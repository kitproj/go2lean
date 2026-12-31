package leanmatrix

import (
	"fmt"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The reads of a handler are in a goroutine of their own: a write that a
// request can see is a race, also after ListenAndServe has returned, and a
// deadlock of the rest of the program does not hide behind the requests.
func TestHTTPHandlerReads(t *testing.T) {
	const locked = `mu.Lock(); n := c.n; mu.Unlock(); fmt.Fprintf(w, "%d", n)`
	for _, tc := range []struct {
		name, handler, before, after string
		raced, stuck                 bool
	}{
		{name: "write during requests", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, before: `go func() { c.n = 1 }()`, raced: true},
		{name: "write after the server", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "write before the server", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, before: `c.n = 1`},
		{name: "variable", handler: `n := plain; fmt.Fprintf(w, "%d", n)`, after: `plain = 2`, raced: true},
		{name: "read of a constant variable", handler: `n := fixed; fmt.Fprintf(w, "%s", n)`},
		{name: "in a loop", handler: `for { select { case <-r.Context().Done(): return; default: }; s := c.s; fmt.Fprintf(w, "%s", s) }`, after: `c.s = "x"`, raced: true},
		{name: "in a select", handler: `select { case <-r.Context().Done(): n := c.n; fmt.Fprintf(w, "%d", n); default: }`, after: `c.n = 1`, raced: true},
		{name: "in a branch", handler: `_, err := w.Write([]byte("x")); if err != nil { ok := c.ok; fmt.Fprintf(w, "%t", ok) }`, after: `c.ok = true`, raced: true},
		{name: "second read", handler: `s := c.s; fmt.Fprintf(w, "%s", s); n := c.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "second handler", handler: `s := c.s; fmt.Fprintf(w, "%s", s) }); m.HandleFunc("/b", func(w http.ResponseWriter, r *http.Request) { n := c.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "locked", handler: locked, before: `go func() { mu.Lock(); c.n = 1; mu.Unlock() }()`, after: `mu.Lock(); c.n++; mu.Unlock()`},
		{name: "read lock", handler: `c.mu.RLock(); n := c.n; s := c.s; c.mu.RUnlock(); fmt.Fprintf(w, "%d %s", n, s)`, after: `c.mu.Lock(); c.n = 1; c.s = "x"; c.mu.Unlock()`},
		{name: "other lock", handler: locked, after: `c.mu.Lock(); c.n = 1; c.mu.Unlock()`, raced: true},
		{name: "writer with a read lock", handler: `c.mu.RLock(); n := c.n; c.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `c.mu.RLock(); c.n = 1; c.mu.RUnlock()`, raced: true},
		{name: "deadlock after the server", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, after: `<-never`, stuck: true},
		{name: "lock that is never free", handler: locked, before: `mu.Lock()`, after: `mu.Lock()`, stuck: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			src := `package handlers
import (
	"fmt"
	"net/http"
	"sync"
)
type state struct {
	mu sync.RWMutex
	n  int
	s  string
	ok bool
}
//lean:system
func Run() {
	c := &state{}
	c.n = 0
	var mu sync.Mutex
	never := make(chan int)
	plain, fixed := 1, "x"
	_, _, _ = plain, fixed, never
	mu.Lock()
	mu.Unlock()
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) { ` + tc.handler + ` })
	s := &http.Server{Handler: m}
	` + tc.before + `
	_ = s.ListenAndServe()
	` + tc.after + `
}`
			res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
			if err != nil {
				t.Fatal(err)
			}
			checkHTTPSystemLean(t, res.Gen+fmt.Sprintf(`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.Run.system
  let (states, edges) := graph sys 4000
  unless edges.isSome do throw (IO.userError "too many states")
  if states.any (fun st => st.panicked) then throw (IO.userError "a panic")
  unless states.any (fun st => cellRaced sys st) == %t do throw (IO.userError "wrong race result")
  -- With the goroutine of the reads: the server was registered.
  unless states.any (fun st => deadlocked sys st && st.procs.length > 1) || !%t do throw (IO.userError "the deadlock is hidden")
`, tc.raced, tc.stuck))
		})
	}
}

// The goroutine of the reads stands for any number of requests only if no other
// goroutine can tell that it waited for a lock (syshttpreads.go).
func TestHTTPHandlerReadsNeedNoTryLock(t *testing.T) {
	for _, lock := range []string{"Mutex", "RWMutex"} {
		src := `package handlers
import (
	"net/http"
	"sync"
)
//lean:system
func Run() {
	var mu sync.` + lock + `
	m := http.NewServeMux()
	s := &http.Server{Handler: m}
	go func() {
		if mu.TryLock() {
			mu.Unlock()
		}
	}()
	_ = s.ListenAndServe()
}`
		_, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
		if err == nil || !strings.Contains(err.Error(), "TryLock") {
			t.Errorf("sync.%s: %v, want a refusal of TryLock", lock, err)
		}
	}
}
