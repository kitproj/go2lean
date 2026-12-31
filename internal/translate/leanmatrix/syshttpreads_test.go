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
	const find = `k := r.PathValue("k"); e, ok := table[k]; if !ok { http.Error(w, "no", 404); return }; `
	const nested = `e := table["a"]; e.mu.RLock(); f := table["b"]; e.mu.RUnlock(); `
	const locked = `mu.Lock(); n := c.n; mu.Unlock(); fmt.Fprintf(w, "%d", n)`
	for _, tc := range []struct {
		name, handler, before, after string
		raced, stuck, refused        bool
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
		{name: "first of two reads", handler: `n := c.n; fmt.Fprintf(w, "%d", n); s := c.s; fmt.Fprintf(w, "%s", s)`, after: `c.n = 1`, raced: true},
		{name: "node", handler: find + `n := e.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "other node", handler: find + `n := e.n; fmt.Fprintf(w, "%d", n)`, after: `other.n = 1`, raced: true},
		{name: "node that is not in the map", handler: find + `n := e.n; fmt.Fprintf(w, "%d", n)`, after: `loose.n = 1`},
		{name: "other field of a node", handler: find + `n := e.n; fmt.Fprintf(w, "%d", n)`, after: `c.s = "x"`},
		{name: "node with its lock", handler: find + `e.mu.RLock(); n := e.n; e.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `c.mu.Lock(); c.n = 1; c.mu.Unlock()`},
		{name: "node with the lock of another", handler: find + `e.mu.RLock(); n := e.n; e.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `c.mu.Lock(); other.n = 1; c.mu.Unlock()`, raced: true},
		{name: "map with a lock", handler: `k := r.PathValue("k"); mu.Lock(); _, ok := table[k]; mu.Unlock(); if ok { return }; fmt.Fprint(w, "x")`, refused: true},
		{name: "changed map with a lock", handler: `k := r.PathValue("k"); mu.Lock(); _, ok := table[k]; mu.Unlock(); if ok { return }; fmt.Fprintf(w, "x")`, after: `mu.Lock(); table["c"] = loose; mu.Unlock()`},
		{name: "changed map with no lock", handler: `k := r.PathValue("k"); _, ok := table[k]; if ok { return }; fmt.Fprintf(w, "x")`, after: `mu.Lock(); table["c"] = loose; mu.Unlock()`, raced: true},
		{name: "node that the map lost", handler: `mu.Lock(); e := table["a"]; mu.Unlock(); n := e.n; fmt.Fprintf(w, "%d", n)`, after: `mu.Lock(); old := table["a"]; table["a"] = loose; mu.Unlock(); if old != nil { old.n = 7 }`, raced: true},
		{name: "node that nobody finds", handler: `mu.Lock(); e := table["a"]; mu.Unlock(); e.mu.RLock(); n := e.n; e.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `mu.Lock(); table["a"] = nil; mu.Unlock()`},
		{name: "section with no read", handler: `mu.Lock(); e := table["a"]; mu.Unlock(); e.mu.RLock(); e.mu.RUnlock(); fmt.Fprintf(w, "x")`, after: `mu.Lock(); table["a"] = nil; mu.Unlock()`},
		{name: "node found in the section of a node", handler: nested + `x := f.n; fmt.Fprintf(w, "%d", x)`, after: `other.n = 7`, raced: true},
		{name: "other field of a node found in a section", handler: nested + `x := f.n; fmt.Fprintf(w, "%d", x)`, after: `other.s = "x"`},
		{name: "map read in the section of a node", handler: nested + `x := f.n; fmt.Fprintf(w, "%d", x)`, after: `table["c"] = loose`, raced: true},
		{name: "read in the section of a node", handler: `e := table["a"]; e.mu.RLock(); y := e.n; f := table["b"]; e.mu.RUnlock(); x := f.ok; fmt.Fprintf(w, "%d %t", y, x)`, after: `c.n = 7`, raced: true},
		{name: "third node", handler: nested + `f.mu.RLock(); g := table["a"]; f.mu.RUnlock(); x := g.n; fmt.Fprintf(w, "%d", x)`, after: `c.n = 7`, raced: true},
		{name: "second handler", handler: `s := c.s; fmt.Fprintf(w, "%s", s) }); m.HandleFunc("/b", func(w http.ResponseWriter, r *http.Request) { n := c.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "locked", handler: locked, before: `go func() { mu.Lock(); c.n = 1; mu.Unlock() }()`, after: `mu.Lock(); c.n++; mu.Unlock()`},
		{name: "read lock", handler: `c.mu.RLock(); n := c.n; s := c.s; c.mu.RUnlock(); fmt.Fprintf(w, "%d %s", n, s)`, after: `c.mu.Lock(); c.n = 1; c.s = "x"; c.mu.Unlock()`},
		{name: "other lock", handler: locked, after: `c.mu.Lock(); c.n = 1; c.mu.Unlock()`, raced: true},
		{name: "writer with a read lock", handler: `c.mu.RLock(); n := c.n; c.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `c.mu.RLock(); c.n = 1; c.mu.RUnlock()`, raced: true},
		{name: "write after a failed shutdown", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, before: `go func() { ctx, cancel := context.WithCancel(context.Background()); cancel(); if err := s.Shutdown(ctx); err != nil { c.n = 1 } }()`, raced: true},
		{name: "shutdown with the lock of a request", handler: locked, before: `go func() { mu.Lock(); _ = s.Shutdown(context.Background()); mu.Unlock() }()`, after: `mu.Lock()`, stuck: true},
		{name: "writer that waits for a read lock", handler: `c.mu.RLock(); n := c.n; c.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, before: `go func() { c.mu.Lock(); c.n = 1; c.mu.Unlock() }()`, after: `c.mu.RLock(); n := c.n; c.mu.RUnlock(); _ = n`},
		{name: "deadlock after the server", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, after: `<-never`, stuck: true},
		{name: "lock that is never free", handler: locked, before: `mu.Lock()`, after: `mu.Lock()`, stuck: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			table := ""
			if strings.Contains(tc.handler, "table[") {
				table = `table := map[string]*state{"a": c, "b": other}`
			}
			src := `package handlers
import (
	"context"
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
	other := &state{}
	loose := &state{}
	other.n, loose.n = 0, 0
	` + table + `
	var mu sync.Mutex
	never := make(chan int)
	plain, fixed := 1, "x"
	_, _, _, _ = plain, fixed, never, context.Background()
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
			if tc.refused {
				if err == nil {
					t.Fatal("accepted")
				}
				return
			}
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

// A captured pointer that the program assigns can point to another object when a
// request reads through it.
func TestHTTPHandlerReadsThroughFixedPointer(t *testing.T) {
	const src = `package handlers
import (
	"fmt"
	"net/http"
)
type state struct{ n int }
//lean:system
func Run() {
	c := &state{}
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) { n := c.n; fmt.Fprintf(w, "%d", n) })
	s := &http.Server{Handler: m}
	c = &state{}
	_ = s.ListenAndServe()
}`
	_, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
	if err == nil || !strings.Contains(err.Error(), "the variable c in a function literal, which the program assigns after its declaration") {
		t.Errorf("%v, want a refusal of the assignment of c", err)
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

// The errors of a server are unknown, and its strings are not. So a program with
// a server can have a map with strings as keys if it builds no text itself.
func TestHTTPSystemStringKeys(t *testing.T) {
	for name, want := range map[string]string{`"b"`: "", `fmt.Sprintf("%d", 1)`: "a map with strings as keys"} {
		src := `package handlers
import (
	"fmt"
	"net/http"
)
//lean:system
func Run() {
	m := http.NewServeMux()
	s := &http.Server{Handler: m}
	counts := map[string]int{"a": 1}
	counts[` + name + `] = 2
	fmt.Println(counts["a"])
	_ = s.ListenAndServe()
}`
		_, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
		if want == "" && err != nil || want != "" && (err == nil || !strings.Contains(err.Error(), want)) {
			t.Errorf("key %s: %v, want %q", name, err, want)
		}
	}
}

// Both outcomes of a lookup are possible, and ok keeps the one that it has.
func TestHTTPHandlerFindsNode(t *testing.T) {
	const src = `package handlers
import "net/http"
type state struct{ n int }
//lean:system
func Run() {
	table := map[string]*state{"a": &state{}}
	m := http.NewServeMux()
	m.HandleFunc("/node/{k}", func(w http.ResponseWriter, r *http.Request) {
		_, ok := table[r.PathValue("k")]
		if ok { return }
		k := r.PathValue("k")
		_, ok2 := table[k]
		if !ok2 {
			_, absent := w.Write([]byte("x"))
			if absent != nil { return }
			if ok2 {
				_, both := w.Write([]byte("x"))
				if both != nil { return }
			}
			return
		}
		if ok2 {
			_, present := w.Write([]byte("x"))
			if present != nil { return }
		} else {
			_, neither := w.Write([]byte("x"))
			if neither != nil { return }
		}
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	fixed := strings.Replace(src, "		_, ok := table[r.PathValue(\"k\")]\n		if ok { return }\n", "", 1)
	if _, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{}); err == nil {
		t.Error("accepted a call in a key")
	}
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(fixed)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var lean strings.Builder
	lean.WriteString(res.Gen)
	lean.WriteString(`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.Run.system
  let (states, edges) := graph sys 1000
  unless edges.isSome do throw (IO.userError "too many states")
  let reached := fun (line : String) => states.any fun st => st.procs.any fun p =>
    (sys.funcs.getD p.fid default).pos.getD p.pc "" == line
`)
	for name, want := range map[string]bool{"absent": true, "both": false, "present": true, "neither": false} {
		before, _, _ := strings.Cut(fixed, "_, "+name+" :=")
		fmt.Fprintf(&lean, "  unless reached \"handler.go:%d\" == %t do throw (IO.userError \"wrong reachability for %s\")\n", strings.Count(before, "\n")+1, want, name)
	}
	checkHTTPSystemLean(t, lean.String())
}
