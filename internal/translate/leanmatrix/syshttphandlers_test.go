package leanmatrix

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// An error on the first checked write should reach the retry, which can
// succeed or fail. Returning from the handler must skip later writes.
// Inspect the reachable source positions without opening a real listener.
func TestHTTPHandlerWrites(t *testing.T) {
	const src = `package handlers
import (
	"fmt"
	web "net/http"
)
//lean:system
func Run() {
	m := web.NewServeMux()
	m.HandleFunc("/dag", func(w web.ResponseWriter, r *web.Request) {
		w.Header().Set("Content-Type", "application/json")
		_, _ = w.Write([]byte("first"))
		fmt.Fprintf(w, "%s", "next")
		_, err := w.Write([]byte("x"))
		if err != nil {
			web.Error(w, err.Error(), web.StatusInternalServerError)
			_, retry := fmt.Fprintf(w, "%s", "retry")
			if retry == nil {
				_, succeeded := w.Write([]byte("ok"))
				if succeeded != nil { return }
			} else {
				web.Error(w, retry.Error(), 500)
				_, failed := w.Write([]byte("fail"))
				if failed != nil { return }
			}
			return
		}
		if err != nil {
			_, unreachable := w.Write([]byte("unreachable"))
			if unreachable != nil { return }
		}
		_, firstOK := w.Write([]byte("done"))
		if firstOK != nil { web.Error(w, "error", web.StatusBadGateway) }
	})
	s := &web.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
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
	for _, name := range []string{"err", "retry", "succeeded", "failed", "firstOK", "unreachable"} {
		before, _, ok := strings.Cut(src, "_, "+name+" :=")
		if !ok {
			t.Fatal(name)
		}
		line := strings.Count(before, "\n") + 1
		fmt.Fprintf(&lean, "  unless reached \"handler.go:%d\" == %t do throw (IO.userError \"wrong reachability for %s\")\n", line, name != "unreachable", name)
	}
	checkHTTPSystemLean(t, lean.String())
}

// The code after a flush is reached, and a flush neither panics nor ends the
// handler. A write after it still has both outcomes.
func TestHTTPHandlerFlush(t *testing.T) {
	const src = `package handlers
import (
	"fmt"
	web "net/http"
)
//lean:system
func Run() {
	m := web.NewServeMux()
	m.HandleFunc("/events", func(w web.ResponseWriter, r *web.Request) {
		w.(web.Flusher).Flush()
		w.Header().Set("Content-Type", "text/event-stream")
		_, err := fmt.Fprintf(w, "%s", "data")
		if err != nil {
			web.Error(w, err.Error(), 500)
			((w).(web.Flusher)).Flush()
			_, failed := w.Write([]byte("x"))
			if failed != nil { return }
			return
		}
		w.(web.Flusher).Flush()
		_, again := w.Write([]byte("x"))
		if again != nil {
			_, lost := w.Write([]byte("x"))
			if lost != nil { return }
		} else {
			_, kept := w.Write([]byte("x"))
			if kept != nil { return }
		}
	})
	s := &web.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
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
  if states.any (fun st => st.panicked || cellRaced sys st) then throw (IO.userError "a flush reached a bad state")
  let reached := fun (line : String) => states.any fun st => st.procs.any fun p =>
    (sys.funcs.getD p.fid default).pos.getD p.pc "" == line
`)
	for _, name := range []string{"err", "failed", "again", "lost", "kept"} {
		before, _, ok := strings.Cut(src, "_, "+name+" :=")
		if !ok {
			t.Fatal(name)
		}
		fmt.Fprintf(&lean, "  unless reached \"handler.go:%d\" do throw (IO.userError \"%s is not reached\")\n", strings.Count(before, "\n")+1, name)
	}
	checkHTTPSystemLean(t, lean.String())
}

// The handler of / in Kit. The error of the write is a new one, so both of
// its outcomes follow a failed os.Stat, and the old one does not come back.
func TestHTTPHandlerReusedError(t *testing.T) {
	const src = `package handlers
import (
	"net/http"
	"os"
)
//lean:system
func Run() {
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		_, err := os.Stat("index.html")
		if err == nil {
			http.ServeFile(w, r, "index.html")
			_, served := w.Write([]byte("x"))
			if served != nil { return }
			return
		}
		if err == nil {
			_, stale := w.Write([]byte("x"))
			if stale != nil { return }
		}
		_, err = w.Write([]byte("page"))
		if err != nil {
			http.Error(w, err.Error(), 500)
			_, failed := w.Write([]byte("x"))
			if failed != nil { return }
			return
		}
		_, wrote := w.Write([]byte("x"))
		if wrote != nil { return }
		if err != nil {
			_, old := w.Write([]byte("x"))
			if old != nil { return }
		}
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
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
  if states.any (fun st => st.panicked || cellRaced sys st) then throw (IO.userError "a handler reached a bad state")
  let reached := fun (line : String) => states.any fun st => st.procs.any fun p =>
    (sys.funcs.getD p.fid default).pos.getD p.pc "" == line
`)
	for _, c := range []struct {
		name string
		want bool
	}{{"served", true}, {"stale", false}, {"failed", true}, {"wrote", true}, {"old", false}} {
		before, _, ok := strings.Cut(src, "_, "+c.name+" :=")
		if !ok {
			t.Fatal(c.name)
		}
		fmt.Fprintf(&lean, "  unless reached \"handler.go:%d\" == %t do throw (IO.userError \"wrong reachability for %s\")\n", strings.Count(before, "\n")+1, c.want, c.name)
	}
	checkHTTPSystemLean(t, lean.String())
}

// The control flow of the streaming handlers of Kit. A break in a select ends
// the select, and one in a loop ends the loop. The error of an iteration does
// not reach the next one. The server can still shut down.
func TestHTTPHandlerLoops(t *testing.T) {
	const src = `package handlers
import (
	"context"
	"fmt"
	"net/http"
	"time"
)
//lean:system
func Run() {
	m := http.NewServeMux()
	m.HandleFunc("/logs/{task}", func(w http.ResponseWriter, r *http.Request) {
		task := r.PathValue("task")
		_, err := fmt.Fprintf(w, "%s", task)
		for {
			_, inner := w.Write([]byte(task))
			if inner != nil {
				http.Error(w, task, 500)
				break
			}
			select {
			case <-r.Context().Done():
				_, gone := w.Write([]byte("x"))
				if gone != nil { return }
				return
			case <-time.After(1 * time.Second):
				if err != nil { break }
				_, tick := w.Write([]byte("x"))
				if tick != nil { continue }
			}
			_, after := w.Write([]byte("x"))
			if after != nil { continue }
			if err == nil {
				_, err = w.Write([]byte("x"))
				if err != nil {
					_, again := w.Write([]byte("x"))
					if again != nil { return }
				}
			}
		}
		_, ended := w.Write([]byte("x"))
		if ended != nil { return }
		if err != nil {
			_, kept := w.Write([]byte("x"))
			if kept != nil { return }
		}
		select {
		case <-r.Context().Done():
			return
		default:
		}
		<-r.Context().Done()
		for {
			return
		}
	})
	m.HandleFunc("/spin", func(w http.ResponseWriter, r *http.Request) {
		for {
			for {
				break
			}
			_, nested := w.Write([]byte("x"))
			if nested != nil { continue }
			select {
			case <-r.Context().Done():
				break
			case <-time.After(1):
				for {
				}
			}
		}
		_, never := w.Write([]byte("x"))
		if never != nil { return }
	})
	s := &http.Server{Handler: m}
	go func() {
		_ = s.Shutdown(context.Background())
	}()
	_ = s.ListenAndServe()
}`
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var lean strings.Builder
	lean.WriteString(res.Gen)
	lean.WriteString(`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.Run.system
  let (states, edges) := graph sys 4000
  if states.size > 400 then throw (IO.userError s!"{states.size} states: a local of an iteration stays")
  unless edges.isSome do throw (IO.userError "too many states")
  if states.any (fun st => st.panicked || cellRaced sys st) then throw (IO.userError "a handler reached a bad state")
  unless states.any (mainDone sys) do throw (IO.userError "the server cannot end")
  let reached := fun (line : String) => states.any fun st => st.procs.any fun p =>
    (sys.funcs.getD p.fid default).pos.getD p.pc "" == line
`)
	line := func(at string) int {
		before, _, ok := strings.Cut(src, at)
		if !ok {
			t.Fatal(at)
		}
		return strings.Count(before, "\n") + 1
	}
	for _, name := range []string{"inner", "gone", "tick", "after", "again", "ended", "kept", "nested", "never"} {
		fmt.Fprintf(&lean, "  unless reached \"handler.go:%d\" == %t do throw (IO.userError \"wrong reachability for %s\")\n", line("_, "+name+" :="), name != "never", name)
	}
	checkHTTPSystemLean(t, lean.String())
}

// The handler of /logs/{task} in Kit, with a constant path. The scan can end
// at once, and its error is a new one after each loop.
func TestHTTPHandlerReadsFile(t *testing.T) {
	const src = `package handlers
import (
	"bufio"
	"fmt"
	"io"
	"net/http"
	"os"
	"time"
)
//lean:system
func Run() {
	m := http.NewServeMux()
	m.HandleFunc("/logs", func(w http.ResponseWriter, r *http.Request) {
		file, err := os.Open("task.log")
		if err != nil {
			http.Error(w, err.Error(), 500)
			_, missing := w.Write([]byte("x"))
			if missing != nil { return }
			return
		}
		defer file.Close()
		for {
			scanner := bufio.NewScanner(file)
			for scanner.Scan() {
				line := scanner.Text()
				_, err := fmt.Fprintf(w, "data: %s", line)
				if err != nil {
					http.Error(w, err.Error(), 500)
					return
				}
				w.(http.Flusher).Flush()
				if _, inside := w.Write([]byte(line)); inside != nil { return }
			}
			_, scanned := w.Write([]byte("x"))
			if scanned != nil { return }
			if err := scanner.Err(); err != nil {
				http.Error(w, err.Error(), 500)
				_, failed := w.Write([]byte("x"))
				if failed != nil { return }
				return
			}
			if err != nil {
				_, stale := w.Write([]byte("x"))
				if stale != nil { return }
			}
			select {
			case <-r.Context().Done():
				return
			case <-time.After(1 * time.Second):
			}
			_, err := file.Seek(0, io.SeekCurrent)
			if err != nil {
				http.Error(w, err.Error(), 500)
				_, sought := w.Write([]byte("x"))
				if sought != nil { return }
				return
			}
		}
	})
	m.HandleFunc("/first", func(w http.ResponseWriter, r *http.Request) {
		file, _ := os.Open("task.log")
		scanner := bufio.NewScanner(file)
		for scanner.Scan() {
			break
		}
		_, first := w.Write([]byte("x"))
		if first != nil { return }
		file.Close()
	})
	m.HandleFunc("/two", func(w http.ResponseWriter, r *http.Request) {
		_, err := os.Stat("task.log")
		if err != nil { return }
		file, err := os.Open("task.log")
		if err != nil {
			_, reopened := w.Write([]byte("x"))
			if reopened != nil { return }
		}
		file.Close()
	})
	m.HandleFunc("/wait", func(w http.ResponseWriter, r *http.Request) {
		for {
			select {
			case <-r.Context().Done():
				return
			case <-time.After(1):
				continue
			}
			_, skipped := w.Write([]byte("x"))
			if skipped != nil { return }
		}
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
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
  if states.any (fun st => st.panicked || cellRaced sys st) then throw (IO.userError "a handler reached a bad state")
  let reached := fun (line : String) => states.any fun st => st.procs.any fun p =>
    (sys.funcs.getD p.fid default).pos.getD p.pc "" == line
`)
	for _, c := range []struct {
		name string
		want bool
	}{{"missing", true}, {"inside", true}, {"first", true}, {"reopened", true}, {"scanned", true}, {"failed", true}, {"stale", false}, {"sought", true}, {"skipped", false}} {
		before, _, ok := strings.Cut(src, "_, "+c.name+" :=")
		if !ok {
			t.Fatal(c.name)
		}
		fmt.Fprintf(&lean, "  unless reached \"handler.go:%d\" == %t do throw (IO.userError \"wrong reachability for %s\")\n", strings.Count(before, "\n")+1, c.want, c.name)
	}
	checkHTTPSystemLean(t, lean.String())
}

func TestHTTPBindBeforeBaseContext(t *testing.T) {
	const src = `package handlers
import (
	"context"
	"net"
	"net/http"
)
//lean:system
func BindBeforeBase() {
	var base context.Context
	m := http.NewServeMux()
	s := &http.Server{
		Addr: "localhost:-1",
		Handler: m,
		BaseContext: func(net.Listener) context.Context { return base },
	}
	_ = s.ListenAndServe()
}`
	res, err := translate.Sources(map[string][]byte{"server.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	// Go returns on bind failure before invoking BaseContext. If the
	// model dropped that transition, the nil callback would always panic.
	checkHTTPSystemLean(t, res.Gen+`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.BindBeforeBase.system
  let (states, edges) := graph sys 1000
  unless edges.isSome do throw (IO.userError "too many states")
  unless states.any (fun st => mainDone sys st && !st.panicked) do
    throw (IO.userError "bind failure must return before BaseContext")
`)
}

func checkHTTPSystemLean(t *testing.T, lean string) {
	t.Helper()
	if testing.Short() {
		return
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	file := filepath.Join(t.TempDir(), "handler.lean")
	if err := os.WriteFile(file, []byte(lean), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean reachability: %v\n%s\n%s", err, out, lean)
	}
}

func TestHTTPServerAddress(t *testing.T) {
	src, err := os.ReadFile(filepath.Join("..", "testdata", "syshttpaddr", "input.go"))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Sources(map[string][]byte{"input.go": src}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	checkHTTPSystemLean(t, res.Gen+`
open Go2Lean.Conc
#eval show IO Unit from do
  for sys in [p.ReadServerAddress.system, p.ReadDefaultAddress.system] do
    let (states, edges) := graph sys 1000
    unless edges.isSome do throw (IO.userError "too many states")
    unless states.any (mainDone sys) do throw (IO.userError "no completed read")
    if states.any (fun st => st.panicked || deadlocked sys st || cellRaced sys st) then
      throw (IO.userError "an address read reached a bad state")
`)
}
