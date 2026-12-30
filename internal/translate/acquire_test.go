package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestAcquires has functions that acquire a mutex, an atomic or a channel, and callers that
// can reach shared memory, and tells if the call is an error (issues #1183 and #1556).
func TestAcquires(t *testing.T) {
	const same = "\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; h(); return x == g.N }"
	const trusted = "//lean:trusted\n//lean:ensures true\n"
	const global = "var mu sync.Mutex\n\n"
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		// With no trusted function.
		{global + "func h() { mu.Unlock(); mu.Lock() }" + same, true},
		{global + "func h() { h2() }\n\nfunc h2() { mu.Unlock(); mu.Lock() }" + same, true},
		{global + "func h() { mu.Lock(); mu.Unlock() }\n\nfunc ap(f func()) { f() }\n\nfunc Same(g *G) bool { x := g.N; ap(h); return x == g.N }", true},
		{global + "type I interface{ h() }\n\ntype M struct{}\n\nfunc (M) h() { mu.Lock(); mu.Unlock() }\n\n//lean:requires i != nil\nfunc Same(i I, g *G) bool { x := g.N; i.h(); return x == g.N }", true},
		{global + "type L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { mu.Lock(); mu.Unlock(); return false }\n\nfunc Same(g *G) bool { x := g.N; sort.Sort(L{1, 2}); return x == g.N }", true},
		{"type L struct{ mu *sync.Mutex }\n\nfunc (l L) h() { l.mu.Unlock(); l.mu.Lock() }\n\nfunc Same(l L, g *G) bool { x := g.N; l.h(); return x == g.N }", true},
		{global + "func h() { mu.Lock(); mu.Unlock() }\n\nfunc Same() { h() }", false},
		{global + "func h() { mu.Lock(); mu.Unlock() }\n\nfunc Same(n int, s string) { h() }", false},
		{"func h() { var m sync.Mutex; m.Lock(); m.Unlock() }" + same, false},
		{"type S struct {\n\tmu sync.Mutex\n\tn  int\n}\n\n//lean:requires s != nil\nfunc (s *S) h() { s.mu.Lock(); s.n++; s.mu.Unlock() }\n\n//lean:requires s != nil\nfunc Same(s *S) { s.h() }", false},

		// In a trusted function.
		{trusted + "func hh(m *sync.Mutex) { m.Unlock(); m.Lock() }\n\n//lean:requires m != nil\nfunc Same(m *sync.Mutex, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(m *atomic.Int32) { for m.Load() == 0 { } }\n\n//lean:requires m != nil\nfunc Same(m *atomic.Int32, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(m *atomic.Int32) { f := m.Load; for f() == 0 { } }\n\n//lean:requires m != nil\nfunc Same(m *atomic.Int32, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(m *sync.RWMutex) { m.RLocker().Lock() }\n\n//lean:requires m != nil\nfunc Same(m *sync.RWMutex, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(m *sync.Mutex) { (*sync.Mutex).Lock(m) }\n\n//lean:requires m != nil\nfunc Same(m *sync.Mutex, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(s *S) { f := s.mu.Lock; f() }\n\ntype S struct {\n\tmu sync.Mutex\n\tn  int\n}\n\n//lean:requires s != nil\nfunc Same(s *S) bool { x := s.n; hh(s); return x == s.n }", true},
		{trusted + "func h() { c := make(chan int); go func() { defer close(c) }(); <-c }" + same, false},
		{trusted + "func h() { var w sync.WaitGroup; w.Add(1); go func() { defer w.Done() }(); w.Wait() }" + same, false},
		{trusted + "func h() { var m sync.Map; m.Store(1, 2); f := m.Load; f(1) }" + same, false},
		{trusted + "func hh(p *sync.Mutex) { m := p; m.Unlock(); m.Lock() }\n\n//lean:requires p != nil\nfunc Same(p *sync.Mutex, g *G) bool { x := g.N; hh(p); return x == g.N }", true},
		{trusted + "func hh(p *sync.Mutex) { var m sync.Locker = p; m.Unlock(); m.Lock() }\n\n//lean:requires p != nil\nfunc Same(p *sync.Mutex, g *G) bool { x := g.N; hh(p); return x == g.N }", true},
		{trusted + "func h() { s := &S{}; s.mu.Lock(); s.mu.Unlock() }\n\ntype S struct {\n\tmu sync.Mutex\n\tn  int\n}" + same, false},
		{trusted + "func h() { m := &sync.Mutex{}; m.Lock(); m.Unlock() }" + same, false},
		{trusted + "func h() { time.Sleep(1); <-time.After(1); t := time.NewTimer(1); <-t.C }" + same, false},
	} {
		src := "package p\n\n"
		for _, path := range []string{"sort", "sync", "sync/atomic", "time"} {
			if strings.Contains(tc.code, path[strings.LastIndex(path, "/")+1:]+".") {
				src += "import \"" + path + "\"\n\n"
			}
		}
		src += "type G struct{ N int }\n\n" + tc.code + "\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if got := err != nil && strings.Contains(err.Error(), "(issue #1556)"); got != tc.bad || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error of issue #1556: %v", tc.code, err, tc.bad)
		}
	}
}

// TestAcquiresDep has a trusted function that waits on a channel of another package, as in
// issue #1183.
func TestAcquiresDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"sig/s.go": "package sig\n\nimport (\n\t\"sync\"\n\t\"time\"\n)\n\nvar tick = time.NewTicker(1)\n\nvar req, done = make(chan int), make(chan int)\n\nfunc Step() { req <- 1; <-done }\n\nvar mu sync.Mutex\n\nvar w sync.WaitGroup\n\nfunc Wait() { w.Wait() }\n\nvar emb struct{ sync.Mutex }\n\nfunc Embedded() { emb.Unlock(); emb.Lock() }\n\nvar cond = sync.NewCond(&mu)\n\nfunc CondL() { cond.L.Unlock(); cond.L.Lock() }\n\nfunc Value() { f, g := mu.Unlock, mu.Lock; f(); g() }\n\nfunc None() int { <-tick.C; return cap(own()) }\n\nfunc own() chan int { return make(chan int) }\n",
		"p/p.go":   "package p\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.Step() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"r/r.go":   "package r\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.Value() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"w/w.go":   "package w\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.Wait() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"e/e.go":   "package e\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.Embedded() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"l/l.go":   "package l\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.CondL() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"q/q.go":   "package q\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.None() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
	})
	for _, p := range []string{"p", "r", "w", "e", "l"} {
		if _, err := Dir(filepath.Join(dir, p), Options{}); err == nil || !strings.Contains(err.Error(), "a use of the function wait, which can acquire") {
			t.Errorf("%s: error = %v", p, err)
		}
	}
	if _, err := Dir(filepath.Join(dir, "q"), Options{}); err != nil {
		t.Errorf("None: error = %v", err)
	}
}

// TestAcquiresStruct checks that a trusted function that locks the mutex of a struct gives the
// caller a new struct (issue #1183).
func TestAcquiresStruct(t *testing.T) {
	for _, body := range []string{"s.mu.Unlock(); s.mu.Lock()", "k(s)", "s.rw.RUnlock(); s.rw.RLock()", "atomic.LoadInt32(&s.i)", "s.o.Do(func() {})", "s.a.Load()"} {
		src := "package p\n\nimport (\n\t\"sync\"\n\t\"sync/atomic\"\n)\n\ntype S struct {\n\tmu sync.Mutex\n\trw sync.RWMutex\n\to  sync.Once\n\ti  int32\n\ta  atomic.Int32\n\tn  int\n}\n\n//lean:trusted\n//lean:requires s != nil\n//lean:ensures true\nfunc hh(s *S) { " + body +
			" }\n\n//lean:trusted\nfunc k(s *S) { s.mu.Unlock(); s.mu.Lock() }\n\n//lean:requires s != nil\nfunc Same(s *S) bool { x := s.n; hh(s); return x == s.n }\n"
		r, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if err != nil || !strings.Contains(r.Gen, "opaque hh (s : (Option S)) : GoIO (Option S)") {
			t.Errorf("%s: the model does not give s back (error %v)\n%s", body, err, r.Gen)
		}
	}
}
