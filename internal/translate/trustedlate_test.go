package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTrustedLateForms has bodies of trusted functions with code that can write a parameter
// after the function returned, in an indirect form, and tells if it is an error (issue #906).
func TestTrustedLateForms(t *testing.T) {
	const inn = "\n\n//lean:trusted\nfunc inn(s []int) { d := make(chan int); go func() { defer close(d); s[0] = 7 }(); if len(s) > 1 { panic(1) }; <-d }"
	const c = "c := make(chan int); go func() { defer close(c); "
	for _, tc := range []struct {
		body string
		bad  bool
	}{
		// A method value.
		{"f := q.Do; go f() }", true},
		{"f := q.Do; time.AfterFunc(1, f) }", true},
		{"f := q.Do; go func() { f() }() }", true},
		{"f := q.Do; defer func() { go f() }() }", true},
		{"var f func(); f = q.Do; g := f; go g() }", true},
		{"f := Doer(q).Do; go f() }", true},
		{"f := sort.IntSlice(s).Swap; go f(0, 1) }", true},
		{"m := map[int]func(){0: q.Do}; go m[0]() }", true},
		{"x := struct{ f func() }{q.Do}; go x.f() }", true},
		{"run(q.Do) }\n\n//lean:trusted\nfunc run(f func()) { go f() }", true},
		{"w := &W{q.Do}; w.Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"w := &W{func() { q.n = 7 }}; w.Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"w := &W{}; w.f = q.Do; w.Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"w := &W{q.Do}; gof(w.f) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gof(f func()) { go f() }", true},
		{"w := &W{q.Do}; late(w.f) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc late(f func()) { time.AfterFunc(1, f) }", true},
		{"gowp(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"gowp(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { gow(w) }\n\n//lean:trusted\nfunc gow(w *W) { go w.f() }", true},
		{"var g goer = &W{q.Do}; g.Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\ntype goer interface{ Go() }", true},
		{"w := &W{q.Do}; w.now() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) now() { w.f() }", false},
		{"w := &W{q.Do}; w.f(); other() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other() { go println(1) }", false},
		{"var e error = &W{q.Do}; start(e) }\n\n//lean:trusted\nfunc start(e error) { e.(*W).Go() }\n\ntype W struct{ f func() }\n\nfunc (w *W) Error() string { return \"\" }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"var x any = &W{q.Do}; start(x) }\n\n//lean:trusted\nfunc start(x any) { x.(*W).Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:ensures r != nil\nfunc Make() (r *Q) { r = &Q{}; w := &W{r.Do}; w.Go(); return r }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"w := &W{q.Do}; h := w.Go; h() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"f := gowp; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"ps := []func(*W){gowp}; ps[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"w := &W{q.Do}; x := struct{ g func() }{w.Go}; x.g() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"f := (*W).Go; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"w := &W{q.Do}; var o sync.Once; o.Do(w.Go) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"gg[*W](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc gg[T interface{ Go() }](x T) { x.Go() }", true},
		{"sort.Sort(L{q.Do, q.Do}) }\n\ntype L []func()\n\n//lean:trusted\nfunc (l L) Len() int { return 2 }\n\n//lean:trusted\nfunc (l L) Swap(i, j int) {}\n\n//lean:trusted\nfunc (l L) Less(i, j int) bool { go l[0](); return false }", true},
		{"srt(L{q.Do, q.Do}) }\n\ntype L []func()\n\n//lean:trusted\nfunc (l L) Len() int { return 2 }\n\n//lean:trusted\nfunc (l L) Swap(i, j int) {}\n\n//lean:trusted\nfunc (l L) Less(i, j int) bool { go l[0](); return false }\n\n//lean:trusted\nfunc srt(l L) { sort.Sort(l) }", true},
		{"hook(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\nvar hook = gowp", true},
		{"w := &W{q.Do}; h := w.now; h() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) now() { w.f() }", false},
		{"sort.Sort(sort.IntSlice(s)); f := q.Do; f() }", false},
		{"hook(&W{q.Do}) }\n\ntype W struct{ f func() }\n\nvar hook = func(w *W) { go w.f() }", true},
		{"hook(&W{q.Do}) }\n\ntype W struct{ f func() }\n\nvar hook = func(w *W) { w.f() }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, r R) { r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { g := run; g(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { g := gowp; g = run; g(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{run}; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := &R{}; r.run = run; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run []func(*W)) { for _, f := range run { f(&W{q.Do}) } }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { func() { run(&W{q.Do}) }() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; r.run = run; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; p := &r.run; *p = run; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { a := [1]func(*W){now}; for _, a[0] = range []func(*W){run} { }; a[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { a := [1]func(*W){now}; copy(a[:], []func(*W){run}); a[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := &R{now}; p := r; p.run = run; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; r.set(run); r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\nfunc (r *R) set(f func(*W)) { r.run = f }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; f := r.set; f(run); r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\nfunc (r *R) set(f func(*W)) { r.run = f }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { m := map[int]func(*W){0: now}; m[0] = run; m[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; func() { r.run = run }(); r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; r, n := R{run}, 1; _ = n; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { f := R{run}.Run; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { fs := []func(*W){R{run}.Run}; fs[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{run: now}; r.n = 2; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W); n int }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; p := r; p.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { f := R{now}.Run; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := &R{now}; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; if r.run != nil { r.run(&W{q.Do}) } }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, r R) { f := r.Run; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, r R) { use(r.Run, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }\n\n//lean:trusted\nfunc use(f func(*W), w *W) { f(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, r R) { f := r.Run; func() { f(&W{q.Do}) }() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(int)) { f := q.Do; f(); run(2) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other(n int) { go println(n) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(int)) { w := &W{q.Do}; w.f(); other(1) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other(n int) { go println(n) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(int)) { g := func(w *W) { w.f() }; g(&W{q.Do}); other(1) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other(n int) { go println(n) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { call(run, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc call(f func(*W), w *W) { f(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { c := struct{ f func(*W); w *W }{run, &W{q.Do}}; callIn(c) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc call(f func(*W), w *W) { f(w) }\n\n//lean:trusted\nfunc callIn(c struct{ f func(*W); w *W }) { c.f(c.w) }", true},
		{"call(gowp, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc call(f func(*W), w *W) { f(w) }", true},
		{"call(func(w *W) { w.f() }, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc call(f func(*W), w *W) { f(w) }", false},
		{"h := &http.Server{}; set(&h, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) ServeHTTP(http.ResponseWriter, *http.Request) { w.f() }\n\n//lean:trusted\nfunc set(h **http.Server, w *W) { (*h).Handler = w }", true},
		{"k := &K{}; k.set(now); now(&W{q.Do}) }\n\ntype W struct{ f func() }\n\ntype K struct{ g func(*W) }\n\nfunc (k *K) set(g func(*W)) { k.g = g }\n\n//lean:trusted\nfunc now(w *W) { w.f() }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil && len(fs) > 0\n//lean:ensures q != nil\nfunc P(q *Q, fs []func(*W), n func(int)) { fs[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil && len(fs) > 0\n//lean:ensures q != nil\nfunc P(q *Q, fs []func(*W), n func(int)) { two(n, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other(n int) { go println(n) }\n\n//lean:trusted\nfunc two(n func(int), w *W) { n(1); w.f() }", false},
		{"f := q.Do; f() }", false},
		{"f := q.Do; defer f() }", false},
		{"f := q.Do; f(); go func() { println(1) }() }", false},
		{"f := q.Do; var w sync.WaitGroup; w.Add(1); go func() { defer w.Done(); f() }(); w.Wait() }", false},
		{"each(q.Do) }\n\n//lean:trusted\nfunc each(f func()) { f() }", false},
		// A goroutine that a panic or runtime.Goexit ends before its wait.
		{c + "defer func() { recover() }(); inn(s) }(); <-c }" + inn, true},
		{c + "defer func() { recover() }(); mid(s) }(); <-c }\n\n//lean:trusted\nfunc mid(s []int) { inn(s) }" + inn, true},
		{c + "defer func() { recover() }(); f := inn; f(s) }(); <-c }" + inn, true},
		{c + "inn(s) }(); <-c }\n\n//lean:trusted\nfunc inn(s []int) { d := make(chan int); go func() { defer close(d); s[0] = 7 }(); if len(s) > 1 { runtime.Goexit() }; <-d }", true},
		{"f := inn; " + c + "defer func() { recover() }(); f(s) }(); <-c }" + inn, true},
		{"var i inner = list(s); " + c + "defer func() { recover() }(); i.inn() }(); <-c }\n\ntype inner interface{ inn() }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) inn() { inn(l) }" + inn, true},
		{"var e error = list(s); " + c + "defer func() { recover() }(); _ = e.Error() }(); <-c }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) Error() string { inn(l); return \"\" }" + inn, true},
		{c + "defer func() { recover() }(); sort.Sort(list(s)) }(); <-c }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) Len() int { inn(l); return 0 }\n\n//lean:trusted\nfunc (l list) Less(i, j int) bool { return true }\n\n//lean:trusted\nfunc (l list) Swap(i, j int) {}" + inn, true},
		{c + "defer func() { if r := recover(); r != nil { println(fmt.Sprint(r)) } }(); work(s) }(); <-c }\n\n//lean:trusted\nfunc work(s []int) { s[0] = 7 }", false},
		{"var i sort.Interface = list(s); " + c + "defer func() { recover() }(); sort.Sort(i) }(); <-c }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) Len() int { inn(l); return 0 }\n\n//lean:trusted\nfunc (l list) Less(i, j int) bool { return true }\n\n//lean:trusted\nfunc (l list) Swap(i, j int) {}" + inn, true},
		{c + "defer func() { if r := recover(); r != nil { println(fmt.Sprint(r)) } }(); work(s) }(); <-c }\n\n//lean:trusted\nfunc work(s []int) { s[0] = 7 }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) other() { inn(l) }" + inn, false},
		{c + "inn(s) }(); <-c }" + inn, false},
		{c + "defer func() { recover() }(); work(s) }(); <-c }\n\n//lean:trusted\nfunc work(s []int) { s[0] = 7 }", false},
		// A function of the library that runs code later.
		{"var h http.Server; h.RegisterOnShutdown(q.Do) }", true},
		{"c := exec.Command(\"echo\"); c.Stdout = q; c.Start() }", true},
	} {
		src := "package p\n\nimport (\n\t\"fmt\"\n\t\"net/http\"\n\t\"os/exec\"\n\t\"runtime\"\n\t\"sort\"\n\t\"sync\"\n\t\"time\"\n)\n\n" +
			"var (\n\t_ = fmt.Sprint\n\t_ http.Server\n\t_ exec.Cmd\n\t_ = runtime.GC\n\t_ = sort.Ints\n\t_ sync.Mutex\n\t_ time.Time\n)\n\n" +
			"type Q struct{ n int }\n\nfunc (q *Q) Do() { q.n = 7 }\n\nfunc (q *Q) Write(b []byte) (int, error) { q.n = 7; return len(b), nil }\n\ntype Doer interface{ Do() }\n\n" +
			"//lean:trusted\n//lean:requires q != nil && len(s) > 0\n//lean:ensures q != nil\nfunc F(q *Q, s []int) { " + tc.body + "\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if got := err != nil && strings.Contains(err.Error(), "(issue #906)"); got != tc.bad {
			t.Errorf("%s\n\terror = %v, want an error of issue #906: %v", tc.body, err, tc.bad)
		}
	}
}

// TestTrustedLateDep has a trusted function that gives a function in a struct to another
// package, which calls it in a goroutine or before it returns (issue #906).
func TestTrustedLateDep(t *testing.T) {
	const p = "\n\nimport \"m/dep\"\n\ntype Q struct{ n int }\n\nfunc (q *Q) Do() { q.n = 7 }\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc F(q *Q) { w := &dep.W{F: q.Do}; w."
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\ntype W struct{ F func() }\n\nfunc (w *W) Go() { start(w) }\n\nfunc start(w *W) { go w.F() }\n\nfunc (w *W) Now() { w.F() }\n",
		"p/p.go":   "package p" + p + "Go() }\n",
		"q/q.go":   "package q" + p + "Now() }\n",
	})
	if _, err := Dir(filepath.Join(dir, "p"), Options{}); err == nil || !strings.Contains(err.Error(), "(issue #906)") {
		t.Errorf("Go: error = %v", err)
	}
	if _, err := Dir(filepath.Join(dir, "q"), Options{}); err != nil && strings.Contains(err.Error(), "(issue #906)") {
		t.Errorf("Now: error = %v", err)
	}
}
