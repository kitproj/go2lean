package translate

import (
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
