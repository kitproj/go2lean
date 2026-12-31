package kdeep
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }
func run(f func()) { defer func() { recover().(*E).n = 7 }(); f() }

//lean:trusted
//lean:ensures true
func T(f func()) { run(f) }
