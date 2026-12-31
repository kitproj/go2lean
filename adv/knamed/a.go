package knamed
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }
func done() { if e, ok := recover().(*E); ok { e.n = 7 } }

//lean:trusted
//lean:ensures true
func T(f func()) { defer done(); f() }
