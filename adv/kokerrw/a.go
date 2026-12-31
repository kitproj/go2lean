package kokerrw
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }

//lean:trusted
//lean:ensures true
func T(f func()) (err error) { defer func() { if e, ok := recover().(error); ok { err = e } }(); f(); return nil }
