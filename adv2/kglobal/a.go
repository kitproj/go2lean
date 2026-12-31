package kglobal
type E struct{ n int }
func (e *E) Error() string { return "e" }
var last error

//lean:trusted
//lean:ensures true
func T(f func()) { defer func() { if e, ok := recover().(error); ok { last = e } }(); f() }
