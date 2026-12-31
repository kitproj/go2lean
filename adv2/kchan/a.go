package kchan
type E struct{ n int }
func (e *E) Error() string { return "e" }
var c = make(chan any, 1)

//lean:trusted
//lean:ensures true
func T(f func()) { defer func() { c <- recover() }(); f() }
