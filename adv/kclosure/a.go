package kclosure
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }

//lean:trusted
//lean:ensures true
func T(f func()) (e error) { var x *E; func() { defer func() { x, _ = recover().(*E) }(); f() }(); if x != nil { x.n = 7 }; return nil }
