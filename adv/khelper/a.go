package khelper
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }
func fix(r any) { r.(*E).n = 7 }

//lean:trusted
//lean:ensures true
func T(f func()) { defer func() { fix(recover()) }(); f() }
