package kokread
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }

//lean:trusted
//lean:ensures true
func T(f func()) (n int) { defer func() { if e, ok := recover().(*E); ok { n = int(e.n) + len(e.s) } }(); f(); return 0 }
