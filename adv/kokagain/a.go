package kokagain
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }

//lean:trusted
//lean:ensures true
func T(f func()) (n int) { defer func() { if r := recover(); r != nil { if _, ok := r.(*E); !ok { panic(r) }; n = 1 } }(); f(); return 0 }
