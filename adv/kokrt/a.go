package kokrt
import "runtime"
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }

//lean:trusted
//lean:ensures true
func T(f func()) (s string) { defer func() { if e, ok := recover().(runtime.Error); ok { s = e.Error() } }(); f(); return "" }
