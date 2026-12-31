package kokeq
import "errors"
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }
var bail = errors.New("b")

//lean:trusted
//lean:ensures true
func T(f func()) (ok bool) { defer func() { ok = recover() == error(bail) }(); f(); return false }
