package kokis
import "errors"
type E struct{ n int }
func (e *E) Error() string { return "e" }
var bail = errors.New("b")

//lean:trusted
//lean:ensures true
func T(f func()) (ok bool) { defer func() { if err, k := recover().(error); k && errors.Is(err, bail) { ok = true } }(); f(); return false }
