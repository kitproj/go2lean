package kokas
import "errors"
type E struct{ n int }
func (e *E) Error() string { return "e" }

//lean:trusted
//lean:ensures true
func T(f func()) (n int) { defer func() { var e *E; if err, ok := recover().(error); ok && errors.As(err, &e) { n = e.n } }(); f(); return 0 }
