package kokjoin
import "errors"
type E struct{ n int }
func (e *E) Error() string { return "e" }

//lean:trusted
//lean:ensures true
func T(f func()) (err error) { defer func() { if e, ok := recover().(error); ok { err = errors.Join(errors.New("a"), e) } }(); f(); return nil }
