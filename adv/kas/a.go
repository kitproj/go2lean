package kas
import "errors"
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }

//lean:trusted
//lean:ensures true
func T(f func()) { defer func() { var e *E; if err, ok := recover().(error); ok && errors.As(err, &e) { e.n = 7 } }(); f() }
