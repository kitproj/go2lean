package kokerr
import "fmt"
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }

//lean:trusted
//lean:ensures true
func T(f func()) (err error) { defer func() { if r := recover(); r != nil { err = fmt.Errorf("p: %v", r) } }(); f(); return nil }
