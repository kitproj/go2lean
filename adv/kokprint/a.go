package kokprint
import "fmt"
type E struct{ n byte; s []byte; get func() []byte }
func (e *E) Error() string { return "e" }
var kept any
var keptE *E
func use(x any) { kept = x }

//lean:trusted
//lean:ensures true
func T(f func()) (s string) { defer func() { s = fmt.Sprint(recover()) }(); f(); return "" }
