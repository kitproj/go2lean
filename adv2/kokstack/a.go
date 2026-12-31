package kokstack
import "fmt"
import "os"
import "runtime/debug"
type E struct{ n int }
func (e *E) Error() string { return "e" }

//lean:trusted
//lean:ensures true
func T(f func()) { defer func() { if r := recover(); r != nil { fmt.Fprintln(os.Stderr, r, string(debug.Stack())) } }(); f() }
