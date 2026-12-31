package kagainv
type E struct{ n int }
func (e *E) Error() string { return "e" }

//lean:trusted
//lean:ensures true
func T(f func()) { defer func() { r := recover(); s := r; s.(*E).n = 7; panic(r) }(); f() }
