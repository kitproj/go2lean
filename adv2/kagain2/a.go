package kagain2
type E struct{ n int }
func (e *E) Error() string { return "e" }

//lean:trusted
//lean:ensures true
func T(f func()) { defer func() { r := recover(); if e, ok := r.(*E); ok { e.n = 7 }; panic(r) }(); f() }
