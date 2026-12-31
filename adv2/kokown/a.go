package kokown
import "errors"
type E struct{ n int }
func (e *E) Error() string { return "e" }
type bail struct{ msg string }

//lean:trusted
//lean:ensures true
func T(s string) (err error) { defer func() { if b, ok := recover().(bail); ok { err = errors.New(b.msg) } }(); if s == "" { panic(bail{"empty"}) }; return nil }
