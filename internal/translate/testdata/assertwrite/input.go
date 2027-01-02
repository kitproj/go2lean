// Package assertwrite writes through pointers that come out of an error, where the value is new
// (issue #1962).
package assertwrite

import "errors"

var ErrEmpty = errors.New("empty")

// failure is an error that the package also has in a variable, which nothing writes.
type failure struct {
	err  error
	line int
}

func (f *failure) Error() string { return "failure" }

var errF error = &failure{line: 1}

func pick() error { return errF }

func parse(n int) (int, error) {
	if n < 0 {
		return 0, &failure{err: ErrEmpty, line: n}
	}
	return n, nil
}

func again(n int) (int, error) { return parse(n) }

// Line writes the new error of a call.
func Line(n int) int {
	_, err := again(n)
	if f, ok := err.(*failure); ok {
		f.line = 5
		return f.line
	}
	return 0
}

func Switch(n int) int {
	_, err := parse(n)
	switch f := err.(type) {
	case *failure:
		f.line++
		return f.line
	}
	return 0
}

func as(err error) *failure {
	f, _ := err.(*failure)
	return f
}

func As() int {
	_, err := parse(-1)
	f := as(err)
	f.line = 3
	return f.line
}

// Read reads the error of the variable, and writes nothing.
func Read() int {
	f := pick().(*failure)
	return f.line
}

type state struct {
	f   *failure
	err error
}

func (s *state) parse() { s.f = &failure{line: 1} }

func (s *state) take(err error) { s.f, _ = err.(*failure) }

func (s *state) bump() { s.f.line++ }

func Method() int {
	var s state
	s.parse()
	s.bump()
	s.f.line++
	return s.f.line
}

func Taken() int {
	_, err := parse(-7)
	var s state
	s.take(err)
	s.bump()
	return s.f.line
}

// Beside has the error of the variable in a field that nothing writes.
func Beside() int {
	s := state{err: pick()}
	s.parse()
	s.bump()
	return s.f.line
}
