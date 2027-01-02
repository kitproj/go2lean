// Package assertwritereject writes through pointers that come out of an error that another variable can
// have too (issue #1962).
package assertwritereject

type failure struct{ code int }

func (f *failure) Error() string { return "failure" }

func (f *failure) set() { f.code = 2 }

var errF error = &failure{1}

func now() int {
	if f, ok := errF.(*failure); ok {
		return f.code
	}
	return 0
}

func pick() error { return errF }

func Result() int {
	f := pick().(*failure)
	f.code = 2
	return now()
}

func Ok() int {
	err := pick()
	if f, ok := err.(*failure); ok {
		f.code++
	}
	return now()
}

func Switch() int {
	switch f := pick().(type) {
	case *failure:
		*f = failure{2}
	}
	return now()
}

func two() (int, error) { return 1, errF }

func Two() int {
	_, err := two()
	f := err.(*failure)
	f.set()
	return now()
}

func write(f *failure) { f.code = 2 }

func Argument() int {
	f := pick().(*failure)
	write(f)
	return now()
}

func FuncValue(get func() error) {
	f := get().(*failure)
	f.code = 2
}

func Literal() int {
	f := func() error { return errF }().(*failure)
	f.code = 2
	return now()
}

type getter interface{ get() error }

type one struct{}

func (one) get() error { return errF }

func Method(g getter) {
	f := g.get().(*failure)
	f.code = 2
}

func as(err error) *failure {
	f, _ := err.(*failure)
	return f
}

func As() int {
	f := as(pick())
	f.code = 2
	return now()
}

func Sometimes(b bool) int {
	f := &failure{3}
	if b {
		f = pick().(*failure)
	}
	f.code = 2
	return now()
}

func Parameter(err error) int {
	err = pick()
	f := err.(*failure)
	f.code = 2
	return now()
}

func Slice() int {
	f := errs()[0].(*failure)
	f.code = 2
	return now()
}

func errs() []error { return []error{pick()} }

type holder struct{ err error }

func (h *holder) fail() { h.err = pick() }

func Field() int {
	h := holder{pick()}
	f := h.err.(*failure)
	f.code = 2
	return now()
}

func FieldOfCall() int {
	var h holder
	h.fail()
	f := h.err.(*failure)
	f.code = 2
	return now()
}

type state struct{ f *failure }

func (s *state) bump() { s.f.code = 2 }

func (s *state) pick() { s.f, _ = pick().(*failure) }

func (s *state) take(err error) { s.f, _ = err.(*failure) }

func Store() int {
	var s state
	s.take(pick())
	s.bump()
	return now()
}

func Inside() int {
	f, _ := pick().(*failure)
	s := state{f}
	s.bump()
	return now()
}

func InsideWrite() int {
	f, _ := pick().(*failure)
	s := state{f}
	s.f.code = 2
	return now()
}

func twice() (int, error) { return two() }

func Twice() int {
	_, err := twice()
	f := err.(*failure)
	f.code = 2
	return now()
}

func named() (err error) {
	err = errF
	return
}

func Named() int {
	f := named().(*failure)
	f.code = 2
	return now()
}

func hold(err error) holder { return holder{err} }

func Held() int {
	h := hold(pick())
	f := h.err.(*failure)
	f.code = 2
	return now()
}

func Range() int {
	list := []error{pick()}
	for _, err := range list {
		f := err.(*failure)
		f.code = 2
	}
	return now()
}

func Appended() int {
	var list []error
	list = append(list, pick())
	f := list[0].(*failure)
	f.code = 2
	return now()
}

func Copied() int {
	list := make([]error, 1)
	copy(list, errs())
	f := list[0].(*failure)
	f.code = 2
	return now()
}
