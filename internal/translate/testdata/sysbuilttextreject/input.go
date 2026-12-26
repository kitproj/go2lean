// Package input has what compares text with one answer, and what fmt does not
// print alone, in a concurrent program that builds text (issue #1229).
package input

import (
	"fmt"
	"strings"
)

type pair struct{ name, text string }

type phase string

func (p phase) String() string { return "phase " + string(p) }

type shout struct{ n int }

func (s *shout) Error() string { return "!" }

//lean:system
func Keys() {
	m := map[string]int{}
	s := fmt.Sprint(1)
	m[s] = 1
	n := m["1"]
	_, ok := m[s]
	delete(m, s)
	_, _ = n, ok
}

//lean:system
func Structs() {
	p := pair{name: "a", text: fmt.Sprint(1)}
	q := pair{name: "a", text: "1"}
	xs, ys := [1]string{"1" + p.text}, [1]string{"1"}
	if p == q || p != q || xs == ys {
		return
	}
}

//lean:system
//lean:always s != "1"
func Always() {
	s := fmt.Sprint(1)
	_ = s
}

//lean:system
func Methods() {
	p := phase("a")
	e := shout{}
	xs := []phase{p}
	f := 1.5
	c := make(chan int)
	s := fmt.Sprint(p) + fmt.Sprint(e) + fmt.Sprint(xs) + fmt.Sprint(f) + fmt.Sprint(c)
	args := []any{1}
	s = fmt.Sprint(args...)
	_ = s
}

// The left side is read, and the call can change it.
//
//lean:system
func Order() {
	c := 1
	f := make(chan int, 1)
	go func() { c = 2; f <- 1 }()
	s := fmt.Sprint(c) + label(&c)
	_ = strings.ToLower(s)
	<-f
}

// s + t is a built text too.
//
//lean:system
func Plus() {
	s := "a"
	m := map[string]int{s + s: 1}
	_ = m
}

func label(c *int) string {
	*c = 3
	return "a"
}
