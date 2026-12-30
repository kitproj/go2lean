// Package syspanicargreject has arguments of panic that the model does not have
// (issue #1234).
package syspanicargreject

import (
	"fmt"
	"os"
)

func size(s string) int {
	if s == "" {
		return 0
	}
	return 1
}

// Text gives a text that it builds to a function.
//
//lean:system
func Text() { panic(size(fmt.Sprint(1))) }

// Library calls a function that the model does not have.
//
//lean:system
func Library() { panic(os.Getpid()) }

// Order reads n and receives: Go does not say which one is first.
//
//lean:system
func Order() {
	ch := make(chan int, 1)
	n := 0
	go func() { n = 1; ch <- 1 }()
	panic(n + next(ch))
}

func next(ch chan int) int {
	v := <-ch
	return v
}

// Deferred receives at the defer.
//
//lean:system
func Deferred() {
	ch := make(chan int)
	defer panic(<-ch)
}
