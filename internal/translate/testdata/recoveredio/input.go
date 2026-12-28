// Package recoveredio reads inputs in functions that recover.
package recoveredio

import (
	"errors"
	"time"
)

var ErrShort = errors.New("short")

//lean:requires e != nil
//lean:ensures e != nil
//lean:ensures old(*e) == nil && panicking() ==> errors.Is(*e, ErrShort)
//lean:ensures (*e == nil) == (old(*e) == nil && !panicking())
func rec(e *error) {
	if r := recover(); r != nil && *e == nil {
		*e = ErrShort
	}
}

// roll gives a number that go2lean does not know.
//
//lean:trusted
//lean:requires n <= len(dst)
//lean:ensures len(dst) == len(old(dst)) && 0 <= result
func roll(dst []byte, n int) int {
	r := time.Now().Second()
	for i := 0; i < n; i++ {
		dst[i] = byte(r)
	}
	return r
}

//lean:on_panic true
//lean:requires n <= len(dst)
//lean:ensures len(dst) == len(old(dst)) && 0 <= result && result < len(dst)
func At(dst []byte, n int) int {
	r := roll(dst, n)
	dst[r] = 1
	return r
}

//lean:requires n <= len(dst)
//lean:ensures len(dst) == len(old(dst))
//lean:ensures err == nil ==> 0 <= k && k < len(dst)
//lean:ensures err != nil ==> k == 0
func Roll(dst []byte, n int) (k int, err error) {
	defer rec(&err)
	r := At(dst, n)
	return r, nil
}

// Seconds reads an input before it can panic.
//
//lean:ensures len(xs) == 0 ==> result == 0
func Seconds(xs []int) int {
	defer quiet()
	d := time.Now().Second()
	return d - d + xs[0]
}

func quiet() { recover() }

// delay has a method String too, and it is not a value of a namer.
const delay time.Duration = 1

type namer interface{ String() string }

type word struct{ k int }

func (word) String() string { return "abc" }

func newNamer() namer { return word{1} }

func nameLen() int {
	v := newNamer()
	return len(v.String())
}

func ignore() { _ = recover() }

//lean:ensures r == 3 || r == 0
func NameLen() (r int) {
	defer ignore()
	return nameLen()
}
