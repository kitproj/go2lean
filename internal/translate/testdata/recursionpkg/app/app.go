package app

import "example.com/recursionpkg/lib"

//lean:may_panic
//lean:ensures result == 99
func Caller() int { return lib.Wrap(3) }

//lean:may_panic
func Fine(n int) int { return lib.Plain(n) }

func NoPanic() int { return lib.Wrap(4) }
