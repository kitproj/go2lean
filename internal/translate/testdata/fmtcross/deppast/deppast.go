// Package deppast has functions that read with unsafe near the value that a pointer points to
// (issue #1674).
package deppast

import "unsafe"

func Rd(p *int) int { return *(*int)(unsafe.Add(unsafe.Pointer(p), 24)) }

func Get(p *int, i int) int { return *(*int)(unsafe.Add(unsafe.Pointer(p), i)) }

func Own(p *int) int { return *(*int)(unsafe.Pointer(p)) }

func Byte(p *byte, i int) byte { return *(*byte)(unsafe.Add(unsafe.Pointer(p), i)) }

func Deep(p *int) int { return Rd(p) }

func Slice(p *int) int { return unsafe.Slice(p, 4)[3] }

func SliceN(p *int, n int) int { return unsafe.Slice(p, n)[n-1] }

func Arr(p *int) int { return (*[4]int)(unsafe.Pointer(p))[3] }

func Two(p *int) int { return unsafe.Slice(p, 2)[1] }

func One(p *int) int { return unsafe.Slice(p, 1)[0] }

func Before(p *int) int { return *(*int)(unsafe.Add(unsafe.Pointer(p), -8)) }

func Low(p *int) byte { q := unsafe.Pointer(p); return *(*byte)(unsafe.Add(q, 7)) }

func Other(p, q *int) int { return *p + *(*int)(unsafe.Add(unsafe.Pointer(q), 24)) }
