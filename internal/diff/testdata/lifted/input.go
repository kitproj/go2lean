// Package lifted has a concurrent program below function literals that go2lean makes
// functions (#1963).
package lifted

func grow(c int) int {
	func() { c += 3 }()
	return c
}

//lean:system
func FirstOK() {
	ch := make(chan int, 1)
	ch <- 1
	n := <-ch
	if n == 2 {
		return
	}
	n++
}

func each(xs []int) int {
	sum := 0
	add := func(x int) { sum += x }
	for _, x := range xs {
		add(x)
	}
	return sum
}

//lean:system
func SecondOK() {
	ch := make(chan int, 1)
	go func() { ch <- 4 }()
	n := <-ch
	if n == 4 {
		n = 6
		return
	}
	n = 9
}
