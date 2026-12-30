package sysliteralargreject

type box struct {
	xs []int
	m  map[int]int
}

func write(b *box) {
	b.xs[0]++
	b.m[0]++
}

//lean:system
func Aliases() {
	xs := []int{1}
	m := map[int]int{0: 1}
	write(&box{xs: xs, m: m})
}

//lean:system
func Race() {
	xs := []int{1}
	go write(&box{xs: xs, m: map[int]int{}})
	xs[0]++
}
