package literalarg

type pair struct{ x, y int }

func change(a, b *pair, want int) {
	a.x++
	if a.x+b.y != want || b.x != 3 {
		panic(1)
	}
}

//lean:system
func FreshOK() {
	change(&pair{y: 7, x: 3}, &pair{3, 7}, 11)
}

func send(p *pair, done chan int) {
	p.y++
	done <- p.x + p.y
}

//lean:system
func SpawnOK() {
	done := make(chan int)
	go send(&pair{x: 4}, done)
	got := <-done
	if got != 5 {
		panic(1)
	}
}
