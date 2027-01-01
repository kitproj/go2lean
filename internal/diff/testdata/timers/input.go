// Package timers has concurrent programs that wait for a time (#710). The end of a
// name is what the program does.
package timers

import (
	"context"
	"sync"
	"time"
)

const short = 100 * time.Microsecond

func work(d time.Duration, done chan int) {
	time.Sleep(d)
	done <- 1
}

// TimeoutOK can end with each of the two values of late.
//
//lean:system
func TimeoutOK() {
	done := make(chan int, 1)
	go work(short, done)
	late := false
	select {
	case <-done:
	case <-time.After(short):
		late = true
	}
	_ = late
}

// TimeoutPanic panics only if the time is over first.
//
//lean:system
func TimeoutPanic() {
	done := make(chan int, 1)
	go work(10*short, done)
	select {
	case <-done:
	case <-time.After(short):
		panic("too late")
	}
}

// OrderPanic waits longer for one goroutine than for the other one. The model has
// no time, so it also has the other order.
//
//lean:system
func OrderPanic() {
	c := make(chan int, 2)
	go func() {
		time.Sleep(20 * short)
		c <- 1
	}()
	go func() {
		time.Sleep(short)
		c <- 2
	}()
	if first := <-c; first == 2 {
		panic("the short wait is first")
	}
}

// SleepRace uses a wait as if it gave an order.
//
//lean:system
func SleepRace() {
	n := 0
	go func() { n = 1 }()
	time.Sleep(10 * short)
	n++
}

// AfterRace is the same with time.After.
//
//lean:system
func AfterRace() {
	n := 0
	go func() { n = 1 }()
	<-time.After(10 * short)
	n++
}

// WaitOK has each goroutine in a wait for a time at once: that is no deadlock.
//
//lean:system
func WaitOK() {
	var wg sync.WaitGroup
	wg.Add(2)
	for range 2 {
		go func() {
			defer wg.Done()
			<-time.After(short)
			time.Sleep(-1)
			time.Sleep(0)
		}()
	}
	<-time.After(short)
	wg.Wait()
}

// AfterDeadlock waits, and then for something that never comes.
//
//lean:system
func AfterDeadlock() {
	c := make(chan int)
	select {
	case <-c:
	case <-time.After(short):
	}
	time.Sleep(short)
	<-c
}

func poll(ctx context.Context, period time.Duration, done chan int) {
	for {
		select {
		case <-ctx.Done():
			done <- 1
			return
		case <-time.After(period):
		}
	}
}

// PollOK waits again and again until main cancels.
//
//lean:system
func PollOK() {
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan int)
	go poll(ctx, short, done)
	time.Sleep(3 * short)
	cancel()
	<-done
}

type config struct {
	mu sync.Mutex
	d  time.Duration
}

func (c *config) next() time.Duration {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.d += time.Microsecond
	return c.d
}

// DurationOK has durations that the program computes.
//
//lean:system
func DurationOK() {
	c := &config{d: short}
	done := make(chan int)
	go func() {
		time.Sleep(c.next())
		done <- 1
	}()
	<-time.After(c.next())
	select {
	case <-done:
	case <-time.After(c.next()):
		<-done
	}
	if c.d != short+3*time.Microsecond && c.d != short+2*time.Microsecond {
		panic("calls")
	}
}

// DurationRace reads the duration with no lock.
//
//lean:system
func DurationRace() {
	c := &config{d: short}
	done := make(chan int)
	go func() {
		c.d = 2 * short
		done <- 1
	}()
	time.Sleep(c.d)
	<-done
}

// IndexPanic computes the duration before the wait.
//
//lean:system
func IndexPanic() {
	ds := []time.Duration{short}
	i := len(ds)
	time.Sleep(ds[i])
}

// BackgroundOK ends while a goroutine waits again and again for ever.
//
//lean:system
func BackgroundOK() {
	done := make(chan int)
	go func() {
		for {
			time.Sleep(short)
		}
	}()
	go work(short, done)
	<-done
}

// DeferOK waits at the return, with the duration of the defer statement, and
// before the older Unlock.
//
//lean:system
func DeferOK() {
	var mu sync.Mutex
	n := 0
	done := make(chan int)
	go func() {
		mu.Lock()
		defer mu.Unlock()
		d := short
		defer time.Sleep(d)
		n++
		d = -1
		_ = d
		done <- 1
	}()
	<-done
	mu.Lock()
	n++
	mu.Unlock()
}

// DeferRace reads the duration at the defer statement, and not at the return.
//
//lean:system
func DeferRace() {
	c := &config{d: short}
	done := make(chan int)
	go func() {
		c.d = 2 * short
		done <- 1
	}()
	defer time.Sleep(c.d)
	<-done
}
