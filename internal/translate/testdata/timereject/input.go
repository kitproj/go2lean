package timereject

import "time"

//lean:ensures true
func Same(a, b time.Time) bool { return a == b }

//lean:ensures true
func Round(d time.Duration) time.Duration { return d.Round(time.Second) }

//lean:ensures true
func Format(t time.Time) string { return t.Format(time.RFC3339) }

//lean:ensures true
func Tick() int {
	<-time.After(time.Second)
	return 0
}

//lean:ensures true
func Date() time.Time { return time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC) }
