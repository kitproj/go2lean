package floats

import (
	"math"
	"testing"
)

func TestArithmetic(t *testing.T) {
	if got := Celsius(100).Fahrenheit(); got != 212 {
		t.Errorf("Fahrenheit = %v", got)
	}
	if got := Dist(Point{0, 0}, Point{3, 4}); got != 5 {
		t.Errorf("Dist = %v", got)
	}
	if got := Mean([]float64{1, 2, 6}); got != 3 {
		t.Errorf("Mean = %v", got)
	}
	if got := Mean(nil); got != 0 {
		t.Errorf("Mean(nil) = %v", got)
	}
	if got := Percent(1, 4); got != 25 {
		t.Errorf("Percent = %v", got)
	}
	if got := Percent(1, 0); got != 0 {
		t.Errorf("Percent(1, 0) = %v", got)
	}
}

func TestClassify(t *testing.T) {
	for _, c := range []struct {
		x    float64
		want int
	}{{math.NaN(), 0}, {math.Inf(1), 1}, {math.Inf(-1), -1}, {-1, -2}, {0, 2}, {math.Copysign(0, -1), 2}, {7, 3}} {
		if got := Classify(c.x); got != c.want {
			t.Errorf("Classify(%v) = %d, want %d", c.x, got, c.want)
		}
	}
}

func TestRoundClamp(t *testing.T) {
	if got := Round(2.5); got != 3 {
		t.Errorf("Round(2.5) = %d", got)
	}
	if got := Round(-2.5); got != -2 {
		t.Errorf("Round(-2.5) = %d", got)
	}
	if got := Round(math.NaN()); got != 0 {
		t.Errorf("Round(NaN) = %d", got)
	}
	if got := Clamp(5, 1, 3); got != 3 {
		t.Errorf("Clamp = %v", got)
	}
	if got := NaNToZero(math.NaN()); got != 0 {
		t.Errorf("NaNToZero = %v", got)
	}
}

func TestSingle(t *testing.T) {
	if got := Halve(3); got != 1.5 {
		t.Errorf("Halve = %v", got)
	}
	if got := Widen(0.1); got == 0.1 {
		t.Errorf("Widen(0.1) is exactly 0.1: float32 lost no digits")
	}
	if got := Narrow(0.1); got != float32(0.1) {
		t.Errorf("Narrow = %v", got)
	}
	if got := Scale(1.5, 200); got != 300 {
		t.Errorf("Scale = %v", got)
	}
}

func TestFormatLimits(t *testing.T) {
	if got := Format(3.14159); got != "3.14" {
		t.Errorf("Format = %q", got)
	}
	if got := Limits(0); got != math.MaxFloat64 {
		t.Errorf("Limits(0) = %v", got)
	}
	if got := Limits(-1); !math.IsInf(got, -1) {
		t.Errorf("Limits(-1) = %v", got)
	}
	if got := Total([]float64{0.5}, 4); got != 6.5 {
		t.Errorf("Total = %v", got)
	}
}
