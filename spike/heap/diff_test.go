package heap

import (
	"bytes"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The differential test of the spike: random operations on the Go code and
// on the translated Lean model (heap_diff.lean runs it) must print the same lines.
// It needs Lean (lake), and the root Lake package built.

// ops makes the operations of one run: a cache, and a list.
func ops(r *rand.Rand) []string {
	var out []string
	capacity := r.Intn(5) // 0 makes the first Put panic, in Go and in Lean
	out = append(out, fmt.Sprintf("N %d", capacity))
	out = append(out, "NL")
	var made int
	var in []int // the nodes made by F that are in the list
	for i := 0; i < 40; i++ {
		switch k := r.Intn(8); {
		case k < 3:
			out = append(out, fmt.Sprintf("P %d %d", r.Intn(8), r.Intn(201)-100))
		case k < 5:
			out = append(out, fmt.Sprintf("G %d", r.Intn(8)))
		case k == 5:
			out = append(out, "L", "K")
		case k == 6:
			out = append(out, fmt.Sprintf("F %d", r.Intn(100)))
			in = append(in, made)
			made++
		default:
			if len(in) > 0 {
				j := r.Intn(len(in))
				out = append(out, fmt.Sprintf("R %d", in[j]))
				in = append(in[:j], in[j+1:]...)
			}
			out = append(out, "LK")
		}
	}
	return out
}

// runGo runs the operations on the Go code, as heap_diff.lean does.
func runGo(lines []string) []string {
	var out []string
	var c *LRU
	var l *List
	var ns []*Node
	stopped := false
	for _, line := range lines {
		op := strings.Fields(line)
		if line == "#" {
			out = append(out, "#")
			c, l, ns, stopped = nil, nil, nil, false
			continue
		}
		if stopped {
			continue
		}
		func() {
			defer func() {
				if e := recover(); e != nil {
					msg := strings.TrimPrefix(fmt.Sprint(e), "runtime error: ")
					out = append(out, "panic: "+msg)
					stopped = true
				}
			}()
			num := func(i int) int {
				var n int
				fmt.Sscan(op[i], &n)
				return n
			}
			switch op[0] {
			case "N":
				c = NewLRU(num(1))
				out = append(out, "ok")
			case "P":
				c.Put(num(1), num(2))
				out = append(out, "ok")
			case "G":
				v, ok := c.Get(num(1))
				out = append(out, fmt.Sprintf("%d %v", v, ok))
			case "L":
				out = append(out, fmt.Sprint(c.Len()))
			case "K":
				out = append(out, keys(c.order.Keys()))
			case "NL":
				l = NewList()
				out = append(out, "ok")
			case "F":
				n := &Node{Key: num(1)}
				l.PushFront(n)
				ns = append(ns, n)
				out = append(out, "ok")
			case "R":
				l.Remove(ns[num(1)])
				out = append(out, "ok")
			case "LK":
				out = append(out, keys(l.Keys()))
			}
		}()
	}
	return out
}

func keys(ks []int) string {
	s := make([]string, len(ks))
	for i, k := range ks {
		s[i] = fmt.Sprint(k)
	}
	return strings.Join(s, " ")
}

func TestDiff(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	r := rand.New(rand.NewSource(1))
	var lines []string
	for i := 0; i < 300; i++ {
		lines = append(lines, ops(r)...)
		lines = append(lines, "#")
	}
	file := filepath.Join(t.TempDir(), "ops.txt")
	if err := os.WriteFile(file, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", "--run", filepath.Join("spike", "heap", "heap_diff.lean"), file)
	cmd.Dir = root
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	got, err := cmd.Output()
	if err != nil {
		t.Fatalf("lean: %v\n%s%s", err, got, stderr.String())
	}
	lean := strings.Split(strings.TrimSuffix(string(got), "\n"), "\n")
	want := runGo(lines)
	if len(lean) != len(want) {
		t.Fatalf("Lean printed %d lines, Go %d", len(lean), len(want))
	}
	panics := 0
	for i := range want {
		if strings.HasPrefix(want[i], "panic") {
			panics++
		}
		if lean[i] != want[i] {
			t.Errorf("line %d: Go %q, Lean %q", i+1, want[i], lean[i])
		}
	}
	if panics == 0 {
		t.Errorf("no run panicked: the test does not check the panics")
	}
	t.Logf("%d lines, %d runs panicked", len(want), panics)
}
