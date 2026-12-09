package main

import (
	"bytes"
	"flag"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write the golden files of the go2lean needs tests")

// TestNeeds runs go2lean needs on the module in testdata/needs and compares
// the output with the golden files in testdata. Run
// `go test ./cmd/go2lean -run TestNeeds -update` to write them again.
func TestNeeds(t *testing.T) {
	golden, err := filepath.Abs("testdata")
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir("testdata/needs")
	for _, tc := range []struct {
		golden string
		args   []string
	}{
		{"needs.txt", []string{"needs", "./..."}},
		{"needs-all.txt", []string{"needs", "-all", "./..."}},
		{"needs-all.json", []string{"needs", "-all", "-json", "./..."}},
	} {
		t.Run(tc.golden, func(t *testing.T) {
			var out, errOut bytes.Buffer
			if code := run(tc.args, &out, &errOut); code != 0 {
				t.Fatalf("run(%q) = %d\n%s", tc.args, code, errOut.String())
			}
			path := filepath.Join(golden, tc.golden)
			if *update {
				if err := os.WriteFile(path, out.Bytes(), 0o644); err != nil {
					t.Fatal(err)
				}
				return
			}
			want, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			if out.String() != string(want) {
				t.Errorf("run(%q):\n%s\nwant:\n%s", tc.args, out.String(), want)
			}
		})
	}
}

// TestNeedsBuildConstraints checks that go2lean needs reads only the files
// that go build uses. The package in testdata/tags has files for other
// platforms and build tags, with the same names and another package name. Read
// together, they give "redeclared" and "expected package" errors.
func TestNeedsBuildConstraints(t *testing.T) {
	t.Chdir("testdata/tags")
	var out, errOut bytes.Buffer
	if code := run([]string{"needs", "-all", "./..."}, &out, &errOut); code != 0 {
		t.Fatalf("run = %d\n%s\n%s", code, out.String(), errOut.String())
	}
	for _, bad := range []string{"redeclared", "expected package", "could not read"} {
		if strings.Contains(out.String(), bad) {
			t.Errorf("output has %q:\n%s", bad, out.String())
		}
	}
	if !strings.Contains(out.String(), "for loop") {
		t.Errorf("output has no result for a.go:\n%s", out.String())
	}
}
