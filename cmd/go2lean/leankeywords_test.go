package main

import (
	"bytes"
	"fmt"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// nameCandidates are the Go names that the matrix test uses: every token of
// the Lean parser that reads like an identifier (translate.LeanTokenWords),
// and the names that are not tokens but that a Lean file uses for something
// else (result, Nat, GoM, ...). A Go keyword cannot be a Go name.
func nameCandidates(tokens bool) []string {
	extra := []string{
		// Names that are not tokens, but that Lean or the translator use for
		// something else (a function, a variable of the generated code).
		"id", "rfl", "x", "xs", "n", "h", "_h", "s", "ok", "this", "sorry_", "fun_", "match_",
		"end_", "in_", "default_", "h0", "r", "arg0", "arg1", "_t", "t_1", "x_1",
		// Names with a letter that Go has and Lean has not, or that Lean has.
		"π", "héllo", "日本", "Ωx", "αβ", "λ", "λx", "xλ", "Σ", "Π", "Πi", "ℕ", "Ünï",
	}
	seen := map[string]bool{}
	var out []string
	words := extra
	if tokens {
		words = slices.Clone(translate.LeanTokenWords)
	}
	for _, w := range words {
		if seen[w] || token.IsKeyword(w) || w == "init" || w == "main" || w == "_" {
			continue
		}
		seen[w] = true
		out = append(out, w)
	}
	sort.Strings(out)
	return out
}

// positionSources gives, for each position where a Go name can be, the Go
// package that uses each of the names there. The names that would be the
// same Lean name in a package (a function and a type of one name) cannot
// be in one Go package, so each position is a package.
func positionSources(words []string) map[string]string {
	pkgs := map[string]*strings.Builder{}
	add := func(pos, format string, args ...any) {
		b := pkgs[pos]
		if b == nil {
			b = &strings.Builder{}
			b.WriteString("package p\n\n")
			pkgs[pos] = b
		}
		fmt.Fprintf(b, format, args...)
		b.WriteString("\n")
	}
	// The other names of the sources are zq, zs, ... so that none of them
	// is one of the names that are tried.
	for i, w := range words {
		// A name that a contract cannot use: a form of the contract language.
		contract := func(s string) string {
			if contractWords[w] {
				return ""
			}
			return s
		}
		// Inside a function: a parameter (used in a contract), a local, a
		// range variable, a loop variable, a named result, a closure
		// parameter and result, a tuple, a switch and a type switch.
		add("func", contract("//lean:requires %[2]s >= 0\n")+"//lean:ensures result >= 0\nfunc Param%[1]d(%[2]s int) int {\n\tif %[2]s < 0 {\n\t\treturn 0\n\t}\n\treturn %[2]s\n}", i, w)
		add("func", "//lean:ensures result >= 0\nfunc Local%[1]d(zs string) int {\n\t%[2]s := []string{zs}\n\treturn len(%[2]s)\n}", i, w)
		add("func", "//lean:ensures result >= 0\nfunc Mut%[1]d(zx uint8) int {\n\tvar %[2]s int = int(zx)\n\t%[2]s++\n\treturn %[2]s\n}", i, w)
		add("func", "//lean:ensures result >= 0\nfunc Range%[1]d(zxs []int) int {\n\tzn := 0\n\tfor _, %[2]s := range zxs {\n\t\tif %[2]s > 0 {\n\t\t\tzn++\n\t\t}\n\t}\n\treturn zn\n}", i, w)
		add("func", "//lean:ensures result >= 0\nfunc Index%[1]d(zxs []int) int {\n\tzn := 0\n\tfor %[2]s := range zxs {\n\t\tzn += %[2]s\n\t}\n\treturn zn\n}", i, w)
		add("func", "//lean:ensures result >= 0\nfunc Loop%[1]d() int {\n\tzn := 0\n\t//lean:decreases 3 - zn\n\tfor %[2]s := 0; %[2]s < 3; %[2]s++ {\n\t\tzn += %[2]s\n\t}\n\treturn zn\n}", i, w)
		add("func", "func Named%[1]d(zx int) (%[2]s int) {\n\t%[2]s = zx\n\treturn\n}", i, w)
		add("func", "func Closure%[1]d(zx int) int {\n\tzf := func(%[2]s int) int { return %[2]s + 1 }\n\treturn zf(zx)\n}", i, w)
		add("func", "func Tuple%[1]d(zm map[int]int, zx int) int {\n\t%[2]s, zok := zm[zx]\n\tif zok {\n\t\treturn %[2]s\n\t}\n\treturn 0\n}", i, w)
		add("func", "func Switch%[1]d(zx int) int {\n\tswitch %[2]s := zx; {\n\tcase %[2]s > 0:\n\t\treturn %[2]s\n\t}\n\treturn 0\n}", i, w)
		add("func", "func TypeSwitch%[1]d(zx any) int {\n\tswitch %[2]s := zx.(type) {\n\tcase int:\n\t\treturn %[2]s\n\t}\n\treturn 0\n}", i, w)
		add("func", "func Shadow%[1]d(%[2]s int) int {\n\t%[2]s = %[2]s + 1\n\t{\n\t\t%[2]s := %[2]s * 2\n\t\t_ = %[2]s\n\t}\n\treturn %[2]s\n}", i, w)
		add("func", "func Slice%[1]d(%[2]s []int) []int {\n\t%[2]s[0] = 1\n\t%[2]s = append(%[2]s, 2)\n\treturn %[2]s\n}", i, w)
		// A function, and a call of it.
		add("funcname", "func %[1]s(zx int) int { return zx }\n\nfunc Call%[2]d(zx int) int { return %[1]s(zx) + %[1]s(1) }", w, i)
		// A struct type with a field of the name, a literal, a read, a
		// write, and a contract that reads it. The type has the name too.
		add("struct", contract("//lean:ensures result.%[1]s >= 0 && zv.%[1]s >= 0\n")+"func Lit%[2]d(zv %[1]s, zx int) %[1]s {\n\tif zx > 0 {\n\t\treturn %[1]s{%[1]s: zx}\n\t}\n\treturn %[1]s{}\n}\n\ntype %[1]s struct {\n\t%[1]s int\n}\n\nfunc Field%[2]d(zv %[1]s) int {\n\tzv.%[1]s++\n\treturn zv.%[1]s\n}\n\nfunc Ptr%[2]d(zv *%[1]s) { zv.%[1]s = 2 }", w, i)
		add("field", "type S%[1]d struct {\n\t%[2]s int\n\tzb int\n}\n\n"+contract("//lean:ensures result.%[2]s >= 0 && zv.%[2]s >= 0\n")+"func Field%[1]d(zv S%[1]d) S%[1]d {\n\tzv.%[2]s = zv.%[2]s + zv.zb\n\treturn S%[1]d{%[2]s: zv.%[2]s, zb: 1}\n}\n\nfunc Ptr%[1]d(zv *S%[1]d) int {\n\tzv.%[2]s = 2\n\treturn zv.%[2]s\n}", i, w)
		// A method of the name, a parameter of the name in a method, and an
		// interface method.
		add("method", "type T%[1]d struct{ za int }\n\nfunc (zt T%[1]d) %[2]s() int { return zt.za }\n\nfunc (zt *T%[1]d) Set%[1]d(%[2]s int) { zt.za = %[2]s }\n\nfunc Use%[1]d(zt T%[1]d) int { return zt.%[2]s() }", i, w)
		add("iface", "type I%[1]d interface{ %[2]s() int }\n\ntype B%[1]d struct{}\n\nfunc (B%[1]d) %[2]s() int { return 1 }\n\nfunc Use%[1]d(zv I%[1]d) int { return zv.%[2]s() }\n\nfunc Make%[1]d() int { return Use%[1]d(B%[1]d{}) }", i, w)
		// A package variable, a constant, and a type.
		add("var", "var %[1]s = 3\n\nfunc Use%[2]d() int { return %[1]s }", w, i)
		add(fmt.Sprintf("varmut%d", i/20), "var %[1]sMut int\n\nfunc Set%[2]d(zx int) { %[1]sMut = zx }", w, i)
		add("const", "const %[1]s = 3\n\nfunc Use%[2]d() int { return %[1]s + 1 }", w, i)
		add("type", "type %[1]s int\n\nfunc Use%[2]d(zx %[1]s) %[1]s { return zx + 1 }", w, i)
		add("generic", "func Gen%[1]d[%[2]s any](zx %[2]s) %[2]s { return zx }", i, w)
	}
	out := map[string]string{}
	for k, b := range pkgs {
		out[k] = b.String()
	}
	return out
}

// contractWords are the names that a contract cannot use for a Go name: its
// quantifiers and its functions (see spec.go).
var contractWords = map[string]bool{
	"exists": true, "forall": true, "old": true, "perm": true, "length": true,
	"has": true, "iterations": true, "entry": true, "decimal": true,
	"returns": true, "result": true,
}

var leanErrRE = regexp.MustCompile(`(?m)^[^\n]*\.lean:\d+:\d+: error: [^\n]*`)

// TestLeanNameMatrix is the matrix of issue #364: a Go name that is a token
// of the Lean parser (matches, using, extends, ...), or another name that Lean
// uses, in each position where go2lean writes a name (a parameter, a local, a
// range variable, a field, a function, a method, a type, a package variable,
// ...), and in a contract. The model of each package must build in Lean.
func TestLeanNameMatrix(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	tmp := t.TempDir()
	for _, tokens := range []bool{true, false} {
		kind := "extra"
		if tokens {
			kind = "token"
		}
		srcs := positionSources(nameCandidates(tokens))
		var positions []string
		for p := range srcs {
			positions = append(positions, p)
		}
		sort.Strings(positions)
		for _, pos := range positions {
			t.Run(kind+"/"+pos, func(t *testing.T) {
				res, err := translate.Sources(map[string][]byte{"p.go": []byte(srcs[pos])}, translate.Options{})
				if err != nil {
					t.Fatalf("translate: %v", err)
				}
				file := filepath.Join(tmp, kind+"_"+pos+"_gen.lean")
				if err := os.WriteFile(file, []byte(res.Gen), 0o644); err != nil {
					t.Fatal(err)
				}
				cmd := exec.Command("lake", "env", "lean", file)
				cmd.Dir = repo
				out, _ := cmd.CombinedOutput()
				errs := leanErrRE.FindAllString(string(out), -1)
				if len(errs) > 0 {
					lines := strings.Split(res.Gen, "\n")
					for i, e := range errs {
						if i == 10 {
							t.Errorf("... and %d more errors", len(errs)-10)
							break
						}
						ctx := ""
						var ln int
						if m := regexp.MustCompile(`\.lean:(\d+):`).FindStringSubmatch(e); m != nil {
							fmt.Sscan(m[1], &ln)
							if ln >= 1 && ln <= len(lines) {
								ctx = "\n    " + strings.TrimSpace(lines[ln-1])
							}
						}
						t.Errorf("%s%s", e, ctx)
					}
				}
			})
		}
	}
}

// TestLeanTokensUpToDate checks that translate.LeanTokenWords, the words that
// leanName escapes, are the tokens of the Lean parser that read like an
// identifier, for the Lean of this repository: the list is the output of
// lean/scripts/DumpTokens.lean. A new Lean, or a notation in the library,
// that adds a token fails this test until the list is made again.
func TestLeanTokensUpToDate(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", "--run", "scripts/DumpTokens.lean")
	cmd.Dir = filepath.Join(repo, "lean")
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("DumpTokens: %v", err)
	}
	ident := regexp.MustCompile(`^[A-Za-zλ_][A-Za-z0-9_]*$`)
	var want []string
	for _, tok := range strings.Split(string(out), "\n") {
		if ident.MatchString(tok) && tok != "_" {
			want = append(want, tok)
		}
	}
	if !slices.Equal(want, translate.LeanTokenWords) {
		var missing, extra []string
		for _, w := range want {
			if !slices.Contains(translate.LeanTokenWords, w) {
				missing = append(missing, w)
			}
		}
		for _, w := range translate.LeanTokenWords {
			if !slices.Contains(want, w) {
				extra = append(extra, w)
			}
		}
		t.Errorf("internal/translate/leantokens.go is not the list of tokens of Lean: it lacks %v and has %v too many; make it again with `cd lean && lake env lean --run scripts/DumpTokens.lean`", missing, extra)
	}
}

// TestLeanKeywordNames runs go2lean check, run-diff and refute on a package
// whose names are Lean tokens (issue #364): a parameter, a local, a range
// variable, a struct field, a type and a function. The contracts name them as
// Go does, and the output of run-diff and refute shows the Go names.
func TestLeanKeywordNames(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	if err := writeFile(filepath.Join(mod, "go.mod"), "module example.com/kw\n\ngo 1.24\n"); err != nil {
		t.Fatal(err)
	}
	src := `package p

type extends struct {
	matches int
	using   int
}

//lean:ensures result >= 0
func Local(s string) int {
	matches := []string{s}
	return len(matches)
}

//lean:requires matches >= 0
//lean:ensures result >= 0
func Param(matches int) int { return max(matches, 0) }

//lean:ensures result >= 0
func Field(t extends) int { return max(t.matches+t.using, 0) }

//lean:ensures result.using >= 0
func Make(matches, using int) extends { return extends{matches, max(using, 0)} }

//lean:requires matches >= 0
//lean:ensures result != 5
func Bad(matches int) int { return matches }

//lean:requires returns(matches(using))
func Apply(matches func(int) int, using int) int { return matches(using) }
`
	if err := os.MkdirAll(filepath.Join(mod, "p"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := writeFile(filepath.Join(mod, "p", "p.go"), src); err != nil {
		t.Fatal(err)
	}
	t.Chdir(mod)
	go2lean := func(args ...string) (string, int) {
		t.Helper()
		var out bytes.Buffer
		code := run(args, &out, &out)
		return out.String(), code
	}
	if out, code := go2lean("init"); code != 0 {
		t.Fatalf("init: %s", out)
	}
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}

	// Bad has a wrong contract on purpose: check must name it by its Go
	// name, and the others must be proved.
	out, code := go2lean("check", "-no-lock", "./p")
	if code == 0 || !strings.Contains(out, "p/p.go:") || !strings.Contains(out, "Bad: the proof of its contract failed") {
		t.Errorf("check = %d:\n%s", code, out)
	}
	for _, f := range []string{"Local", "Param", "Field", "Make", "Apply"} {
		if strings.Contains(out, f+": the proof of its contract failed") {
			t.Errorf("check: the contract of %s is not proved:\n%s", f, out)
		}
	}
	if strings.Contains(out, "does not compile") {
		t.Errorf("check: the model does not compile:\n%s", out)
	}

	out, code = go2lean("run-diff", "./p")
	if code != 0 || !strings.Contains(out, "0 with different results") {
		t.Errorf("run-diff = %d:\n%s", code, out)
	}
	out, code = go2lean("refute", "./p.Bad", "5")
	if code != 0 || !strings.Contains(out, "Bad(5)") || !strings.Contains(out, "The contract of Bad is false for this input") {
		t.Errorf("refute Bad = %d:\n%s", code, out)
	}
	out, code = go2lean("refute", "./p.Make", "1", "-3")
	if code != 1 || !strings.Contains(out, "Make(1, -3)") || !strings.Contains(out, "{1 0}") {
		t.Errorf("refute Make = %d:\n%s", code, out)
	}
}
