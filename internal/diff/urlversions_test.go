package diff

import (
	"fmt"
	"net/url"
	"path/filepath"
	"strings"
	"testing"
)

// TestURLVersions checks the inputs for which the versions of Go do not agree
// (issue #903): the model does not know their results, and it has the result of
// the Go that runs this test for the others. (Run it with another Go to compare
// the model with that Go.)
func TestURLVersions(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Url
import Go2Lean.UrlValues
set_option maxRecDepth 100000
open Go2Lean

def parsed (s : GoString) : Bool := (Url.parseURL s).toOption.isSome
def hostOf (s : GoString) : Option GoString := (Url.parseURL s).toOption.map (·.Host)
def text (s : GoString) : Option Url.B := (Url.parseURL s).toOption.map Url.toBytes
def resolved (b r : GoString) : Option Url.B := do
  let b ← (Url.parseURL b).toOption
  let r ← (Url.parseURL r).toOption
  return Url.toBytes (Url.resolveReference b r)
`)
	lit := func(s string) string { return stringValue(s).leanLit }

	// Each version has the same result, and the kernel can compute it.
	for _, h := range []string{"", "a", "a:", "a:80", "a:b", ":80", "a]", "a]:1", "[::1]", "[::1]:80", "[::1]:", "[::1]x", "[::1]:x",
		"[::ffff:1.2.3.4]", "[1:2:3:4:5:6:7:8]:99", "a%41", "a%zz", "a%3A1:2", "a b"} {
		s := "http://" + h + "/p"
		u, err := url.Parse(s)
		want := "none"
		if err == nil {
			want = "some " + lit(u.Host)
		}
		fmt.Fprintf(&src, "#guard Url.sameHost %s.data.toList\nexample : hostOf %s = %s := by decide +kernel\n", lit(h), lit(s), want)
	}
	// The versions do not agree, and a proof does not know the result.
	for _, h := range []string{"::1", "a:1:2", "a:1,b:2", "::", "[", "[]", "[a]", "[1.2.3.4]", "[::1", "a[::1]", "[[::1]", "[::1]]", "[::1][",
		"[::1]:[", "[::1]:]", "[::1%25en0]", "[::%31]", "[1:2]", "::1]"} {
		s := lit("http://" + h + "/p")
		fmt.Fprintf(&src, "#guard !Url.sameHost %s.data.toList\n", lit(h))
		for _, v := range []string{"true", "false"} {
			fmt.Fprintf(&src, "example : True := by\n  fail_if_success (have : parsed %s = %s := by decide +kernel)\n  trivial\n", s, v)
		}
	}
	unknown := func(term, a, b string) {
		for _, v := range []string{a, b} {
			fmt.Fprintf(&src, "example : True := by\n  fail_if_success (have : %s = some %s.data.toList := by decide +kernel)\n  trivial\n", term, lit(v))
		}
	}
	unknown("text "+lit("///x"), "///x", "/x")
	unknown("(text "+lit("http:/%2F%41")+")", "http://A", "http:%2F/A")
	unknown("resolved "+lit("http://h/x/a")+" "+lit("..//y"), "http://h//y", "http://h/y")
	for _, s := range []string{"//h/x", "/x", "x", "file:///x", "http:/x", "http:/%2Fx", "http:/%41//b"} {
		u, err := url.Parse(s)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&src, "example : text %s = some %s.data.toList := by decide +kernel\n", lit(s), lit(u.String()))
	}
	// String of a URL that the program fills.
	u := url.URL{Scheme: "http", Path: "//h", OmitHost: true}
	made := func(user, fields string) string {
		return fmt.Sprintf("some (Url.toBytes { Scheme := %s, Path := %s, User := %s%s })", lit(u.Scheme), lit(u.Path), user, fields)
	}
	unknown(made("none", ", OmitHost := true"), "http://h", "http:%2F/h")
	for _, c := range []struct {
		u    url.URL
		lean string
	}{
		{url.URL{Scheme: "http", Path: "//h", OmitHost: true, Host: "a"}, made("none", ", OmitHost := true, Host := "+lit("a"))},
		{url.URL{Scheme: "http", Path: "//h", OmitHost: true, User: url.User("u")}, made("some { username := "+lit("u")+" }", ", OmitHost := true")},
		{url.URL{Scheme: "http", Path: "//h"}, made("none", "")},
	} {
		fmt.Fprintf(&src, "example : %s = some %s.data.toList := by decide +kernel\n", c.lean, lit(c.u.String()))
	}
	base, err := url.Parse("http://h/x/a")
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range []string{"../y", "..", "./../", "../../y", "b//../y", "/..//y", ".//y"} {
		r, err := url.Parse(s)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&src, "example : resolved %s %s = some %s.data.toList := by decide +kernel\n", lit(base.String()), lit(s), lit(base.ResolveReference(r).String()))
	}
	// The limit of the parameters: 10000 are fine in each version.
	src.WriteString(`
def amps (n : Nat) : GoString := GoString.ofBytes (List.replicate n 38)
example (h : UrlValues.versionLimit (amps 10000) = true) : (UrlValues.parse (amps 10000)).2.isSome = true := by
  unfold UrlValues.parse
  rw [h, if_pos (by decide +kernel)]
  rfl
example : (UrlValues.parse (amps 9999)).2 = (UrlValues.parse (amps 9999)).2 := by
  conv => lhs; unfold UrlValues.parse; rw [if_neg (by decide +kernel)]
  conv => rhs; unfold UrlValues.parse; rw [if_neg (by decide +kernel)]
#guard (UrlValues.parse (amps 9999)).2.isNone
`)
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("net/url: %v\n%s", err, out)
	}
}
