package nomodel

import (
	"bytes"
	"strings"
	"unicode"
)

func Cut(a, b []byte) bool { _, _, ok := bytes.Cut(a, b); return ok }

func Title(s string) string { return strings.Title(s) }

func Upper(r rune) bool { return unicode.IsUpper(r) }

func Apply(f func(int) int, x int) int { return f(x) }

func Map(s string) string { return strings.Map(unicode.ToUpper, s) }

func Write(b *strings.Builder) { b.WriteString("x") }
