package nomodel

import (
	"strings"
	"unicode"
)

func Replace(s string) string { return strings.Replace(s, "a", "b", 1) }

func Title(s string) string { return strings.Title(s) }

func Upper(r rune) bool { return unicode.IsUpper(r) }

func Apply(f func(int) int, x int) int { return f(x) }

func Map(s string) string { return strings.Map(unicode.ToUpper, s) }

func Write(b *strings.Builder) { b.WriteString("x") }
