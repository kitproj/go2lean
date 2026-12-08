package nomodel

import (
	"bytes"
	"strings"
	"unicode"
)

func Equal(a, b []byte) bool { return bytes.Equal(a, b) }

func Title(s string) string { return strings.Title(s) }

func Upper(r rune) bool { return unicode.IsUpper(r) }

func Apply(f func(int) int, x int) int { return f(x) }

func Map(s string) string { return strings.Map(unicode.ToUpper, s) }

func Write(b *strings.Builder) { b.WriteString("x") }
