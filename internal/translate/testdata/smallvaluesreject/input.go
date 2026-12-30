package smallvaluesreject

import (
	"fmt"
	"strings"
	"unicode"
)

type raw []byte

func (raw) String() string { return "raw" }

func Int(n int) string { return string(n) }

func Uint32(n uint32) string { return string(n) }

func List(b []byte) error { return fmt.Errorf("%v", b) }

func Width(b []byte) error { return fmt.Errorf("%5s", b) }

func Named(b raw) error { return fmt.Errorf("%s", b) }

func Other(s string) string { return strings.Map(unicode.SimpleFold, s) }
