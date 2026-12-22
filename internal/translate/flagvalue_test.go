package translate

import (
	"strings"
	"testing"
)

func TestUnsupportedFlagVar(t *testing.T) {
	const source = `package sample
import "flag"

type word string
func (w *word) String() string { return string(*w) }
func (w *word) Set(s string) error { *w = word(s); return nil }
func observe(args []string) string {
	fs := flag.NewFlagSet("example", flag.ContinueOnError)
	value := word("initial")
	fs.Var(&value, "name", "usage")
	fs.Parse(args)
	return string(value)
}
`
	for _, tc := range []struct{ name, old, new, why string }{
		{"string changes value", "return string(*w)", `*w = word("changed"); return string(*w)`, "of Var without a distinct local named string"},
		{"setter changes argument", "*w = word(s)", `*w = word(s + "suffix")`, "of Var without a distinct local named string"},
		{"setter returns error", "return nil", "return flag.ErrHelp", "of Var without a distinct local named string"},
		{"boolean callback", "func observe", "func (w *word) IsBoolFlag() bool { return true }; func observe", "of Var without a distinct local named string"},
		{"alias", "value := word(\"initial\")", `value := word("initial"); p := &((value)); _ = p`, "takes the address of value other than in the registration"},
		{"method value", "value := word(\"initial\")", `value := word("initial"); set := value.Set; _ = set`, "takes the address of value as a method receiver"},
		{"two names for destination", `fs.Var(&value, "name", "usage")`, `fs.Var(&value, "name", "usage"); fs.Var(&value, "other", "usage")`, "of Var without a distinct local named string"},
		{"nil destination", "&value", "(*word)(nil)", "whose destination is not the address of a local variable"},
		{"caller set", "args []string) string {\n\tfs := flag.NewFlagSet(\"example\", flag.ContinueOnError)", "args []string, fs *flag.FlagSet) string {", "of Var that is not a statement of the block of a local flag.NewFlagSet"},
		{"package Var", "fs.Var", "flag.Var", "this call of flag.Var"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			input := strings.Replace(source, tc.old, tc.new, 1)
			_, err := Sources(map[string][]byte{"input.go": []byte(input)}, Options{})
			if err == nil || !strings.Contains(err.Error(), tc.why) {
				t.Fatalf("expected %q, got %v", tc.why, err)
			}
		})
	}
}
