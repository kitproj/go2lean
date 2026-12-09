package translate

import (
	"go/ast"
	"go/constant"
	"go/types"
	"regexp/syntax"
	"strings"
)

// The models of regexp (lean/Go2Lean/Regexp.lean) know a subset of the syntax
// of Go: literals, ., classes with ranges and \d \w \s, ^ $ \A \z \b \B,
// groups (also (?: ) and named), |, and the repetitions with their lazy forms.
// A pattern that is a constant is checked here: a pattern with another
// syntax gets a compile error in the model, but Go accepts it, so a proof
// about it would not be about Go.

// regexpSubsetError gives the part of a pattern that the model does not know,
// or "" if the model knows the pattern, or Go gives a syntax error for it
// (the model gives an error too).
func regexpSubsetError(p string) string {
	if _, err := syntax.Parse(p, syntax.Perl); err != nil {
		return ""
	}
	rs := []rune(p)
	for i := 0; i < len(rs); i++ {
		switch rs[i] {
		case '\\':
			if i+1 < len(rs) && strings.ContainsRune("pPxQEC0", rs[i+1]) {
				return `\` + string(rs[i+1])
			}
			i++
		case '[':
			if i+1 < len(rs) && rs[i+1] == ':' {
				return "[:"
			}
		case '(':
			if i+1 < len(rs) && rs[i+1] == '?' {
				rest := string(rs[i+2:])
				switch {
				case strings.HasPrefix(rest, ":"), strings.HasPrefix(rest, "P<"):
				case strings.HasPrefix(rest, "<") && !strings.HasPrefix(rest, "<=") && !strings.HasPrefix(rest, "<!"):
				default:
					return "(?" + string(rs[i+2:min(i+3, len(rs))])
				}
			}
		}
	}
	return ""
}

// checkRegexpPattern records an error for a constant pattern that the model
// does not know. A pattern that is not a constant is not checked: the model
// gives a compile error for it at run time (see docs/trust.md).
func (t *translator) checkRegexpPattern(e ast.Expr) {
	tv, ok := t.info.Types[e]
	if !ok || tv.Value == nil || tv.Value.Kind() != constant.String {
		return
	}
	if bad := regexpSubsetError(constant.StringVal(tv.Value)); bad != "" {
		t.unsupported(e, "the regexp syntax "+bad+" (go2lean models literals, ., classes, ^ $ \\A \\z \\b \\B, groups, |, and the repetitions; see docs/trust.md)")
	}
}

// regexpType tells if a type is regexp.Regexp.
func isRegexpType(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "regexp" && name == "Regexp"
}
