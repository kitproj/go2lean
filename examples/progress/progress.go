// Package progress is a copy of the Progress type of argo-workflows v3.7.18
// (pkg/apis/workflow/v1alpha1/progress.go) and of RecoverIndexFromNodeName
// (util/util.go), for go2lean issues #113 and #114.
//
// The contracts convert between Progress and string (#113). M has a fix:
// in argo-workflows it panics on a string with no "/", such as "50", so
// ParseProgress panics too. The proofs of RecoverIndexFromNodeName and of
// the length of a text of fmt.Sprintf reached "maximum recursion depth" in
// go_verify before #114.
package progress

import (
	"strconv"
	"strings"
)

// Progress in N/M format. N is number of task complete. M is number of tasks.
type Progress string

const (
	ProgressUndefined = Progress("")
	ProgressZero      = Progress("0/0") // zero value (not the same as "no progress)
	ProgressDefault   = Progress("0/1")
)

//lean:requires len(s) < 1000000000000
//lean:ensures string(result0) == s && result0 == Progress(s)
//lean:ensures result1 ==> result0 != ProgressUndefined
func ParseProgress(s string) (Progress, bool) {
	v := Progress(s)
	return v, v.IsValid()
}

//lean:requires len(string(in)) < 1000000000000
//lean:ensures len(result) >= 1
func (in Progress) parts() []string {
	return strings.SplitN(string(in), "/", 2)
}

//lean:requires len(string(in)) < 1000000000000
func (in Progress) N() int64 {
	return parseInt64(in.parts()[0])
}

// M is 0 for a string with no "/". argo-workflows reads parts()[1], which
// panics.
//
//lean:requires len(string(in)) < 1000000000000
func (in Progress) M() int64 {
	p := in.parts()
	if len(p) < 2 {
		return 0
	}
	return parseInt64(p[1])
}

//lean:requires len(string(in)) < 1000000000000
//lean:ensures result ==> string(in) != ""
func (in Progress) IsValid() bool {
	return in != "" && in.N() >= 0 && in.N() <= in.M() && in.M() > 0
}

func parseInt64(s string) int64 {
	v, _ := strconv.ParseInt(s, 10, 64)
	return v
}

// RecoverIndexFromNodeName is the code of argo-workflows. It panics on
// "a:b(c", where ":" is before "(", so the contract asks for the other
// order.
//
//lean:requires strings.Index(name, "(") < 0 || strings.Index(name, ":") < 0 || strings.Index(name, "(") < strings.Index(name, ":")
func RecoverIndexFromNodeName(name string) int {
	startIndex := strings.Index(name, "(")
	endIndex := strings.Index(name, ":")
	if startIndex < 0 || endIndex < 0 {
		return -1
	}
	out, err := strconv.Atoi(name[startIndex+1 : endIndex])
	if err != nil {
		return -1
	}
	return out
}
