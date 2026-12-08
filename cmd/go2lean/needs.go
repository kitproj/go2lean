package main

import (
	"encoding/json"
	"fmt"
	"io"
	"sort"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// maxPositions is the number of positions that the text output shows for
// each function or construct. The JSON output has all of them.
const maxPositions = 5

// needsReport is the output of go2lean needs.
type needsReport struct {
	// Models are the library functions with no model, the most calls first.
	Models []need `json:"models"`
	// Unsupported are the constructs that go2lean does not support yet.
	Unsupported []need `json:"unsupported"`
	// Other are the other translation errors (for example, in a contract).
	Other []otherError `json:"other"`
	// Packages are the packages that go2lean could not read.
	Packages []packageError `json:"packages"`
}

type need struct {
	Name        string   `json:"name"`
	Count       int      `json:"count"`
	Issue       int      `json:"issue,omitempty"`
	IssueURL    string   `json:"issueURL,omitempty"`
	SearchURL   string   `json:"searchURL,omitempty"`
	NewIssueURL string   `json:"newIssueURL,omitempty"`
	Positions   []string `json:"positions"`
}

type otherError struct {
	Position string `json:"position"`
	Message  string `json:"message"`
}

type packageError struct {
	Dir   string `json:"dir"`
	Error string `json:"error"`
}

// needs lists the library calls that have no model and the unsupported
// constructs in the packages in dirs. It does not stop at the first error.
// It returns false if a package could not be read.
func needs(dirs []string, opts translate.Options, asJSON bool, stdout io.Writer) bool {
	rep := needsReport{Models: []need{}, Unsupported: []need{}, Other: []otherError{}, Packages: []packageError{}}
	models := map[string]*need{}
	unsupported := map[string]*need{}
	add := func(m map[string]*need, e *translate.Error, pos string) {
		n := m[e.Name]
		if n == nil {
			n = &need{Name: e.Name, Issue: e.Issue}
			m[e.Name] = n
		}
		n.Count++
		n.Positions = append(n.Positions, pos)
	}
	for _, dir := range dirs {
		errs, err := translate.Needs(dir, opts)
		if err != nil {
			rep.Packages = append(rep.Packages, packageError{Dir: dir, Error: err.Error()})
			continue
		}
		for _, e := range errs {
			pos := fmt.Sprintf("%s:%d:%d", e.Pos.Filename, e.Pos.Line, e.Pos.Column)
			switch e.Kind {
			case translate.NoModel:
				add(models, e, pos)
			case translate.Unsupported:
				add(unsupported, e, pos)
			default:
				msg, _, _ := strings.Cut(e.Msg, "\n")
				rep.Other = append(rep.Other, otherError{Position: pos, Message: msg})
			}
		}
	}
	rep.Models = sortNeeds(models, true)
	rep.Unsupported = sortNeeds(unsupported, false)
	if asJSON {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		enc.SetEscapeHTML(false)
		enc.Encode(rep)
	} else {
		printNeeds(stdout, rep)
	}
	return len(rep.Packages) == 0
}

// sortNeeds gives the needs with the most uses first, and fills in the
// issue links. For a library function with no issue, the links search for
// an issue and open one.
func sortNeeds(m map[string]*need, model bool) []need {
	out := []need{}
	for _, n := range m {
		if n.Issue != 0 {
			n.IssueURL = translate.IssueURL(n.Issue)
		} else if model {
			n.SearchURL = translate.SearchURL(n.Name)
			n.NewIssueURL = translate.NewIssueURL(n.Name)
		}
		out = append(out, *n)
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].Count != out[j].Count {
			return out[i].Count > out[j].Count
		}
		return out[i].Name < out[j].Name
	})
	return out
}

func printNeeds(w io.Writer, rep needsReport) {
	section := func(title string, ns []need) {
		calls := 0
		for _, n := range ns {
			calls += n.Count
		}
		fmt.Fprintf(w, "%s: %d, at %d places\n", title, len(ns), calls)
		for _, n := range ns {
			fmt.Fprintf(w, "\n%5d  %s\n", n.Count, n.Name)
			switch {
			case n.IssueURL != "":
				fmt.Fprintf(w, "       issue: %s\n", n.IssueURL)
			case n.SearchURL != "":
				fmt.Fprintf(w, "       no issue: search %s or open %s\n", n.SearchURL, n.NewIssueURL)
			}
			pos := n.Positions
			more := ""
			if len(pos) > maxPositions {
				more = fmt.Sprintf(" and %d more", len(pos)-maxPositions)
				pos = pos[:maxPositions]
			}
			fmt.Fprintf(w, "       at: %s%s\n", strings.Join(pos, ", "), more)
		}
	}
	section("Library functions with no model", rep.Models)
	fmt.Fprintln(w)
	section("Unsupported constructs", rep.Unsupported)
	if len(rep.Other) > 0 {
		fmt.Fprintf(w, "\nOther errors: %d\n\n", len(rep.Other))
		for _, o := range rep.Other {
			fmt.Fprintf(w, "%s: %s\n", o.Position, o.Message)
		}
	}
	if len(rep.Packages) > 0 {
		fmt.Fprintf(w, "\nPackages that go2lean could not read: %d\n\n", len(rep.Packages))
		for _, p := range rep.Packages {
			fmt.Fprintf(w, "%s: %s\n", p.Dir, p.Error)
		}
	}
}
