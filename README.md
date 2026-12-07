# go2lean

`go2lean` translates Go source code into Lean 4, so that you can prove that a Go program is correct.

You write specifications as `//lean:` comments in the Go file. The file stays valid Go. Lean checks the proofs.

Status: plan only. See [PLAN.md](PLAN.md) and the issues.
