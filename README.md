# go2lean

`go2lean` translates Go source code into Lean 4, so that you can prove that a Go program is correct.

You write specifications as `//lean:` comments in the Go file. The file stays valid Go. Lean checks the proofs.

Status: M0. The translator is not written yet. The repository has the Lean library, two examples that are modelled and proved by hand, and the test harness. See [PLAN.md](PLAN.md) and the issues.

## Layout

| Path | What it is |
|---|---|
| `cmd/go2lean` | The command (skeleton) |
| `internal/golden` | The golden test harness for the translator |
| `examples/` | Go examples with `//lean:` contracts |
| `lean/Go2Lean/` | The Lean library: the `GoM` monad, Go integers, slices, the `go_verify` tactic |
| `lean/Examples/Gen/` | Lean models of the examples (the translator will make these) |
| `lean/Examples/Proofs/` | Proofs of the contracts |
| `lean/scripts/CheckAxioms.lean` | Fails if a proof uses `sorry` or an axiom other than the standard three |

## Build and check

You need Go and [elan](https://github.com/leanprover/elan) (`brew install elan-init`). The Lean version is in `lean/lean-toolchain`.

```sh
make test
```

This runs `gofmt`, `go vet`, `go test`, `lake build` and the axiom check. CI runs the same checks.

`lake build` alone passes if a proof has `sorry`. The axiom check finds it.
