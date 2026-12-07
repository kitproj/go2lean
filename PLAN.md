# go2lean: project plan

Status: draft 1, 2026-12-06. Alex can overrule each line that starts with "Decided:".

## 1. Goal

`go2lean` is a tool that translates Go source code into Lean 4.
The Lean code is a model of the Go code.
You write specifications as comments in the Go file.
Lean checks the proofs.
The Go file stays valid Go, and the usual Go compiler builds it.

The result is verifiable Go code: a `go2lean check` command passes only if Lean accepts all the proofs.

## 2. Prior work, and what we take from it

| Tool | What it does | What we take |
|---|---|---|
| VeGo (arXiv 2608.22630) | Contracts in Go comments. The `vegop` engine checks them. Made for education. | Contracts in comments. Files stay valid Go. A simple command-line workflow. |
| TLA+ / PlusCal | A system is a state machine: `Init`, `Next`, invariants, temporal properties. A model checker finds counterexamples. | The model for goroutines and channels. Check a bounded model first, then prove. |
| Aeneas (Rust to Lean) | Translates safe Rust to pure functional Lean. | Translate to pure functions when the code permits it. Keep the Lean output readable. |
| Goose (Go to Rocq) | Translates a Go subset to GooseLang. Proofs use separation logic (Perennial, Iris). | A defined Go subset. The translator is written in Go and uses `go/types`. |
| Gobra (Go to Viper) | Separation logic contracts, SMT automation. | The contract vocabulary: `requires`, `ensures`, `invariant`. |
| Lean `Std.Do` and `mvcgen` | Hoare triples and a verification condition generator for monadic Lean programs. | The proof engine. We do not write our own. |

A general Go to Lean 4 translator does not exist at this time.
The nearest tool is `reilabs/lean-circuit-compiler`, which translates only gnark circuits.

## 3. How it works

```mermaid
graph LR
  A[Go source with //lean: comments] --> B[Frontend: go/packages, go/types]
  B --> C[Core IR]
  C --> D[Lean emitter]
  D --> E[Generated Lean: definitions and theorem statements]
  F[Proof files, written by a person or an agent] --> G[lake build]
  E --> G
  H[Go2Lean Lean library: semantics, tactics] --> G
  G --> I[Pass or fail, with Go source positions]
```

### 3.1 Example (sketch, not final syntax)

Go input:

```go
//lean:requires x != math.MinInt64
//lean:ensures  result >= 0
func Abs(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}
```

Generated Lean (`Gen/Mypkg.lean`, the tool overwrites it):

```lean
def Abs (x : Int64) : GoM Int64 := do
  if x < 0 then return -x else return x

def Abs.spec : Prop :=
  ∀ x : Int64, x ≠ Int64.minValue →
    ⦃⌜True⌝⦄ Abs x ⦃⇓ r => ⌜0 ≤ r⌝⦄
```

Proof file (`Proofs/Mypkg.lean`, the tool creates it one time and then does not change it):

```lean
theorem Abs.correct : Abs.spec := by
  go_verify   -- our tactic: unfold, mvcgen, then omega / bv_decide / grind
```

Without the `requires` line, the proof fails, because `-MinInt64` overflows.
This is the type of defect that the tool must find.

### 3.2 Design decisions

- Decided: the translator is written in Go, because `go/parser`, `go/types` and `go/packages` give a correct frontend at no cost.
- Decided: translate from the typed AST, not from SSA, because the Lean output must look like the Go source. People must read it to prove things about it.
- Decided: a shallow embedding. Go functions become Lean functions in a monad `GoM` (panic, heap state, divergence), because then `mvcgen`, `omega`, `bv_decide` and `grind` work directly.
- Decided: pure Go functions (no heap, no panic possible) become pure Lean functions, because their proofs are much shorter.
- Decided: Go integers are fixed-width (`Int64`, `UInt8`, …) with wrap-around, because that is the Go specification. Overflow becomes a proof obligation only when the contract needs it.
- Decided: a panic is a failure. Each proof also shows that the function does not panic (index range, nil, division by zero), unless a `//lean:may_panic` comment says otherwise.
- Decided: specifications are Go boolean expressions (`go/parser.ParseExpr`), plus `result`, `old(e)`, `forall` and `exists`. For anything more, write a Lean theorem in the proof file.
- Decided: generated files and proof files are separate, because a new generation must not delete proofs. If the Go code changes, the proof breaks, and that is correct.
- Decided: unsupported Go gives an error with the source position. The tool never drops code silently, because a silent drop makes the proof false.
- Decided: `sorry` and new axioms make `go2lean check` fail.

### 3.3 What you must trust

1. The Lean kernel.
2. The `Go2Lean` Lean library: our model of Go semantics.
3. The translator.

Items 2 and 3 are not proved. We decrease the risk with differential tests:
the generated Lean is executable, thus we run the Go code and the Lean code on the same inputs (Go fuzzing) and compare the results.
We also run the applicable parts of the Go specification tests through the translator.

## 4. Go subset, by stage

| Stage | Go features |
|---|---|
| A. Pure | `bool`, integers, strings (read only), constants, `if`, `for`, `switch`, functions, multiple results, structs as values, arrays |
| B. Data | slices, maps, `range`, `append`, `len`, `cap`, panics, `error` values, methods with value receivers |
| C. Heap | pointers, pointer receivers, slice aliasing, `new`, `make`, closures, `defer` |
| D. Abstraction | interfaces, generics, embedded structs, packages and imports, standard library models (`sort`, `strings`, `math/bits`, `errors`) |
| E. Concurrency | goroutines, channels, `select`, `sync.Mutex`, `sync.WaitGroup`, `context` |
| Not planned | `unsafe`, cgo, reflection, assembly, data races as defined behaviour |

Stage C is the difficult one. Slices share memory, thus a write through one slice changes a different slice.
Plan: stages A and B use value semantics and the tool rejects code where aliasing is visible.
Stage C adds an explicit heap in `GoM` and ownership rules that keep most proofs free of heap reasoning.
If that is not sufficient, we add separation logic (`iris-lean`).

## 5. Concurrency: the TLA+ part

- The tool makes a state machine from each concurrent program: a state (shared variables, channel buffers, one program counter for each goroutine), `Init`, and `Next`.
- Each channel operation, lock operation and shared memory access is one atomic step.
- You write properties as comments:
  - `//lean:always <expr>` is a safety invariant.
  - `//lean:eventually <expr>` and `//lean:leads_to <p> <q>` are liveness properties (later).
  - Deadlock freedom is checked by default.
- Two methods to check a property:
  1. Bounded check: Lean runs the state machine for all interleavings up to a limit and gives a counterexample trace with Go source positions. This is fast and needs no proof.
  2. Proof: an inductive invariant (`Init → Inv`, `Inv ∧ Next → Inv'`). This is valid for all sizes.
- The memory model is sequentially consistent. The tool must also prove that there are no data races, because a Go program with a data race has no defined behaviour.

## 6. Command-line interface

```
go2lean init            make the Lake project and pin the Lean toolchain
go2lean gen ./...       translate packages, write Gen/*.lean, make missing Proofs/*.lean
go2lean check ./...     gen, then lake build; fail on errors, sorry, or axioms
go2lean run-diff ./...  differential test: Go result against Lean result
go2lean explore ./...   bounded check of concurrent properties (stage E)
```

Errors point to the Go file and line, not only to the Lean file.

## 7. Repository layout

```
cmd/go2lean/          command-line interface
internal/frontend/    load packages, read //lean: comments
internal/ir/          core IR: a small, typed language between Go and Lean
internal/lower/       Go typed AST to IR
internal/emit/        IR to Lean text
lean/Go2Lean/         Lean library: GoM, integers, slices, maps, tactics
testdata/             Go inputs, expected Lean output, expected errors
examples/             verified examples: binary search, sort, ring buffer, LRU, worker pool
docs/                 Go subset reference, specification language, trust statement
```

## 8. Milestones

Each milestone ends with a verified example in `examples/` and passes in CI.

| # | Result | Exit test |
|---|---|---|
| M0 | Skeleton: Go module, Lake project, CI, golden test harness. A manual Lean model of `Abs` and binary search to prove that the encoding works before we write the translator. | `lake build` passes; the two proofs are complete. |
| M1 | Stage A translator and `go_verify` tactic. | `Abs`, `Gcd`, `IsPrime`, integer square root are verified from Go source. |
| M2 | Loops with `//lean:invariant` and `//lean:decreases`; stage B data. | Binary search and insertion sort are verified (sorted, permutation, no panic). |
| M3 | Differential test (`run-diff`); error messages with Go positions; `go2lean init`. | A deliberate translator defect is found by `run-diff`. |
| M4 | Stage C heap: pointers, aliasing, methods with pointer receivers. | Ring buffer and linked list are verified. |
| M5 | Stage D: interfaces, generics, packages, first standard library models. | An LRU cache with `container/list` behaviour is verified. |
| M6 | Stage E: state machine extraction, `explore`, invariant proofs. | A worker pool: bounded check finds a seeded deadlock; the corrected version is proved deadlock-free. |
| M7 | Liveness properties; documentation; first release. | A mutual exclusion example with `leads_to` is proved. |

M0 has the most important risk: it shows if `mvcgen` proofs of Go-shaped code are short enough.
If they are not, we change the encoding before we write the translator.

## 9. Risks

| Risk | Answer |
|---|---|
| The model of Go semantics is incorrect. | Differential tests from M3. Small, readable Lean library. Each semantic rule cites the Go specification. |
| Proofs are too much work for normal Go programmers. | Strong default tactic. Bounded check before proof. Proof files are a good task for an AI agent, and Lean checks the result. |
| Aliasing makes stage C proofs very long. | Value semantics where the tool can show there is no aliasing. Separation logic only as a last step. |
| Lean versions change `Std.Do`. | Pin the toolchain in `lean-toolchain`. Update on a schedule. |
| The Go subset is too small to be useful. | Select the examples from real code first, and let them set the order of features. |

## 10. Open items for Alex

1. Lean 4 is not installed on this Mac (`elan`, `lake` are missing). M0 needs `brew install elan-init` or the `elan` installer.
2. Order of work. This plan does sequential code first (M1 to M5) and concurrency after that (M6, M7). If the TLA+ part is the primary interest, M6 can come directly after M2.
3. Target code. A real Go package that you want to verify would set the feature order better than textbook examples.
4. Repository: private or public, and the licence.
