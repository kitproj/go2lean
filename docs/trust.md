# What a go2lean proof means, and what you must trust

A proof from go2lean says: **the Lean model of your Go function satisfies its contract.** The contract is the `//lean:requires` and `//lean:ensures` comments, plus two obligations that every function has:

- the function does not panic (no division by zero, no index out of range), and
- every loop terminates (its `//lean:decreases` measure gets smaller).

The proof is about your Go code only if the model does what the Go code does. That depends on these parts:

| Part | What it does | How it is checked |
|---|---|---|
| The Lean kernel | Checks each proof. | Lean's own trust base. The axiom check (`lean/scripts/CheckAxioms.lean`) fails if a proof uses `sorry` or an axiom other than `propext`, `Classical.choice` and `Quot.sound`. So a `bv_decide` or `native_decide` proof is rejected. |
| The `Go2Lean` library | The model of Go: integer types, `goDiv`, `goMod`, `conv`, `Slice`, and the specs of its operations. | The specs are proved in Lean. The definitions are compared with Go by the differential test. |
| The translator | Makes the Lean model from the Go source. | The golden tests, and the differential test: `go2lean run-diff` runs the Go functions and their Lean models on the same inputs (edge values such as `MinInt64`, and random values) and compares the results, panics included. CI runs it on all the examples. A test checks that it finds a translator defect that is put in on purpose. |
| `go/types` | Type-checks the Go code and the contracts. | It is the Go type checker. |

## Known limits of the model

- **Shared memory.** A slice is a value in the model. The translator rejects the Go code where two slices can share memory (see the README). Pointers and shared memory are issue #5.
- **Memory.** `append` panics in the model when a length gets to 2^63 − 1; a real program runs out of memory before that.
- **Concurrency.** Not in the model yet (issue #7).
- **The differential test is a test.** It can miss a difference that its inputs do not reach. It uses equal values and edge values on purpose, because most differences are at a boundary.
