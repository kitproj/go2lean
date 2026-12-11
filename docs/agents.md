# Using go2lean with an agent


These rules are for a coding agent (or a person) that adds contracts and proofs.

Before you start, and after you add contracts, run `go tool go2lean needs ./...`. It lists all the library calls with no model and the unsupported constructs in the code that the contracts reach, at one time. Plan the trusted functions (see below) from this list before you write proofs.

When a proof fails:

1. Read the build output. `check` names the Go function and the line in the proof file. The Lean error above it shows the condition that `go_verify` could not prove: the hypotheses, and the goal under `⊢`.
2. Decide what is wrong. If the condition is false, the contract or the code is wrong: correct the one that does not agree with the intent. If the condition is true but needs a fact about the earlier iterations, add a `//lean:invariant`. If the condition is true and follows from the hypotheses, write the proof by hand.
3. To write a proof by hand, change `go_verify [F]` in the proof file to `vcgen [F]` and `all_goals go_auto`. Then add a `case vcN => …` for each condition that stays. The build output gives the name `vcN`. See steps 3 and 4 of [docs/tutorial.md](docs/tutorial.md).
4. Never use `sorry` to make a failure go away. The axiom check rejects it.

When go2lean cannot translate the code:

1. Read the error. It gives the Go position and the reason, and the steps that follow. For example:

   ```
   port.go:12:9: strings.Replace has no model in go2lean v0.5.0
       Upgrade go2lean: go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest. If it is still missing, add a 👍 to its issue: https://github.com/kitproj/go2lean/issues/41
   ```

   Do the steps: a newer version can have the model. A 👍 on the issue, or a new issue, tells the project which models to add next.
2. Look for the construct in [docs/subset.md](docs/subset.md). It shows what is supported, and the rules for shared memory.
3. Do not change working production code only to make it translate.
4. Put the code that go2lean cannot translate in a small function, and give it `//lean:trusted` and a contract. A trusted contract is an axiom: go2lean does not prove it. The axiom check lists each trusted contract, so a person can review it.

The work is done when all of these are true:

- `go tool go2lean check ./...` exits with status 0.
- The axiom check prints `checked N theorems, 0 with sorry or other axioms` and `checked N contracts, 0 without a proof`. If it prints `the proofs trust these contracts (//lean:trusted)`, each item in the list is a contract that a person must accept.
- The generated Lean is up to date. CI can run `go tool go2lean gen ./...` and then `git diff --exit-code`.

`lake build` alone is not sufficient: it passes when a proof has `sorry`.

