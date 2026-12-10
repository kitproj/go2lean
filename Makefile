# Run the same checks as CI.
.PHONY: all test go lean

# The modules of the library to check: the library, and the proofs of the
# copies of standard library packages in std/.
LIB = Go2Lean Go2Lean.Proofs.Bits Go2Lean.Proofs.Unicode Go2Lean.Proofs.Utf8

all: test

test: go lean

go:
	@test -z "$$(gofmt -l .)" || (echo "Run gofmt on:"; gofmt -l .; exit 1)
	go vet ./...
	go test ./...

# The library in lean/, then the examples: the Lake project of this Go module
# is at the root, and the Lean files of each example are next to its Go code.
lean:
	cd lean && lake build && lake env lean --run scripts/CheckAxioms.lean $(LIB)
	lake build && lake env lean --run lean/scripts/CheckAxioms.lean
	go test ./internal/diff/ ./internal/explore/ ./cmd/go2lean/
