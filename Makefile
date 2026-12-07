# Run the same checks as CI.
.PHONY: all test go lean

all: test

test: go lean

go:
	@test -z "$$(gofmt -l .)" || (echo "Run gofmt on:"; gofmt -l .; exit 1)
	go vet ./...
	go test ./...

lean:
	cd lean && lake build && lake env lean --run scripts/CheckAxioms.lean
	go test ./internal/diff/ ./internal/explore/ ./cmd/go2lean/
