# The proof for `hashicorp/golang-lru`

The Lean files have a proof about the model of the real `internal/list.go` and `simplelru/lru.go` of v2.0.7. `marks.patch` has the lines that the two files need. Each of them is a comment: two `//lean:heap`, a `//lean:may_panic` for each function other than `Purge`, and a `//lean:decreases` for two loops.

**This is not a corpus entry yet, and no CI checks it.** It needs [#1870](https://github.com/kitproj/go2lean/pull/1870), which is not reviewed.

## The theorem

`simplelru_ok` in `all.lean`: from `NewLRU(size, nil)` with `0 < size < 2^62`, each sequence of calls of `Add`, `Get`, `Contains`, `Peek`, `Remove`, `RemoveOldest`, `GetOldest`, `Keys`, `Values`, `Len` and `Resize` (to a size of the same range) ends with no panic. Each call returns what it returns on an LRU cache, which `Call.spec` defines on a list of pairs. The cache never has more pairs than its size.

Those are the two theorems of [#1847](https://github.com/kitproj/go2lean/issues/1847). The proof uses the three standard axioms, and no `sorry`.

`Call.spec` was compared with the real library: 40 random runs of 30 calls give the same results (`spec_test_gen.go.txt` writes them as Lean checks).

## What it does not say

- Nothing about `Purge`, which deletes entries in a `range` over the same map, and nothing about the interface `LRUCache`. go2lean does not translate them.
- Nothing about a cache with a callback `onEvict`.
- Nothing about more than one goroutine. `simplelru` is not for that.
- Nothing about the other packages of the module, such as the type `Cache` of the root package with its lock.

## To check it

Apply the patch to the two files in a copy of the module, run `go2lean gen ./simplelru` of #1870, put the four Lean files in `simplelru/`, and build the module `simplelru.all`.
