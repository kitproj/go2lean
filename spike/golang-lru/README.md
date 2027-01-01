# The proof for `hashicorp/golang-lru`, in progress

`ring.lean` has a theorem about the model of the real `internal/list.go` and `simplelru/lru.go` of v2.0.7. `marks.patch` has the lines that the two files need. Each of them is a comment: two `//lean:heap`, a `//lean:may_panic` for each function other than `Purge`, and a `//lean:decreases` for two loops.

**This is not a corpus entry yet, and no CI checks it.** It needs [#1870](https://github.com/kitproj/go2lean/pull/1870), which is not reviewed.

The theorem, `lru_ok`: from `NewLRU(size, nil)`, with `0 < size < 2^62`, each sequence of `Add` and `Get` ends with no panic. The cache then has the pairs that `specRun` gives, which is an LRU cache on a list, and `Len()` is at most `size`. `Get_ok` and `Add_ok` say what each call returns. They use the three standard axioms, and no `sorry`.

Not proved yet, of the theorems of [#1847](https://github.com/kitproj/go2lean/issues/1847): `Remove`, `RemoveOldest`, `GetOldest`, `Peek`, `Contains`, `Resize`, `Keys` and `Values`.

Not in the model: `Purge`, which deletes entries in a `range` over the same map, and the interface `LRUCache`.

To check it, apply the patch to the two files in a copy of the module, run `go2lean gen ./simplelru` of #1870, put `ring.lean` in `simplelru/`, and check it with `lake env lean simplelru/ring.lean`.
