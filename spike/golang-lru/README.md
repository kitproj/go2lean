# An experiment: the proof for `hashicorp/golang-lru`

**This proves nothing about the library.** `ring.lean` has proofs about the model of a *changed copy* of `internal/list.go` and `simplelru/lru.go` of v2.0.7. It shows that the theorems of [#1847](https://github.com/kitproj/go2lean/issues/1847) can be proved, before go2lean learns to translate the library as it is.

The copy has these changes:

- one package, `one`, for the two packages;
- the sentinel of the list is a node behind a pointer (`root *Entry[K, V]`, made in `Init`), and not a part of the list (`root Entry[K, V]`);
- no field `ExpiresAt`, and no `PushFrontExpirable`;
- no `Purge`, `Keys` and `Values`;
- `//lean:heap` on `Entry` and `LruList`.

The copy itself is not here, because it is code of the library (MPL-2.0). The list above says how to make it.

The last theorem, `lru_ok`: from `NewLRU(size, nil)`, with `0 < size < 2^62`, each sequence of `Add` and `Get` ends with no panic. The cache then has the pairs that `specRun` gives, which is an LRU cache on a list, and `Len()` is at most `size`. It uses the three standard axioms, and no `sorry`.

Not proved: `Remove`, `RemoveOldest`, `GetOldest`, `Peek`, `Contains` and `Resize`.
