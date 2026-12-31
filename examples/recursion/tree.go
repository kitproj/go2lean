package recursion

// Branch is a node of a search tree. Height is the measure of a recursion down the tree.
//
//lean:heap
type Branch struct {
	Val, Height int
	L, R        *Branch
}

// lower tells that each child is lower than its parent, so the recursion ends: a cycle has no
// such heights.
//
//lean:def ∀ r, (Heap.at! h (h.heapBranch.read r).L).Height.toInt.toNat < (h.heapBranch.read r).Height.toInt.toNat ∧ (Heap.at! h (h.heapBranch.read r).R).Height.toInt.toNat < (h.heapBranch.read r).Height.toInt.toNat
func lower() bool { return true }

// Find looks for v. The default frame of the contract says that it writes no node.
//
//lean:requires lower()
//lean:ensures ok == (result != nil)
//lean:ensures ok ==> result.Val == v
//lean:decreases p.Height
func (p *Branch) Find(v int) (result *Branch, ok bool) {
	if p == nil {
		return nil, false
	}
	if p.Val == v {
		return p, true
	}
	if v < p.Val {
		return p.L.Find(v)
	}
	return p.R.Find(v)
}

// Insert adds v below p, at most d levels down.
//
//lean:requires 0 <= d
//lean:ensures result != nil
//lean:ensures p != nil ==> result == p
//lean:decreases d
func Insert(p *Branch, v, d int) *Branch {
	if p == nil {
		return &Branch{Val: v, Height: 1}
	}
	if d == 0 {
		return p
	}
	if v < p.Val {
		p.L = Insert(p.L, v, d-1)
	} else {
		p.R = Insert(p.R, v, d-1)
	}
	return p
}

// calls counts the calls of Ping and Pong.
var calls int

// Ping and Pong call each other and change a package variable.
//
//lean:requires 0 <= n && 0 <= calls && calls + n < 1000000
//lean:ensures calls == old(calls) + n + 1
//lean:decreases n
func Ping(n int) bool {
	calls++
	if n == 0 {
		return true
	}
	return Pong(n - 1)
}

// Pong is the other half of Ping.
//
//lean:requires 0 <= n && 0 <= calls && calls + n < 1000000
//lean:ensures calls == old(calls) + n + 1
//lean:decreases n
func Pong(n int) bool {
	calls++
	if n == 0 {
		return false
	}
	return Ping(n - 1)
}
