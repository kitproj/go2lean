package heap

// LRU is a least-recently-used cache. Each entry is a node, in the map by
// its key and in the list: the most recently used entry is at the front.
//
//lean:heap
type LRU struct {
	cap   int
	items map[int]*Node
	order *List
}

// entries are the entries of the cache, from the most recently used: the
// key and the value of each node of its list.
//
//lean:def (List.nodes h (Heap.at! h c).order).map fun r => ((h.heapNode.read r).Key, (h.heapNode.read r).Val)
func (c *LRU) entries() [][2]int {
	var out [][2]int
	for _, n := range c.order.nodes() {
		out = append(out, [2]int{n.Key, n.Val})
	}
	return out
}

// lookup is the value of the key k in the entries, if it has one: none or
// one value.
//
//lean:def ((LRU.entries h c).filter (·.1 = k)).head?.map (·.2)
func (c *LRU) lookup(k int) []int {
	for _, e := range c.entries() {
		if e[0] == k {
			return []int{e[1]}
		}
	}
	return nil
}

// ok is the invariant of a cache: its list is a list, the map has a node
// of the list for each of its keys and each node of the list is in the map
// at its key, and the list is not longer than the capacity.
//
//lean:def (∃ r, c = some r ∧ h.heapLRU.valid r) ∧
//lean:def   (∃ r, (Heap.at! h c).order = some r ∧ h.heapList.valid r) ∧
//lean:def   List.ok h (Heap.at! h c).order ∧
//lean:def   (Heap.at! h c).items.live = true ∧
//lean:def   (Heap.at! h c).items.size = (List.nodes h (Heap.at! h c).order).length ∧
//lean:def   (∀ k r, (Heap.at! h c).items.get? k = some (some r) →
//lean:def     r ∈ List.nodes h (Heap.at! h c).order ∧ (h.heapNode.read r).Key = k) ∧
//lean:def   (∀ k, (Heap.at! h c).items.get? k ≠ some none) ∧
//lean:def   (∀ r ∈ List.nodes h (Heap.at! h c).order,
//lean:def     (Heap.at! h c).items.get? (h.heapNode.read r).Key = some (some r)) ∧
//lean:def   0 < (Heap.at! h c).cap.toInt ∧
//lean:def   ((List.nodes h (Heap.at! h c).order).length : Int) ≤ (Heap.at! h c).cap.toInt
func (c *LRU) ok() bool {
	if c == nil || c.order == nil || !c.order.ok() || c.cap <= 0 || len(c.items) != c.order.n || c.order.n > c.cap {
		return false
	}
	for _, n := range c.order.nodes() {
		if c.items[n.Key] != n {
			return false
		}
	}
	return true
}

// isEmpty tells if the cache has no entries.
//
//lean:def LRU.entries h c = []
func (c *LRU) isEmpty() bool { return len(c.entries()) == 0 }

// size is the number of entries.
//
//lean:def (LRU.entries h c).length
func (c *LRU) size() int { return len(c.entries()) }

// got tells what Get gave: if the key was not there, 0, false and the same
// entries; if it was, its value, true, and its entry is at the front.
//
//lean:def (ok = false → LRU.lookup h0 c k = none ∧ v = 0 ∧ LRU.entries h c = LRU.entries h0 c) ∧
//lean:def   (ok = true → LRU.lookup h0 c k = some v ∧
//lean:def     LRU.entries h c = (k, v) :: (LRU.entries h0 c).filter (·.1 ≠ k))
func (c *LRU) got(k, v int, ok bool) bool { return true }

// put tells what Put did: the entry of k is at the front with the value v,
// and the least recently used entry is gone if there were more than the
// capacity.
//
//lean:def LRU.entries h c = ((k, v) :: (LRU.entries h0 c).filter (·.1 ≠ k)).take (Heap.at! h0 c).cap.toInt.toNat
func (c *LRU) put(k, v int) bool { return true }

// NewLRU makes an empty cache for at most capacity entries.
//
//lean:requires capacity > 0
//lean:ensures result.ok() && result.cap == capacity && result.isEmpty()
func NewLRU(capacity int) *LRU {
	return &LRU{cap: capacity, items: map[int]*Node{}, order: NewList()}
}

// Get gives the value for k, and makes it the most recently used entry.
//
//lean:requires c.ok()
//lean:ensures c.ok() && c.cap == old(c.cap) && c.got(k, result0, result1)
func (c *LRU) Get(k int) (int, bool) {
	n, ok := c.items[k]
	if !ok {
		return 0, false
	}
	c.order.Remove(n)
	c.order.PushFront(n)
	return n.Val, true
}

// Put sets the value for k, and makes it the most recently used entry. If
// the cache is full and has no entry for k, it removes the least recently
// used entry.
//
//lean:requires c.ok()
//lean:ensures c.ok() && c.cap == old(c.cap) && c.put(k, v)
func (c *LRU) Put(k, v int) {
	if n, ok := c.items[k]; ok {
		n.Val = v
		c.order.Remove(n)
		c.order.PushFront(n)
		return
	}
	if c.order.n == c.cap {
		t := c.order.tail
		c.order.Remove(t)
		delete(c.items, t.Key)
	}
	n := &Node{Key: k, Val: v}
	c.items[k] = n
	c.order.PushFront(n)
}

// Len is the number of entries.
//
//lean:requires c.ok()
//lean:ensures result == c.size()
func (c *LRU) Len() int {
	return c.order.n
}
