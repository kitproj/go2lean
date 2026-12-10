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

// NewLRU makes an empty cache for at most capacity entries.
func NewLRU(capacity int) *LRU {
	return &LRU{cap: capacity, items: map[int]*Node{}, order: NewList()}
}

// Get gives the value for k, and makes it the most recently used entry.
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
func (c *LRU) Len() int {
	return c.order.n
}
