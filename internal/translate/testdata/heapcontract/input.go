package heapcontract

// Node is a node of the heap.
//
//lean:heap
type Node struct {
	Val  int
	Next *Node
}

// Ensures reads the heap in a contract: the next step of issue #90.
//
//lean:requires n != nil
//lean:ensures n.Val == 1
func Ensures(n *Node) {
	n.Val = 1
}

// Measure uses length(p) of the heap in a contract.
//
//lean:ensures result == length(n)
func Measure(n *Node) int {
	return 0
}
