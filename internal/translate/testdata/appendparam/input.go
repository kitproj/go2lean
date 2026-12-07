package appendparam

func F(a []int) []int {
	a = append(a, 1)
	return a
}
