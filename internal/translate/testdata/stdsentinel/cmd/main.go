package main

import (
	"example.com/stdsentinel/contract"
	"example.com/stdsentinel/imp"
	"example.com/stdsentinel/none"
	"example.com/stdsentinel/read"
)

func main() { println(imp.IsNil(), read.Fails(), contract.IsNil(nil), none.Wrap(1) != nil) }
