/-
Proofs of the contracts of package heap.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import spike.heap.heap_gen

open Go2Lean Std.WP

namespace spike.heap

theorem NewList.correct : NewList.spec := by
  intro h0
  go_verify_heap [NewList, List.valid, List.has]
go_spec NewList.correct

theorem List.PushFront.correct : List.PushFront.spec := by
  intro l n
  intro h0
  go_verify_heap [List.PushFront, List.valid, Node.valid, List.ok, List.contains, List.nodes, List.has, cons]
go_spec List.PushFront.correct

theorem List.Remove.correct : List.Remove.spec := by
  intro l n
  intro h0
  go_verify_heap [List.Remove, List.valid, List.ok, List.contains, List.has, without, List.nodes]
go_spec List.Remove.correct

theorem List.Keys.correct : List.Keys.spec := by
  intro l
  intro h0
  go_verify_heap [List.Keys, List.valid, List.ok, List.keysAre, List.walked]
go_spec List.Keys.correct

theorem NewLRU.correct : NewLRU.spec := by
  intro capacity
  intro h0
  go_verify_heap [NewLRU, LRU.ok, LRU.isEmpty]
go_spec NewLRU.correct

theorem LRU.Get.correct : LRU.Get.spec := by
  intro c k
  intro h0
  go_verify_heap [LRU.Get, LRU.ok, LRU.got]
go_spec LRU.Get.correct

theorem LRU.Put.correct : LRU.Put.spec := by
  intro c k v
  intro h0
  go_verify_heap [LRU.Put, LRU.ok, LRU.put]
go_spec LRU.Put.correct

theorem LRU.Len.correct : LRU.Len.spec := by
  intro c
  intro h0
  go_verify_heap [LRU.Len, LRU.ok, LRU.size]
go_spec LRU.Len.correct

end spike.heap
