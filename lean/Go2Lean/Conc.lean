/-
The model of concurrent Go programs: a state machine, as in TLA+.

A Go program with goroutines becomes a `Sys`: one small program (a list of
`Instr`) for each Go function that runs as a goroutine. A state has each
goroutine's program counter and variables, the channels, the wait groups and
the mutexes. One step of the system is one instruction of one goroutine,
so the steps of the goroutines interleave in each possible order. A send on
an unbuffered channel and the receive that takes the value are one step.

`check` computes the set of reachable states and checks that it is closed
under steps, that the initial state is in it, and that no state in it is
deadlocked or panicked. `check_sound` proves that then no reachable state is
deadlocked or panicked. So a proof that a program is deadlock-free is
`check_sound sys fuel (by decide)`: the Lean kernel computes the check.

Values are mathematical integers in this model: a concurrent program with
integer overflow is out of scope.
-/

namespace Go2Lean.Conc

/-- An expression over the variables of a goroutine. A condition is an
integer: 0 is false. -/
inductive Expr where
  | lit (n : Int)
  | var (i : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | eq (a b : Expr)
  | not (a : Expr)
  deriving Repr, DecidableEq, Inhabited

def Expr.eval (locals : List Int) : Expr → Int
  | .lit n => n
  | .var i => locals.getD i 0
  | .add a b => a.eval locals + b.eval locals
  | .sub a b => a.eval locals - b.eval locals
  | .mul a b => a.eval locals * b.eval locals
  | .lt a b => if a.eval locals < b.eval locals then 1 else 0
  | .le a b => if a.eval locals ≤ b.eval locals then 1 else 0
  | .eq a b => if a.eval locals = b.eval locals then 1 else 0
  | .not a => if a.eval locals = 0 then 1 else 0

/-- One instruction. A channel, a wait group or a mutex is an integer: its
index in the state. -/
inductive Instr where
  | assign (dst : Nat) (e : Expr)
  | jmp (target : Nat)
  /-- Jump if the condition is 0 (false). -/
  | jz (cond : Expr) (target : Nat)
  | makeChan (dst : Nat) (cap : Nat)
  | send (ch : Expr) (v : Expr)
  /-- Receive into `dst`; `ok` gets 1, or 0 if the channel is closed and empty. -/
  | recv (ch : Expr) (dst : Nat) (ok : Nat)
  | close (ch : Expr)
  | makeWG (dst : Nat)
  | wgAdd (wg : Expr) (n : Expr)
  | wgWait (wg : Expr)
  | makeMutex (dst : Nat)
  | lock (mu : Expr)
  | unlock (mu : Expr)
  /-- `go f(args)`: start a goroutine that runs function `fn`. -/
  | spawn (fid : Nat) (args : List Expr)
  | halt
  deriving Repr, DecidableEq, Inhabited

/-- A function: its instructions, the number of its variables, and the Go
position of each instruction (for traces). -/
structure Func where
  name : String
  code : List Instr
  nlocals : Nat
  pos : List String
  deriving Repr, DecidableEq, Inhabited

/-- A system: the functions, and the one that starts (main). -/
structure Sys where
  funcs : List Func
  main : Nat
  deriving Repr, Inhabited

structure Proc where
  fid : Nat
  pc : Nat
  locals : List Int
  deriving Repr, DecidableEq, Inhabited

structure Chan where
  cap : Nat
  buf : List Int
  closed : Bool
  deriving Repr, DecidableEq, Inhabited

structure St where
  procs : List Proc
  chans : List Chan
  wgs : List Int
  mutexes : List Bool
  panicked : Bool
  deriving Repr, DecidableEq, Inhabited

def instrOf (sys : Sys) (p : Proc) : Instr :=
  ((sys.funcs.getD p.fid default).code).getD p.pc .halt

def setLocal (p : Proc) (i : Nat) (v : Int) : Proc :=
  { p with locals := p.locals.set i v }

/-- Run the local instructions (assign, jmp, jz) of a goroutine, up to its
next instruction that another goroutine can see. A local step changes only
the goroutine's own variables, so it does not change what the other
goroutines can do: the steps of the system are the visible instructions.
This makes the state space much smaller. `fuel` bounds a loop with no
visible instruction. -/
def runLocal (sys : Sys) : Nat → Proc → Proc
  | 0, p => p
  | fuel + 1, p =>
    match ((sys.funcs.getD p.fid default).code).getD p.pc .halt with
    | .assign dst e => runLocal sys fuel { p with pc := p.pc + 1, locals := p.locals.set dst (e.eval p.locals) }
    | .jmp t => runLocal sys fuel { p with pc := t }
    | .jz c t => runLocal sys fuel (if c.eval p.locals = 0 then { p with pc := t } else { p with pc := p.pc + 1 })
    | _ => p

def localFuel : Nat := 10000

def mainProc (sys : Sys) : Proc :=
  let f := sys.funcs.getD sys.main default
  runLocal sys localFuel (Proc.mk sys.main 0 (List.replicate f.nlocals 0))

def initial (sys : Sys) : St :=
  St.mk [mainProc sys] [] [] [] false


def setProc (s : St) (i : Nat) (p : Proc) : St := { s with procs := s.procs.set i p }

/-- The next instruction, and then the local instructions after it. -/
def advanceIn (sys : Sys) (p : Proc) : Proc := runLocal sys localFuel { p with pc := p.pc + 1 }

def idx (v : Int) : Nat := v.toNat

/-- The states after one step of goroutine `i`, other than the step of a
receiver on an unbuffered channel, which `rendezvous` makes. -/
def stepProc (sys : Sys) (s : St) (i : Nat) (p : Proc) : List St :=
  let ev := fun (e : Expr) => e.eval p.locals
  match instrOf sys p with
  | .halt => []
  | .assign _ _ => [setProc s i (runLocal sys localFuel p)]
  | .jmp t => [setProc s i (runLocal sys localFuel { p with pc := t })]
  | .jz _ _ => [setProc s i (runLocal sys localFuel p)]
  | .makeChan dst cap =>
    let s' := { s with chans := s.chans ++ [{ cap := cap, buf := [], closed := false }] }
    [setProc s' i (advanceIn sys (setLocal p dst s.chans.length))]
  | .send ch v =>
    let c := s.chans.getD (idx (ev ch)) default
    if c.closed then [{ s with panicked := true }]
    else if c.cap = 0 then []  -- a rendezvous: see `rendezvous`
    else if c.buf.length < c.cap then
      let s' := { s with chans := s.chans.set (idx (ev ch)) { c with buf := c.buf ++ [ev v] } }
      [setProc s' i (advanceIn sys p)]
    else []
  | .recv ch dst ok =>
    let c := s.chans.getD (idx (ev ch)) default
    match c.buf with
    | v :: rest =>
      let s' := { s with chans := s.chans.set (idx (ev ch)) { c with buf := rest } }
      [setProc s' i (advanceIn sys (setLocal (setLocal p dst v) ok 1))]
    | [] => if c.closed then [setProc s i (advanceIn sys (setLocal (setLocal p dst 0) ok 0))] else []
  | .close ch =>
    let c := s.chans.getD (idx (ev ch)) default
    if c.closed then [{ s with panicked := true }]
    else [setProc { s with chans := s.chans.set (idx (ev ch)) { c with closed := true } } i (advanceIn sys p)]
  | .makeWG dst =>
    [setProc { s with wgs := s.wgs ++ [0] } i (advanceIn sys (setLocal p dst s.wgs.length))]
  | .wgAdd wg n =>
    let v := s.wgs.getD (idx (ev wg)) 0 + ev n
    if v < 0 then [{ s with panicked := true }]
    else [setProc { s with wgs := s.wgs.set (idx (ev wg)) v } i (advanceIn sys p)]
  | .wgWait wg => if s.wgs.getD (idx (ev wg)) 0 = 0 then [setProc s i (advanceIn sys p)] else []
  | .makeMutex dst =>
    [setProc { s with mutexes := s.mutexes ++ [false] } i (advanceIn sys (setLocal p dst s.mutexes.length))]
  | .lock mu =>
    if s.mutexes.getD (idx (ev mu)) false then []
    else [setProc { s with mutexes := s.mutexes.set (idx (ev mu)) true } i (advanceIn sys p)]
  | .unlock mu =>
    if s.mutexes.getD (idx (ev mu)) false then
      [setProc { s with mutexes := s.mutexes.set (idx (ev mu)) false } i (advanceIn sys p)]
    else [{ s with panicked := true }]
  | .spawn fid args =>
    let f := sys.funcs.getD fid default
    let locals := (args.map ev) ++ List.replicate (f.nlocals - args.length) 0
    [setProc { s with procs := s.procs ++ [runLocal sys localFuel { fid := fid, pc := 0, locals := locals }] } i (advanceIn sys p)]

/-- The steps where goroutine `i` sends on an unbuffered channel and
goroutine `j` receives the value, as one step. -/
def rendezvous (sys : Sys) (s : St) (i : Nat) (p : Proc) : List St :=
  match instrOf sys p with
  | .send ch v =>
    let c := s.chans.getD (idx (ch.eval p.locals)) default
    if c.cap ≠ 0 || c.closed then [] else
    (List.range s.procs.length).filterMap fun j =>
      if j = i then none else
      let q := s.procs.getD j default
      match instrOf sys q with
      | .recv ch' dst ok =>
        if ch'.eval q.locals = ch.eval p.locals then
          some (setProc (setProc s i (advanceIn sys p)) j
            (advanceIn sys (setLocal (setLocal q dst (v.eval p.locals)) ok 1)))
        else none
      | _ => none
  | _ => []

/-- The main goroutine (goroutine 0) is at its end: the program has ended,
as in Go, also if other goroutines are blocked. -/
def mainDone (sys : Sys) (s : St) : Bool :=
  instrOf sys (s.procs.getD 0 default) == .halt

/-- All the states after one step. A panicked state, and a state where main
has ended, have no steps. -/
def successors (sys : Sys) (s : St) : List St :=
  if s.panicked || mainDone sys s then [] else
  (List.range s.procs.length).flatMap fun i =>
    let p := s.procs.getD i default
    stepProc sys s i p ++ rendezvous sys s i p

/-- No step is possible, and main is not at its end: Go reports "all
goroutines are asleep - deadlock!". -/
def deadlocked (sys : Sys) (s : St) : Bool :=
  !s.panicked && (successors sys s).isEmpty && !mainDone sys s

/-- The states that the system can reach. -/
inductive Reachable (sys : Sys) : St → Prop where
  | init : Reachable sys (initial sys)
  | step {s t : St} : Reachable sys s → t ∈ successors sys s → Reachable sys t

/-- A set of states: the reachable states after at most `fuel` rounds. -/
def closure (sys : Sys) : Nat → List St → List St
  | 0, S => S
  | n + 1, S =>
    let next := (S.flatMap (successors sys)).eraseDups.filter (fun t => !S.contains t)
    if next.isEmpty then S else closure sys n (S ++ next)

/-- The check: the set has the initial state, every step from a state in the
set goes to a state in the set, and no state in it is deadlocked or panicked. -/
def check (sys : Sys) (fuel : Nat) : Bool :=
  let S := closure sys fuel [initial sys]
  S.contains (initial sys) &&
  S.all (fun s => (successors sys s).all (fun t => S.contains t)) &&
  S.all (fun s => !deadlocked sys s && !s.panicked)

theorem reachable_mem {sys : Sys} {S : List St} (hinit : initial sys ∈ S)
    (hclosed : ∀ s ∈ S, ∀ t ∈ successors sys s, t ∈ S) :
    ∀ s, Reachable sys s → s ∈ S := by
  intro s h
  induction h with
  | init => exact hinit
  | step _ ht ih => exact hclosed _ ih _ ht

/-- If the check passes, no reachable state is deadlocked or panicked: the
program cannot deadlock, and it does not panic (send on a closed channel,
close of a closed channel, a negative WaitGroup counter, unlock of an
unlocked mutex). -/
theorem check_sound (sys : Sys) (fuel : Nat) (h : check sys fuel = true) :
    ∀ s, Reachable sys s → deadlocked sys s = false ∧ s.panicked = false := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hinit, hclosed⟩, hsafe⟩ := h
  intro s hs
  have hm := reachable_mem hinit (fun s hs t ht => by simpa using hclosed s hs t ht) s hs
  have := hsafe s hm
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact this

/-- No reachable state is deadlocked or panicked. -/
def Safe (sys : Sys) : Prop :=
  ∀ s, Reachable sys s → deadlocked sys s = false ∧ s.panicked = false

/-! ## A counterexample trace, for `go2lean explore` -/

/-- A state and the steps to it: (goroutine, function, pc) of each step. -/
abbrev Path := St × List (Nat × Nat × Nat)

/-- The step that goroutine `i` took from `s` to `t`. -/
def stepLabel (s : St) : Nat → Nat × Nat × Nat := fun i =>
  let p := s.procs.getD i default
  (i, p.fid, p.pc)

/-- Breadth-first search for a deadlocked or panicked state. -/
partial def findBad (sys : Sys) (fuel : Nat) (frontier : List Path) (seen : List St) :
    Option Path × Nat :=
  match fuel with
  | 0 => (none, seen.length)
  | fuel + 1 =>
    match frontier.find? (fun (s, _) => deadlocked sys s || s.panicked) with
    | some bad => (some bad, seen.length)
    | none =>
      let next := frontier.flatMap fun (s, path) =>
        if s.panicked || mainDone sys s then [] else
        (List.range s.procs.length).flatMap fun i =>
          let p := s.procs.getD i default
          (stepProc sys s i p ++ rendezvous sys s i p).map fun t => (t, path ++ [stepLabel s i])
      let fresh := next.foldl (fun (acc : List Path × List St) (t, path) =>
        if acc.2.contains t then acc else (acc.1 ++ [(t, path)], acc.2 ++ [t])) ([], seen)
      if fresh.1.isEmpty then (none, fresh.2.length) else findBad sys fuel fresh.1 fresh.2

/-- Print the result of the search: the steps to a bad state, with the Go
position of each step. -/
def explore (sys : Sys) (fuel : Nat := 100000) : IO UInt32 := do
  let (bad, n) := findBad sys fuel [(initial sys, [])] [initial sys]
  match bad with
  | none =>
    IO.println s!"no deadlock and no panic in {n} reachable states"
    return 0
  | some (s, path) =>
    IO.println (if s.panicked then "PANIC" else "DEADLOCK")
    IO.println s!"after {path.length} steps:"
    for (g, fid, pc) in path do
      let f := sys.funcs.getD fid default
      IO.println s!"  goroutine {g} ({f.name}): {f.pos.getD pc "?"}"
    IO.println "the goroutines that cannot continue:"
    for i in List.range s.procs.length do
      let p := s.procs.getD i default
      let f := sys.funcs.getD p.fid default
      if instrOf sys p != .halt then
        IO.println s!"  goroutine {i} ({f.name}) at {f.pos.getD p.pc "?"}"
    return 1

end Go2Lean.Conc
