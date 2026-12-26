/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.Logic.Open
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.MemOK
import LvccNautyProofs.C.Nextelement

/-!
# The shape of every function specification (WP0, frozen)

Every C function of the nauty link gets its specification in one of two
shapes. Both depend only on lvcc's semantics (`Exec`, `Reach`, `openLTS`),
not on any tactic.

- `SilentSpec`: from the function's entry, with arguments `args` pushed
  in the caller's memory `m` (`entryState`), every execution takes silent
  steps only and returns some value `r`, in a memory whose frame-freed
  form `M` is sound and satisfies `Post args m r M`. It is for the
  functions that make no external call under their precondition: no
  `malloc` (their `DYNALLOC1` arrays already big enough) and no output.
- `OpenSpec`: the same in the open semantics with events (`Reach` on
  `openLTS`), with an invariant `P` of the trace and waiting states `W`. It
  is for the functions that may call `malloc` or `free` (the first call
  of a `DYNALLOC1`, the `*_freedyn` functions, `nauty`, `densenauty` and
  `main`).

`SilentSpec.open` turns the first into the second, so a caller in the open
semantics can use either.

v16: specs before v16 that quantified over all stacks were false for stacks with
a pending external frame, and none was proved. An event (a `malloc` or `free`
call, a volatile read) rewrites such a frame (`recordEv`), so the return was
not the state the continuation accepts. `OpenSpec` now asks `Internal stk`, as
lvcc's VCG `OpenSpec` (`TrackerTheorems/VCG/Spec.lean`) does, and `Kept`
follows lvcc's VCG too. (Where lvcc's VCG is pinned, these shapes are abbrevs
of lvcc's, which also give the continuation `a'.unit = u`.)

The postcondition is continuation-passing, as in lvcc's tracker proofs
(`TrackerTheorems.Heapsort.SiftSpec`): the specification holds for every
continuation that accepts every return the postcondition allows.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The names of a function's parameters, in order. -/
def paramNames (b : FunctionBody) : List String := b.params.toList.map (·.var.name)

/-- **A function's entry**: unit `u`'s function `d` with body `b`, called from
the caller's memory `m` with the arguments `args` (one cell each, at
`m.next`, `m.next + 1`, …, `pushArgs`), the frame stack `stk` and the
return continuation `.stop` (the caller's continuation is in `stk`). -/
def entryState (L : Linked) (u : Nat) (d : FunctionDecl) (b : FunctionBody) (m : Mem) (args : List Val)
    (stk : List Frame) : State :=
  .stmt b.body (.endBlock (List.range' m.next b.params.size) .stop)
    (bindFrom (Act.start u d b) (paramNames b) m.next) stk
    (pushArgs (L.declTy u) m b.params.toList args)

/-- **A silent specification** (module documentation). -/
def SilentSpec (L : Linked) (E : EnvSpec) (u : Nat) (d : FunctionDecl) (b : FunctionBody)
    (Pre : List Val → Mem → Prop) (Post : List Val → Mem → Val → Mem → Prop) : Prop :=
  ∀ (log : List Event) (Q : State → Prop) (m : Mem) (stk : List Frame) (args : List Val),
    MemOK m → Pre args m →
    (∀ (k : Cont) (m₂ : Mem) (a' : Act) (r : Val), a'.fn = d → MemOK (m₂.freeAll k.scopes) →
      Post args m r (m₂.freeAll k.scopes) → Exec L E log Q (.ret r k a' stk m₂)) →
    Exec L E log Q (entryState L u d b m args stk)

/-- The memory of a state that has one (copy of VCG PR3's `memOf`). -/
def memOf : State → Option Mem
  | .stmt _ _ _ _ m => some m
  | .expr _ _ _ _ _ m => some m
  | .ret _ _ _ _ m => some m
  | .wait _ m => some m
  | .emit _ s => memOf s
  | _ => none

/-- An address apart from every protected block's (copy of lvcc VCG's
`AddrApart`, `TrackerTheorems/VCG/Reach.lean`). -/
def AddrApart (K : BlockId → Prop) (m' : Mem) (x : Option Nat) : Prop :=
  ∀ a, x = some a → ∀ b₀ blk₀, K b₀ → m'.blocks b₀ = some blk₀ → blk₀.addr ≠ some a

/-- **`m'` keeps the protected blocks `K` of `m`** (v16: copy of lvcc VCG's
`Kept`, `TrackerTheorems/VCG/Reach.lean`, to become an abbrev of it): each
block of `m'` is either not protected, with no address before and an address
apart from the protected blocks', or one of `m`'s at the same address, with
the same contents if protected; and every block of `m` is still one of `m'`. -/
def Kept (K : BlockId → Prop) (m m' : Mem) : Prop :=
  (∀ b blk', m'.blocks b = some blk' →
    (¬ K b ∧ AddrApart K m' blk'.addr ∧ (m.blocks b = none ∨ ∃ blk, m.blocks b = some blk ∧ blk.addr = none)) ∨
    ∃ blk, m.blocks b = some blk ∧ blk'.addr = blk.addr ∧ (K b → blk'.contents = blk.contents)) ∧
  (∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk')

/-- **The frames are all internal calls** (v16: copy of lvcc VCG's
`Internal`): no external call or `asm` block is pending beneath. -/
def Internal : List Frame → Prop
  | [] => True
  | .internal _ _ _ _ :: stk => Internal stk
  | _ => False

/-- **`I` is kept by every change of memory that keeps `K`** (copy of VCG
PR3's `IKeep`). -/
def IKeep (I : State × List Event → Prop) (K : BlockId → Prop) : Prop :=
  ∀ (s s' : State) (log : List Event) (m m' : Mem), memOf s = some m → memOf s' = some m' → Kept K m m' →
    I (s, log) → I (s', log)

/-- **An open specification** (module documentation), with the invariant `I`
of states and traces (v6b: a trace part and a state part such as stdout's
bytes kept) and the waiting states `W`. -/
def OpenSpec (L : Linked) (E : EnvSpec) (I : State × List Event → Prop) (W : State × List Event → Prop)
    (u : Nat) (d : FunctionDecl) (b : FunctionBody)
    (Pre : List Event → List Val → Mem → Prop) (Post : List Event → List Val → Mem → Val → List Event → Mem → Prop) :
    Prop :=
  ∀ (log : List Event) (Q : State × List Event → Prop) (m : Mem) (stk : List Frame) (args : List Val),
    Internal stk → I (entryState L u d b m args stk, log) → MemOK m → Pre log args m →
    (∀ (k : Cont) (m₂ : Mem) (a' : Act) (r : Val) (log' : List Event), I (.ret r k a' stk m₂, log') → a'.fn = d →
      MemOK (m₂.freeAll k.scopes) → Post log args m r log' (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret r k a' stk m₂, log')) →
    Reach (openLTS L E) I W Q (entryState L u d b m args stk, log)

/-- A silent specification is an open one, with the trace unchanged, for an
invariant of the trace alone. -/
theorem SilentSpec.open {L : Linked} {E : EnvSpec} {u : Nat} {d : FunctionDecl} {b : FunctionBody}
    {Pre : List Val → Mem → Prop} {Post : List Val → Mem → Val → Mem → Prop}
    (h : SilentSpec L E u d b Pre Post) (P : List Event → Prop) (W : State × List Event → Prop) :
    OpenSpec L E (fun c => P c.2) W u d b (fun _ => Pre) (fun log args m r log' M => log' = log ∧ Post args m r M) := by
  intro log Q m stk args _ hP hm hpre hk
  let R : State → Prop := fun t => ∃ (k : Cont) (m₂ : Mem) (a' : Act) (r : Val), a'.fn = d ∧
    MemOK (m₂.freeAll k.scopes) ∧ Post args m r (m₂.freeAll k.scopes) ∧ t = .ret r k a' stk m₂
  refine Exec.reach (R := R) (h log R m stk args hm hpre
    (fun k m₂ a' r hf hok hpost => .done ⟨k, m₂, a', r, hf, hok, hpost, rfl⟩)) hP ?_
  rintro t ⟨k, m₂, a', r, hf, hok, hpost, rfl⟩
  exact hk k m₂ a' r log hP hf hok ⟨rfl, hpost⟩

end LvccNautyProofs.Spec
