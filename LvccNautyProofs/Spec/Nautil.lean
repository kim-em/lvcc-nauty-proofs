/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Template

/-!
# nautil.c's specifications (WP0 statements; WP1 proofs)

Each specification is a `SilentSpec`/`OpenSpec` family indexed by its
logical data (the represented sets, the arrays, the blocks), with the
arguments the C call passes fixed by that data.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  Hex.GraphIso.Nauty LvccNautyProofs.C

/-- **`nextelement(set1, m, pos)`**: `set1` points `off` bytes into `bs`,
which holds `ws` representing `s`, `m = words n`, `-1 ≤ pos < n`, and
`leftbit` is at `bl`. It returns the least member of `s` above `pos`, or
`-1` (`nextResult`, which is `VSet.nextElem` read as nauty's `int`), and
keeps the caller's memory. -/
def NextelementSpec (L : Linked) (E : EnvSpec) (u bl : Nat) (n : Nat) (ws : List (BitVec 64)) (s : VSet n)
    (pos : Int) (bs : BlockId) (off : Nat) : Prop :=
  SilentSpec L E u nextDecl nextBody
    (fun args m => args = [.ptr (.blk bs off .whole), .int (TrackerTheorems.Graphs.words n), .int pos] ∧
      Rep n ws s ∧ -1 ≤ pos ∧ pos < n ∧ n + 64 < 2 ^ 31 ∧ SetBlk bs off ws m ∧ LbTab bl m)
    (fun _ m r M => r = .int (nextResult s (if pos < 0 then none else some pos.toNat)) ∧ Keeps m M)

/-- The pilot's proof gives it. -/
theorem nextelementSpec {L : Linked} {E : EnvSpec} {u bl : Nat} (hL : NextLink L u bl) (n : Nat)
    (ws : List (BitVec 64)) (s : VSet n) (pos : Int) (bs : BlockId) (off : Nat) :
    NextelementSpec L E u bl n ws s pos bs off := by
  rintro log Q m stk args hm ⟨rfl, hr, hp0, hp1, hn, hS, hLB⟩ hk
  exact nextSpec hL log Q n ws s pos bs off m stk hr hp0 hp1 hn hm hS hLB
    (fun k m₂ a' hf hu hkeep hok => hk k m₂ a' _ hf hu hok ⟨rfl, hkeep⟩)

end LvccNautyProofs.Spec
