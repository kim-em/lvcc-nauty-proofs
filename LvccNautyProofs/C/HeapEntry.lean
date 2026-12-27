/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.VCG.HeapFrame
import TrackerTheorems.VCG.HeapIte

/-!
# A pointer parameter's slot as a heap cell (untrusted)

A frame's pointer slot holding a value `q` that points (`PtrTo`) into a live
block below the frame's entry memory's `next` is a heap cell (`HCells`) of the
run's memory, the view rules' premise (`hview`, `reach_vcg_iteTo`,
`reach_vcg_assignHDestInt`). Shared by the leaves' and the targetcell
family's entries.

* `ptrCell_of_slot`: a pointer slot's cell holds its value.
* `hcells_of_entry`: the slot is a heap cell, from `PtrTo` in the entry memory.
-/

namespace LvccNautyProofs.C

open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast

/-- **A pointer slot's cell holds its value** in the frame's memory. -/
theorem ptrCell_of_slot {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr) {q : Ptr}
    (hv : s.v = .ptr q) : ptrCellAt M s.b 0 8 = some q := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hva := (hF.base.slots s hs).val
  rw [hlay, hv] at hva
  exact hva.1

/-- **A pointer parameter's slot is a heap cell of the run's memory**: its
value `q` points to offset `off` of a live block `b` below the frame's entry
memory's `next`, short of its end, in that entry memory, and `q`'s
candidates, if it is ambiguous, are below `next` too. The run's memory
reads every block below `next` and every choice as the entry memory does
(`FrB`'s chain). -/
theorem hcells_of_entry {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr) {q : Ptr}
    (hv : s.v = .ptr q) {b : BlockId} {off : Nat} (hp : VCG.PtrTo m₀ q b off) (hb : b < m₀.next)
    (hal : m₀.aliveB b = true) (hoff : off < m₀.blockSize b)
    (hq : ∀ b₁ b₂ i t, q = .amb b₁ b₂ i t → b₁ < m₀.next ∧ b₂ < m₀.next) :
    HCells M [⟨s.b, 0, q, b, off⟩] := by
  have hB : ∀ y, y < m₀.next → M.blocks y = m₀.blocks y := fun y hy => hF.base.chain.blocks_lt hy
  have hA : ∀ y, y < m₀.next → M.aliveB y = m₀.aliveB y := fun y hy => by simp only [Mem.aliveB, hB y hy]
  have hS : M.blockSize b = m₀.blockSize b := by simp only [Mem.blockSize, hB b hb]
  obtain ⟨hc, hr⟩ := hF.choice
  intro c hc'
  simp only [List.mem_singleton] at hc'
  subst hc'
  refine ⟨ptrCell_of_slot hF hl hlay hv, ?_, by rw [hA b hb]; exact hal, by rw [hS]; exact hoff⟩
  refine VCG.PtrTo.mono hp (fun _ _ _ _ _ => by simp only [Mem.choiceOf, hc, hr]) (fun h => by rw [hA b hb]; exact h)
    hS fun b₁ b₂ i t e => ?_
  obtain ⟨h₁, h₂⟩ := hq b₁ b₂ i t e
  exact ⟨fun h => by rw [hA b₁ h₁]; exact h, fun h => by rw [hA b₂ h₂]; exact h⟩

end LvccNautyProofs.C
