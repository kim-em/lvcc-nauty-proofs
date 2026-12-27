/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.Dispatch
import LvccNautyProofs.Top.StaticApart

/-!
# The function blocks of the witness memories (v17 item 1)

v17's `AllTables` asks for a live function block (`FnBlockAt`) of every
function a unit defines. The witness memories (`NonVacuous.mem`,
`NonVacuousDense.mem`, `NonVacuousGen.memG`) all take theirs from here:
* `fnPairs`, every defined function with its unit (`allFnsB`'s functions),
  and `fnBlock u f`, a live unshared unplaced block of kind
  `.function (some u) f`;
* `apartPairs`, the function pairs and every kept name, whose symbols the
  kernel checks resolve and are distinct (`fnSyms_ok`), so their blocks are
  distinct (`apart_inj`): no function block is a kept block (`fn_not_kept`).
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec

/-- Every function a unit defines, with its unit. -/
def fnPairs : List (Nat × String) := (List.range 6).flatMap fun u => match unitProg u with
  | some p => p.functions.toList.filterMap fun d => if d.body.isSome then some (u, d.symbol) else none
  | none => []

/-- The kept names (`keptBlocks`'): the statics, the constants and `dispatch_graph`. -/
def keptPairs : List (Nat × String) := staticPairs ++ constPairs ++ [(uNaugraph, "dispatch_graph")]

/-- The function pairs, then the kept names. -/
def apartPairs : List (Nat × String) := fnPairs ++ keptPairs

/-- **The kernel's check**: every function's and kept name resolves, to
distinct symbols. -/
def fnSymsB : Bool :=
  (apartPairs.all fun q => (symOfB q.1 q.2).isSome) && (apartPairs.map fun q => symOfB q.1 q.2).Nodup

theorem fnSyms_ok : fnSymsB = true := by decide +kernel

theorem mem_fnPairs {u : Nat} {p : Ast.Program} {f : String} (hp : unitProg u = some p)
    (hb : (declIn p f).body.isSome) : (u, f) ∈ fnPairs := by
  obtain ⟨hm, hs⟩ := declIn_mem' hb
  simp only [fnPairs, List.mem_flatMap, List.mem_range]
  refine ⟨u, unitProg_lt hp, ?_⟩
  rw [hp]
  exact List.mem_filterMap.2 ⟨_, hm, by rw [if_pos hb, hs]⟩

/-- **A function's block**: live from time 0, unit-owned, unshared, at no
address, of one byte. -/
def fnBlock (u : Nat) (f : String) : Block :=
  { size := 1, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, shared := false, kind := .function (some u) f, owner := .unit, ty := .untyped }

/-- The place of the `i`-th function block in the witness memories'
placements: past `2 ^ 19`, 8 bytes apart. -/
def fnAddr (i : Nat) : Nat := 2 ^ 19 + 8 * (i + 1)

theorem fnPairs_length : fnPairs.length = 70 := by decide +kernel

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: l, h, x, hx, y, hy, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hy') h.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem hx') h.1
    · exact nodup_map_inj h.2 x hx' y hy' he

theorem nodup_append_ne {α β : Type} {l₁ l₂ : List α} (g : α → β) (hn : (l₁.map g ++ l₂.map g).Nodup)
    {x y : α} (hx : x ∈ l₁) (hy : y ∈ l₂) : g x ≠ g y :=
  (List.nodup_append.1 hn).2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)

variable {L : Linked} (S : NautyLink L)

/-- The function blocks. -/
def fnBlocks : List BlockId := fnPairs.map fun q => S.blk q.1 q.2

theorem apart_syms (q : Nat × String) (hq : q ∈ apartPairs) : L.syms[S.blk q.1 q.2]? = symOfB q.1 q.2 := by
  have hc := fnSyms_ok
  simp only [fnSymsB, Bool.and_eq_true, List.all_eq_true] at hc
  exact syms_blk S (hc.1 q hq)

/-- **The function and kept names' blocks are distinct.** -/
theorem apart_inj {q q' : Nat × String} (hq : q ∈ apartPairs) (hq' : q' ∈ apartPairs)
    (h : S.blk q.1 q.2 = S.blk q'.1 q'.2) : q = q' := by
  have hc := fnSyms_ok
  simp only [fnSymsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h1 := apart_syms S q hq
  rw [h, apart_syms S q' hq'] at h1
  exact nodup_map_inj hc.2 q hq q' hq' h1.symm

theorem fn_inj {q q' : Nat × String} (hq : q ∈ fnPairs) (hq' : q' ∈ fnPairs)
    (h : S.blk q.1 q.2 = S.blk q'.1 q'.2) : q = q' :=
  apart_inj S (List.mem_append_left _ hq) (List.mem_append_left _ hq') h

theorem mem_keptPairs {b : BlockId} (hb : b ∈ keptBlocks S) : ∃ q ∈ keptPairs, b = S.blk q.1 q.2 := by
  unfold keptBlocks at hb
  rw [staticBlocks_eq, constBlocks_eq] at hb
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hb
  rcases hb with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | rfl
  · exact ⟨q, by simp [keptPairs, hq], rfl⟩
  · exact ⟨q, by simp [keptPairs, hq], rfl⟩
  · exact ⟨(uNaugraph, "dispatch_graph"), by simp [keptPairs], rfl⟩

/-- **No function block is a kept block.** -/
theorem fn_not_kept {q : Nat × String} (hq : q ∈ fnPairs) : S.blk q.1 q.2 ∉ keptBlocks S := by
  intro hk
  obtain ⟨q', hq', he⟩ := mem_keptPairs S hk
  have hc := fnSyms_ok
  simp only [fnSymsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hn : ((fnPairs.map fun q => symOfB q.1 q.2) ++ (keptPairs.map fun q => symOfB q.1 q.2)).Nodup := by
    rw [← List.map_append]; exact hc.2
  have h1 := apart_syms S q (List.mem_append_left _ hq)
  rw [he, apart_syms S q' (List.mem_append_right _ hq')] at h1
  exact nodup_append_ne _ hn hq hq' h1.symm

theorem fnBlocks_length : (fnBlocks S).length = 70 := by rw [fnBlocks, List.length_map, fnPairs_length]

theorem fn_idx_lt {b : BlockId} (hb : b ∈ fnBlocks S) : (fnBlocks S).idxOf b < 70 :=
  fnBlocks_length S ▸ List.idxOf_lt_length_of_mem hb

theorem fn_not_kept' {b : BlockId} (hb : b ∈ fnBlocks S) : b ∉ keptBlocks S := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  exact fn_not_kept S hq

theorem kept_inj {q q' : Nat × String} (hq : q ∈ keptPairs) (hq' : q' ∈ keptPairs)
    (h : S.blk q.1 q.2 = S.blk q'.1 q'.2) : q = q' :=
  apart_inj S (List.mem_append_right _ hq) (List.mem_append_right _ hq') h

/-- `stdout`'s block is a kept block. -/
theorem stdout_kept : S.blk uNauty "stdout" ∈ keptBlocks S := by
  unfold keptBlocks constBlocks; simp

/-- **`AllTables`' function part** of a memory holding `fnBlock` at every
function block. -/
theorem fnBlocks_of {m : Mem} (h : ∀ q ∈ fnPairs, m.blocks (S.blk q.1 q.2) = some (fnBlock q.1 q.2)) :
    ∀ u p f, unitProg u = some p → (declIn p f).body.isSome → FnBlockAt m (S.blk u f) u f :=
  fun _ _ _ hp hb => ⟨_, h _ (mem_fnPairs hp hb), rfl, rfl⟩

/-- info: 'LvccNautyProofs.Top.fn_not_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fn_not_kept

/-- info: 'LvccNautyProofs.Top.fnBlocks_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fnBlocks_of

end LvccNautyProofs.Top
