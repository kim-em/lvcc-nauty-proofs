/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Link

/-!
# The program's pointer comparisons squeeze no placement (WP5)

For the top level's `GBase.exec_of_respond` with `Z` the states reachable
from `main`'s entry: a `malloc` on the realizable path must have a response,
so no step of the program may narrow the placements the environment can
answer with. The only program steps that touch the placements are pointer
comparisons. An equality (`Red.ptrEq`) records its outcome
(`Mem.observe`); a relational comparison (`Red.ptrRel`) of two block
pointers changes nothing (`Mem.SameObj.blk`); a truth test (`truth`) does
not touch memory.

The comparisons nauty and canonio make on the run are all `Benign`, by the
units' ASTs:
- against `NULL` (every `eq`/`ne` with a null pointer constant operand: the
  `DYNALLOC1` results, `DYNFREE`'s and `nauty_freedyn`'s tests, `tcp != NULL`,
  `options->dispatch == NULL`, `canong_arg == NULL`, the callback tests);
- within one block: densenauty's `options->dispatch != &dispatch_graph`
  (naugraph.c:655, both `dispatch_graph`'s block), processnode's
  `fmptr == worktop` (nauty.c:983, 996, 1044, both the workspace's block),
  and every relational comparison (`es_ > setadd` and the like).

The other pointer equalities of the six units are schreier.c's, which the
run does not call (`doschreier` is 0).

**Each benign observation keeps every placement** (`placement_observe`):
a placement of the memory before is one after, and conversely. So the
placements a later `malloc` may be answered with are the same
(`noSqueeze_eq`, `noSqueeze_rel`).
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem

/-- **A benign comparison**: two pointers into one block, or a block pointer
and `NULL` (either way round), or two nulls. -/
inductive Benign : Ptr → Ptr → Prop
  | same {b o₁ o₂ s₁ s₂} : Benign (.blk b o₁ s₁) (.blk b o₂ s₂)
  | nullR {b o s} : Benign (.blk b o s) (.addr 0)
  | nullL {b o s} : Benign (.addr 0) (.blk b o s)
  | nulls : Benign (.addr 0) (.addr 0)

/-- A recorded outcome every consistent placement already meets changes no
consistency. -/
theorem consistent_observe_iff {m : Mem} {p q : Ptr} {r : Bool} {pl : BlockId → Nat}
    (hm : Consistent m pl → decide (locOf pl p.loc = locOf pl q.loc) = r) :
    Consistent (m.observe p q r) pl ↔ Consistent m pl := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun c hc => h3 c (List.mem_cons_of_mem _ hc)⟩
  · intro hc
    have hr := hm hc
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨h1, h2, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hr
    · exact h3 c hc

/-- A block of the memory is never placed at 0. -/
theorem pl_pos {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) {b : BlockId} (hb : m.isAlive b) :
    0 < pl b := by
  obtain ⟨blk, hblk, -⟩ := hb
  exact (hc.1 b blk hblk).2.1

/-- **What a benign comparison's outcome is**: offset equality within one
block, false against `NULL` for a live block, true for two nulls; and every
consistent placement meets it. -/
theorem benign_meets {m : Mem} {p q : Ptr} {r : Bool} (hb : Benign p q) (he : m.PtrEq p q r)
    {pl : BlockId → Nat} (hc : Consistent m pl) : decide (locOf pl p.loc = locOf pl q.loc) = r := by
  cases hb with
  | same =>
    cases he with
    | sameBlock _ => simp [locOf]; rfl
    | known _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn _ _ _ _ _)
    | unknownNe _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn _ _ _ _ _)
    | unknownMay _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn _ _ _ _ _)
  | @nullR b o s =>
    have hlhs : ∀ pl', Consistent m pl' → m.isAlive b →
        decide (locOf pl' (Ptr.blk b o s).loc = locOf pl' (Ptr.addr 0).loc) = false := by
      intro pl' hc' ha
      have := pl_pos hc' ha
      simp [locOf]; omega
    cases he with
    | known hp _ _ ha₁ ha₂ =>
      rw [hlhs pl hc hp]
      obtain ⟨blk, hblk, hal⟩ := hp
      simp only [ptrAddr, hblk, hal, ite_true] at ha₁
      simp only [ptrAddr] at ha₂
      obtain ⟨a, haddr, rfl⟩ := Option.map_eq_some_iff.1 ha₁
      have hpos := (hc.1 b blk hblk).2.1
      have hpa := (hc.1 b blk hblk).2.2.2 a haddr
      simp at ha₂; subst ha₂
      simp; omega
    | unknownNe hp _ _ _ _ => exact hlhs pl hc hp
    | unknownMay hp _ _ _ _ hw =>
      rw [hlhs pl hc hp]
      obtain ⟨pl', ⟨hc', -⟩, hd⟩ := hw
      rw [← hd, hlhs pl' hc' hp]
  | @nullL b o s =>
    have hlhs : ∀ pl', Consistent m pl' → m.isAlive b →
        decide (locOf pl' (Ptr.addr 0).loc = locOf pl' (Ptr.blk b o s).loc) = false := by
      intro pl' hc' ha
      have := pl_pos hc' ha
      simp [locOf]; omega
    cases he with
    | known _ hq _ ha₁ ha₂ =>
      rw [hlhs pl hc hq]
      obtain ⟨blk, hblk, hal⟩ := hq
      simp only [ptrAddr, hblk, hal, ite_true] at ha₂
      simp only [ptrAddr] at ha₁
      obtain ⟨a, haddr, rfl⟩ := Option.map_eq_some_iff.1 ha₂
      have hpos := (hc.1 b blk hblk).2.1
      have hpa := (hc.1 b blk hblk).2.2.2 a haddr
      simp at ha₁; subst ha₁
      simp; omega
    | unknownNe _ hq _ _ _ => exact hlhs pl hc hq
    | unknownMay _ hq _ _ _ hw =>
      rw [hlhs pl hc hq]
      obtain ⟨pl', ⟨hc', -⟩, hd⟩ := hw
      rw [← hd, hlhs pl' hc' hq]
  | nulls =>
    cases he with
    | known _ _ _ ha₁ ha₂ => simp [ptrAddr] at ha₁ ha₂; subst ha₁; subst ha₂; simp [locOf]
    | unknownNe _ _ _ hn _ => simp [ptrAddr] at hn
    | unknownMay _ _ _ hn _ _ => simp [ptrAddr] at hn

/-- **A benign observation keeps every consistent placement**, and adds none. -/
theorem consistent_observe {m : Mem} {p q : Ptr} {r : Bool} (hb : Benign p q) (he : m.PtrEq p q r)
    (pl : BlockId → Nat) : Consistent (m.observe p q r) pl ↔ Consistent m pl :=
  consistent_observe_iff fun hc => benign_meets hb he hc

/-- **And every placement**: the placements of the memory after a benign
equality are those before (`Placement`, bounded ones included: the blocks
are unchanged). -/
theorem placement_observe {m : Mem} {p q : Ptr} {r : Bool} (hb : Benign p q) (he : m.PtrEq p q r)
    (pl : BlockId → Nat) : Placement (m.observe p q r) pl ↔ Placement m pl := by
  unfold Placement
  have hB : ∀ pl', Bounded (m.observe p q r) pl' ↔ Bounded m pl' := fun _ => Iff.rfl
  simp only [consistent_observe hb he, hB]

/-- **The no-squeeze lemma, for equality** (`Red.ptrEq`): a benign pointer
equality's memory has exactly the placements of the memory before it. -/
theorem noSqueeze_eq {m : Mem} {p q : Ptr} {r : Bool} (hb : Benign (m.norm p) (m.norm q))
    (he : m.PtrEq (m.norm p) (m.norm q) r) :
    (m.observe (m.norm p) (m.norm q) r).blocks = m.blocks ∧
      ∀ pl, Placement (m.observe (m.norm p) (m.norm q) r) pl ↔ Placement m pl :=
  ⟨rfl, placement_observe hb he⟩

/-- **The no-squeeze lemma, for relational comparison** (`Red.ptrRel`): of
two block pointers, the memory is unchanged. -/
theorem noSqueeze_rel {m m' : Mem} {b₁ b₂ : BlockId} {o₁ o₂ o₁' o₂' : Nat} {s₁ s₂ : PtrSub} {bk : BlockId}
    (h : m.SameObj (.blk b₁ o₁ s₁) (.blk b₂ o₂ s₂) m' bk o₁' o₂') : m' = m := by
  cases h; rfl

end LvccNautyProofs.Top
