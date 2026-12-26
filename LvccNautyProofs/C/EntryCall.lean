/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.VCG.AmbCall

/-!
# WP4: the caller's start facts for the `.amb` simulation at a leaf's entry (untrusted)

`entry_simR_of_call` (lvcc sim-amb 1d23cf8e, TrackerTheorems/VCG/AmbCall.lean:40)
relates a leaf's entry state to its view from a caller's facts. ALL.txt row
entry-call-1 is its `hT`, `hu`, `hb`, `ha` (and `hleaf`, row entry-call-2,
`leaves_ok_io`) at the state an `OSpec` starts the leaf in (`entryState`);
the template is longprune, the call at nauty.c:848.
-/

namespace LvccNautyProofs.C.EntryCall

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG
  LeanCFrontend LeanCFrontend.Ast LvccNautyProofs.Spec

/-- Binding parameters keeps the activation's unit and body. -/
theorem bindFrom_unit_body (a : Act) : ∀ (xs : List String) (b : BlockId),
    (bindFrom a xs b).unit = a.unit ∧ (bindFrom a xs b).body = a.body
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, b => by
    simp only [bindFrom]
    exact bindFrom_unit_body (a.bind x b) xs (b + 1)

/-- The activation an `OSpec` of unit `u`'s `f` starts. -/
abbrev entryAct (u : Nat) (f : String) (m : Mem) : Act :=
  bindFrom (Act.start u (fd u f) (fb u f)) (VCG.paramNames (fb u f)) m.next

theorem entryState_eq {L : Linked} (u : Nat) (f : String) (m : Mem) (args : List Val) (stk : List Frame) :
    VCG.entryState L u (fd u f) (fb u f) m args stk =
      State.stmt (fb u f).body (.endBlock (List.range' m.next (fb u f).params.size) .stop) (entryAct u f m) stk
        (pushArgs (L.declTy u) m (fb u f).params.toList args) := rfl

/-- `longprune`'s body is the one `defBody?` finds. -/
theorem defBody_longprune :
    defBody? TrackerTheorems.NautyCanonIO.nautil "longprune" = some (fb uNautil "longprune") := by
  rfl

/-- **entry-call-1 at longprune** (nauty.c:848): `entry_simR_of_call`'s
`hT`, `hu`, `hb`, `ha`, and `hleaf` (entry-call-2), at the activation
longprune's `OSpec` starts. -/
theorem entry_call1_longprune {L : Linked} (S : NautyLink L) (m : Mem) :
    L.target = Target.x86_64_linux ∧
      L.units[(entryAct uNautil "longprune" m).unit]? = some TrackerTheorems.NautyCanonIO.nautil ∧
      defBody? TrackerTheorems.NautyCanonIO.nautil "longprune" = some (fb uNautil "longprune") ∧
      (entryAct uNautil "longprune" m).body = fb uNautil "longprune" ∧
      LeafOK TrackerTheorems.NautyCanonIO.nautil "longprune" = true := by
  obtain ⟨hu, hb⟩ := bindFrom_unit_body (Act.start uNautil (fd uNautil "longprune") (fb uNautil "longprune"))
    (VCG.paramNames (fb uNautil "longprune")) m.next
  refine ⟨S.target, ?_, defBody_longprune, hb, leaves_ok_io.2.2.2.2.2.2.1⟩
  rw [hu]
  exact S.units uNautil _ rfl


/-! ## entry-call-6: `hcells` from the caller's argument cells -/

/-- The entry memory keeps the ambiguity classes and choices. -/
theorem pushArgs_amb (dt : QualType → DeclTy) (m : Mem) (ps : List Param) (vs : List Val) :
    (pushArgs dt m ps vs).ambRep = m.ambRep ∧ (pushArgs dt m ps vs).ambChoice = m.ambChoice :=
  have e := stepRest_pushArgs dt m ps vs
  ⟨by have := congrArg (fun M : Mem => M.ambRep) e; exact this,
    by have := congrArg (fun M : Mem => M.ambChoice) e; exact this⟩

/-- `UpperOK` of blocks below the caller's `next` carries to the entry memory. -/
theorem upperOK_pushArgs {T : Target} {ps : List Param} {vs : List Val} {dt : QualType → DeclTy}
    (h : ArgsFit T ps vs) {m : Mem} {b₁ b₂ : BlockId} (h₁ : b₁ < m.next) (h₂ : b₂ < m.next)
    (hu : UpperOK m b₁ b₂) : UpperOK (pushArgs dt m ps vs) b₁ b₂ := by
  intro blk₁ blk₂ e₁ e₂
  rw [pushArgs_blocks_lt h h₁] at e₁
  rw [pushArgs_blocks_lt h h₂] at e₂
  exact hu blk₁ blk₂ e₁ e₂

/-- **entry-call-6, `hcells`** (caller side): each class `i` the view
commits is an argument's, `vs[k] = .ptr (.amb b₁ b₂ j sb)` with `j` in
`i`'s class, not committed to its lower block, and `UpperOK` of its blocks
in the caller's memory, both below `next`. Then parameter `k`'s slot
(`m.next + k`, `pushArgs_ptr`) holds it whole in the entry memory, as
`entry_simR_of_call` asks. -/
theorem entry_call6 {T : Target} {ps : List Param} {vs : List Val} {dt : QualType → DeclTy}
    (h : ArgsFit T ps vs) (hdv : DtVolFree dt) (hdt : DtConstFree dt) (m : Mem) (Kc : List Nat)
    (hK : ∀ i ∈ Kc, ∃ k, ∃ hk : k < vs.length, ∃ b₁ b₂ j sb, vs[k] = .ptr (.amb b₁ b₂ j sb) ∧
      m.ambRep j = m.ambRep i ∧ m.choiceOf j ≠ some false ∧ b₁ < m.next ∧ b₂ < m.next ∧ UpperOK m b₁ b₂) :
    ∀ i ∈ Kc, ∃ b off al b₁ b₂ j sb, ptrCellAt (pushArgs dt m ps vs) b off al = some (.amb b₁ b₂ j sb) ∧
      (pushArgs dt m ps vs).ambRep j = (pushArgs dt m ps vs).ambRep i ∧
      (pushArgs dt m ps vs).choiceOf j ≠ some false ∧ UpperOK (pushArgs dt m ps vs) b₁ b₂ := by
  intro i hi
  obtain ⟨k, hk, b₁, b₂, j, sb, hv, hr, hch, h₁, h₂, hu⟩ := hK i hi
  obtain ⟨er, ec⟩ := pushArgs_amb dt m ps vs
  refine ⟨m.next + k, 0, 8, b₁, b₂, j, sb, (pushArgs_ptr_of h hdv hdt m k hk hv).1, ?_, ?_,
    upperOK_pushArgs h h₁ h₂ hu⟩
  · rw [er]; exact hr
  · simpa only [Mem.choiceOf, er, ec] using hch

/-- info: 'LvccNautyProofs.C.EntryCall.entry_call1_longprune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_call1_longprune

/-- info: 'LvccNautyProofs.C.EntryCall.entry_call6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_call6


end LvccNautyProofs.C.EntryCall
