/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.VCG.CallLibc

/-!
# `main`'s tail, canonio.c:81-93 (WP5, T1-T4)

After `densenauty` returns, `main` tests `stats.errstatus` (canonio.c:81),
writes `lab`'s `4 * n` bytes and `h`'s `8 * n * m` bytes with `putbyte`
(canonio.c:82-87), frees its five `malloc`'d arrays (canonio.c:88-92) and
returns 0 (canonio.c:93).

`PutbyteSpec` is `putbyte`'s specification (canonio.c:34-37): one call of
`putchar` with `b & 0xff`, whose two events are appended to the trace, and
the result 1 unless `putchar` returned `EOF`. `main`'s output loops use it at
each `if (!putbyte(…)) return 1;`. It is an internal premise of the tail (coordinator,
27 Dec) until T1 discharges it with the libc statement rule for
`return putchar(a) != -1;` (`reach_vcg_retPutcharCmp`, VCG LibcStmt). It must
be discharged before anything reaches the final canon theorem, and it is never
a hypothesis of a `Spec/` or `*/Theorem.lean` statement.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LvccNautyProofs.Spec

variable (L : Linked) (E : EnvSpec) (I W : State × List Event → Prop)

/-- The byte `putbyte(b)` passes to `putchar`: `(int)(b & 0xff)`. -/
abbrev putArg (b : Nat) : BitVec 32 := BitVec.ofNat 32 (b % 256)

/-- **`putbyte(b)`** (canonio.c:34-37), where the units read `stdout` at `so`
(`Libc.putcharS so`): for an `unsigned long` argument `b`, the trace gains one
`putchar` call with `b & 0xff` and its return `rv` (`PutcharSRes`), the result
is 0 if `rv` is `EOF` and 1 otherwise, and no block of the caller changes. -/
def PutbyteSpec (so : Nat) : Prop :=
  OpenSpec L E I W uCanonio (fd uCanonio "putbyte") (fb uCanonio "putbyte")
    (fun _ args _ => ∃ b : Nat, b < 2 ^ 64 ∧ args = [.int b])
    (fun log args m r log' M => ∃ b : Nat, args = [.int b] ∧ ∃ sp rv ops,
      log' = log ++ [.extCall "putchar" [.mk 32 (putArg b)] sp, .extRet (some (.mk 32 rv)) ops] ∧
      VCG.PutcharSRes so (putArg b) rv ops ∧ r = .int (if rv.toInt = -1 then 0 else 1) ∧ ChangesOnly m M [])

/-- A call that changes nothing: the memory itself is a call's frame. -/
theorem changesOnly_self {m : Mem} (hf : Mem.Fresh m) : ChangesOnly m m [] := by
  refine ⟨[], ⟨Nat.le_refl _, fun _ _ _ => rfl, (fun _ h => nomatch h), ?_, ?_, hf, Nat.le_refl _, Nat.le_refl _,
    fun _ _ h => h, rfl, ?_⟩⟩
  · intro b blk hb h; rw [hf b hb] at h; cases h
  · intro b blk hb h; rw [hf b hb] at h; cases h
  · simp only [callRest]

/-- **`PutbyteSpec`'s conditions are satisfiable** (nonvacuity witness): its
precondition holds of `putbyte(65)`, and its postcondition of the successful
call that writes `'A'` and returns 1, at any memory. -/
theorem putbyteSpec_sat (so : Nat) (log : List Event) {m : Mem} (hf : Mem.Fresh m) :
    (∃ b : Nat, b < 2 ^ 64 ∧ ([.int 65] : List Val) = [.int b]) ∧
    ∃ b : Nat, ([.int 65] : List Val) = [.int b] ∧ ∃ sp rv ops,
      log ++ [.extCall "putchar" [.mk 32 65] 0, .extRet (some (.mk 32 65)) [.output 1 65]] =
        log ++ [.extCall "putchar" [.mk 32 (putArg b)] sp, .extRet (some (.mk 32 rv)) ops] ∧
      VCG.PutcharSRes so (putArg b) rv ops ∧ (Val.int 1 : Val) = .int (if rv.toInt = -1 then 0 else 1) ∧
      ChangesOnly m m [] :=
  ⟨⟨65, by decide, rfl⟩, 65, rfl, 0, 65, [.output 1 65], rfl,
    ⟨fun op h => by simp at h; exact .inl ⟨65, h⟩, .inl ⟨by decide, by decide⟩⟩, by decide,
    changesOnly_self hf⟩

/-- info: 'LvccNautyProofs.Top.putbyteSpec_sat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms putbyteSpec_sat

end LvccNautyProofs.Top
