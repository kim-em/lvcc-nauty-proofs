/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Template

/-!
# canonio's internal calls are made on internal stacks (v16)

`OpenSpec` asks `Internal stk` of its call (v16, as lvcc's VCG does). canonio's
`main` is entered by the environment from the waiting state with no frame
pending (`.wait []`, `TrackerTheorems/Top/Full.lean`; `Step.callIn` runs the
body on `recordEv [] _ = []`), so its own stack is `[]`. Each internal call it
makes, `densenauty` at canonio.c:80 among them, pushes one `.internal` frame:
the callee's stack is `[.internal e c k a]`, which is `Internal`. A call made
from a callee on an `Internal` stack again pushes an `.internal` frame, so the
stacks of every nested call (`nauty`, the search, the nautil and naugraph
functions) are `Internal` too.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG

/-- `main` runs on the empty stack: the environment's `callIn` from `.wait []`. -/
theorem main_stack (ev : Event) : recordEv [] ev = [] := rfl

/-- **The stack of a call from `main`** (`densenauty`, canonio.c:80) is internal. -/
theorem internal_call_from_main (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) :
    Internal [.internal e c k a] := trivial

/-- **A nested internal call** keeps the stack internal. -/
theorem internal_cons {stk : List Frame} (h : Internal stk) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) :
    Internal (.internal e c k a :: stk) := h

end LvccNautyProofs.Top
