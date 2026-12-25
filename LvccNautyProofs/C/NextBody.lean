/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.NautyCanonIO.Program
import VerifiedCCLogic.Rules

/-!
# `nextelement`'s definition

The declaration of nauty's `nextelement` (nautil.c:110-145) in the frozen
AST of the unit `nautil` (`nextDecl`, `nextBody`), and its body as a term
(`nextBodyC`, `nextBody_body`, by evaluation), with abbreviations for its
repeated parts: the reads of locals (`rdL`), integer constants (`cst`),
`set1[i]` (`setAt`), `leftbit[i]` (`lbAt`) and `FIRSTBITNZ(setwd)`
(`fbE`). The term was generated from the AST's `repr` by a script; the
equation `nextBody_body` checks it.
-/

namespace LvccNautyProofs.C

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO

/-- `nextelement`'s declaration. -/
def nextDecl : FunctionDecl := (nautil.functions.toList.find? (·.symbol == "nextelement")).get!

/-- `nextelement`'s body. -/
def nextBody : FunctionBody := nextDecl.body.get!

/-- A position in `nautil.c`. -/
def spc (l c o : Nat) : SrcPos := { file := "cache/nauty/unpacked/nauty2_9_3/nautil.c", line := l, col := c, offset := o }
/-- A position in `nauty.h`. -/
def sph (l c o : Nat) : SrcPos := { file := "cache/nauty/unpacked/nauty2_9_3/nauty.h", line := l, col := c, offset := o }

/-- No qualifiers. -/
abbrev q0 : Quals := { const := false, volatile := false, restrict := false, align := 0, mayAlias := false }
/-- `const`. -/
abbrev qC : Quals := { const := true, volatile := false, restrict := false, align := 0, mayAlias := false }

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) q0 none
/-- `const int`. -/
abbrev tCI : QualType := .mk (.int .int) qC none
/-- `setword` (`unsigned long`). -/
abbrev tSW : QualType := .mk (.int .ulong) q0 (some "setword")
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) q0 none
/-- `const set` (`const unsigned long`). -/
abbrev tSETC : QualType := .mk (.int .ulong) qC (some "set")
/-- `set`, an rvalue. -/
abbrev tSETR : QualType := .mk (.int .ulong) q0 (some "set")
/-- `const set *`. -/
abbrev tPSET : QualType := .mk (.pointer tSETC) q0 none
/-- `const int *`. -/
abbrev tPCI : QualType := .mk (.pointer tCI) q0 none
/-- `const int [256]`, `leftbit`'s type. -/
abbrev tLBT : QualType := .mk (.array tCI (.fixed 256)) q0 none

/-- The rvalue of the local `x` of type `t`. -/
abbrev rdL (x : String) (t : QualType) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂

/-- An integer constant. -/
abbrev cst (v : Int) (t : QualType) (l : SrcPos) : Expr := .mk (.intConst v) t .rvalue l

/-- `leftbit[i]`, read. -/
abbrev lbAt (i : Expr) (p₁ p₂ p₃ p₄ p₅ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global "leftbit" none)) tLBT
    .lvalue p₁) false false []) tPCI .rvalue p₂) i 4 false) tPCI .rvalue p₃) true) tCI .lvalue p₄) false false [])
    tI .rvalue p₅

/-- `set1[i]`, read. -/
abbrev setAt (i : Expr) (a b p₃ p₄ p₅ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rdL "set1" tPSET a b) i 8 false) tPSET .rvalue p₃) true) tSETC
    .lvalue p₄) false false []) tSETR .rvalue p₅

/-- `FIRSTBITNZ(setwd)` (nauty.h:608-615), its positions `l`. -/
abbrev fbE (l : List SrcPos) : Expr :=
  (Expr.mk (ExprNode.cond (Expr.mk (ExprNode.arith (ArithOp.bitAnd) (ArithKind.unsigned 64) (rdL "setwd" tSW
    l[0]! l[1]!) (cst 18446744069414584320 tUL l[2]!) false) tUL (ValueCat.rvalue) l[3]!) (Expr.mk
    (ExprNode.cond (Expr.mk (ExprNode.arith (ArithOp.bitAnd) (ArithKind.unsigned 64) (rdL "setwd" tSW l[4]!
    l[5]!) (cst 18446462598732840960 tUL l[6]!) false) tUL (ValueCat.rvalue) l[7]!) (Expr.mk (ExprNode.cond
    (Expr.mk (ExprNode.arith (ArithOp.bitAnd) (ArithKind.unsigned 64) (rdL "setwd" tSW l[8]! l[9]!) (cst
    18374686479671623680 tUL l[10]!) false) tUL (ValueCat.rvalue) l[11]!) (Expr.mk (ExprNode.arith
    (ArithOp.add) (ArithKind.signed 32) (cst 0 tI l[12]!) (lbAt (Expr.mk (ExprNode.arith (ArithOp.bitAnd)
    (ArithKind.unsigned 64) (Expr.mk (ExprNode.arith (ArithOp.shr) (ArithKind.unsigned 64) (rdL "setwd" tSW
    l[15]! l[16]!) (cst 56 tI l[17]!) false) tSW (ValueCat.rvalue) l[18]!) (cst 255 tUL l[19]!) false) tUL
    (ValueCat.rvalue) l[20]!) l[13]! l[14]! l[21]! l[22]! l[23]!) false) tI (ValueCat.rvalue) l[24]!)
    (Expr.mk (ExprNode.arith (ArithOp.add) (ArithKind.signed 32) (cst 8 tI l[25]!) (lbAt (Expr.mk
    (ExprNode.arith (ArithOp.shr) (ArithKind.unsigned 64) (rdL "setwd" tSW l[28]! l[29]!) (cst 48 tI l[30]!)
    false) tSW (ValueCat.rvalue) l[31]!) l[26]! l[27]! l[32]! l[33]! l[34]!) false) tI (ValueCat.rvalue)
    l[35]!)) tI (ValueCat.rvalue) l[36]!) (Expr.mk (ExprNode.cond (Expr.mk (ExprNode.arith (ArithOp.bitAnd)
    (ArithKind.unsigned 64) (rdL "setwd" tSW l[37]! l[38]!) (cst 280375465082880 tUL l[39]!) false) tUL
    (ValueCat.rvalue) l[40]!) (Expr.mk (ExprNode.arith (ArithOp.add) (ArithKind.signed 32) (cst 16 tI l[41]!)
    (lbAt (Expr.mk (ExprNode.arith (ArithOp.shr) (ArithKind.unsigned 64) (rdL "setwd" tSW l[44]! l[45]!) (cst
    40 tI l[46]!) false) tSW (ValueCat.rvalue) l[47]!) l[42]! l[43]! l[48]! l[49]! l[50]!) false) tI
    (ValueCat.rvalue) l[51]!) (Expr.mk (ExprNode.arith (ArithOp.add) (ArithKind.signed 32) (cst 24 tI l[52]!)
    (lbAt (Expr.mk (ExprNode.arith (ArithOp.shr) (ArithKind.unsigned 64) (rdL "setwd" tSW l[55]! l[56]!) (cst
    32 tI l[57]!) false) tSW (ValueCat.rvalue) l[58]!) l[53]! l[54]! l[59]! l[60]! l[61]!) false) tI
    (ValueCat.rvalue) l[62]!)) tI (ValueCat.rvalue) l[63]!)) tI (ValueCat.rvalue) l[64]!) (Expr.mk
    (ExprNode.cond (Expr.mk (ExprNode.arith (ArithOp.bitAnd) (ArithKind.unsigned 64) (rdL "setwd" tSW l[65]!
    l[66]!) (cst 4294901760 tUL l[67]!) false) tUL (ValueCat.rvalue) l[68]!) (Expr.mk (ExprNode.cond (Expr.mk
    (ExprNode.arith (ArithOp.bitAnd) (ArithKind.unsigned 64) (rdL "setwd" tSW l[69]! l[70]!) (cst 4278190080
    tUL l[71]!) false) tUL (ValueCat.rvalue) l[72]!) (Expr.mk (ExprNode.arith (ArithOp.add) (ArithKind.signed
    32) (cst 32 tI l[73]!) (lbAt (Expr.mk (ExprNode.arith (ArithOp.shr) (ArithKind.unsigned 64) (rdL "setwd"
    tSW l[76]! l[77]!) (cst 24 tI l[78]!) false) tSW (ValueCat.rvalue) l[79]!) l[74]! l[75]! l[80]! l[81]!
    l[82]!) false) tI (ValueCat.rvalue) l[83]!) (Expr.mk (ExprNode.arith (ArithOp.add) (ArithKind.signed 32)
    (cst 40 tI l[84]!) (lbAt (Expr.mk (ExprNode.arith (ArithOp.shr) (ArithKind.unsigned 64) (rdL "setwd" tSW
    l[87]! l[88]!) (cst 16 tI l[89]!) false) tSW (ValueCat.rvalue) l[90]!) l[85]! l[86]! l[91]! l[92]!
    l[93]!) false) tI (ValueCat.rvalue) l[94]!)) tI (ValueCat.rvalue) l[95]!) (Expr.mk (ExprNode.cond
    (Expr.mk (ExprNode.arith (ArithOp.bitAnd) (ArithKind.unsigned 64) (rdL "setwd" tSW l[96]! l[97]!) (cst
    65280 tUL l[98]!) false) tUL (ValueCat.rvalue) l[99]!) (Expr.mk (ExprNode.arith (ArithOp.add)
    (ArithKind.signed 32) (cst 48 tI l[100]!) (lbAt (Expr.mk (ExprNode.arith (ArithOp.shr)
    (ArithKind.unsigned 64) (rdL "setwd" tSW l[103]! l[104]!) (cst 8 tI l[105]!) false) tSW (ValueCat.rvalue)
    l[106]!) l[101]! l[102]! l[107]! l[108]! l[109]!) false) tI (ValueCat.rvalue) l[110]!) (Expr.mk
    (ExprNode.arith (ArithOp.add) (ArithKind.signed 32) (cst 56 tI l[111]!) (lbAt (rdL "setwd" tSW l[114]!
    l[115]!) l[112]! l[113]! l[116]! l[117]! l[118]!) false) tI (ValueCat.rvalue) l[119]!)) tI
    (ValueCat.rvalue) l[120]!)) tI (ValueCat.rvalue) l[121]!)) tI (ValueCat.rvalue) l[122]!)

/-- `if (pos < 0) setwd = set1[0]; else setwd = set1[0] & BITMASK(pos);` (nautil.c:118-119). -/
def stM1Pos : Stmt :=
  (Stmt.ite (Expr.mk (ExprNode.cmp (CmpOp.lt) (CmpKind.signed 32) (rdL "pos" tI (spc 118 13 221) (spc 118
    13 221)) (cst 0 tI (spc 118 19 227)) false) tI (ValueCat.rvalue) (spc 118 17 225)) (Stmt.expr (Expr.mk
    (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "setwd")) tSW (ValueCat.lvalue) (spc 118 22 230))
    (setAt (cst 0 tI (spc 118 35 243)) (spc 118 30 238) (spc 118 30 238) (spc 118 34 242) (spc 118 34 242)
    (spc 118 34 242))) tUL (ValueCat.rvalue) (spc 118 28 236))) (Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk
    (ExprNode.var (VarRef.local "setwd")) tSW (ValueCat.lvalue) (spc 119 22 268)) (Expr.mk (ExprNode.arith
    (ArithOp.bitAnd) (ArithKind.unsigned 64) (setAt (cst 0 tI (spc 119 35 281)) (spc 119 30 276) (spc 119 30
    276) (spc 119 34 280) (spc 119 34 280) (spc 119 34 280)) (Expr.mk (ExprNode.arith (ArithOp.shr)
    (ArithKind.unsigned 64) (cst 9223372036854775807 tUL (spc 119 41 287)) (rdL "pos" tI (spc 119 66 312)
    (spc 119 66 312)) false) tUL (ValueCat.rvalue) (spc 119 62 308)) false) tUL (ValueCat.rvalue) (spc 119 38
    284))) tUL (ValueCat.rvalue) (spc 119 28 274))))

/-- `if (setwd == 0) return -1; else return FIRSTBITNZ(setwd);` (nautil.c:121-122). -/
def stM1Ret : Stmt :=
  (Stmt.ite (Expr.mk (ExprNode.cmp (CmpOp.eq)
    (CmpKind.unsigned 64) (rdL "setwd" tSW (spc 121 13 331) (spc 121 13 331)) (Expr.mk (ExprNode.conv
    (ConvKind.usualArith) (cst 0 tI (spc 121 22 340)) false false []) tUL (ValueCat.rvalue) (spc 121 22 340))
    false) tI (ValueCat.rvalue) (spc 121 19 337)) (Stmt.ret (some (Expr.mk (ExprNode.unary (UnaryArith.neg)
    (ArithKind.signed 32) (cst 1 tI (spc 121 33 351))) tI (ValueCat.rvalue) (spc 121 32 350)))) (Stmt.ret
    (some (fbE [(spc 122 34 387), (spc 122 34 387), (spc 122 43 396), (spc 122 41 394), (spc 122 67 420),
    (spc 122 67 420), (spc 122 76 429), (spc 122 74 427), (spc 122 100 453), (spc 122 100 453), (spc 122 109
    462), (spc 122 107 460), (spc 122 132 485), (spc 122 134 487), (spc 122 134 487), (spc 122 144 497), (spc
    122 144 497), (spc 122 152 505), (spc 122 150 503), (spc 122 158 511), (spc 122 156 509), (spc 122 141
    494), (spc 122 141 494), (spc 122 141 494), (spc 122 133 486), (spc 122 168 521), (spc 122 170 523), (spc
    122 170 523), (spc 122 179 532), (spc 122 179 532), (spc 122 187 540), (spc 122 185 538), (spc 122 177
    530), (spc 122 177 530), (spc 122 177 530), (spc 122 169 522), (spc 122 130 483), (spc 122 194 547), (spc
    122 194 547), (spc 122 203 556), (spc 122 201 554), (spc 122 222 575), (spc 122 225 578), (spc 122 225
    578), (spc 122 234 587), (spc 122 234 587), (spc 122 242 595), (spc 122 240 593), (spc 122 232 585), (spc
    122 232 585), (spc 122 232 585), (spc 122 224 577), (spc 122 248 601), (spc 122 251 604), (spc 122 251
    604), (spc 122 260 613), (spc 122 260 613), (spc 122 268 621), (spc 122 266 619), (spc 122 258 611), (spc
    122 258 611), (spc 122 258 611), (spc 122 250 603), (spc 122 220 573), (spc 122 97 450), (spc 122 275
    628), (spc 122 275 628), (spc 122 284 637), (spc 122 282 635), (spc 122 300 653), (spc 122 300 653), (spc
    122 309 662), (spc 122 307 660), (spc 122 324 677), (spc 122 327 680), (spc 122 327 680), (spc 122 336
    689), (spc 122 336 689), (spc 122 344 697), (spc 122 342 695), (spc 122 334 687), (spc 122 334 687), (spc
    122 334 687), (spc 122 326 679), (spc 122 350 703), (spc 122 353 706), (spc 122 353 706), (spc 122 362
    715), (spc 122 362 715), (spc 122 370 723), (spc 122 368 721), (spc 122 360 713), (spc 122 360 713), (spc
    122 360 713), (spc 122 352 705), (spc 122 322 675), (spc 122 377 730), (spc 122 377 730), (spc 122 386
    739), (spc 122 384 737), (spc 122 397 750), (spc 122 400 753), (spc 122 400 753), (spc 122 409 762), (spc
    122 409 762), (spc 122 417 770), (spc 122 415 768), (spc 122 407 760), (spc 122 407 760), (spc 122 407
    760), (spc 122 399 752), (spc 122 422 775), (spc 122 425 778), (spc 122 425 778), (spc 122 433 786), (spc
    122 433 786), (spc 122 432 785), (spc 122 432 785), (spc 122 432 785), (spc 122 424 777), (spc 122 395
    748), (spc 122 297 650), (spc 122 64 417)]))))

/-- `if (m == 1) { ... }` (nautil.c:116-123). -/
def stM1 : Stmt :=
  (Stmt.ite (Expr.mk (ExprNode.cmp (CmpOp.eq) (CmpKind.signed 32) (rdL "m" tI (spc 116 9 195) (spc 116 9
    195)) (cst 1 tI (spc 116 14 200)) false) tI (ValueCat.rvalue) (spc 116 11 197)) (Stmt.block #[]
    #[stM1Pos, stM1Ret]) (Stmt.null))

/-- The start of the scan (nautil.c:125-134). -/
def stStart : Stmt :=
  (Stmt.ite (Expr.mk (ExprNode.cmp (CmpOp.lt) (CmpKind.signed 32) (rdL "pos" tI (spc 125 9 809) (spc 125 9
    809)) (cst 0 tI (spc 125 15 815)) false) tI (ValueCat.rvalue) (spc 125 13 813)) (Stmt.block #[]
    #[(Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "w")) tI (ValueCat.lvalue)
    (spc 127 9 832)) (cst 0 tI (spc 127 13 836))) tI (ValueCat.rvalue) (spc 127 11 834))), (Stmt.expr
    (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "setwd")) tSW (ValueCat.lvalue) (spc 128 9
    847)) (setAt (cst 0 tI (spc 128 22 860)) (spc 128 17 855) (spc 128 17 855) (spc 128 21 859) (spc 128 21
    859) (spc 128 21 859))) tUL (ValueCat.rvalue) (spc 128 15 853)))]) (Stmt.block #[] #[(Stmt.expr (Expr.mk
    (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "w")) tI (ValueCat.lvalue) (spc 132 9 893))
    (Expr.mk (ExprNode.arith (ArithOp.shr) (ArithKind.signed 32) (rdL "pos" tI (spc 132 15 899) (spc 132 15
    899)) (cst 6 tI (spc 132 21 905)) false) tI (ValueCat.rvalue) (spc 132 19 903))) tI (ValueCat.rvalue)
    (spc 132 11 895))), (Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "setwd"))
    tSW (ValueCat.lvalue) (spc 133 9 917)) (Expr.mk (ExprNode.arith (ArithOp.bitAnd) (ArithKind.unsigned 64)
    (setAt (rdL "w" tI (spc 133 22 930) (spc 133 22 930)) (spc 133 17 925) (spc 133 17 925) (spc 133 21 929)
    (spc 133 21 929) (spc 133 21 929)) (Expr.mk (ExprNode.arith (ArithOp.shr) (ArithKind.unsigned 64) (cst
    9223372036854775807 tUL (spc 133 28 936)) (Expr.mk (ExprNode.arith (ArithOp.bitAnd) (ArithKind.signed 32)
    (rdL "pos" tI (spc 133 55 963) (spc 133 55 963)) (cst 63 tI (spc 133 60 968)) false) tI (ValueCat.rvalue)
    (spc 133 59 967)) false) tUL (ValueCat.rvalue) (spc 133 49 957)) false) tUL (ValueCat.rvalue) (spc 133 25
    933))) tUL (ValueCat.rvalue) (spc 133 15 923)))]))

/-- `if (setwd != 0) return TIMESWORDSIZE(w) + FIRSTBITNZ(setwd);` (nautil.c:138). -/
def stFound : Stmt :=
  (Stmt.ite (Expr.mk (ExprNode.cmp (CmpOp.ne) (CmpKind.unsigned 64) (rdL "setwd" tSW (spc 138 13 1014) (spc
    138 13 1014)) (Expr.mk (ExprNode.conv (ConvKind.usualArith) (cst 0 tI (spc 138 22 1023)) false false [])
    tUL (ValueCat.rvalue) (spc 138 22 1023)) false) tI (ValueCat.rvalue) (spc 138 19 1020)) (Stmt.ret (some
    (Expr.mk (ExprNode.arith (ArithOp.add) (ArithKind.signed 32) (Expr.mk (ExprNode.arith (ArithOp.shl)
    (ArithKind.signed 32) (rdL "w" tI (spc 138 34 1035) (spc 138 34 1035)) (cst 6 tI (spc 138 38 1039))
    false) tI (ValueCat.rvalue) (spc 138 36 1037)) (fbE [(spc 138 54 1055), (spc 138 54 1055), (spc 138 63
    1064), (spc 138 61 1062), (spc 138 87 1088), (spc 138 87 1088), (spc 138 96 1097), (spc 138 94 1095),
    (spc 138 120 1121), (spc 138 120 1121), (spc 138 129 1130), (spc 138 127 1128), (spc 138 152 1153), (spc
    138 154 1155), (spc 138 154 1155), (spc 138 164 1165), (spc 138 164 1165), (spc 138 172 1173), (spc 138
    170 1171), (spc 138 178 1179), (spc 138 176 1177), (spc 138 161 1162), (spc 138 161 1162), (spc 138 161
    1162), (spc 138 153 1154), (spc 138 188 1189), (spc 138 190 1191), (spc 138 190 1191), (spc 138 199
    1200), (spc 138 199 1200), (spc 138 207 1208), (spc 138 205 1206), (spc 138 197 1198), (spc 138 197
    1198), (spc 138 197 1198), (spc 138 189 1190), (spc 138 150 1151), (spc 138 214 1215), (spc 138 214
    1215), (spc 138 223 1224), (spc 138 221 1222), (spc 138 242 1243), (spc 138 245 1246), (spc 138 245
    1246), (spc 138 254 1255), (spc 138 254 1255), (spc 138 262 1263), (spc 138 260 1261), (spc 138 252
    1253), (spc 138 252 1253), (spc 138 252 1253), (spc 138 244 1245), (spc 138 268 1269), (spc 138 271
    1272), (spc 138 271 1272), (spc 138 280 1281), (spc 138 280 1281), (spc 138 288 1289), (spc 138 286
    1287), (spc 138 278 1279), (spc 138 278 1279), (spc 138 278 1279), (spc 138 270 1271), (spc 138 240
    1241), (spc 138 117 1118), (spc 138 295 1296), (spc 138 295 1296), (spc 138 304 1305), (spc 138 302
    1303), (spc 138 320 1321), (spc 138 320 1321), (spc 138 329 1330), (spc 138 327 1328), (spc 138 344
    1345), (spc 138 347 1348), (spc 138 347 1348), (spc 138 356 1357), (spc 138 356 1357), (spc 138 364
    1365), (spc 138 362 1363), (spc 138 354 1355), (spc 138 354 1355), (spc 138 354 1355), (spc 138 346
    1347), (spc 138 370 1371), (spc 138 373 1374), (spc 138 373 1374), (spc 138 382 1383), (spc 138 382
    1383), (spc 138 390 1391), (spc 138 388 1389), (spc 138 380 1381), (spc 138 380 1381), (spc 138 380
    1381), (spc 138 372 1373), (spc 138 342 1343), (spc 138 397 1398), (spc 138 397 1398), (spc 138 406
    1407), (spc 138 404 1405), (spc 138 417 1418), (spc 138 420 1421), (spc 138 420 1421), (spc 138 429
    1430), (spc 138 429 1430), (spc 138 437 1438), (spc 138 435 1436), (spc 138 427 1428), (spc 138 427
    1428), (spc 138 427 1428), (spc 138 419 1420), (spc 138 442 1443), (spc 138 445 1446), (spc 138 445
    1446), (spc 138 453 1454), (spc 138 453 1454), (spc 138 452 1453), (spc 138 452 1453), (spc 138 452
    1453), (spc 138 444 1445), (spc 138 415 1416), (spc 138 317 1318), (spc 138 84 1085)]) false) tI
    (ValueCat.rvalue) (spc 138 50 1051)))) (Stmt.null))

/-- `if (++w == m) return -1;` (nautil.c:139). -/
def stInc : Stmt :=
  (Stmt.ite (Expr.mk (ExprNode.cmp (CmpOp.eq) (CmpKind.signed 32) (Expr.mk (ExprNode.incDec true true
    (Expr.mk (ExprNode.var (VarRef.local "w")) tI (ValueCat.lvalue) (spc 139 15 1477)) (ArithKind.signed 32)
    tI false) tI (ValueCat.rvalue) (spc 139 13 1475)) (rdL "m" tI (spc 139 20 1482) (spc 139 20 1482)) false)
    tI (ValueCat.rvalue) (spc 139 17 1479)) (Stmt.ret (some (Expr.mk (ExprNode.unary (UnaryArith.neg)
    (ArithKind.signed 32) (cst 1 tI (spc 139 31 1493))) tI (ValueCat.rvalue) (spc 139 30 1492))))
    (Stmt.null))

/-- `setwd = set1[w];` (nautil.c:140). -/
def stNext : Stmt :=
  (Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "setwd")) tSW (ValueCat.lvalue)
    (spc 140 9 1504)) (setAt (rdL "w" tI (spc 140 22 1517) (spc 140 22 1517)) (spc 140 17 1512) (spc 140 17
    1512) (spc 140 21 1516) (spc 140 21 1516) (spc 140 21 1516))) tUL (ValueCat.rvalue) (spc 140 15 1510)))

/-- The scan loop, `for (;;) { ... }` (nautil.c:136-141). -/
def stLoop : Stmt := .for none none (.block #[] #[stFound, stInc, stNext]) .none

/-- `nextelement`'s body (nautil.c:110-145), as the frontend gives it. -/
def nextBodyC : Stmt := .block #["setwd", "w"] #[.init "setwd" #[], .init "w" #[], stM1, stStart, stLoop]

/-- **`nextelement`'s body**, by evaluation. -/
theorem nextBody_body : nextBody.body = nextBodyC := by rfl

end LvccNautyProofs.C
