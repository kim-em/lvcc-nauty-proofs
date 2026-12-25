# lvcc-nauty-proofs

A proof, in Lean 4, that nauty's canonical labelling, compiled as C by
[lean-verified-c-compiler](https://github.com/kim-em/lean-verified-c-compiler)
(lvcc), is correct for graphs of any size up to `nMax` (2^23 vertices),
including graphs of more than 64 vertices (multi-word sets).

## The theorem

The target is lvcc's `TrackerTheorems.NautyCanonIO.CanonStatement`
(`TrackerTheorems/NautyCanonIO/Canon.lean` in lvcc). It asks for a canonical
form `canon` and a labelling `labOf` with:

- `canon n G = canon n H ↔ Iso G H`;
- `canon n G = G.relabel (labOf n G)`;
- for every graph `G` of 1 to `nMax` vertices, the C program (nauty 2.9.3's
  `nauty.c`, `nautil.c`, `naugraph.c` and `schreier.c`, lvcc's stub in place
  of `naurng.c`, and lvcc's driver `canonio.c`, whose `main` reads a graph,
  calls `densenauty` and writes the canonical labelling and graph), run under
  lvcc's C semantics on `G`'s input, writes exactly
  `outOf (labOf n G) (canon n G)`.

The witnesses are [HexGraphIso](https://github.com/leanprover/hex-graph-iso)'s
canonical form and label, so the first two conjuncts come from HexGraphIso
(`LvccNautyProofs/Math`, `LvccNautyProofs/Reduce.lean`). The third, the C
conjunct (`LvccNautyProofs.IOConjunct`), is proved in stages: each C function
meets a specification (`LvccNautyProofs/Spec`) stated in terms of a Lean
model (`LvccNautyProofs/Model`), and the models are proved equal to
HexGraphIso's functions.

This is work in progress: the C conjunct is not yet proved. Nothing in the
repository uses `sorry`, `axiom`, `implemented_by`, `extern` or
`native_decide`; every theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Dependencies

Pinned by commit in `lakefile.toml`:

| Package | Repository | Commit |
|---|---|---|
| verified-c-compiler | kim-em/lean-verified-c-compiler | `f3e560e7b508e12e206a29f09dd99394a365fecc` |
| hex-graph-iso | leanprover/hex-graph-iso | `dbd9e4b758345280fdbc46486f4f8c0e815afad9` (v0.17.0) |
| HexBasic | leanprover/hex-basic | `7ed79ac92e4296dd43dd9f8ee989b8e719372464` |
| HexMatrix | leanprover/hex-matrix | `8efe7c13318449af5eed4776641f47bb36c4472c` |
| HexPermGroup | leanprover/hex-perm-group | `3105a89b065d6d5821e2b93aae952522d8beba7f` |

The toolchain is in `lean-toolchain`. The proofs do not depend on
nauty-verified, CompCert4Lean or Mathlib.

## Building

    lake build LvccNautyProofs

## License

Apache License 2.0 (`LICENSE`); see `NOTICE` for the nauty excerpts quoted
in documentation comments.
