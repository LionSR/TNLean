# TNLean Archive

This directory holds checked counterexamples that explain why a hypothesis is needed and that no
production module uses. Each is described in `docs/counterexamples.md`:

- `BlockSepCounterexample.lean`: weighted cancellation of matrix-product vectors does not give
  equality block by block.
- `PerronFrobeniusRankOneCounterexample.lean`: a primitive nonnegative matrix whose powers all have
  the same trace need not have rank one.
- `PerronFrobeniusVirtualSpanningCounterexample.lean`: nor does it when the sector matrices span
  the full matrix algebra.

The archive belongs to no layer of `docs/library_layers.md`. Its modules may import production
modules, and no production module may import an archive module. `TNLean.lean` does not import them,
and `scripts/check_policies.sh` and `scripts/build_changed.sh` skip them: after a change, check a
module with `lake build TNLean.Archive.<Name>`.
