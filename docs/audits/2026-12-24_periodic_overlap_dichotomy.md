# The periodic overlap dichotomy without cyclic sectors

Source: arXiv:1708.00029, Proposition `equal-or-orthogonal-generalized` (lines 589–609, proof in
Appendix A, lines 903–1118).

`MPSTensor.periodicOverlapDichotomy` was proved by the source's comparison of cyclic sectors:
different periods, different bond dimensions, no matching sectors, and a matching pair of sectors
that is propagated and contracted. The hypotheses already contain a shorter argument. A periodic
tensor is irreducible and left-canonical, so

- if the bond dimensions differ, the overlap tends to zero
  (`mpvOverlap_tendsto_zero_of_dim_ne_of_irreducible_TP`);
- if they agree and the tensors are not gauge-phase equivalent, the overlap tends to zero
  (`mpvOverlap_tendsto_zero_of_irreducible_TP`);
- otherwise the phase has modulus one
  (`gaugePhase_scalar_norm_eq_one_of_leftCanonical_irreducible`).

The periods do not enter. The statement and its hypotheses are unchanged.

The steps of the source's proof keep their declarations and blueprint entries, but nothing outside
that chain uses them any more: `periodicOverlap_tendsto_zero_of_ne_period`,
`periodicOverlap_tendsto_zero_of_ne_dim`, `periodicOverlap_tendsto_zero_of_no_sector_match`,
`sectorMatch_propagation`, `sectorTensor_proportional_of_blockedMatch`,
`periodicOverlap_gaugeEquiv_of_sector_match`, and the modules `CornerContraction`, `GlobalGauge`,
`SectorContraction`, `SectorMatch`, `SectorMatchCyclicTransport` and `SectorMatchPropagation` in
`MPS/CanonicalForm/Periodic/Overlap/`. Whether to retain this formalization of Appendix A is left
open here. `SelfOverlapNonrep`, on the self-overlap and the inequivalence of distinct sectors, is
still used.

## Self-overlap and distinct sectors

`Overlap/SelfOverlapNonrep.lean` carried the same list of about forty hypotheses on a cyclic
sector decomposition through three private statements. They are now steps of the two public
theorems, `sectorBlocks_not_gaugePhaseEquiv_of_ne` and `periodicSelfOverlap_tendsto`, where the
decomposition is already in scope:

- `not_gaugePhaseEquiv_of_orthogonal_cyclicSector_traces`, which differed from the public
  theorem only in assuming `P u * P v = 0` instead of deriving it from `u ≠ v`;
- `sectorOverlap_tendsto_delta_of_cyclicSectorDecomp`;
- `blockTensor_selfOverlap_tendsto_of_cyclicSectorDecomp`.
