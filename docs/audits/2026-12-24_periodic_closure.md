# One circuit around the ring

The uniqueness of the periodic ground state of a normal tensor, `chainGroundSpace_eq_mpvSubmodule_normal`
(arXiv:2011.12127, Section IV.C, lines 2078–2090), had three proofs: one for the minimal ring of
\(L₀+1\) sites, one for longer rings, and one for injective tensors. The proof for longer rings compared
the two cyclic windows that cross the cut, through about forty auxiliary statements on restrictions,
background configurations and one-sided boundary products.

The proof for the minimal ring does not use that the ring is minimal. Every translate of a ground state
has an open-boundary matrix. Moving the cut by one letter gives \(Y_iA^a=A^aY_{s+i}\), because the
remaining \(N-1\ge L₀\) letters span; after \(N\) moves the matrix commutes with every word of length
\(N\), and these words span. This is now the only proof, for all \(L₀<L\le N\). The injective case is
\(L₀=1\). The multi-block theorem already used the same circuit, and both share
`boundary_commutes_evalWord_of_cyclic_intertwining`.

The hypotheses `2 ≤ N` and `L₀ + 1 ≤ N` followed from `L₀ < L ≤ N` and are dropped from
`chainGroundSpace_le_mpvSubmodule_of_normal_range_reduction`, `chainGroundSpace_eq_mpvSubmodule_normal`
and `chainGroundSpace_eq_mpvSubmodule`.

Two supporting proofs also became direct. A matrix commuting with all words of one length `m ≥ L₀` is
central because these words span. The common right factor in the grow-back step is found from the
subspace of matrices `M` with `Z j * M = A j * Y`, which contains all words of length `K + L₀`.

## Removed

From `MPS/Tensor/GroundSpace/`, the modules `BlockStrip`, `BoundaryClosing`, `BoundaryClosingStripping`,
`BoundaryClosingTraceReconstruction`, `BoundaryClosingWitness`, `BoundaryOverlap`, `WrappingWindow` and
`WrappingWindowLastSiteFactorization` with all their declarations, except `replaceWindow_last_eq`,
`replaceWindow_window_site` and `replaceWindow_complement_site`, which moved to `CyclicWindow`.

From surviving modules:

- `CyclicWindow`: `contiguous_mem_groundSpace` (the case `L₀ = 1` of
  `contiguous_mem_groundSpace_of_isNBlkInjective`, for ranges `L ≥ 2`);
- `ChainGroundSpace`: `chainGroundSpace_window_witnesses`;
- `SuffixWindow`: the private one-letter and successor steps of
  `exists_right_factor_of_evalWord_compatibility`;
- `RingBoundaryCommutation`: `full_ring_boundary_intertwines_of_cyclicTranslate_groundSpaceMap_eq`,
  `full_ring_boundary_intertwines_of_chainGroundSpace`, the theorems
  `groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_*` for positive words, two-sided compatibility
  and witness comparison, `chainGroundSpace_wrapped_boundary_compatibilities_of_isNBlkInjective` and
  `chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_of_wrapped_witness_comparison`;
- `UniqueGroundState`: `chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_full_ring`, both
  `wrapped_mirror_witness_agree_*` theorems and all `closure_property_*` theorems.

Uses were checked in this repository only.
