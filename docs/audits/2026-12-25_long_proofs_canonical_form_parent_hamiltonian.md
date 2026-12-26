# Long proofs on canonical forms and parent Hamiltonians

Proofs of at least 100 lines in `MPS/CanonicalForm/` and `MPS/ParentHamiltonian/` were read for a
common induction or a general lemma that shortens them. The one public theorem that is replaced is
named in its entry.

## Shortened

- `Stationary/UpperTriangularSupport.lean`. The product of a one-interval projection over `m`
  disjoint intervals annihilates the ground space of a block-upper-triangular tensor with `m`
  blocks. The proof expanded each word over all paths of block indices and found an interval on
  which a monotone path is constant. Now each matrix has a degree, a number of blocks by
  which it raises the block index (`Raises`). Degrees add under products, words have degree 0, and
  the projection turns a word into a matrix of degree 1. A matrix of degree `m` is zero.
- `Stationary/UpperTriangularDecomp.lean`. The induction carries a family of blocks, each with its
  dimension, isometry and tensor, and pushes the blocks of a compression forward by one lemma.
- `Stationary/GVBSMinimalGenerators.lean`. An element that commutes with a generated star algebra
  is block diagonal by induction on the algebra. One hypothesis replaces six arguments of the private lemma.
- `Stationary/MinimalAuxiliaryAlgebra.lean`. The sector lift is a homomorphism of algebras, so the
  orthogonality of the projections is that of matrix units.
- `CyclicSectors/CyclicSectorDecomposition.lean`, `CyclicSectors/PeriodicSectorDecomposition.lean`
  and `Overlap/SelfOverlapNonrep.lean`, all in `CanonicalForm/Periodic/`. The corner equivalence is
  used through one intertwining identity; the two sector isometries share one lemma; the fixed
  point of trace zero is a telescoping sum; the overlaps are summed by one limit of finite sums.

- `Stationary/PeriodicTranslationAverage.lean`. The average over the translates of a periodic state
  was computed sector by sector, for lengths divisible by the period. The density of the state in the
  ambient space is fixed by the transfer map of the blocked tensor, so the average over its translates is
  fixed by the transfer map of one site, and the fixed point is unique. No sector and no divisibility enters.
  `MPSTensor.periodic_cyclic_sector_shift_and_average` is replaced by
  `MPSTensor.average_translates_blockedState`, for every positive length, and
  `MPSTensor.periodic_cyclic_sector_shift`, the permutation of the sector states.

## Read and left as they are

- `exists_periodic_faithful_stationary_of_periodic_groundSpace_support` assembles named results.
  It can be split but no step is repeated.
- `exists_periodic_diagonal_support_of_translationInvariant_groundSpace_support` evaluates the
  counting bound in a state after the lemma above.
- `isNBlkInjective_succ_of_cyclicSector_ne`, `norm_overlapping_groundProjection_defect_le` and
  `exists_approximationError_le` already use the general lemmas for their inductions and estimates.

The modules `SectorMatch`, `SectorMatchCyclicTransport` and `GlobalGauge` were not considered here.
