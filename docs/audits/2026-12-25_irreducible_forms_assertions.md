# The assertions of arXiv:1708.00029 against the library

Every mathematical assertion of "Irreducible forms of matrix product states"
(`Papers/1708.00029/main.tex`, lines 100–1118) was compared with a Lean signature of TNLean or
QICLean. Numbers in brackets are source lines. Hypotheses were compared, not names.

**How far this was checked.** One reading of the source and of the signatures. "Missing" means that a
search by name and by statement found no counterpart. The two errors marked "new" were also checked
numerically on explicit tensors. The fifteen assertions of the section "Proved after this reading" were
narrower or missing at that reading and are proved now; the table counts them as proved.

| Lines | Subject | Proved | Narrower | Missing | Wrong or imprecise |
|---|---|---|---|---|---|
| 100–360 | irreducible form | 18 | 0 | 0 | 3 |
| 361–460 | blocking | 9 | 0 | 0 | 3 |
| 461–700 | the fundamental theorems | 14 | 0 | 0 | 0 |
| 701–850 | refinement, symmetries | 4 | 1 | 0 | 2 |
| 851–1118 | appendix | 7 | 0 | 0 | 2 |
| | total | 52 | 1 | 0 | 10 |

## The numbered statements

- [266] Existence of the irreducible form, with \(\tilde D\le D\): proved,
  `MPSTensor.exists_isIrreducibleFormII_sectorDecomposition`.
- [378, 434] Blocking a periodic block: proved,
  `MPSTensor.IsPeriodic.exists_stepOrbit_blockDecomposition`; non-repetition
  below.
- [446] The decomposition \(u=[\alpha+pk]_m\): proved, `Fin.stepOrbitEquiv`.
- [474, 487] The theorems for canonical forms, and [496] equal or orthogonal: proved.
- [512] Almost orthonormal vectors: proved,
  `exists_pos_forall_linearIndependent_of_norm_inner_le`. [522, 537] Power sums: proved.
- [589] Dichotomy for periodic tensors: proved, `MPSTensor.periodicOverlapDichotomy`.
- [613] Proportional vectors: proved,
  `MPSTensor.fundamentalTheorem_periodic_proportional_irreducibleForm`. Proportionality is needed
  only at large lengths; the periods of different blocks may differ.
- [643] Equal vectors: proved, `MPSTensor.fundamentalTheorem_periodic_equalCase_irreducibleForm`,
  for arbitrary nonzero weights, so weights of modulus less than one are included. The source does
  not assert that \(Z\) is unique; it remarks that every \(Z\) of this kind leaves the vectors
  unchanged [659], `MPSTensor.sameMPV_toTensorFromBlocks_of_pow_period_eq_one`.
- [729] Refinement and divisibility: the forward implication is false as printed and proved for
  weights of modulus one; the converse is open.
- [834] Symmetries: proved, `MPSTensor.exists_diagonal_unitary_of_irreducibleForm_physical_symmetry`.

## Proved after this reading

The library had several of these for trace-preserving blocks. They are now stated for every irreducible
block of spectral radius one, as in the source, and replace the trace-preserving statements.

- [257] Every peripheral eigenvalue has multiplicity one:
  `MPSTensor.IsSpectrallyPeriodic.finrank_maxGenEigenspace_eq_one`.
- [258, 271] Blocks of period one are normal, and then the form is the canonical form:
  `MPSTensor.isSpectrallyPeriodic_one_iff`, `MPSTensor.isCanonicalForm_toTensorFromBlocks_of_period_one`.
- [286–305] Grouping repeated blocks by a similarity: `MPSTensor.MPVPhaseClassData.exists_sectorDecomposition`.
- [339] The off-diagonal structure, with idempotents that need not be Hermitian:
  `MPSTensor.IsSpectrallyPeriodic.exists_cyclic_idempotents`.
- [357] Translation by one site permutes the \(m\) terms of \(|V_N(A)\rangle\) cyclically:
  `MPSTensor.trace_mul_evalWord_comp_finRotate`.
- [404, 451] Every peripheral eigenvalue of \(\mathcal E_A^p\) has multiplicity \(\gcd(m,p)\):
  `MPSTensor.IsSpectrallyPeriodic.finrank_maxGenEigenspace_pow`.
- [409] and [444] The blocks of the blocked tensor are not repeated, for every \(p\):
  `MPSTensor.IsSpectrallyPeriodic.blocksNotGaugePhaseEquiv_of_sameMPV_block`.
- [594] \(\langle V_N(A)|V_N(A)\rangle\to m_a\): `MPSTensor.IsSpectrallyPeriodic.tendsto_mpvOverlap_self`.
- [597] The dichotomy: `MPSTensor.periodicOverlapDichotomy`.
- [176] The state \(|0101\ldots\rangle+|1010\ldots\rangle\) has no tensor in canonical form, with the bond
  dimension left free: `MPSTensor.not_isCanonicalForm_of_sameMPV₂Pos_neelTensor`, a case of
  `MPSTensor.IsSpectrallyPeriodic.not_sameMPV₂Pos_of_isCanonicalForm`.
- [183] After blocking two sites it is a ferromagnet: `MPSTensor.mpv_block_neelTensor_two`.
- [426] Blocking \(\operatorname{lcm}\{m_j\}\) sites gives a tensor in canonical form, up to a similarity,
  for arbitrary nonzero weights: `MPSTensor.exists_gaugeEquiv_isCanonicalFormII_block`.
- [512] One \(\epsilon\) for all families of \(g\) vectors: every \(\epsilon<1/g\) serves,
  `linearIndependent_of_norm_inner_le`.
- [917–950] Blocks of two tensors of different periods are not repeated after blocking, for every
  blocking length: `MPSTensor.IsSpectrallyPeriodic.not_gaugePhaseEquiv_of_sameMPV_block_of_period_ne`.
  The source treats \(m_a=1\) and calls the general case analogous.

Replaced declarations of `MPSTensor`, all with a stronger normalization hypothesis or used only in the
former proofs:

| Removed | Replacement |
|---|---|
| `periodicSelfOverlap_tendsto` | `IsSpectrallyPeriodic.tendsto_mpvOverlap_self` |
| `sectorBlocks_not_gaugePhaseEquiv_of_ne` | `IsSpectrallyPeriodic.blocksNotGaugePhaseEquiv_of_sameMPV_block` |
| `MPVPhaseClassData.exists_unitary_sectorDecomposition` | `MPVPhaseClassData.exists_sectorDecomposition`, which includes the unitary case |
| `offDiag_eigenvector_eq_zero_of_isPeriodic`, `offDiag_pow_supp_of_cyclic_shift`, `exists_offDiag_eigenvector_of_gaugePhase_same_dim`, `exists_offDiag_eigenvector_of_gaugePhase_cast_left` | none; the multiplicity count replaces them |

## Narrower

- [812] A \(p\)-divisible \(\mathcal E_B\) gives a \(p\)-refinement. Library: under conditions on
  \(\mathcal E_B\), the block dimensions or the physical dimension, listed in
  `dccsp17_root_kraus_rank_thm41.tex`. The general statement is open.

## Wrong or imprecise in the source

Entries without a note of their own are in `dccsp17_errata.tex`.

- [343], new: with \(P_uA^i=A^iP_{u+1}\) one has \(\mathcal E^*(P_u)=P_{u+1}\), hence
  \(\mathcal E^*(U^l)=\omega^{-l}U^l\), not \(\omega^lU^l\). The set of eigenvalues is the same.
- [421], new: \(\mathcal E_{C_v}(P_v)=P_v\) fails, since \(\mathcal E_{C_v}\) preserves the trace
  and need not be unital. With \(\Lambda_v=P_v\Lambda_AP_v\) the computation gives
  \(\mathcal E_A^m(U\Lambda_v)=e^{i\xi}U\Lambda_v\), and the argument goes through.
- [451] The exponent of the peripheral roots: `dccsp17_blocking_peripheral_roots.tex`.
- [729] Weights different from one: `dccsp17_thm41_forward_trace_preservation.tex`.
- [801] The phases at the end of an orbit: `dccsp17_orbit_phase_wraparound.tex`.
- [1048] The number of right inverses: `dccsp17_periodic_overlap_route_alignment.tex`.
- [248] \(\varrho_j>0\) fails for a zero block of dimension one; such blocks are dropped.
- [332, 625] The invertible matrix is a scalar multiple of a unitary, not necessarily unitary.
- [406] The fixed points of \(\mathcal E_A^m\) are the span of the \(P_u\Lambda_AP_u\).
- [909] \(\sum_iA^i\otimes\bar A^i\) is the matrix of \(\mathcal E_A\), not its Choi matrix.

## Notes marked resolved

The printed assertion remains wider than the library in one place: the forward implication of
[729] for weights not of modulus one, where it is false.

## Boundary cases

Vectors are compared at lengths \(N\ge1\); at \(N=0\) the source would assert equal bond
dimensions. For \(0<N<m\) the vector of a block of period \(m\) is zero,
`MPSTensor.IsSpectrallyPeriodic.mpv_eq_zero_of_not_dvd`. A periodic block has \(D\ge1\); a tensor
whose vectors all vanish has an irreducible form without blocks, and the theorems include it. For
\(D=1\) the period is one, by `MPSTensor.IsPeriodic.period_le_bondDim`.
