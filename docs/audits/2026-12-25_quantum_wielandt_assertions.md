# The assertions of arXiv:0909.5347 against the library

Sanz, Pérez-García, Wolf and Cirac, *A quantum version of Wielandt's inequality*
(`Papers/0909.5347/main.tex`, lines 307–914), compared with the signatures of TNLean and QICLean.
Numbers in the first column are source lines. **Q** marks a name in QICLean and **T** a name in
TNLean, where the namespace `MPSTensor` is left out. A theorem of either library counts as proved.

**How far this was checked.** The source was read once in full. For the entries called proved the
signature was opened and its hypotheses compared; nothing was compiled for this comparison. For the
entries called missing, names and docstrings of both libraries were searched with several keywords,
so an unusual name can have been overlooked. "(s)" marks work estimated at a few hundred lines or
fewer; the estimates are untested. An entry can bundle the parts of one numbered statement.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Introduction and basic notions | 11 | 1 | 3 | 2 | 0 |
| Quantum Wielandt inequalities | 10 | 0 | 1 | 2 | 0 |
| Zero-error capacity | 3 | 1 | 1 | 0 | 0 |
| Frustration-free Hamiltonians and matrix product states | 9 | 0 | 1 | 2 | 1 |
| total | 33 | 2 | 6 | 6 | 1 |

The source assumes a primitive channel in its inequalities. The library assumes that the words of
some length span \(M_D(\mathbb C)\), which for a channel is equivalent by Proposition 3 and needs no
normalization.

## Introduction and basic notions

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 337–342 | classical Wielandt inequality \(p(A)\le D^2-2D+2\), and its optimality | missing (s) | only the index, Q `Matrix.positivePowerIndex` |
| 391–393 | the Choi matrix of \(\mathcal E_A^n\) has rank \(\dim S_n(A)\) | proved | Q `Channel.choiRank_mapLM_eq_finrank_wordSpan_one` for the blocked family; full rank: Q `Kraus.choiMatrix_mapLM_pow_posDef_iff_wordSpan_eq_top` |
| 395–398 | \(\mathcal E_A^n(\lvert\varphi\rangle\langle\varphi\rvert)\) has rank \(\dim H_n(A,\varphi)\) | narrower (s) | full rank only, Q `Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan` |
| 403–412 | (a): the two formulations of primitivity; persistence for \(n\ge q\); powers of a primitive channel | proved | Q `Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan`, `isPositivityImproving_pow_of_ge_positivityImprovingIndex`, `isPrimitive_pow_of_isPrimitive` |
| 413–420 | (b): \(S_n(A)=M_D\) for all \(n\ge i(A)\) | proved | Q `Kraus.isNBlkInjective_of_le` |
| 421–426 | footnote: \(\mathcal E\) is strongly irreducible iff \(\mathcal E^n\) is *reducible* for all \(n\) | wrong (s) | must read *irreducible*; the corrected equivalence is not stated in either library |
| 429–435 | (c): \(\mathcal E_A^n\to\rho\operatorname{tr}\) | proved | Q `Kraus.HasComplementaryFixedPointGap.transferMap_pow_tendsto_fixedPointProj` |
| 436–439 | a channel has the eigenvalue 1 with some \(\rho\ge0\) | proved | Q `IsPositiveMap.exists_posSemidef_fixedPoint` |
| 439–442 | \(i(A)\lesssim O(\exp(1/\lambda_2))\) | imprecise | \(\exp(1/\lambda_2)\) stays bounded as \(\lambda_2\to1\), where the index can grow; no quantitative version found |
| 447–458 | Proposition 1: \(q(\mathcal E_A)\le i(A)\) | proved | T `qIndex_le_iIndex_of_tracePreserving`; Q `Kraus.positivityImprovingIndex_le_wielandtIndex` |
| 463–469 | the channel of a stochastic matrix acts on diagonal matrices as \(p'=Ap\) | proved | Q `Kraus.stochasticFamily_isChannel`, `Kraus.stochasticFamily_mapLM_diagonal` |
| 469–473 | for a stochastic matrix \(d\) counts the positive entries, and the general quantum bound is worse than the classical one | missing (s) | needs the classical inequality |
| 478–494 | Proposition 2: \(q=p=i\) for a primitive stochastic matrix | proved | T `stochasticFamily_primitive_and_indices`; Q `Kraus.stochasticFamily_indices_eq_positivePowerIndex` |
| 496–499 | the three Pauli matrices: \(q=1<2=i\) | proved | T `threePauliTensor_qIndex_lt_iIndex`; Q `Kraus.threePauliKraus_strict_index_separation` |
| 504–509 | Proposition 3: primitive, eventually full Kraus rank, strongly irreducible | proved | T `primitivity_tfae`; Q `Kraus.wolf_theorem_6_8_tfae` |
| 528–532 | the other eigenvalues of modulus one are roots of unity | proved | Q `IsChannel.peripheral_isRootOfUnity_of_irreducible` |
| 558–562 | a stochastic matrix is primitive iff it has a unique eigenvalue of maximal modulus and a positive fixed point | missing (s) | special cases in Q `Algebra/PerronFrobenius/` |

## Quantum Wielandt inequalities

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 572–590 | Lemma 1: a product of length at most \(D^2-d+1\) has nonzero trace | proved | Q `Kraus.exists_nonzero_trace_word_sharp_pos` |
| 593–615 | Lemma 2(a): \(H_{D-1}(A,\varphi)=\mathbb C^D\) | proved | Q `Kraus.vectorSpreadSpan_eq_top_of_isNormal_of_eigenvector` |
| 593–641 | Lemma 2(b): \(\lvert\varphi\rangle\langle\psi\rvert\in S_{D^2-D+1}(A)\) | proved | Q `Kraus.vecMulVec_eigenvector_mem_wordSpan_of_isNormal` |
| 645–684 | Theorem 1, general bound \((D^2-d+1)D^2\) | proved | T `iIndex_le_general_of_isNormal`; Q `Kraus.wielandtIndex_le_general` |
| 645–684 | Theorem 1, invertible element: \(D^2-d+1\) | proved | T `iIndex_le_of_mem_wordSpan_one_of_isUnit`; Q `Kraus.wielandtIndex_le_of_mem_wordSpan_one_of_isUnit` |
| 645–684 | Theorem 1, singular element with a nonzero eigenvalue: \(D^2\) | proved | T `iIndex_le_sq_of_mem_wordSpan_one_of_noninvertible_eigenvector`; Q `Kraus.wielandtIndex_le_of_mem_wordSpan_one_of_nonzero_eigenvalue` |
| 660–664 | \(\dim S_n(A)\) grows strictly if \(S_1(A)\) contains an invertible element | proved | Q `Kraus.wordSpan_finrank_strict_mono_of_isUnit_of_isNormal` |
| 686–689 | examples with \(q=i=D^2-2D+2\) | missing (s) | |
| 691–696 | a channel-like map with \(i(A)=D^2-D\), above the classical bound for \(D>2\) | proved | T `CyclicWielandt.iIndex_eq`, `CyclicWielandt.classical_bound_lt_iIndex` |
| 699 | its proof: at \(N=D^2-D\) the exponents \(k,l\) can be chosen freely | wrong | fails at \(k=l=D-1\); corrected proof in T, note `docs/paper-gaps/spwc10_cyclic_missing_diagonal.tex` |
| 701 | for \(D=2,3\) some element of \(S_1(A)\) has a nonzero eigenvalue | proved | Q `Kraus.exists_nonzero_eigenvector_mem_wordSpan_one_fin_two`, `Kraus.exists_not_isNilpotent_mem_wordSpan_one_fin_three` |
| 701 | for \(D=2\) a nilpotent subspace has dimension at most one | proved | Q `QICLean.finrank_le_one_of_isNilpotent_submodule_fin_two` |
| 701 | for \(D=3\) there are two types of nilpotent subspaces with \(d>1\) | wrong | \(\operatorname{span}\{E_{12},E_{13}\}\) is another two-dimensional type; the conclusion holds, Q `Kraus.not_isPrimitive_of_isTP_of_forall_isNilpotent_fin_three` |

The sharpness of the bounds is left open in the source [686]. The library proves Shitov's bound
\(i(A)\le D^2+2D-3\) for \(D\ge2\), T `iIndex_le_shitov_of_isNormal`.

## Zero-error capacity

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 722–725 | computing the zero-error capacity is QMA-hard; it can be superactivated | missing | |
| 747–753 | fixed points of a channel with a full-rank fixed point: \(V(\bigoplus_i\rho_i\otimes M_{m_i})V^\dagger\) | proved | Q `IsPositiveMap.exists_fixedPoints_densityBlocks_isometry` |
| 736–741 | Theorem 2 for one use of the channel (footnote) | proved | Q `Kraus.zeroError_dichotomy_positivityImprovingIndex` |
| 736–771 | Theorem 2 for the regularized capacity at \(q(\mathcal E)\) | narrower | from \(i(A)\) on in every dimension, Q `Kraus.regularizedZeroError_dichotomy_eventually`; at \(q(\mathcal E)\) for \(D\le5\), Q `Kraus.regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_five` |
| 733–734 | the critical length can be taken \((D^2-d+1)D^2\) | proved | the previous theorem at \(i(A)\) with Q `Kraus.wielandtIndex_le_general` |

For the regularized capacity at \(q(\mathcal E)\) the source refers to a cited paper that does not
contain the step. The case \(D\ge6\) is open in the library; the QICLean note
`spwc10_zero_error_capacity.tex` has the details.

## Frustration-free Hamiltonians and matrix product states

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 782–786 | matrix product states approximate ground states of local one-dimensional Hamiltonians | proved | T `MPS/AreaLaw/Approximation/` |
| 794–797 | the parent Hamiltonian is frustration free with ground state \(\psi_A\) | proved | T `mpv_mem_chainGroundSpace`, `zeroSpace_parentRingInteraction_eq_map_chainGroundSpace`; Q `isFrustrationFree_of_zeroSpace_ne_bot` |
| 800–806 | definition of a frustration-free Hamiltonian | not an assertion | Q `ManyBody.Interaction.IsFrustrationFree` |
| 807–809 | frustration-free Hamiltonians include the classical Hamiltonians, where the terms commute | wrong (s) | the antiferromagnetic Ising chain on an odd ring is classical and frustrated; not stated in either library |
| 810–811 | the AKLT Hamiltonian | proved | T `aklt_parentHamiltonian_two_unique_gs` |
| 820–825 | the map \(X\mapsto\sum\operatorname{tr}(XA_{i_1}\cdots A_{i_L})\lvert i_1\cdots i_L\rangle\) is injective for large \(L\) iff \(\mathcal E_A\) is primitive, and for all \(L\ge i(A)\) | proved | T `groundSpaceMap_injective_of_isNBlkInjective`, `primitivity_tfae`; Q `Kraus.isNBlkInjective_of_le` |
| 823–824 | \(\mathcal E_A\) may be taken trace preserving | proved | T `exists_leftCanonical_normalTensor_scale_of_isNormal` |
| 828–832 | Theorem 3: for \(L>i(A)\) the ground state is unique and there is a gap | proved | T `parentHamiltonian_unique_gs`, `exists_hamiltonian_parentChainInteraction_gap_of_isNBlkInjective` |
| 850–859 | Theorem 4: the bond dimension is independent of \(N\) or exceeds \(\Omega(N^{1/5})\) for all primes | wrong as printed | one short length can fail, T `ShortMomentum.exists_seven_site_interaction_without_short_fixed_ground`; corrected, T `eventually_fixed_mps_or_prime_length_bound`; note `docs/paper-gaps/spwc10_ground_state_dichotomy_quantifiers.tex` |
| 861–864 | for prime \(N>D\) the matrices decompose into injective blocks | proved | T `exists_normal_blocks_of_no_small_divisor` |
| 864–870 | each block gives a ground state if \(N\ge3(b-1)(L_0+1)+L\) | proved | T `toEuclideanLin_translationInvariant_term_smul_mpvState_eq_zero_of_wordTupleSpanTop` |
| 872–879 | a ground state with \(b=1\) stays a ground state in all larger volumes | proved | T `toEuclideanLin_hamiltonian_translationInvariant_mpvState_eq_zero_all_volumes` |
| 882–884 | prime number theorem | missing | |
