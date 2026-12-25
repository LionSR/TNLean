# The assertions of arXiv:1010.3732 against the library

Schuch, Pérez-García and Cirac, *Classifying quantum phases using matrix product states and PEPS*
(`Papers/1010.3732/paper_v3.tex`, lines 60–3035), compared with the signatures of TNLean and
QICLean. Numbers in brackets are source lines. Names are relative to `MPSTensor` or complete. The
assertions on symmetries in one dimension overlap the entries 1070–1424 of
`2026-12-25_review_assertions.md`; the estimates there are not repeated.

**How far this was checked.** The source was read once in full. For the entries called proved the
signature was opened and its hypotheses compared; nothing was compiled for this comparison. For the
entries called missing, names and docstrings of both libraries were searched with several keywords.
"(s)" marks work estimated at a few hundred lines or fewer; the estimates are untested. An entry can
bundle the parts of one argument.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| One dimension | 15 | 5 | 1 | 0 | 0 |
| Two dimensions | 7 | 2 | 9 | 2 | 0 |
| Discussion and examples | 15 | 3 | 3 | 0 | 1 |
| total | 37 | 10 | 13 | 2 | 1 |

## The definition of a phase

The relation `IsSameSymmetricGappedPhase` has every clause of the source [404–466]: a common
blocking, a common physical space that contains the two sites as orthogonal subrepresentations, a
gauge by characters, a continuous path of symmetric two-site interactions of norm at most one, and
one lower bound on the gap for all lengths and all parameters. The ground states inside the path
need not be matrix product states. It asks for a unique ground state. Several ground states are
treated by `IsSameDegenerateGappedPhase`, and by
`MPOSymmetry.IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF`, whose symmetry is a finite
family of matrix product operators.

## One dimension

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 283–390 | standard form; parent Hamiltonian and its ground space | proved | `MPS/CanonicalForm/`, `MPS/ParentHamiltonian/` |
| 404–466 | definition of phases, with symmetries | proved | `IsSameSymmetricGappedPhase` |
| 485–500 | without symmetry a small local term lifts the degeneracy | narrower | `isingHamiltonian_add_field_unstable`: the Ising chain only |
| 496–512 | a symmetry that permutes the ground states makes the phase stable | missing | for a unique ground state `IsParentInteraction.exists_gap_stability` |
| 517–528 | Hamiltonians with one ground space are joined by the segment | proved | `MPOSymmetricGappedPath.ofConvex` |
| 567–642, 2475–2580 | isometric form; the path to it has a uniform gap, several blocks included | proved | `exists_uniform_positiveDeformedParentInteraction_gap` |
| 644–676 | the path keeps the symmetry | proved | `commute_leftPolarPhysicalFactor_of_isOnSiteSymmetricUpToPhase` |
| 692–735 | any two injective states are in one phase | proved | `isSameSymmetricGappedPhase_of_cohomologous`, trivial group |
| 738–806 | states with the same degeneracy are in one phase | proved | `MPSTensor.isSameDegenerateGappedPhase_one_iff_card_eq`, with the converse |
| 803–805 | the degeneracy is constant along a gapped path | proved | `MPSTensor.GappedInteractionPath.finrank_groundSpace_eq` |
| 815–830, 2581–2600 | gauge freedom of an injective tensor | proved | `cohomologousTo_of_samePositiveMpvRay` and the fundamental theorem |
| 832–867 | virtual projective representation and its class | proved | `exists_projectiveRepresentation_of_isOnSiteSymmetric` |
| 870–921 | equal classes give one phase | proved | `isSameSymmetricGappedPhase_of_cohomologous` |
| 923–946, 957–1072, 2653–2728 | different classes give different phases | proved | `IsSameSymmetricGappedPhase.cohomologousTo` |
| 946–949 | the gap closes already on a finite chain | narrower | the theorem uses the gap on all rings of at least two sites |
| 949–956 | the class labels phases beyond matrix product states | proved | `SymmetricGappedInteractionPath.cohomologousTo`; a conjecture in the source |
| 1098–1187, 2730–2920 | several ground states: the action is an induced representation | proved | `exists_permHom_twistedTensor` and `exists_induced_virtual_action`; the invariance of the Hamiltonian enters through the invariance of the span of the ground states |
| 1189–1206 | phases with symmetry breaking: the permutation action and the classes of the stabilizers | narrower (s) | `MPOSymmetry.isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_of_isFusionRing`: finite groups, through action associators |
| 1207–1212 | the two Ising Hamiltonians are in different phases | proved | `MPSTensor.not_isSameDegenerateGappedPhase_ising`, for the ferromagnetic signs |
| 1215–1249 | equality of phases with symmetry breaking | narrower (s) | as [1189] |
| 1251–1320 | separation of phases with symmetry breaking | narrower (s) | as [1189]; the ground states inside the path have to be matrix product states |

## Two dimensions

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1357–1360 | the deformation to the isometric form keeps the degeneracy | narrower (s) | proved for every invertible physical map and every graph, `TNLean.PEPS.finrank_regionParentGroundSpace_physicalDeform`, `TNLean.PEPS.map_ker_hamiltonian_ofPlace_deformedRegionInteraction`; the isometric form itself is not stated for PEPS |
| 1366–1370 | injective case: unique ground state | proved | `TNLean.PEPS.finrank_regionParentGroundSpace_eq_one_of_isInjective_of_cover` |
| 1371–1379 | block-diagonal case: ground space spanned by the blocks | missing | |
| 1380–1389 | sum over a group: degeneracy; regular representation gives the double models | proved | `TNLean.PEPS.finrank_ker_torusLabelledDependentPlaquetteParent`, `TNLean.PEPS.finrank_ker_quantumDoubleKHamiltonian` |
| 1389–1392 | the three isometric parent Hamiltonians commute | wrong | see below; proved for the regular representation, `TNLean.PEPS.multigraphRegularIsometric_canonicalRegionParentInteractions_commute` |
| 1400–1412 | the Ising state at the critical temperature is injective without a gap | missing | |
| 1414–1437, 2923–2950 | a lower bound on \(h_ih_j+h_jh_i\) gives a gap | proved | `TNLean.PEPS.torusPlaquette_gap_of_anticommutator` |
| 1439–1449, 2951–3033 | the bound survives deformations with \(\lambda_{\min}(Q)/\lambda_{\max}(Q)>0.967\) | proved | `TNLean.PEPS.torusPlaquette_gap_deform`, `TNLean.PEPS.torusParent_deform_gap`; \(\Delta_{ij}\le1\) is needed, `spc11_gap_deformation_bound.tex` |
| 1464–1474 | injective PEPS near the isometric form are in the phase of the product state | missing | |
| 1476–1486 | block-diagonal PEPS near the isometric form are in the GHZ phase | missing | |
| 1488–1510 | multiplicities can be changed within commuting Hamiltonians | wrong | see below |
| 1512–1532 | the two-qubit model | proved | `TNLean.PEPS.commute_parityTerm_weightTerm`, `TNLean.PEPS.parityTerm_weightTerm_mulVec_eq_zero_iff`; only the model, not the multiplicities of a general PEPS |
| 1534–1537 | all representations with every irreducible give one phase | missing | the printed argument fails, see below |
| 1546–1552 | one phase implies equivalent doubles | missing | |
| 1555–1570 | plaquette entanglement changes the kernel of the tensor | proved | `TNLean.PEPS.sum_prod_ghzCorner`, `TNLean.PEPS.exists_unitary_mulVec_eq_ghzVector`, `TNLean.PEPS.rank_kronecker_ghzCorner_lt`; the extended classification is only announced |
| 1593–1611 | symmetries act by projective gauges | proved | `TNLean.PEPS.IsNormalSiteTensor.symmetric_iff_exists_projective` |
| 1612–1623 | blocking makes the classes trivial | narrower (s) | `TNLean.projectiveTensorPower`: the powers of the representation; the symmetry of the blocked PEPS is not stated |
| 1625–1639 | a symmetric path between any two injective PEPS | missing | |
| 1641–1656 | symmetries of GHZ-type PEPS | missing | |
| 1657–1675 | the permutation action separates GHZ-type phases, and only it does | missing | |

## Discussion and examples

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1697–1699 | \(O(\log D)\) sites are typically enough for injectivity | proved | `MPSTensor.exists_mvPolynomial_isNBlkInjective_log`: \(5\lfloor\log_2D\rfloor+2\) sites, for \(d\ge2\) |
| 1699–1700 | \(O(D^4)\) sites are always enough | proved | `isNBlkInjective_shitov_of_isNormal`, with \(O(D^2)\) |
| 1726–1772 | translation into matrices | proved | `rotatePhysical` and the entries above |
| 1784–1791 | a gapped path gives a quasi-local transformation of the ground states | proved | `MPS/Symmetry/QuasiLocalFlow/GroundStateFlow.lean` |
| 1793–1815 | blocking provides ancillas on which the symmetry is trivial | proved | `TNLean.conj_kronecker_mulVec_pairs`, `TNLean.linearIndependent_pairs` |
| 1821–1845 | a faithful \(V\otimes\bar V\) contains every representation in its powers | narrower | `TNLean.exists_injective_intertwiner_tensorPower_of_trace_nonneg`, for finite groups; compact Lie groups, where the source cites a reference, are not covered, `spc11_faithful_power_finite_group.tex` |
| 1847–1873 | one or two symmetry representations: equivalent definitions | missing (s) | |
| 1875–1907 | with a fixed gauge the characters label phases | missing | |
| 1909–1930 | with a changing representation there is one phase for each degeneracy | missing (s) | |
| 1941–1943, 2600–2612 | a symmetry of an injective state is a linear representation | proved | `MPSTensor.factorSystem_eq_coboundary_of_isNormal` |
| 1943–1952 | the Majumdar–Ghosh chain has projective symmetries | proved | `MPSTensor.majumdarGhosh_mpv_rotatePhysical`, `MPSTensor.aklt_isNontrivialSPT` |
| 1953–1956 | the \(d\)-th power of a \(d\)-dimensional projective representation is linear | proved | `TNLean.projectiveTensorPower`, `TNLean.factorSystem_pow_mul_det` |
| 1981–2002 | several copies of any two states are in one phase | proved | `MPSTensor.isSameSymmetricGappedPhase_copies`: \(D_0\) and \(D_1\) copies of two states with a unique ground state |
| 2013–2045 | reflection: \(V\bar V=\pm1\) | proved | `mul_map_star_eq_one_or_neg_one_of_reflection_gauge` |
| 2046–2055 | the sign separates phases; time reversal and reflection protect the AKLT state | narrower | `timeReversal_index_eq_of_continuous_path`, `reflection_index_eq_of_continuous_path`, `aklt_reflection_index_of_continuous_path`: paths of normal tensors of fixed bond dimension; gapped paths of Hamiltonians are missing |
| 2064–2070 | six phases with symmetry \(\mathbb Z_2\times\mathbb Z_2\) | proved | `MPOSymmetry.natCard_abelianMPOPhase_klein_trivial`, as a count of pairs of a subgroup and a class |
| 2085–2128 | the trivial state and the AKLT state are in different phases | proved | `aklt_not_isSameSymmetricGappedPhase_productTensor` |
| 2145–2240 | representatives of the four phases with symmetry breaking | proved | `not_isSameDegenerateGappedPhase_halfTurnGHZ`, `not_isSameDegenerateGappedPhase_halfTurnGHZ_four`, `toMatrix'_parentInteraction_productTensor` |
| 2246–2284 | two phases with symmetry \(\mathrm{SO}(3)\) | narrower | `MPSTensor.aklt_not_isSameSymmetricGappedPhase_productTensor_of_SO3`; that there are only two phases is not stated |
| 2302–2340 | with symmetry \(\mathrm{SU}(2)\) the AKLT state is in the trivial phase | proved | `MPSTensor.aklt_isSameSymmetricGappedPhase_productTensor_of_SU2` |
| 2285–2300 | a continuous symmetry is not broken by matrix product states | proved | `MPSTensor.exists_unitary_rotatePhysical_of_continuous`: connected groups; that breaking a continuous symmetry closes the gap is quoted by the source and not proved |
| 2410–2430 | hierarchy of cohomology groups with the dimension | not an assertion | |

## Wrong in the source

**The isometric parent Hamiltonian need not commute when the multiplicities differ**
[1389–1392, 1503–1510]. For \(\mathbb Z_2\) with multiplicities \(D_0\ne D_1\), both positive, no
positive terms on two adjacent \(2\times2\) blocks with the block ground spaces as kernels commute:
`TNLean.PEPS.not_commute_place_torusLabelledPlaquetteParent_of_card_ne`,
`spc11_unequal_multiplicity_parent_commutation.tex`. The argument in [1503–1537], which changes
multiplicities within commuting Hamiltonians, fails. The conclusion that these states are in one
phase is not refuted. arXiv:1001.3807 is not affected, since its isometric tensors carry the
regular representation.

Smaller points:

- [1234–1237] The second coefficient \((1-\gamma)\) of \(\ket{\omega_\alpha(\gamma)}\) has to be
  \(\gamma\).
- [900–903] The upper limit \(D_1\) of the second sum has to be \(D_0+D_1\); noted in
  `spc11_spt_interpolation_upper_range.tex`.
- [1418, 2930] \(\tilde h_i\ge1\) has to be \(\tilde h_i^2\ge\tilde h_i\); noted in
  `spc11_gap_deformation_bound.tex`.
- [2030–2034] An injective tensor can be symmetric under reflection of the chain with a trivial
  action on one site when \(D=1\). The assertion holds for \(D>1\).

## Notes marked resolved while the printed assertion is wider

- `spc11_spt_classification_continuous_realization.tex` treats unique ground states only. The
  classification with symmetry breaking [1189–1320] is narrower in the library and has no note.
- `rmp_example_parent_hamiltonian_scope.tex` treats the Ising chain; the general instability of
  degenerate ground states [485–500] is not covered.
