# The assertions of arXiv:1001.3807 against the library

Schuch, Cirac and Pérez-García, *PEPS as ground states: degeneracy and topology*
(`Papers/1001.3807/paper_v3.tex`, lines 91–3073), compared with the signatures of TNLean and
QICLean. Numbers in brackets are source lines. Names are relative to `TNLean.PEPS` or complete.

**How far this was checked.** The source was read once in full. For the entries called proved the
signature was opened and its hypotheses compared; nothing was compiled for this comparison. For the
entries called missing, names and docstrings of both libraries were searched with several keywords,
so an unusual name can have been overlooked. "(s)" marks work estimated at a few hundred lines or
fewer; the estimates are untested. An entry can bundle the parts of one numbered statement.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Quoted results and the one-dimensional case | 20 | 3 | 8 | 0 | 0 |
| Injective tensors with a group symmetry in two dimensions | 9 | 0 | 0 | 0 | 0 |
| Isometric tensors with a group symmetry | 9 | 0 | 0 | 0 | 0 |
| Anyons | 10 | 3 | 0 | 0 | 0 |
| Examples and outlook | 9 | 0 | 1 | 1 | 2 |
| total | 57 | 6 | 9 | 1 | 2 |

## Conventions of the comparison

- The library asks for a semi-regular representation exactly where the source does, and the torus
  statements carry a representation on every link and a tensor at every site.
- The parent Hamiltonian of a torus is treated for all periods \(w,h\ge2\), not only for large ones.
  At period 1 the four sites of a plaquette are not distinct; this is a degenerate reading.
- "Any region" in the entropy statements means a connected region whose union of cells is simply
  connected. The source assumes the same in the proof [2027–2070].

## Quoted results and the one-dimensional case

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 99–104 | area law of gapped chains | proved | `MPS/AreaLaw/` |
| 108–112 | area law for the mutual information of Gibbs states | proved | `QICLean/ManyBody/Thermal/AreaLaw.lean` |
| 176–181 | ground states of gapped chains are approximated by matrix product states | proved | `MPS/AreaLaw/Approximation/` |
| 181–192 | dynamic programming for the best matrix product state; NP-hardness; QMA-completeness | missing | |
| 201–210 | string order and local symmetries | proved | `MPSTensor.IsPureCanonical.stringOrder_tfae` |
| 205–210 | string order and localizable entanglement | missing | |
| 211–215 | Lieb–Schultz–Mattis theorem for matrix product states | proved | `MPSTensor.not_isOnSiteSymmetricUpToPhase_specialUnitaryGroup` |
| 216–218 | reflection symmetry protects AKLT states of odd spin | missing | only the index, `MPSTensor.aklt_reflection_index_eq_neg_one` |
| 222–231 | matrix product states with phase transitions of any order | missing | |
| 233–235 | sequential generation | proved | `MPS/Preparation/Sequential/` |
| 255–276 | canonical form, degeneracy, decay of correlations and gap | proved | `MPS/CanonicalForm/`, `MPS/ParentHamiltonian/` |
| 287–292 | gapped states in two dimensions are approximated by PEPS under a condition on the density of states | missing | |
| 294–297 | contraction of PEPS is #P-complete | missing | |
| 302–305 | PEPS with power-law decay | missing | remark in `ch24_peps_torus_examples.tex` |
| 310, 322–325 | cluster state, toric code and string nets as PEPS | narrower | `stateCoeff_clusterPEPS_eq_smul_clusterCircuitState`; string nets only on chains |
| 343–353 | injective PEPS: unique ground state | proved | `finrank_regionParentGroundSpace_eq_one_of_isInjective_of_cover` |
| 347–353 | Lieb–Schultz–Mattis theorem in two dimensions from the symmetries of PEPS | missing | |
| 440–444 | translation-invariant description of a translation-invariant state | proved | `MPSTensor.exists_pgvwc07_site_independent_tensor` |
| 523–554 | pseudo-inverse; restriction to the physical support | proved | `exists_physicalSupport_isometry_section` |
| 572–577 | blocks of more than \(2\log_dD\) sites are typically injective | narrower | `MPSTensor.exists_mvPolynomial_isNBlkInjective_clog`: \(2\lceil\log_2D\rceil\) sites, for \(d\ge4\); `MPSTensor.exists_mvPolynomial_isNBlkInjective_log`: \(5\lfloor\log_2D\rfloor+2\) sites, for \(d\ge2\) |
| 581–588 | block-diagonal form of the remaining tensors | proved | `MPS/CanonicalForm/` |
| 627–635 | injectivity is stable under concatenation | proved | `IsGInjective.mpsSiteMap_concatTensor`, trivial group |
| 657–679 | reduced states of an injective state have full rank on \(\mathcal S_k\) | proved | `MPSTensor.range_reducedPureBlockState_of_isInjective` |
| 691–752 | intersection and closure, two tensors | proved | `IsGInjective.intersection_property`, `IsGInjective.closure_property`, trivial group |
| 758–828 | unique ground state, also without translation invariance | proved | `MPSTensor.ker_hamiltonian_ringWindow_eq_span` |
| 852–910 | span of the matrices as a commutant; \(G\)-injectivity and left inverses | proved | `StarSubalgebra.exists_isGInjective_mpsSiteMap_of_span`, `isGInjective_mpsSiteMap_iff` |
| 919–921 | a different representation on each bond of a chain | narrower | `MPSTensor.ker_hamiltonian_eq_span_ringClosure_of_isGInjective`, if the same irreducible representations occur on all bonds, as for one representation and for semi-regular ones; `scp10_bond_dependent_representations.tex` |
| 923–1033 | commutant, twirl, linear independence of semi-regular representations | proved | `Algebra/GInjective.lean` and the semi-regular files |
| 1036–1163 | concatenation, intersection and closure | proved | `IsGInjective.mpsSiteMap_concatTensor`, `IsGInjective.intersection_property`, `IsGInjective.closure_property` |
| 1171–1175 | bond dimension of the W state | proved | `MPSTensor.lt_periodic_wState_poly_bound` |
| 1177–1265 | ground space spanned by the closures; dimension; block states | proved | `MPSTensor.chainGroundSpace_eq_span_closure_of_isGInjective`, `MPSTensor.finrank_chainGroundSpace_of_isGInjective`, `MPSTensor.finrank_chainGroundSpace_of_isSemiRegular` |

## Injective tensors with a group symmetry in two dimensions

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1278–1316 | definition, one representation per link | proved | `isGInjective_iff_exists_leftInverse` |
| 1319–1357 | stability under concatenation | proved | `IsGInjective.linkContraction`, `IsGInjective.legContraction` |
| 1373–1420 | intersection property | proved | `ThreeBlockDependent.regionalBoundarySpace_inf_eq_openBoundarySpace` |
| 1424–1512 | closure property | proved | `iInf_torusLabelledPlaquetteCutSpace_eq_commutingClosureSpan` |
| 1515–1555 | parent Hamiltonian of \(2\times2\) terms | proved | `ker_torusLabelledDependentPlaquetteParent_eq_commutingClosureSpan` |
| 1560–1612 | degeneracy: classes of commuting pairs | proved | `finrank_ker_torusLabelledDependentPlaquetteParent`, `linearIndependent_torusLabelledDependentClosureClass` |
| 1613–1621 | the degeneracy is the number of particle types of the double | proved | `finrank_ker_torusLabelledDependentPlaquetteParent_eq_sum_card_centralizer`, `TNLean.exists_eq_sum_groupTubeProjector` |
| 1623–1652 | strings can be deformed | proved | `TorusDualHomotopy.torusDualFluxState_eq` |
| 1653–1658 | ground space of the GHZ Hamiltonian | proved | `MPSTensor.isingHamiltonian_groundSpace_eq` |

## Isometric tensors with a group symmetry

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1692–1720 | definition; stability under concatenation | proved | `IsGIsometric.linkContraction_fourLeg`, `IsGIsometricMPS.concatTensor` |
| 1730–1816 | equivalence up to a physical unitary; accessible virtual spins | proved | `IsGIsometric.exists_unitary_comp_eq`, `IsGIsometric.exists_accessibleCoordinates` |
| 1818–1901 | blocked bonds: regular part and maximally entangled pairs | proved | `RegularMultigraphPhysicalBlocking.lean` |
| 1903–1910 | fixed points under blocking | proved | `exists_multRegTwoByTwoAmbientUnitary_torus` |
| 1904–1908 | footnote: the regular representation is the only one | proved | `not_tensorSelf_equiv_tensorTrivial_minimalSemiRegular_of_not_comm`; corrected in `scp10_two_by_two_regular_fixed_point.tex` |
| 1998–2023 | ground states are locally equivalent and locally indistinguishable | proved | `IsGIsometric.torusGroundState_stripes_local_equivalence`, `IsGIsometric.exists_torusGroundState_common_density` |
| 2027–2090 | topological entropy; Rényi entropies | proved | `IsGInjective.torusGroundState_rank_zeroEntropy`, `IsGIsometric.exists_torusGroundState_common_density` |
| 2098–2129 | the local terms for chains; tensors that are not isometric | proved | `IsGIsometricMPS.parentInteraction_regularMPSTensor`, `exists_isGInjective_groundProjector_not_isHermitian` |
| 2131–2153 | the parent Hamiltonian commutes | proved | `multigraphRegularIsometric_canonicalRegionParentInteractions_commute` |

## Anyons

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 2174–2214 | fluxons; deformation of the string | proved | `torusLabelledNetworkState_dualFlux_eq_of_displacement_eq` |
| 2216–2268 | detection of fluxons | proved | `IsGIsometric.exists_torusLabelledDualFlux_clockwise_cutMeasurement` |
| 2270–2302 | moving fluxons | proved | `IsGIsometric.exists_unitary_torusVacantPlaquetteMove` |
| 2304–2339 | creating fluxon pairs | proved | `IsGIsometric.exists_unitary_torusTranslatedGlobalFluxCreation` |
| 2310–2313 | footnote: other superpositions carry charge and cannot be created | proved | `IsGInjective.torusFluxPairSuperposition_conj_eq`, for operations whose coefficients do not depend on the bonds leaving the region |
| 2341–2392 | braiding of fluxons | narrower | `IsGIsometric.exists_torusSweptPhysicalRoute_commutatorMeasurement`: one route of 12 steps, periods at least 8 and 7 |
| 2392–2410 | joint flux of two neighbours | proved | `IsGIsometric.exists_torusJointFlux_physicalMeasurement` |
| 2411–2413 | joint flux of any number of fluxes | narrower | two neighbouring plaquettes only |
| 2415–2423 | the braiding also changes the other pair | narrower | only through the same route |
| 2432–2481 | charges and their detection | proved | `IsGIsometric.exists_torusEdgePhysicalAllChargeMeasurement` |
| 2483–2508 | moving charges | proved | `IsGIsometric.exists_unitary_torusPhysicalChargeMotion` |
| 2510–2559 | creating charge pairs | proved | `IsGIsometric.exists_unitary_torusPhysicalChargePairCreation` |
| 2561–2610 | braiding of charges with fluxes; return probability | proved | `IsGIsometric.exists_torusChargeFluxBraidExperiment`, `exists_semiRegular_torusChargeFluxBraidExperiment` |

## Examples and outlook

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 2625–2666 | Kitaev's Hamiltonian on the spins; its terms commute | proved | `ManyBody.ToricCode.commute_interaction_term` |
| 2668–2748 | the PEPS is a ground state of this Hamiltonian | proved | `TNLean.PEPS.hamiltonian_mulVec_kitaevNetworkState`, `TNLean.PEPS.kitaevNetworkState_ne_zero` |
| 2750–2754 | the elementary tensor is invariant but not \(\mathbb Z_2\)-injective | proved | `TNLean.PEPS.not_isGInjective_kitaevElementaryMap` |
| 2755–2827 | blocking, the CNOT gates and the tensor \(K\) | proved | `kitaevCheckerboardBlock_boundaryCNOT`, `KitaevGlobalPhysicalSupportTiling.lean` |
| 2829–2855 | the parent Hamiltonian splits into three kinds of terms | proved | `ker_quantumDoubleKHamiltonianFin_eq_torusParentKernel`, with \(G=\mathbb Z_2\) |
| 2858–2882 | Hamiltonian of the double models on the unblocked lattice | proved | `reindex_quantumDoubleSpinHamiltonian`, periods \(2w,2h\) with \(w,h\ge3\) |
| 2883–2894 | its ground state by projecting \(\ket{1,\dots,1}\) | proved | `quantumDoubleSpinHamiltonian_mulVec_network`, for the network of the resulting tensors |
| 2896–2935 | renormalized tensor and the blocked Hamiltonian | proved | `quantumDoubleRenorm_unitary`, `quantumDoubleKInteraction_commute`, `finrank_ker_quantumDoubleKHamiltonian` |
| 2938–3016 | smaller bond dimension with a semi-regular representation | proved | `exists_isometric_multiplicityOneSemiRegular_torusState` |
| 3038–3043 | three and more dimensions: degeneracy, entropy, indistinguishability, fixed points, commutation | missing | |
| 3068–3073 | tensor powers of a faithful representation converge to the regular character | imprecise | false for the sign representation of \(\mathbb Z_2\), see below |
| 3044–3064 | membranes, other symmetries, string nets | not an assertion | |
| 1911–1918 | approximate fixed points | not an assertion | `scp10_two_by_two_regular_fixed_point.tex` |

## False or imprecise in the source

With a note: the projector onto \(\mathcal S_2\) is \(1-h_i\), not \(h_i\) [2098, 2117]; the factor
\(1/|G|\) in the double models [2871]; the footnote on the regular representation [1904]; the
deformation of strings on a torus needs the homotopy class [2199].

Without a note:

- [3068–3073] The normalized character of \(V^{\otimes N}\) tends to zero at \(g\) exactly when
  \(V(g)\) is not a multiple of the identity. For the sign representation of \(\mathbb Z_2\), which
  is faithful, its absolute value is 1 for all \(N\), and phases do not repair this. The statement
  holds when no \(V(g)\) with \(g\ne1\) is scalar; then the limit is the regular character.
- [2652–2660] The printed sum for \(h_B\) is \(X\)-averaging up to a factor; the projector is
  \(1\) minus one half of the sum.
- [2671–2672, 2680, 2691] The factor \(\tfrac12(1-h)\) is \(1-h\) for projectors \(h\).
- [2876] \(L_s:\ket s\mapsto\ket{sg}\) has to read \(\ket g\mapsto\ket{sg}\).
- [2963] \(\Theta^4=\Delta\) holds up to the factor \(1/|G|\).
- [1613–1621] "Normalizer" has to read "centralizer".

## Notes marked resolved while the printed assertion is wider

None was found. `scp10_quantum_double_local_hamiltonian.tex` was in this state until the Hamiltonian
on the original spins [2858–2882] was added.
