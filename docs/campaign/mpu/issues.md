# MPU campaign: open issues, sources and Lean status

Source: Cirac, Pérez-García, Schuch and Verstraete, *Matrix product unitaries:
structure, symmetries, and topological invariants*, arXiv:1703.09188v2, local copy
`Papers/1703.09188/paper_v2.tex` (line numbers below refer to it). Tracker: #5704.
Blueprint: `blueprint/src/chapter/ch28_mpu_fundamental_theorem.tex` (structure,
standard form, index) and `ch28_mpu_symmetries.tex` (symmetries).

Audit baseline: main `73007e1` (2026-11-16), updated after #10688. The closed structure issues
#5705–#5711 (operator family, normality, simple tensors, ranks, standard form and
fundamental theorem, QCA correspondence, index definition and additivity) are not
listed. The fundamental theorem is proved in the form comparing tensors on rings of
even length; the printed all-length converse fails
(`docs/paper-gaps/mpu_standard_form_parity_gap.tex`).

Out of scope here: the MPO-symmetry campaign (tracker #8012, #8048–#8060, #8321,
#8322), and `mpu`-labelled issues about other papers
(#10521, #8040, #8011, #8273, #8315, #8319, #8320). The MPU–QCA and gauging issues
#5710, #6028, #7036 were handed over to QCALean (see `docs/related_libraries.md`).

## Index (tracker #5712)

| Issue | Source result | Lines | Lean on main | Status |
|---|---|---|---|---|
| #6023 | `IndexTh`, four-clause index theorem | statement 824–832, proof 834–865 | `MPOTensor.IsMPU.indexTheorem`; clause (iv) `IsMPU.equivalent_iff_index_eq` (`IndexClassification.lean`); (i) `IsMPU.index_blockTensor`; (ii) `IsMPU.index_tensorProduct`, `IsMPU.index_mulTensor`; (iii) `IsMPU.index_const_of_continuous` | Proved (#10687, #10691, #10692, #10696, #10703); the canonical-form hypotheses of clause (iv) are the source's (lines 708–714); the omitted step from gates to tensors is recorded in `docs/paper-gaps/mpu_index_classification_tensor_to_gates.tex` |
| #6024 | `coruvSF`, continuous choice of standard form | 869–875, proof 877–950 | `MPOTensor.IsMPU.exists_continuous_standardForm_of_path`; gate relation `TwoSiteStandardFormData.mpo_eq_iff_exists_gate_gauges` (#10715); local cross-section `Matrix.exists_continuous_lift_of_continuous_mod_localUnitary` (#10716) | Proved (#10715, #10725, #10731, #10733, #10735, #10736, #10739, #10742) with no canonical-form hypothesis on the path; the slice theorem is replaced by a direct local cross-section (`docs/paper-gaps/mpu_standard_form_path_cross_section.tex`, resolved) |
| #6140 | continuous reduced source data along equivalence paths (context `coruvSF`, `lem:equivalent-symmetry`) | 867–950, 1367–1380 | none | Closed as superseded: `coruvSF` (#10742) and the path criterion (#10747) need no reduced source data |

## Symmetry-respecting equivalence (tracker #6017) and source-data transport (#6136, #6139)

| Issue | Source result | Lines | Lean on main | Status |
|---|---|---|---|---|
| #7016 | `lem:equivalent-symmetry`, standard-form path criterion | 1369–1376, proof 1378–1380 | `exists_strictlyEquivalentUnderSymmetry_blockOp_iff_exists_gate_path` (`SymmetryPathCriterion.lean`) | Proved with blocking allowed on both sides. The printed statement without blocking is false (`exists_counterexample_unblocked_symmetry_path_criterion`, `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`) |
| #7032 | transport of reduced source data along symmetry paths (infrastructure for `lem:equivalent-symmetry`) | 1367–1380, 867–875 | none | Closed as superseded by #10742 and #10747 |

## Complex conjugation (tracker #5713)

| Issue | Source result | Lines | Lean on main | Status |
|---|---|---|---|---|
| #7017 | `prop1conj`, local characterization (equations `uconjugation`, `vconjugation`) | 1014–1027, proof 1029–1039 | `IsMPUCanonicalFormII.standardForm_conjugation_iff`, `TwoSiteStandardFormData.blockTwo_mpo_conjugation_invariant_of_local` (`StandardFormConjugation.lean`) | Proved (#10704, #10714), with SF the standard form of a canonical representative and lengths counted in two-spin sites (`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`, `mpu_standard_form_parity_gap.tex`) |
| #7018 | `corconj`; `cor:sympl-to-orthogonal` (equation `upvpconj`) | 1098–1127, proof 1129–1163; 1168–1181, proof 1183–1185 | `IsMPUCanonicalFormII.exists_conjugation_standard_form`, `exists_orthogonal_gauge_of_mpo_eq`, `exists_symplectic_gauge_of_mpo_eq` (`ConjugationStandardForms.lean`); `Matrix.exists_real_of_map_star_eq_sourceSkewForm_mul` | Proved (#10693, #10714); Case II uniqueness carries the local fix of `docs/paper-gaps/mpu_conjugation_symplectic_uniqueness_transpose.tex` |
| #7019 | `conjphs`, `prop:conjsym-strict-equiv`, `cor:all-equivalent-under-conjugation`, `cor:equiv-under-conjugation` | 1406–1413, 1482–1546, 1548–1567 | `strictlyEquivalentUnderSymmetry_conjugation_iff_det_mul_eq`, `StrictlyEquivalentUnderSymmetry.det_mul_eq_of_conjugation` (`ConjugationDeterminantInvariant.lean`); `strictlyEquivalentUnderSymmetry_conjugation_of_det_eq_of_even` (`ConjugationStrictEquivalence.lean`); `det_eq_of_symmetric_gate_path` (`ConjugationGatePathDeterminant.lean`); `equivalentUnderSymmetry_conjugation_of_odd` (`ConjugationOddRankEquivalence.lean`); `equivalentUnderSymmetry_conjugation_iff_same_case` (`ConjugationCaseEquivalence.lean`) | VI.4 is proved in both directions (#10760, #10778); its "only if" reads det(uv) off the operator on one standard-form site, with no path criterion (Local fix (proof route)). VI.5 (#10769) and VI.7 (#10771, #10774) are proved. VI.6 is proved with its correct invariant, the product det u · det v, in `strictlyEquivalentUnderSymmetry_conjugation_iff_same_case_and_det_mul_eq_of_even` (`ConjugationEvenRankUnrestricted.lean`); the printed separate determinants are invariants of paths of gates only (`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`) |

## Time reversal and transposition (trackers #5714, #7021, #7109)

| Issue | Source result | Lines | Lean on main | Status |
|---|---|---|---|---|
| #7020 | `PropChiral` (equation `UUdaggertrick`); `prop:local-char-transposition` (equation `UUtransposetrick`) | 1214–1225, proof 1230–1252; 1266–1276, proof 1278–1288 | `IsMPUCanonicalFormII.standardForm_even_timeReversal_iff`, `IsMPUCanonicalFormII.standardForm_even_transposition_iff` (`StandardFormSymmetryCriteria.lean`), `intermediateRanks_eq_phys_of_even_mpo_eq_adjoint`, `intermediateRanks_eq_phys_of_even_mpo_eq_transpose` | Proved (#10688), reading "tensor in SF" as the standard form of a canonical representative and counting lengths in two-spin sites (`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`) |
| #7108 | `eq:sigma-from-trace`, trace formula for σ | 1595–1603, proof 1605–1611 | `IsMPUCanonicalFormII.standardForm_timeReversalSign` (`StandardFormTimeReversalSign.lean`), `TwoSiteStandardFormData.timeReversalSign_eq_of_local_relation`, `Matrix.trace_swapMatrix_mul_kronecker` | Proved (#10702); the local relation is derived from `PropChiral` (#10688), under `docs/paper-gaps/mpu_standard_form_canonical_convention.tex` |
| #9880 | `prop:sigma-well-defined`, gauge and path invariance of σ | 1616–1622, proof 1624–1631 | `IsMPUSimple.intrinsicTimeReversalSign_blockTwo_eq_standardForm_sign`, `intrinsicTimeReversalSign_blockTwo_eq_one_or_neg_one_of_representative`, `intrinsicTimeReversalSign_blockTwo_eq_on_path` (`TimeReversalSignInvariance.lean`), `MPOTensor.timeReversalTrace_gauge` | Proved (#10706); a path stays in SF when each tensor has a simple canonical-form-II representative with the same operators; no canonical form or continuous choice of gates along the path |
| #7111 | `prop:sigma1-and-sigma2-equal`, blocking parity of σ (equation `eq:unwind-dagger-trick`) | 1643–1655, proof 1657–1733 | `TwoSiteStandardFormData.timeReversalSign_blocking_parity` (`TimeReversalBlockingParity.lean`), from the intrinsic parity in `IntrinsicBlockingParity.lean` | Proved (#10770) for arbitrary standard-form gates of each blocking, as the source allows ("we can choose the representations at will", lines 1657–1658); the sequential unwinding is replaced by the intrinsic trace parity, Local fix (proof route) in `docs/paper-gaps/mpu_time_reversal_blocking_parity_route.tex` |
| #7110 | unnumbered corollary `cor:sigma-equivalence-necessary`: σ is a necessary invariant of equivalence | 1736–1743 | `StrictlyEquivalentUnderSymmetry.timeReversalSign_eq` (`TimeReversalStrictEquivalence.lean`); `timeReversalSign_eq_of_blocked_ancilla_strictlyEquivalent`, `EquivalentUnderSymmetry.timeReversalSign_eq` (`TimeReversalEquivalence.lean`) | Proved (#10773, #10775). The non-strict part uses the canonical time-reversal family, for which the coherent-family restriction of `docs/paper-gaps/mpu_symmetry_ancilla_transport.tex` is discharged, and assumes no coprimality of the ancillas |
| #7023 | `prop:mps-class-eq-mpu-class-for-conjugation`, `prop:dagger-mps-class-and-mpu-class-equal` (equation `eq:mps-class-gauge-trafo`) | 1748–1789, 1791–1805, 1808–1829 | `IsMPUCanonicalFormII.mps_conjugation_sign_iff` (`ConjugationMPSClass.lean`), `equivalentUnderSymmetry_conjugation_iff_mps_sign` (`ConjugationMPSPhase.lean`); `IsMPUCanonicalFormII.mps_timeReversal_sign_eq` (`TimeReversalMPSClass.lean`) | Proved (#10730, #10732, #10776); the conjugation proposition needs no parity hypothesis and carries the Local fix (missing argument) of `cor:equiv-under-conjugation` |
| #10781 | gate-level local certificates for `PropChiral` and `prop:local-char-transposition` (no canonical form) | 1214–1252, 1266–1288 | `TimeReversalGateCertificate.lean`, `TranspositionGateCertificate.lean`; `mpo_standardFormTensorOfGates_even_eq_transpose_of_transposition_certificate` | Proved (#10799, #10806); the canonical-form-II hypothesis is dropped from both supplied criteria |

## Examples (tracker #5715)

| Issue | Source result | Lines | Lean on main | Status |
|---|---|---|---|---|
| #5715 | `example:czx`, `ex:dagger-all-but-czx` (time-reversal signs of the CZX examples) | 1914–1958 | `MPOTensor.TimeReversalExamples.timeReversalSigns_czx`, `timeReversalSigns_one` and companions (`TimeReversalSecondSigns.lean`, `TimeReversalTraceSigns.lean`) | Proved (#10766, #10782), including time-reversal invariance and both signs |
| #5715 | `ex:all-phases-under-conjugation` | 1850–1870, check 1871–1876 | `MPOTensor.ConjugationExamples.conjugation_oddRank_two_phases`, `conjugation_evenRank_four_phases` (`ConjugationPhaseRepresentatives.lean`) | Proved with four classes at even ranks in place of the printed eight (`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`); Local fix `docs/paper-gaps/mpu_conjugation_example_r_side.tex` |
| #10804 | a canonical-form tensor realizing the MPU of given standard-form gates (needed by the examples) | 603–622, 258–267 | `MPOTensor.exists_isMPUCanonicalForm_twoSiteStandardFormData` (`StandardFormCanonicalRepresentative.lean`) | Proved (#10807), bond the operator-Schmidt rank of `v` |
| #7574 | `lemma:sym-trafo-swap` | 2065–2074, proof 2076–2085 | `strictlyEquivalentUnderSymmetry_shiftSwapDagger_iff`, `_shiftSwapTranspose_iff`, `_conjugation_ketLeftMul_swap_iff` | Proved (#10640, #10810) under the strict reading fixed by the section (lines 725–730, 2071–2078, 2208) |
| #5715 | `prop:U2-U3-trivial-conjugation` | 2130–2134 | `MPOTensor.shiftExampleU₂_strictlyEquivalentUnderSymmetry_conjugation` | Proved (#10796) for every `d` |
| #5715 | `prop:U2-U3-trivial-tr-transpose` | 2137–2141, proof 2143–2155 | `MPOTensor.shiftExampleTildeU₂_strictlyEquivalentUnderSymmetry_dagger`, `_transpose` (`ShiftTildeSymmetricPhases.lean`) | Proved (#10798) |
| #5715 | `prop:eqiv-U1-U2-conjugate` | 2164–2172, proof 2174–2191 | `MPOTensor.shiftExampleU₁_strictlyEquivalentUnderSymmetry_conjugation_shiftExampleU₂` (`ShiftU1U2ConjugationPhases.lean`) | Proved for every `d > 0`; the printed exclusion of `d = 4k+2` is false (`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`) |
| #5715 | `prop:U1-U2-equiv-ancillatrick` | 2210–2215, proof 2225–2235 | level-triangular bridge `IsLevelTriangular` (#10800) | Open, parked: the endpoint reduction has a spectator loop; plan and estimate recorded on #5715 |

The admissible twin nodes of these and of the conjugation classification were deleted as scaffolding (#10750, #10789, #10809), and so were the supplied local-action nodes, which state no source result (#10829; lines 2300–2310, QCALean handover).
