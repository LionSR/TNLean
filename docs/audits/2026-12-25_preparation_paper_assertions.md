# The assertions of three preparation papers against the library

The mathematical assertions of three papers were compared with Lean signatures of TNLean and
QICLean:

- arXiv:2307.01696, Malz, Styliaris, Wei and Cirac, preparation of matrix product states in
  logarithmic depth (`main.tex`, 1416 lines);
- arXiv:2404.15883, Stephen et al., split-index matrix product states (`main.tex`, 1016 lines);
- arXiv:2103.13367, Piroli, Styliaris and Cirac, quantum circuits assisted by local operations
  and classical communication (`main.tex`, 430 lines).

Numbers in brackets are source lines. Equations of 2307.01696 are numbered as in the compiled
paper: main text (1)–(20), Supplemental Material (S1)–(S46).

**How far this was checked.** Each paper was read by one read-only pass that opened the
signatures of the main statements; nothing was compiled. For 2307.01696 the "proved" entries
other than the main theorems were often matched by name and docstring only, with their existence
checked by grep. For the entries called missing, the names and docstrings of both libraries were
searched with the keywords recorded in the reports. Check the signature before starting work on
any entry.

Categories: **Proved** (same or weaker hypotheses than the source), **Narrower** (an extra
hypothesis or a weaker conclusion), **Missing**, **Source error**, and **Not an assertion**
(motivation, numerics, review material, results cited from other work, conjectures and outlook).
Definitions are counted only for 2404.15883 and 2103.13367. Sizes of missing items are rough and
untested: (s) under about 300 lines, (m) about 300–1500 lines, (l) more.

## arXiv:2307.01696: preparation in logarithmic depth

Every depth statement uses `QuantumCircuit.Geometry.ring N`: two-site nearest-neighbour gates on
the ring of physical qudits, free one-site unitaries, no ancillas. With measurements, the
measurements are on-site in the computational basis and the corrections are on-site unitaries,
without postselection. This is at least as strong as the source's model, which allows gates of
support q, SWAPs and Bell-pair ancillas.

| Lines | Part | Proved | Narrower | Missing | Source error | Not an assertion |
|---|---|---|---|---|---|---|
| 242–360 | abstract, introduction | 17 | 0 | 0 | 0 | 8 |
| 383–479 | preliminaries, lower bound | 6 | 0 | 0 | 0 | 1 |
| 481–857 | algorithm for normal translation-invariant tensors | 19 | 0 | 2 | 1 | 2 |
| 859–929 | inhomogeneous, measurements, MERA, outlook | 14 | 2 | 0 | 1 | 3 |
| 958–1106 | Lemma 1′ and non-normal tensors | 8 | 2 | 0 | 6 | 2 |
| 1108–1289 | Lemma 2 and the proof of Theorem 1 | 7 | 1 | 4 | 8 | 0 |
| 1291–1416 | numerics, CNOT counts, variational step | 2 | 0 | 1 | 0 | 13 |
| | **total** | **73** | **5** | **7** | **16** | **29** |

The two narrower entries of the row 958–1106, [1060] and [1068], and the missing items [772] and
[1311–1320], are now proved (see below). The table records the state at the time of the pass.

### Headline results

- **Theorem 1** [470–473]: proved. `MPSTensor.eventually_one_half_lt_infidelity_of_isNormalTensor`
  for the source's normality, and `MPSTensor.eventually_one_half_lt_infidelity_of_isNormal` for
  eventual injectivity. Quantitative forms:
  `MPSTensor.exists_log_le_of_infidelity_le_one_half_of_isNormal` and
  `MPSTensor.exists_depth_isTheta_log`. Lean averages over separated windows instead of using the
  source's fidelity of blocked product states.
- **Eq. (1)** [260]: proved. `MPSPreparation.exists_isPreparedInDepth_le_log` gives depth
  ≤ c·log(N/ε) for every N ≥ N₀ and 0 < ε ≤ 1, at every chain length and including ξ = 0.
- **Eq. (2)** [368]: proved for every translation-invariant tensor.
  `MPSPreparation.exists_isMeasurementConversion_le_log_log_arbitrary` assumes no normality;
  `MPSPreparation.exists_isMeasurementConversion_le_log_log` is the normal case.
- **Eq. (5)** [415–424]: proved. `MPSTensor.exists_normalGauge_of_isNormal`.
- **Eqs. (13)–(16)**: proved. `MPSPreparation.exists_isometric_chain_of_eq_mul`,
  `MPSPreparation.exists_isometric_chain_polarIsoMatrix` (q ≥ 1) and
  `MPSTensor.polarIsoMatrix_block_eq_treeIsoMatrix`.
- **Lemma 1 and Lemma 1′(i)** [844–850, 1038–1041]: proved with a stronger rate.
  `MPSTensor.exists_approximationError_le_mul` gives ε ≤ C·M·e^{−2γq/ξ} for 0 < γ < 1, against
  the source's e^{−γq/ξ} with γ < 1/2. Neither q ≥ L₀ nor q = o(N) is needed.
- **Lemma 1′(ii)** [1042–1047]: source error; the corrected bound is proved,
  `MPSTensor.exists_approximationError_le_mul_repeatedOverlappingBlockSum`.
- **Lemma 2** [1111–1124]: source error; the corrected statement is proved,
  `MPSTensor.exists_decayingCorrelations`.
- **Eq. (19)** [904–906]: proved.
  `MPSTensor.nonNormalFixedPointState_eq_piKronecker_mulVec_ghzState`.
- **Eq. (20)** [918–923]: proved. `MPSPreparation.exists_unequalMERA_of_normal`.
- **(S23)** [1177–1183]: proved.
  `MPSTensor.exists_approximationError_le_polynomial_of_uniformBlocks`.

### Narrower

1. **[885]** Inhomogeneous short-range preparation in depth O(log(N/ε)).
   - Lean: `MPSPreparation.exists_isPreparedInDepth_inhomogeneous_sequence_le_log_of_two_clog`.
   - Extra hypothesis: the blocks eventually have ℓ ≥ 2⌈log_d D⌉ sites. The source requires only
     d^q ≥ D², that is q ≥ ⌈2 log_d D⌉. When D is not a power of d, a class approximable only by
     blocks of 2⌈log_d D⌉ − 1 sites is not covered. Bond dimensions may vary and injectivity is
     not assumed, so the theorem is otherwise more general.
   - Note: `mswc24_inhomogeneous_scope.tex`, scope-restriction, resolved.
2. **[913]** Inhomogeneous long-range states "exactly as in the short-range case".
   - Lean: `MPSPreparation.exists_isOneRoundConversion_inhomogeneousLongRange_sequence`, one
     measurement round and depth O(log N), with the same threshold ℓ ≥ 2⌈log_d D⌉.
   - The double-logarithmic depth is proved only under an extra uniform rate K N^k e^{−rq},
     `MPSPreparation.exists_inhomogeneousLongRange_depth_le_log_log_of_uniform_rate_varying_labels`,
     and under the sector-mixing and window classes. It is not stated for the source's
     qualitative class. This counts only if [913] is read as covering the measurement tree.
   - **Proved for the qualitative class:**
     `MPSPreparation.exists_isMeasurementConversion_inhomogeneousLongRange_sequence_le_log_log`,
     error δ_N and depth O(log log N), assuming only δ_N → 0.
   - Note: `mswc24_inhomogeneous_long_range.tex`, scope-restriction, resolved.
3. **[1060]** Proof of Lemma 1′(i): |c_N − 1| = O(e^{−N/ξ}). The pass found only
   `MPSTensor.exists_abs_norm_mpvState_sq_sub_one_le`, with rate e^{−γN/ξ} for γ < 1. No note.
   **Proved with the exact rate:** `MPSTensor.abs_norm_mpvState_sq_sub_one_le_pow`.
4. **[1068–1075] (S14)** |⟨v_j|v_j′⟩| = O(e^{−N/ξ_jj′}). The pass found only
   `MPSTensor.exists_norm_mpvOverlap_le_of_mixedMapLM`, with rate K e^{−γN/ξ} for γ < 1. No note.
   **Proved with the exact rate:** `MPSTensor.norm_mpvOverlap_le_pow`.
5. **[1111–1124] Lemma 2 in its repaired modulus form.** The note establishes, for the source's
   own non-Hermitian pair of observables, vanishing one-point functions and
   |⟨O₁O′_s⟩| ≥ c e^{−(s−1)/ξ} for every s ≥ 2 and N ≥ s.
   - Lean: `MPSTensor.exists_decayingCorrelations`.
   - Weaker conclusion: Hermitian observables, the connected correlator, and the bound only at
     some s′ in a window {s, …, s+K−1} with K ∈ {1, 2}, for s ≥ s₀ and N ≥ 3s′. This suffices
     for Theorem 1.
   - Note: `mswc24_decaying_correlations_windowed_connected.tex`, false-source, resolved.

**The exact rates of items 3 and 4.** The new theorems are
`MPSTensor.abs_norm_mpvState_sq_sub_one_le_pow`, `MPSTensor.abs_norm_mpvState_sub_one_le_pow`
and `MPSTensor.norm_mpvOverlap_le_pow`. They give the bounds D²|λ₂|^N for the normalization and
D₁D₂ q^N for the overlap, where q bounds the mixed spectrum. The proof uses that the trace of a
power of the transfer map is the power sum of its eigenvalues. The consumers now use the exact
rates, and the γ < 1 forms are removed: `MPSTensor.exists_abs_norm_mpvState_sq_sub_one_le` is
replaced by `MPSTensor.abs_norm_mpvState_sq_sub_one_le_pow`, and
`MPSTensor.exists_norm_mpvOverlap_le_of_mixedMapLM` by `MPSTensor.norm_mpvOverlap_le_pow`. The
norm of a combination of block states (`MPSTensor.exists_abs_sum_norm_sq_sum_mpv_sub_le`, and
`MPSTensor.exists_abs_norm_div_sqrt_sq_sub_one_le` built on it) and the logical Gram matrix
(`MPSTensor.exists_norm_gram_sectorColumnMatrix_sub_one_le`) are now stated at the rate |λ₂|^N,
without γ. Consumers whose other ingredients only have the rate e^{−γq/ξ} weaken |λ₂| to
e^{−γ/ξ} for γ ≤ 1 (`MPSTensor.norm_le_exp_neg_div_correlationLength`).

### Missing

1. **[772]** Blocking two sites halves the correlation length: the subleading eigenvalue of
   E_A² is λ₂², and the correlation length of λ² is half that of λ. Only
   `Kraus.transferMap_block` exists. About 30–60 lines.
   **Proved:** `MPSTensor.correlationLength_pow` and
   `MPSTensor.norm_le_of_hasEigenvalue_mapLM_block`, for blocks of any length L.
2. **[839–841]** The tree circuit itself, without measurements, with SWAP gates in depth O(q).
   Only the factorization (eq. (16)) and the measurement rounds
   `MPSPreparation.exists_rounds_blockLayerOp_treeLevelsOp` exist; the depth O(q) is proved by
   the sequential route. About 300–500 lines.
3. **[1203–1222] (S26)–(S28)** Tracing out alternate blocks of 2q sites leaves a product state
   when q > T. Only the factorization of expectation values exists,
   `QuantumCircuit.IsPreparedInDepth.dotProduct_mul_eq`. About 200–300 lines; source route only.
4. **[1226] (S29)** d(ρ, σ) ≥ 1 − F(ρ, σ) for mixed states, the lower Fuchs–van de Graaf
   inequality. QICLean has the pure-target bound and contractivity under partial trace. About
   150–250 lines in QICLean. **Proved in an open QICLean pull request (#1692) for mixed states
   on any finite index type, `Matrix.one_sub_rootFidelity_le_traceDistance`; to be cited once
   it merges, not reproved.**
5. **[1231–1235] (S30)** Multiplicativity of the fidelity under tensor products, and
   F ≤ √(1 − d²). Uhlmann's theorem exists. About 150–250 lines. **Proved in the same QICLean
   pull request, `Matrix.rootFidelity_kronecker` and
   `Matrix.traceDistance_le_sqrt_one_sub_rootFidelity_sq`; to be cited once it merges.**
6. **[1264–1271] (S36)** An elementary real inequality,
   min max(|x₁| − μ/3, |x₂| − μ/3, 2μ/3 − |x₁x₂|) > μ/3 for μ < 1/2. About 40–80 lines;
   source route only.
7. **[1311–1320] (S40)** The family A⁰ = [[0,0],[1,1]], A¹ = [[1,g],[0,0]] has correlation
   length |ln((1−g)/(1+g))|⁻¹. Checked numerically. About 80–150 lines.
   **Proved:** `MPSTensor.correlationLength_tunable`, from the spectrum {0, 1+g, 1−g} of the
   transfer map (`MPSTensor.tunableTensor_hasEigenvalue_iff`).

### Source errors

With a note before this pass:

- **[622, footnote 3]** For non-injective B, the pseudo-inverse construction does not give an
  isometry on the full input. Witness `MPSPreparation.mixedPolarFullInputCounterexample_spec`,
  correction `MPSPreparation.exists_mixed_sequential_polar_support`
  (`mswc24_mixed_polar_injectivity_scope.tex`).
- **[964–967]** The normalization c_N can vanish for a normal tensor: d = 4, D = 3, φ₂ = 0
  (`mswc24_depth_upper_bound_nonzero_state.tex`).
- **[989–1006] (S5)–(S6)** P does not inherit the block structure of A when a block repeats or
  when the states of distinct blocks overlap (`mswc24_multiplicity_fixed_point.tex`,
  `mswc24_block_form_mixed_overlap.tex`).
- **[1008–1019] (S7)–(S8)** The coefficients β_j are wrong: with weights 1 and −1 at odd N the
  error is 1, and with multiplicity two it does not vanish
  (`mswc24_repeated_block_corrected_state.tex`).
- **[1042–1105] Lemma 1′(ii) and (S16)** The rate with ξ_diag alone is false for overlapping
  blocks; the mixed transfer maps enter.
- **[1111–1166] Lemma 2 and its proof** The real inequality fails for nonreal or negative λ₂,
  and the proof assumes that E_A is diagonalizable; (S21) and (S22) belong here
  (`mswc24_decaying_correlations_windowed_connected.tex`).
- **[1241, 1261–1262] (S35)** s = 2T + 1 puts the observables at distance 2T, where the light
  cones of a depth-T circuit overlap (same note).
- **[1251] (S34)** The factor 1/2 is missing (same note).
- **[1278]** (1−δ)^{k/2} < 1/e gives d > 1 − 1/e − o(1), not d > √(3/4)
  (`mswc24_depth_lower_bound_constant.tex`).
- **[1285] (S38)** γ is undefined (same note).
- **[926]** States in the same phase are related by a log-depth circuit: proved for normal
  tensors, `MPSPreparation.exists_isUnitaryCircuit_le_log`, and in the ground-space reading for
  non-normal ones, `MPSPreparation.exists_log_depth_coherent_sectorEncoder_conversion`. False
  when vectors are mapped to vectors: `MPSPreparation.ghz_sector_weight_infidelity_lower_bound`
  (`mswc24_same_phase_circuit_normal_case.tex`, `mswc24_same_phase_compatible_seed.tex`).

Without a note before this pass, now recorded in
`docs/paper-gaps/mswc24_supplement_errata.tex`:

- **[968–973] (S2)** Not every tensor is a combination of normal tensors after a gauge
  transformation: periodic tensors need blocking. A⁰ = E₁₂, A¹ = E₂₁ gives φ_N = 0 at odd N and
  a two-point function oscillating as (−1)^r. The canonical form after blocking is
  `MPSTensor.exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized`.
- **[1136–1139] (S19)** Index slip: for sites 1 and s the factors are E^{s−2} and E^{N−s}. The
  lower bound survives. The library already uses the corrected count.
- **[1258–1260]** d(φ̃, φ) ≤ μ/3 gives |ã_Q − a_Q| ≤ 2μ/3, not μ/3. Only constants change.
- **[1275] (S37)** The last term should be √(2c₀) N^{−η/2}, as in (S24).

Proof gaps whose statements hold: [852] and (S23), where q = ⌈2ξ(1+η) ln N⌉ does not give
O(N^{−η}) from Lemma 1 as printed; [1061], where q = o(N) is used but not assumed; [774], where
the tree layers are partial isometries; and [852] at zero correlation length.

### Notes marked resolved whose assertion is still narrower

All 21 notes `docs/paper-gaps/mswc24_*.tex` of the pass carry the status resolved. Three leave
the source assertion narrower:

1. `mswc24_decaying_correlations_windowed_connected.tex`: the modulus form for the source's own
   observables is not formalized (item 5).
2. `mswc24_inhomogeneous_scope.tex`: the block threshold ℓ ≥ 2⌈log_d D⌉ (item 1).
3. `mswc24_inhomogeneous_long_range.tex`: the same threshold, and the double-logarithmic depth
   only under an extra uniform rate (item 2).

## arXiv:2404.15883: split-index matrix product states

The Lean content for this paper formalizes one instance of its theory: the split-index tensor
B^{ij} = X^iZ^{ij} with d = 2 and the group generated by ∏Z and ∏CZ. It lives in
`TNLean/MPS/Examples/ControlledZ/`, `TNLean/MPS/Tensor/Words/SplitIndexTrace.lean` and
`TNLean/MPS/Symmetry/MPOSymmetry/Anomaly/LSymbolComputation.lean`. The general theory is not
formalized.

| Lines | Subject | Proved | Narrower | Missing | Source error | Not an assertion |
|---|---|---|---|---|---|---|
| 80–106 | introduction, summary | 0 | 0 | 0 | 0 | 1 |
| 108–186 | MPS and split-index MPS, normality, open boundary | 2 | 2 | 4 | 0 | 3 |
| 188–216 | conversion, good split-index MPS, optimal conversion | 1 | 1 | 2 | 0 | 0 |
| 217–228 | fundamental theorem | 0 | 0 | 2 | 0 | 0 |
| 229–320 | examples: cluster, nice tensor, GHZ, anomalous | 3 | 0 | 4 | 1 | 0 |
| 325–363 | SPT order in MPS (review) | 0 | 0 | 0 | 0 | 1 |
| 365–416 | non-onsite symmetries | 3 | 0 | 3 | 0 | 0 |
| 417–448 | anomalous symmetries | 0 | 0 | 3 | 0 | 2 |
| 450–580 | SPT order with non-onsite symmetry | 0 | 4 | 7 | 1 | 2 |
| 583–690 | quantum wire, teleportation, MBQC | 0 | 0 | 4 | 0 | 2 |
| 692–754 | constrained chains | 0 | 0 | 3 | 0 | 1 |
| 822–885 | discussion | 0 | 0 | 1 | 0 | 3 |
| 897–1013 | appendices | 0 | 0 | 1 | 1 | 0 |
| | **total** | **9** | **7** | **34** | **3** | **15** |

### Headline results

- **[198–204]** MPS to split-index MPS gives the same state: proved for any d, any D and any
  factorization, `MPSTensor.mpv_eq_trace_prod_ofFn_of_eq_mul`.
- **[236–244]** The cluster state is ∏CZ|+…+⟩: proved, `clusterTensorRMP_mpv_eq_clusterCZRing`.
- **[262–279]** The nice tensor is normal and has the printed split-index form:
  `ControlledZGauging.stateTensor`, `stateTensor_isNormal`, `ControlledZGauging.simpsTensor_eq`
  and `mpv_stateTensor_eq_trace_simpsTensor`.
- **[402–411]** The virtual action of X and Z, and the symmetries ∏CZ and ∏Z, with ∏CZ
  non-onsite: `ControlledZGauging.xInt_mul_simpsTensor_mul_xInt`,
  `fixesMPV_combinedFamily_stateTensor`, `combinedFamily_not_isOnSite`, and
  `combinedFamily_blockFin_not_isOnSite` for every blocking.
- **[415]** The virtual representations anticommute:
  `ControlledZGauging.simpsTensor_isNontrivialClass`.
- **[478]** No symmetric finite-depth circuit to a symmetric product state: proved in a narrower
  form, `ControlledZGauging.H2π_eq_of_locallySymmetricCircuit_simps` (item 7 below).

### Narrower

1. **[135–138] Split-index MPS.** `ControlledZGauging.simpsState` is defined only for d = 2 and
   a uniform χ. The source allows any d and rectangular χ^i × χ^j blocks; its AKLT example needs
   mixed χ. No note.
2. **[154–157] Normal split-index MPS.** `ControlledZGauging.IsUniformBoundarySpanning` is for
   d = 2 and uniform χ, adds the hypothesis that S^{00} is invertible, and requires spanning at a
   single length. No note.
3. **[192–196] Conversion to an MPS.** `ControlledZGauging.simpsToMPS` is a lifting to bond 2χ,
   not the singular-value construction with bond rank 𝔹. Minimality and the transfer of
   normality are not proved. No note.
4. **[452–466] The family G_ab.** `IsSplitIndexSymmetric` fixes a_ij = i and b_ij = ij with
   d = 2; it allows any χ and any projective representation. General a, b and d, and the
   criterion that a non-factorizable a gives a non-onsite U^a, are missing.
5. **[473–476] String order.** `exists_charged_truncZ_endpoints_of_uniformBoundarySpanning`
   covers the ∏Z string only, under uniform boundary spanning, on a ring with R + ℓ + 2 < N.
6. **[478] Endpoint charge.** With `commPhase_eq_of_truncZ_endpoint_action`, only the ∏CZ-charge
   of the ∏Z-string endpoint is shown. The ∏Z-charge of the CZ-string endpoints is not proved.
7. **[478] No symmetric finite-depth circuit to a symmetric product state.** Lean:
   `ControlledZGauging.H2π_eq_of_locallySymmetricCircuit_simps`,
   `not_locallySymmetricCircuit_from_zInvariantProduct_of_H2π_ne_zero`,
   `not_locallySymmetricCircuit_zeroState_to_stateTensor` and
   `not_locallySymmetricRingCircuit_zeroState_to_stateTensor`. The group is the single nice
   group with d = 2, the geometry a ring of bounded range, and N is bounded below
   (N ≥ 8T + 26 in the last). The map is exact up to a scalar. The product target need only be
   ∏Z-invariant, and the class of S is general.

Items 4–7 are covered by `fbc25_controlled_z_split_index_class_scope.tex`, scope-restriction,
open; it is owned by arXiv:2502.20257. No note is owned by 2404.15883, and none exists for
items 1–3, which restrict definitions.

### Missing

| Lines | Item | Size |
|---|---|---|
| 149–152 | open-boundary split-index MPS | s |
| 159 | normality ⇔ injectivity of the projected MPS | s |
| 160–170 | stability of normality from L to L + 1 | s |
| 172–182 | inverse maps B_{[s₁,L,s₂]}, B_L | s |
| 206–208 | good split-index MPS | s |
| 212–214, 897–916 | optimal conversion | m |
| 220–226, 918–954 | fundamental theorem | m–l |
| 227 | well-defined bond dimension | s |
| 244–247 | cluster state with χ = 1; full rank in the X basis | s |
| 270 | the nice A^i have rank two | s |
| 286–290 | GHZ as a non-normal tensor with χ = 1 | s |
| 294–319 | anomalous CZX-type example | s |
| 367–378 | non-onsite diagonal symmetry as a gauge | m (needs the fundamental theorem) |
| 382–396 | non-onsite symmetry forces a rank-deficient A^i | s–m |
| 398 | the cluster state has no X-diagonal non-onsite symmetry | s |
| 430–437 | action of T^g; V^g_h | s, plus the fundamental theorem |
| 440–446 | U_CZX as a gauge | s |
| 480 | edge projective representation and degeneracy | s–m |
| 493–495 | entanglement spectrum (1/2, 1/4, 1/4) | s |
| 497–507 | hidden entanglement-spectrum degeneracy | s–m |
| 512–527 | symmetry twists and charges | s–m |
| 542–544, 956–1013 | lemma on fingerprints | m |
| 547–565 | universal fingerprints | m–l |
| 567–576 | invariants throughout the phase | m |
| 640–653 | quantum wire and byproduct | m |
| 655 | nonlinear processing of byproducts | s |
| 657–661 | string-order view of the wire | s |
| 667–690 | measurement-based computation | m–l |
| 698–704 | Rydberg constraint gives a good tensor | s–m |
| 712–735 | linear constraint B^{11} = 0 | s |
| 740–752 | AKLT split-index form | s |
| 826–862 | the example of Wahl et al. | s–m |
| ~975–985 | faithfulness of G_ab | s |

### Source errors

- [286, 294] Two examples are numbered "Example 3".
- [503–505] The summation index of R^s_γ should run over i_{k+1}, …, i_N.
- [~1003] "(and similarly for U^a)" should read U^b.

### The citation check

All 111 citations of 2404.15883 in the repository were checked against the paper: 34 correct, 17
with a wrong locator, 59 citing content not in the paper, 1 unclear.

- Section 6.3 of the paper is "Future directions"; it only poses the question of L-symbols for
  split-index MPS. The Toffoli and CCZ disentangling, the edge MPUs, the conjugation of
  Hamiltonians and the MPO-intertwining embedding are this library's own constructions. The
  paper never mentions Toffoli.
- Most wrong locators point to §6.3 for material of §2.1 (the lifting) or §3.4 (the phase
  claims).
- The fixes are in the same change, except in files left for their owners' open pull requests:
  `ControlledZEdgeHamiltonianConjugation.lean`, the note
  `fbc25_controlled_z_split_index_class_scope.tex`, and `ControlledZ.lean`,
  `ControlledZGauging.lean` and `ControlledZPhaseSeparation.lean`. The last three have no errors.
- The unclear case is `ControlledZSymmetricCircuit.lean:700`, a commutator factorization of
  truncated Z strings cited to §3.4. Section 3.4.1 only invokes the argument of Huang2015, and a
  citation of Huang2015 may fit better.

The nice-tensor objects (`stateTensor`, `simpsTensor`, `mpv_eq_trace_prod_ofFn_of_eq_mul`) cite
arXiv:2502.20257, although their matrices are those of 2404.15883 [262–279].

### Notes marked resolved whose assertion is still narrower

None. The only note covering a narrower entry, `fbc25_controlled_z_split_index_class_scope.tex`,
is open.

## arXiv:2103.13367: circuits assisted by local operations and classical communication

| Lines | Subject | Proved | Narrower | Missing | Source error | Not an assertion |
|---|---|---|---|---|---|---|
| 1–100 | abstract, introduction, QC_ℓ and QCcc_ℓ | 2 | 0 | 0 | 0 | 1 |
| 101–157 | Prop. 1, Examples 1–3, area law, Prop. 2 | 3 | 2 | 2 | 0 | 2 |
| 158–168 | phases, Theorem 1, strictness | 3 | 0 | 0 | 0 | 1 |
| 169–193 | unitaries, U_GHZ and U_TC, outlook | 0 | 0 | 4 | 0 | 2 |
| 213–236 | Supp. A: cellular automata | 1 | 0 | 1 | 0 | 1 |
| 237–273 | Supp. B–D: proofs of Props. 1 and 2, W state | 1 | 0 | 0 | 0 | 0 |
| 275–398 | Supp. E: proof of Theorem 1 | 4 | 0 | 0 | 1 | 1 |
| 399–430 | Supp. F–G: stabilizer unitaries, U_TC | 0 | 0 | 2 | 0 | 0 |
| | **total** | **14** | **2** | **9** | **1** | **8** |

### Headline results

- **[80–99]** The classes QC_ℓ and QCcc_ℓ: `QuantumCircuit.UnitaryCircuit` with
  `IsPreparedInDepth`, and `QuantumCircuit.IsQCccBlock`, generalized by `IsQCccProtocol`.
- **[101–107] Prop. 1**, factorization beyond distance 2ℓ: proved for any geometry,
  `QuantumCircuit.IsPreparedInDepth.dotProduct_mul_mul`.
- **[109–118] Example 1**, GHZ in QCcc_2 and not in QC_ℓ for small ℓ:
  `QuantumCircuit.exists_isQCccBlock_withZeroAncillas_ghzState`,
  `isOneRoundConversion_withZeroAncillas_ghzState` and
  `exists_isQCccProtocol_ghzState_connectedCorrelation`.
- **[158–160]** The phase relation is an equivalence:
  `QuantumCircuit.isQCccPhaseEquivalent_equivalence`.
- **[162–165] Theorem 1**, every translation-invariant MPS is in the trivial phase: proved for an
  arbitrary tensor, `MPSPreparation.isQCccPhaseEquivalent_normalizedMPVState_trivialProduct` and
  `isQCccPhaseEquivalent_normalizedMPVState`, under eventual nonvanishing of the state (a local
  fix for the zero state).
- **[287–395]** The fixed-point approximation error O(N e^{−βq}): proved for any γ < 1,
  `MPSTensor.exists_approximationError_le`.

### Narrower

1. **[123–130] Example 2**, renormalization fixed points in QCcc_4.
   `MPSPreparation.exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn` prepares the
   state in one measurement round with depth ≤ C·L, C unspecified and L the block length,
   against the source's depth 4 on three-qudit sites. It needs d ≥ 2 and blocks injective on S.
   Notes: `psc21_adaptive_channel_round_scope.tex` and
   `psc21_physical_port_simulation_scope.tex`, both scope-restriction, resolved.
2. **[152–156] Prop. 2**, the area law for QCcc_ℓ. Proved only on the one-dimensional port ring
   and chain, as growth of the Schmidt rank: `QuantumCircuit.Circuit.cutSchmidtRank_portRing_le`.
   No bound S(A) ≤ c|∂A| is assembled on D-dimensional lattices. Note:
   `psc21_physical_port_simulation_scope.tex`, resolved.

### Missing

| Lines | Item | Size |
|---|---|---|
| 112, 116, 242–269 | W state in QCcc_2 | s |
| 132–144 | toric code in QCcc_16 | m |
| 173–181 | QCcc_ℓ for unitaries | s–m |
| 181 | QC_ℓ ⊊ QCcc_ℓ for unitaries | s, after the definition |
| 182–186, 399–417 | stabilizer and LME states give deterministic unitaries | m |
| 413 | R is the Choi state of a unitary iff tr_s R = 1 | s, within the row above |
| 188–191 | U_GHZ | m |
| 419–429 | U_TC ∈ QCcc_16, U_TC ∉ QC_ℓ for ℓ < N/4 | m |
| 226–232 | the shift on the finite ring: in QC_2 with ancillas, not in QC_ℓ for ℓ < N/2 | s–m |

The index of the shift exists only for infinite chains (`TNLean/QCA/SupportAlgebra/GNVWShift.lean`).
**The shift row is now proved**, in the source's range and without an index:
`QuantumCircuit.isUnitaryCircuit_ringShift_kronecker` (T ⊗ T† = S′S in depth 2, with the
ancillas between the system sites on the ring of 2N sites) and
`QuantumCircuit.not_isUnitaryCircuit_ringShift` (no circuit of depth ℓ with 2ℓ < N, for N ≥ 2
and local dimension at least 2; on one site the shift is the identity). The lower bound lifts
the circuit to two copies of the ring cut at one bond and counts supports.

### Source errors

- **[289]** Gathering 2q qudits takes "fewer than 2q² gates". Under the swap reading at least
  2q² swaps are needed, so the bound is off by one. This is already recorded in
  the QICLean note <https://sirui-lu.com/QICLean/paper-gaps/psc21_local_channel_phase_scope.pdf>.

### Notes marked resolved whose assertion is still narrower

- `psc21_physical_port_simulation_scope.tex`: Prop. 2 holds only on the one-dimensional port
  ring and chain.
- `psc21_adaptive_channel_round_scope.tex` with `psc21_physical_port_simulation_scope.tex`:
  Example 2 has one round of depth C·L, not depth 4.

## Next

1. The block-length thresholds at [885] and [913] of 2307.01696: lower ℓ ≥ 2⌈log_d D⌉ to the
   source's d^q ≥ D².
2. The missing items 1 and 7 of 2307.01696, then items 4–5. Check QICLean first for the
   fidelity inequalities.
3. From 2103.13367: the W state, the shift on the finite ring, the conversion of stabilizer and
   LME states with the Choi criterion, U_GHZ, QCcc_ℓ for unitaries and U_TC. Most of these
   belong in QICLean.
4. From 2404.15883: the fundamental theorem and the optimal conversion for general d, to be
   coordinated with the MPU work.
5. Item 2 of 2307.01696, the unitary tree circuit, last.
