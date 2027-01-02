# Concept glossary

TNLean keeps several source-faithful formulations of the same broad mathematical
ideas. They are not interchangeable merely because their names are similar. This
glossary identifies the public entry points, records the bridges that may be used,
and states the hypotheses or known gaps that prevent stronger identifications.
Declarations under `QICLean/` paths moved to the companion
[QICLean](https://github.com/LionSR/QICLean) library in the quantum-channel
extraction; TNLean imports them through its Lake dependency, so they remain
usable here under the same names.

For new declarations, prefer namespace overloading (`Kraus.IsInjective`,
`MPSChainTensor.IsInjective`, and so on) rather than putting the carrier name into
the predicate name. Preserve a paper's established terminology when a declaration
is deliberately source-faithful.

Cite declarations by their full names. The nightly workflow passes every backticked
qualified name of this file to `checkdecls` (`scripts/blueprint_decls.py`),
so a renamed or deleted declaration must be updated here in the same change.

## Two-site matrix product unitaries

### `MPOTensor.TwoSiteStandardFormData`

- **Declaration:** `MPOTensor.TwoSiteStandardFormData W u v`, for a tensor
  `W : MPOTensor (d * d) D`, a gate from the physical pair to the ordered
  intermediate pair `(ℓ,r)`, and a gate from `(r,ℓ)` back to the physical pair.
- **Defined in:** `TNLean/MPS/MPU/StandardForm/TwoSiteStandardForm.lean`.
- **Meaning:** the dimensions are positive, both supplied gates are unitary
  between their coordinate spaces, the second gate contracts as
  $v^{(i_1,i_2)}_{s,l}=\sum_\beta (X_1)_{(i_1,\beta),s}(X_2)_{(\beta,i_2),l}$,
  and the open tensor contracts as
  $W^{(i_1,i_2),(j_1,j_2)}_{\alpha,\gamma}
  =\sum_{l,s}(X_2)_{(\alpha,i_1),l}u_{(l,s),(j_1,j_2)}
  (X_1)_{(i_2,\gamma),s}$.
- **Source:** arXiv:1703.09188, equations `uuvv` and `StandardForm`, and
  Definition `SF`, `Papers/1703.09188/paper_v2.tex:532-543,603-622`.
- **Sanctioned bridge:**
  `MPOTensor.IsMPUCanonicalFormII.twoSiteStandardFormData` constructs this
  datum for `U.blockOp 2` when `U` is simple and carries the full-support
  canonical-form-II presentation; `MPOTensor.SourceFactors.ketLeftMul`,
  `MPOTensor.IsMPUCanonicalFormII.ketLeftMul`, and `MPOTensor.IsMPUSimple.ketLeftMul`
  (`PhysicalAncillaLeftMul.lean` and `ShiftSourceCutIdentification.lean`) transport these structures under on-site ket
  unitary multiplication, yielding Definition `SF` source-cut standard forms for all
  Section VII shift families (`shiftExampleU₁StandardForm_eq_identitySourceFactors`,
  `shiftExampleTildeU₁BlockedStandardForm`, `shiftExampleTildeU₂BlockedStandardForm`,
  `shiftBlockedSourceGates_eq_twoBlockGates`).
  `MPOTensor.IsMPUCanonicalFormII.exists_twoSiteStandardFormData_blockOp`
  chooses a positive simple block of length at most $D^4$ and relates its
  two-site block to direct blocking at length $2k$ by an explicit physical
  relabeling. For arbitrary (possibly nonminimal) MPUs without passing to a
  canonical-form-II representative,
  `MPOTensor.IsMPU.exists_raw_twoSided_twoSiteStandardFormData_of_three_sq_le`
  and `MPOTensor.IsMPU.exists_raw_twoSided_twoSiteStandardFormData_pow_four`
  (`RawBlockedStandardFormTransport.lean`) construct this datum directly from
  the raw two-sided `(L, R)`-weighted source factors at every $k \ge 3 D^2$
  and at $k = D^4$.
- **Caveat:** the generic datum does not assume `W.IsMPU` or identify its
  supplied gates with a selected source-cut factorization. The open equation
  has input pair `(j₁,j₂)` in that order; the alternative reflected periodic
  equation is source-specific. The one-sided canonical-form-II construction
  requires $L = I$; on nonminimal MPUs with singular $L$ use the two-sided
  `(L, R)`-weighted raw construction, which succeeds unconditionally
  (`docs/paper-gaps/mpu_canonical_form_full_support.tex`).

### `MPOTensor.IsLevelTriangular`

- **Declaration:** `MPOTensor.IsLevelTriangular w W`, for a tensor
  `W : MPOTensor d D` and levels `w : Fin D → ℕ` on the bond directions.
- **Defined in:** `TNLean/MPS/MPU/Symmetry/Phases/LevelTriangularReduction.lean`.
- **Meaning:** no letter has an entry from a higher level to a lower one:
  $(W^{ij})_{\beta\alpha}=0$ whenever $w(\beta)<w(\alpha)$, with $\beta$ the
  row and $\alpha$ the column of the bond matrix. `MPOTensor.levelDiag w W`
  keeps the entries with $w(\beta)=w(\alpha)$.
- **Source:** auxiliary; no source predicate. It realizes as a path the
  standard fact that only the diagonal blocks of a block-triangular family
  contribute to traces of words, which is what the endpoints of strict
  equivalence need (arXiv:1703.09188, Definition
  `def:strictly-equivalent-tensors`, `Papers/1703.09188/paper_v2.tex:708-714`).
- **Sanctioned bridge:** `MPOTensor.joinedIn_sameMPOSet_levelDiag` joins a
  level-triangular tensor to `levelDiag w W` inside `SameMPOSet W`, through the
  bond gauges $\operatorname{diag}(s^{w})$, $s\to0$; and
  `MPOTensor.joinedIn_sameMPOSet_padBond_of_levelDiag_eq` ends the path at a
  padding. Combine with `joinedIn_sameMPOSet_bondReindex` or
  `joinedIn_sameMPOSet_virtualSandwich` when the triangular form appears only
  after a bond relabelling or gauge.
- **Caveat:** the predicate depends on the chosen levels and on the bond basis;
  it is not invariant under bond gauges. A block whose words all have zero
  trace is removed by the reduction only when the levels make it strictly
  level-triangular; no general triangularization is provided.

### Source factors under virtual conjugation

- **Declarations:**
  `MPOTensor.transported_source_factor_premises_at_selected_ranks` and
  `MPOTensor.exists_source_factor_unitary_gauges_of_virtualSandwich`.
- **Defined in:** `TNLean/MPS/MPU/StandardForm/VirtualSourceFactorTransport.lean`.
- **Meaning:** If two simple canonical-form-II tensors are related by a
  unitary virtual conjugation, their selected source factors obey four exact
  identities after identifying their equal source-cut ranks. The two
  source-rank changes are unitary; no positive scalar remains because both
  second-cut left factors are isometries.
- **Source:** arXiv:1703.09188, Theorem `FundamentalMPU`,
  `Papers/1703.09188/paper_v2.tex:624-648`, for the local gauge diagrams;
  Proposition IV.5, lines 786–812, for raw rank transport. The scalar-free
  comparison is the normalized specialization of arXiv:2502.20257,
  Lemma `lem:deco`, lines 1052–1066.
- **Caveat:** The two canonical-form-II weights may be different. This is a
  forward comparison given a virtual conjugation, not a converse asserting
  equality of the original periodic operators at every length.

### `MPOTensor.TwoSidedSourceFactors` and `MPOTensor.TwoSidedSourceFactorTransport`

- **Declarations:** `MPOTensor.TwoSidedSourceFactors U L R`,
  `MPOTensor.twoSidedSourceFactorsOf`, `MPOTensor.twoSidedSourceFactors`,
  `MPOTensor.ReducedCFIIReduction`, and
  `MPOTensor.TwoSidedSourceFactorTransport F Q SV`.
- **Defined in:** `TNLean/MPS/MPU/StandardForm/TwoSidedSourceFactors.lean`,
  `TNLean/MPS/MPU/StandardForm/RawBlockedReducedCFII.lean`, and
  `TNLean/MPS/MPU/StandardForm/RawBlockedSourceFactorTransport.lean`.
- **Meaning:** Two-sided `(L, R)`-weighted source-cut factorizations normalize
  the first cut by $I_d \otimes R^{\mathsf T}$ and the second cut by
  $L \otimes I_d$ via the compressed Gram matrices
  $G_1 = V_1 (I_d \otimes R^{\mathsf T}) V_1^\dagger$ and
  $G_2 = V_2 (L \otimes I_d) V_2^\dagger$, requiring only compressed Gram
  positivity (not ambient `L.PosDef` or `R.PosDef`).
  `MPOTensor.ReducedCFIIReduction` bundles the compression of a raw blocked
  tensor `W` along the reduced projection $T = \widetilde P(P, Q) = R_t L_f$ of
  a positive semidefinite trace pair `(L, R)` into a simple canonical-form-II
  tensor $B^{(i, j)} = L_f W^{(i, j)} R_t$ of bond dimension `m` with right
  fixed point $\rho_B$, recording letterwise support absorption $W P = W$ and
  $Q W = W$, equality of positive-length periodic operators and source ranks,
  and the exact metric and cancellation identities
  $P R P = R_t \rho_B R_t^\dagger$, $Q L Q = (L_f Q)^\dagger (L_f Q)$, and
  $R_t (L_f Q) = P Q$.
  `MPOTensor.TwoSidedSourceFactorTransport` is a generic structure parameterized
  by arbitrary bond dimensions `D, E : ℕ`, raw two-sided factors `F`, a virtual
  matrix `Q`, and arbitrary target one-sided factors `SV : SourceFactors V ρ`;
  it packages rectangular virtual reductions
  $L_f \in M_{E \times D}(\mathbb{C})$, $R_t \in M_{D \times E}(\mathbb{C})$
  with $V = L_f W R_t$, rank bijections $e_r, e_\ell$, and unitaries
  $W_1 \in \mathrm{U}(r)$, $W_2 \in \mathrm{U}(\ell)$ transporting all four
  raw two-sided factors and both raw gates onto `SV`. When constructed by the
  canonical-form-II transport theorems below for a canonical-form-II
  representative `V` of an MPU `U`, the bond-dimension bound $E \le D$ follows
  from equality of positive-length periodic operators.
- **Source:** arXiv:1703.09188, Section III--IV; resolves
  `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
- **Sanctioned bridges:**
  `MPOTensor.IsMPU.twoSidedSourceGrams_blockOp_posDef_of_three_sq_le`
  ($k \ge 3 D^2$) and
  `MPOTensor.IsMPU.twoSidedSourceGrams_blockOp_posDef_pow_four` ($k = D^4$)
  prove compressed Gram positivity unconditionally;
  `MPOTensor.IsMPU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_of_three_sq_le`
  ($k \ge 3 D^2$) and
  `MPOTensor.IsMPU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_pow_four`
  ($k = D^4$) construct `MPOTensor.TwoSidedSourceFactorTransport` onto any
  canonical-form-II representative `V` of `U` (deriving $E \le D$);
  `MPOTensor.IsMPU.exists_twoSided_sourceGate_unitary_gauges_of_mpo_eq_of_three_sq_le`
  ($k \ge \max(3 D_1^2, 3 D_2^2)$) and
  `MPOTensor.IsMPU.exists_twoSided_sourceGate_unitary_gauges_of_mpo_eq_pow_four`
  ($k = (\max(D_1, D_2))^4$) intertwine raw two-sided gates across arbitrary
  MPUs of unequal bond dimensions; and
  `MPOTensor.IsMPU.exists_twoSided_mulTensor_sourceFactor_transport_of_three_sq_le`
  ($k \ge 3 (D_1 D_2)^2$) and
  `MPOTensor.IsMPU.exists_twoSided_mulTensor_sourceFactor_transport_pow_four`
  ($k = (D_1 D_2)^4$) (`RawBlockedStandardFormTransport.lean`) transport
  factors, gates, and two-site standard forms for nonminimal compositions.
- **Caveat:** When $L = I_D$ and $R^{\mathsf T} = R > 0$, the two-sided
  construction reduces literally to `MPOTensor.sourceFactorsOf`
  (`MPOTensor.twoSidedSourceFactorsOf_one_eq_sourceFactorsOf`). On nonminimal
  MPUs with singular $L$ the $L$-weighting cannot be omitted, even when $R > 0$
  (`docs/paper-gaps/mpu_canonical_form_full_support.tex`).

## Symmetry-preserving matrix product unitary equivalence

### `MPOTensor.EquivalentUnderPhysicalMatrixSymmetry`

- **Declaration:** `EquivalentUnderPhysicalMatrixSymmetry kind Q U V`, where
  `U` and `V` have one fixed labelled physical space and independent virtual
  dimensions, and `kind` is adjunction, transposition or conjugation.
- **Defined in:** `TNLean/MPS/MPU/Equivalence/PhysicalMatrixEquivalence.lean`.
- **Meaning:** the original tensors are MPUs, and some common positive
  identity ancilla and common positive canonical blocking give the existing
  strict symmetry-preserving path relation. The physical matrix is retained
  as $Q\otimes I_x$ when an ancilla is added. Endpoint canonical form and a
  common padded virtual dimension come from `StrictlyEquivalentUnderSymmetry`;
  intermediate paths range over the full enlarged physical space.
- **Source:** the fixed-labelled-space reading of arXiv:1703.09188,
  `SSymmetries` (lines 1301--1322), `def:equivalent-symmetry` (1356--1366),
  and the labelled ancillary-spin construction (2210--2234), in
  `Papers/1703.09188/paper_v2.tex`.
- **Sanctioned bridges:** for a unitary involution $Q$, the three declarations
  `MPOTensor.equivalentUnderPhysicalMatrixSymmetry_dagger_iff`,
  `MPOTensor.equivalentUnderPhysicalMatrixSymmetry_transpose_iff`, and
  `MPOTensor.equivalentUnderPhysicalMatrixSymmetry_conjugation_iff` identify the
  retained-matrix comparison of $U,V$ with the comparison of $QU,QV$ under
  retained matrix $I$ in the same labelled relation,
  under $Q^\dagger=Q$, $Q^{\mathsf T}=Q$, and $\overline Q=Q$, respectively.
  Both directions use the same ancilla and blocking witnesses. The generic
  blocked-action identities include blocking length zero; the stabilized
  relation itself requires positive blocking.
- **Source-example specialization:**
  `MPOTensor.labelledShiftExamples_swap_dagger_iff`,
  `MPOTensor.labelledShiftExamples_swap_transpose_iff`, and
  `MPOTensor.labelledShiftExamples_swap_conjugation_iff` cover every ordered pair of
  the three source examples and their source-defined output transforms.
  The one-sided transformation follows the documented correction in
  `docs/paper-gaps/mpu_swap_symmetry_one_sided.tex`.
- **Caveat:** this is not interchangeable with `EquivalentUnderSymmetry`.
  The latter uses a symmetry given at every physical dimension and coprime
  ancilla sizes; the labelled relation retains $Q$ and permits arbitrary
  common positive ancillas. No equivalence theorem between those predicates
  is asserted. A family that commutes with identity ancillas
  (`FiniteChainOperatorSymmetryFamily`) cannot contain the species swap; see
  `docs/paper-gaps/mpu_symmetry_ancilla_transport.tex`. No phase classification
  is claimed.

### `MPOTensor.HasThreeDefectAssociator`

- **Declaration:** `MPOTensor.HasThreeDefectAssociator {d : ℕ} {G : Type*} [Group G] (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) (F : G → G → G → ℂ) : Prop`.
- **Defined in:** `TNLean/MPS/MPU/Gauging/GaussProjectorCommutation.lean`.
- **Meaning:** on three matter sites, the right-associated and left-associated unitary
  fusion paths of `R` differ by the scalar phase `F g₁ g₂ g₃`:
  `rightAssociatedFusion R g₁ g₂ g₃ = F g₁ g₂ g₃ • leftAssociatedFusion R g₁ g₂ g₃`
  for all `g₁, g₂, g₃ : G`.
- **Source:** Franco-Rubio--Bultinck--Cirac (`arXiv:2502.20257`, Proposition `prop:comm_proj`,
  lines 3602--3655) and Seifnashri (`arXiv:2308.05151v3`, Section 3.2, lines 1745--1960).
- **Sanctioned bridges:** for `0 < d`, assuming right-axis normalization `∀ a b, F a b 1 = 1`,
  `MPOTensor.HasThreeDefectAssociator.isMulCocycle₃_toCircle` and `isMulCocycle₃_toUnits` derive the
  `U(1)`/`ℂˣ` 3-cocycle law from the four-site pentagon; assuming both left- and mid-axis
  normalizations `∀ g h, F 1 g h = 1` and `∀ g h, F g 1 h = 1`
  (`commute_placedGaussProjector_iff_associator_eq_one`), or
  `∀ x, R 1 x = 1` (`commute_placedGaussProjector_iff_associator_eq_one_of_one_left`),
  all-pair commutation of placed Gauss projectors on periodic chains `N ≥ 3` is equivalent
  to `F = 1`; assuming all three identity axes are normalized (`F 1 g h = F g 1 h = F g h 1 = 1`,
  plus `[Fintype G]`), `exists_phaseRegauge_commute_placedGaussProjector_iff_H3π_eq_zero` and
  `exists_phaseRegauge_commute_placedGaussProjector_iff_H3π_circle_eq_zero` characterize
  commutativity after unitary phase regauging by vanishing of `[F]` in `H³(G, ℂˣ)`
  (equivalently `H³(G, U(1))`). Without identity-axis normalization, constant `R = -1`,
  `F = -1` at `d = 1` yields commuting projectors even though `F` is neither pointwise `1`
  nor a 3-cocycle.
  For the fusion operators of a finite group represented by matrix product unitaries,
  `MPOTensor.GroupFamily.FusionGauge.hasThreeDefectAssociator` gives this relation with
  `F = ω` (`arXiv:2502.20257`, Appendix `app:associativity`), and
  `MPOTensor.GroupFamily.FusionGauge.commute_placedGaussProjector_iff` is the proposition of the
  paper; both are in `TNLean/MPS/MPU/Gauging/AnomalyCommutation.lean`.
- **Caveat:** the predicate concerns an abstract family `R`. For the wrapped `N = 2` chain,
  `TNLean/MPS/MPU/Gauging/GaussProjectorCommutationTwo.lean` extends all forward sufficiency implications
  to `N ≥ 2` (`commute_placedGaussProjector_of_threeSite`,
  `commute_placedGaussProjector_of_associator_ratio`,
  `commute_placedGaussProjector_of_associator_eq_one`,
  `exists_normalized_phaseRegauge_commute_placedGaussProjector_of_isMulCoboundary₃`), while
  `TNLean/MPS/MPU/Gauging/GaussProjectorCommutationTwoCounterexamples.lean` shows via four counterexamples
  that every `N ≥ 3` converse and the wrapped eight-associator converse fail at `N = 2` — including
  the normalized unitary phase-regauging converse in `H³` via a strictly minimal anomalous
  `ℤ₂ × ℤ₂`, `d = 2` Levin–Gu pullback family (while `GaussProjectorCommutationTwo.lean` proves
  positive sharpness converses for all `d = 1` with `F(a,b,1) = 1` and for all `d > 0` on `G = ℤ₂`
  and `G = ℤ₃`), so `N ≥ 3` is sharp for all equivalences; see
  `docs/paper-gaps/fbc25_gauss_law_commuting_projector_source_audit.tex`.

## Normality

### `Kraus.IsNormal`

- **Declaration:** `Kraus.IsNormal (A : MPSTensor d D) : Prop`.
- **Defined in:** `QICLean/Kraus/Injectivity.lean`.
- **Meaning:** there is a positive word length `N` for which the length-`N`
  products of the matrices of `A` span the full `D × D` matrix algebra; equivalently,
  `A` becomes injective after blocking `N` sites.
- **Source:** Sanz--Pérez-García--Wolf--Cirac, arXiv:0909.5347, definition after
  equation (1), `Papers/0909.5347/main.tex:387-419`; see also
  Cirac--Pérez-García--Schuch--Verstraete, arXiv:2011.12127,
  `Papers/2011.12127/TN-Review-main.tex:1815-1830`.
- **Sanctioned bridges:**
  `Kraus.IsInjective.isNormal` and
  `MPTensor.IsNormalTensor.isNormal`. This is the "eventually full Kraus
  rank" of arXiv:0909.5347, clause (b) of `MPSTensor.primitivity_tfae`.
  `Kraus.isNormal_iff_eventually_isNBlkInjective` (no hypothesis) identifies
  normality with fullness of every sufficiently long word span; QICLean keeps no
  separate predicate for eventual fullness. `MPSTensor.normality_tfae` (for `[NeZero D]`, no normalization) gives the
  equivalent forms: every sufficiently long word span is full, the word span of
  length `D ^ 4` is full, and some positive blocking is injective.
- **Caveat:** `Kraus.IsNormal` is invariant under rescaling of the tensor, so it
  is not equivalent to `MPTensor.IsNormalTensor`, which fixes the spectral
  radius of the transfer map at one. The exact relation is
  `MPSTensor.isNormalTensor_iff_isNormal_and_spectralRadius_eq_one`, with no
  hypothesis.

### `MPTensor.IsNormalTensor`

- **Declaration:**
  `MPTensor.IsNormalTensor (A : MPSTensor d D) : Prop`.
- **Defined in:** `TNLean/MPS/CanonicalForm/Definitions.lean`.
- **Meaning:** the CPSV normal-tensor condition: no nontrivial invariant
  orthogonal projection, transfer-map spectral radius exactly one, and no
  unit-modulus eigenvalue other than one. Equivalently, with no hypothesis,
  normal (`Kraus.IsNormal`) with transfer-map spectral radius one; the name does
  not show the normalization.
- **Source:** Cirac--Pérez-García--Schuch--Verstraete, arXiv:1606.00608,
  Definition NT, `Papers/1606.00608/MPDO-22-12-17-2.tex:231-235`.
- **Sanctioned characterization:**
  `MPSTensor.isNormalTensor_iff_isNormal_and_spectralRadius_eq_one`, in
  `TNLean/MPS/CanonicalForm/NormalBlocks/NormalTensorGauge.lean`.
- **Sanctioned bridges:** `MPTensor.IsNormalTensor.exists_tpGauge`,
  `MPTensor.IsNormalTensor.isNormal`, and
  `MPTensor.IsNormalTensor.selfOverlap_tendsto_one`, all in
  `TNLean/MPS/CanonicalForm/NormalBlocks/NormalTensorGauge.lean`.
- **Caveat:** `exists_tpGauge` and `isNormal` derive nonzero bond dimension
  internally from spectral normality. Other asymptotic consequences may still
  expose a positive-dimension instance in their signatures. These bridges run
  only from the normalized spectral predicate to downstream algebraic or
  asymptotic consequences. The converse needs the spectral-radius-one clause,
  as in the characterization above.

### Basis-level normality

- **Declaration:**
  `MPSTensor.IsBasisOfNormalTensors A blocks` in
  `TNLean/MPS/CanonicalForm/Definitions.lean`; it is the only predicate for a
  basis of normal tensors.
- **Meaning:** a finite family of normal tensors (`IsNormalTensor`) spans every
  positive-length matrix-product-vector family of `A` and is eventually linearly
  independent. The family is a sigma type of varying bond dimensions.
- **Sources:** arXiv:1606.00608,
  `Papers/1606.00608/MPDO-22-12-17-2.tex:271-274`, and arXiv:2011.12127,
  Definition 4.2, `Papers/2011.12127/TN-Review-main.tex:1846-1850` (whose
  normal tensors have a primitive channel as transfer operator, so the same
  normalized notion).
- **Sanctioned characterizations and consequences:**
  `MPSTensor.IsBasisOfNormalTensors.blocks_dim_pos` (positive bond
  dimensions); `MPSTensor.IsBasisOfNormalTensors.blocks_not_gaugePhaseEquiv`
  (distinct members are not gauge-phase equivalent);
  `MPSTensor.isBasisOfNormalTensors_toTensorFromBlocks_iff` (normal tensors
  are a basis of normal tensors of any weighted direct sum of themselves exactly
  when they are gauge-phase separated). A block given only as `Kraus.IsNormal`
  enters through `MPSTensor.isNormalTensor_iff_isNormal_and_spectralRadius_eq_one`.
- **Caveat:** a statement that uses only the eventual linear independence of a
  family takes that clause as its hypothesis (as `MPSTensor.nncph_implies_rfp`
  does), not the whole predicate.

### `MPSTensor.IsBNTSectorPresentation`

- **Declaration:** `MPSTensor.IsBNTSectorPresentation A P : Prop` for a
  sector decomposition `P`.
- **Defined in:** `TNLean/MPS/CanonicalForm/BNTPresentation/Refinement.lean`.
- **Meaning:** `P` presents `A` by a basis of normal tensors grouped into
  phase classes with copy weights: at least one representative occurs, the
  presentation has the same positive-length matrix-product vectors as `A`,
  every representative is a normal tensor, and the representative families are
  eventually linearly independent. Copy weights are nonzero and multiplicities
  are positive by construction of the sector decomposition, in line with the
  nonzero-coefficient convention of
  `docs/audits/2026-08-23_nonzero_coefficient_convention.md`.
- **Sources:** arXiv:1606.00608, lines 217--246 (canonical-form convention),
  eq. `II_CF1`, lines 265--301, and lines 1135--1148.
- **Sanctioned bridges:**
  `MPSTensor.IsBNTSectorPresentation.isBasisOfNormalTensors` forgets the
  grouping to the literal Definition 2.4 interface; every canonical-form datum
  with at least one block yields a presentation through each of its BNT
  refinements,
  `MPTensor.CanonicalFormData.BNTRefinement.isBNTSectorPresentation`, and
  presentations of tensors with the same matrix product vectors agree up to
  permutation, dimension identification, gauge, phase and the matching weights
  through `MPSTensor.fundamentalTheorem_equal_of_isBNTSectorPresentation`.
  `MPSTensor.IsLeftCanonicalBNTPresentation` extends this predicate (a
  presentation of `P.toTensor` with left-canonical basis tensors), and
  `MPSTensor.IsBNTSectorPresentation.exists_leftCanonical_withBasis` puts every
  presentation into that gauge.
- **Caveat:** this is the grouped presentation used by the sector fundamental
  theorem and the MPDO simplicity predicate, not a second BNT definition; the
  literal interface remains `MPSTensor.IsBasisOfNormalTensors`.

## Periodic irreducible blocks

### `MPSTensor.IsSpectrallyPeriodic`

- **Declaration:**
  `MPSTensor.IsSpectrallyPeriodic (m : ℕ) (A : MPSTensor d D) : Prop`.
- **Defined in:** `TNLean/MPS/Transfer/Irreducible/Periodic.lean`.
- **Meaning:** the transfer map is irreducible, has spectral radius one, and has
  unit-circle eigenvalues exactly the `m`-th roots of unity, with `m > 0`.
  No trace-preserving normalization is assumed.
- **Source:** de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
  lines 248--261.
- **Sanctioned bridge:**
  `MPSTensor.IsSpectrallyPeriodic.exists_isPeriodic_tpGauge` in
  `TNLean/MPS/CanonicalForm/Periodic/SectorNormalization.lean` gives a pure-similarity
  trace-preserving representative. The independence of the vectors of
  non-repeated blocks
  (`MPSTensor.eventually_linearIndependent_of_isSpectrallyPeriodic`) and the
  periodic fundamental theorems are stated for `IsSpectrallyPeriodic` blocks
  and use this representative only in their proofs.
- **Caveat:** general invertible similarities do not preserve
  left-canonicality. The bridge is therefore one-way into `IsPeriodic`, not an
  equivalence between the two predicates.

### `MPSTensor.IsPeriodic`

- **Declaration:** `MPSTensor.IsPeriodic (m : ℕ) (A : MPSTensor d D) : Prop`.
- **Defined in:** `TNLean/MPS/Transfer/Irreducible/Periodic.lean`.
- **Meaning:** the tensor is irreducible and left-canonical, `m > 0`, and the
  peripheral eigenvalues are exactly the `m`-th roots of unity.
- **Source:** the trace-preserving form obtained in arXiv:1708.00029,
  lines 313--332.
- **Caveat:** this predicate is the normalized input to the periodic overlap
  theory. It must not be substituted for the unnormalized source assumptions
  without applying the pure Perron normalization theorem.

### `MPSTensor.IsIrreducibleFormIIBlock`

- **Declaration:** `MPSTensor.IsIrreducibleFormIIBlock {α : Type*} [Fintype α] {D : ℕ} (A : MPTensor α (Fin D)) : Prop`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/Periodic/IrreducibleFormII.lean`.
- **Meaning:** the tensor block is irreducible (`Kraus.IsIrreducibleFamily A`),
  left-canonical (`IsLeftCanonical A`, i.e. trace-preserving transfer map), and admits a
  diagonal positive-definite trace-one fixed point.
- **Source:** irreducible form II for single blocks in arXiv:1708.00029, lines 320--332.
- **Sanctioned bridges:** `MPSTensor.exists_unitary_isIrreducibleFormIIBlock` reduces any
  irreducible left-canonical block with positive bond dimension to irreducible form II by a
  unitary similarity; `MPSTensor.IsIrreducibleFormIIBlock.exists_isPeriodic` derives periodicity.
- **Caveat:** requires positive bond dimension (forced by the trace-one fixed point) and
  trace preservation; for unnormalized irreducible blocks, Perron normalization must be
  applied first.

### `MPSTensor.SectorDecomposition.IsIrreducibleFormII`

- **Declaration:** `MPSTensor.SectorDecomposition.IsIrreducibleFormII {α : Type*} [Fintype α] (P : SectorDecomposition α) : Prop`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/Periodic/IrreducibleFormII.lean`.
- **Meaning:** every basis block `P.basis j` satisfies `IsIrreducibleFormIIBlock` and
  distinct basis blocks are pairwise non-repeated (`¬ HetRepeatedBlocks`).
- **Source:** irreducible form II for sector decompositions in arXiv:1708.00029,
  eq. `bdnr` and lines 320--332.
- **Sanctioned bridges:** `MPSTensor.exists_isIrreducibleFormII_sectorDecomposition`
  (Proposition 2.1) reduces any tensor to an irreducible-form-II sector decomposition with
  `P.totalDim ≤ D` and identical positive-length matrix product vectors;
  `MPSTensor.SectorDecomposition.exists_unitary_isIrreducibleFormII_replaceBasis` reduces any
  trace-preserving periodic decomposition by a global unitary;
  `MPSTensor.SectorDecomposition.exists_gaugeEquiv_isIrreducibleFormII_replaceBasis` reduces any
  general irreducible form by a block-diagonal similarity.
- **Caveat:** does not replace the separate root-Kraus-rank bound of Theorem 4.1
  (`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`).

### `MPSTensor.UnitaryScalarGaugeEquiv`

- **Declaration:** `MPSTensor.UnitaryScalarGaugeEquiv {α : Type*} {D₁ D₂ : ℕ} (ζ : ℂ) (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) : Prop`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/Periodic/RepeatedBlocks.lean`.
- **Meaning:** there is a matrix `U` with `U * Uᴴ = 1` and `Uᴴ * U = 1` (so `D₁ = D₂`) such that
  `A i = ζ • (U * B i * Uᴴ)` for every physical index `i`.
- **Source:** unitary block similarity in Theorems 3.4 and 3.8 of arXiv:1708.00029,
  lines 613--693.
- **Sanctioned bridges:** `MPSTensor.HetRepeatedBlocks.exists_unitaryScalarGaugeEquiv` replaces the
  similarity between trace-preserving blocks by a unitary one;
  `MPSTensor.fundamentalTheorem_periodic_proportional_leftCanonical` and
  `MPSTensor.fundamentalTheorem_periodic_equalCase_leftCanonical` are the fundamental theorems in
  this form.
- **Caveat:** stricter than `ScalarGaugeEquiv` (which allows arbitrary invertible gauges);
  unitarity holds only after normalizing to trace-preserving (or irreducible form II) blocks.

### `MPSTensor.PeriodicCyclicSpanData`

- **Declaration:** `MPSTensor.PeriodicCyclicSpanData {α : Type*} [Fintype α] {D : ℕ} (A : MPTensor α (Fin D)) (m L₀ : ℕ) [NeZero m] : Type`.
- **Defined in:** `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/Sector/PeriodicCyclicWordSpan.lean`.
- **Meaning:** cyclic-sector orthogonal projections `Q : ZMod m → Matrix (Fin D) (Fin D) ℂ`
  summing to the identity and shifted by every letter (`Q u * A i = A i * Q (u + 1)`),
  together with word-span saturation `Kraus.wordSpan A L = cyclicMatrixSubspace Q L` for
  all `L ≥ L₀`.
- **Source:** periodic cyclic-sector decomposition of arXiv:1708.00029 and Shitov's
  quadratic quantum Wielandt bound (`D ^ 2 + 2 * D - 3`), applied directly without
  least-common-multiple blocking.
- **Sanctioned bridges:** `MPSTensor.exists_cyclic_wordSpan_eq_of_isPeriodic` constructs
  this data at `L₀ = periodicWordSpanBound D = 6 * D ^ 2` for every `IsPeriodic m A` with
  bond dimension `≤ D`. For pairwise inequivalent blocks with total dimension at most $D$,
  `MPSTensor.periodic_multiblock_simultaneous_span_quadratic` gives simultaneous
  control at every length at least $6D^2$.
  `MPSTensor.cutRank_eq_sum_finrank_cyclicBoundarySpace` computes the physical
  Schmidt rank for active blocks when both intervals have this length.
- **Caveat:** this is a data-carrying `Type` (carrying the projection family `Q`), not a
  `Prop`. Saturation holds for the cyclic-shift subspace `cyclicMatrixSubspace Q L`, not
  the full matrix algebra unless `m = 1`.

## Primitivity

Three notions are in use, each with one definition: the peripheral-spectrum
predicate `_root_.IsPrimitive`, the algebraic span condition `Kraus.IsNormal`
(see "Normality" above), and the complementary fixed-point gap
`Kraus.HasComplementaryFixedPointGap`. The three properties of
arXiv:0909.5347 (primitivity, eventually full Kraus rank, strong
irreducibility) have no predicates of their own; Proposition 3 of that paper
is the single theorem `MPSTensor.primitivity_tfae`, with each clause written
out.

### `_root_.IsPrimitive`

- **Declaration:**
  `_root_.IsPrimitive (E : V →ₗ[ℂ] V) : Prop`.
- **Defined in:** `QICLean/Channel/Peripheral/Spectrum/Spectrum.lean`.
- **Meaning:** the unit-circle eigenvalue set of `E` is exactly `{1}`. For an
  MPS tensor it is applied to the transfer map, as
  `IsPrimitive (Kraus.mapLM A)`.
- **Source:** Wolf, *Quantum Channels & Operations: Guided Tour*, §6.3,
  Theorem 6.7; compare arXiv:2011.12127 §IV.
- **Sanctioned bridges:** `_root_.isPrimitive_iff` and
  `_root_.isPrimitive_iff_period_one`;
  `MPSTensor.isPrimitive_transferMap_of_isNormal` for a normal left-canonical
  tensor.
- **Caveat:** `_root_.isPrimitive_iff_period_one` requires a specified nonzero
  fixed point and finiteness of `peripheralEigenvalues E`; it is not an
  unconditional period-one characterization of an arbitrary linear map. By
  itself `IsPrimitive` does not assert irreducibility, existence of a
  positive-definite fixed point, trace preservation, or spectral radius one.
  Those facts must be supplied separately where required.

### `Kraus.HasComplementaryFixedPointGap`

- **Declarations:**
  `Kraus.HasComplementaryFixedPointGap A ρ`, with the existential form
  `Kraus.HasPrimitiveFixedPoint A`, in
  `QICLean/Kraus/PrimitiveFixedPoint/Basic.lean`. It has no second name in
  TNLean; lemmas about it are stated in the namespace
  `Kraus.HasComplementaryFixedPointGap`.
- **Meaning:** left-canonical normalization, a nonzero positive-semidefinite
  fixed point `ρ`, and spectral radius less than one on the complement of the
  fixed-point projection.
- **Source:** the complementary transfer-map-gap formulation used in the MPS
  convergence route; compare Wolf §6.3, Theorem 6.7, and the convergence
  consequences of arXiv:0909.5347 Proposition 3.
- **Sanctioned bridges:**
  QICLean's `Kraus.hasPrimitiveFixedPoint_of_peripheralPrimitive` and
  `Kraus.hasPrimitiveFixedPoint_of_peripheralPrimitive_of_irreducible`;
  `MPSTensor.exists_hasComplementaryFixedPointGap_posDef_of_isIrreducibleMap_of_isPrimitive`
  and `MPSTensor.exists_hasComplementaryFixedPointGap_posDef_of_isNormal`; in the
  opposite direction
  `MPSTensor.isNormal_of_hasComplementaryFixedPointGap_with_posDef`,
  `Kraus.HasComplementaryFixedPointGap.isPrimitive` and
  `Kraus.HasComplementaryFixedPointGap.isIrreducibleMap_of_posDef`.
- **Caveat:** every listed bridge requires `[NeZero D]`. The bridges into the
  gap require left-canonical normalization. The bridges to normality and to
  irreducibility require `ρ.PosDef`; positive semidefiniteness alone is
  insufficient.

### Proposition 3 of arXiv:0909.5347

- **Declaration:** `MPSTensor.primitivity_tfae`, in
  `TNLean/MPS/Transfer/Primitivity/Equivalence.lean`.
- **Statement:** for `[NeZero D]` and a left-canonical tensor
  (`∑ i, (A i)ᴴ * A i = 1`), the following are equivalent:
  (a) some positive length `q` has `Kraus.vectorSpreadSpan A φ q = ⊤` for every
  nonzero `φ`; (b) some positive length `n` has `Kraus.wordSpan A n = ⊤`;
  (c) there is a positive-definite fixed matrix of `Kraus.mapLM A` that
  spans the fixed eigenspace, and `IsPrimitive (Kraus.mapLM A)`.
- **Source:** Sanz--Pérez-García--Wolf--Cirac, arXiv:0909.5347, the three
  definitions at `Papers/0909.5347/main.tex:403-430` and Proposition 3 at
  `:501-509`; Wolf Chapter 6, Theorems 6.7 and 6.8.
- **Relation to the kept notions:** clause (b) is `Kraus.IsNormal A` by
  definition. Clause (c) is the source's literal one; irreducibility of the
  transfer map is a consequence
  (`MPSTensor.isIrreducibleMap_transferMap_of_isNormal`), not an assumption.
- **Caveat:** the implication from (b) to (a),
  `MPSTensor.exists_vectorSpreadSpan_eq_top_of_isNormal`, needs no
  normalization; the other implications do. The separate tensor predicates for
  the paper's primitivity, eventually full Kraus rank, strong irreducibility,
  peripheral primitivity and the primitive fixed point were removed in favour of
  the kept notions above; see
  `docs/audits/2026-11-16_primitivity_one_definition.md`.

## Injectivity

### MPS predicates

#### `Kraus.IsInjective`

- **Declaration:** `Kraus.IsInjective (A : MPSTensor d D) : Prop`.
- **Defined in:** `QICLean/Kraus/Injectivity.lean`.
- **Meaning:** the one-site matrices `{A i}` span the full matrix algebra; this
  is the linear-algebraic injectivity of the tensor as a virtual-to-physical map.
- **Source:** arXiv:1804.04964 §2,
  `Papers/1804.04964/paper_normal.tex:196-222`; see also arXiv:2011.12127,
  `Papers/2011.12127/TN-Review-main.tex:298-300`.
- **Sanctioned bridges:** `Kraus.isNBlkInjective_one_of_isInjective`,
  `Kraus.IsInjective.isNormal`, and
  `Kraus.isNBlkInjective_iff_isInjective_block`.
- **Caveat:** this is one-site injectivity. A tensor can fail this predicate and
  satisfy `Kraus.IsNBlkInjective A N` for a larger `N`.
- **Simple MPO tensors:** injectivity of a simple MPO tensor `K` is written
  `Kraus.IsInjective K`, on the pair alphabet of physical indices; this is the
  hypothesis of the inverse tensor of arXiv:1606.00608 Appendix C.2,
  `Papers/1606.00608/MPDO-22-12-17-2.tex:1628-1658`. It does not mean
  injectivity of the MPO as an operator on every chain length.

#### `Kraus.IsNBlkInjective`

- **Declaration:**
  `Kraus.IsNBlkInjective (A : MPSTensor d D) (N : ℕ) : Prop`.
- **Defined in:** `QICLean/Kraus/Injectivity.lean`.
- **Meaning:** products indexed by all words of exactly length `N` span the full
  matrix algebra.
- **Source:** arXiv:0909.5347, equation (1) and the following definition of
  eventual full Kraus rank; arXiv:2011.12127 §IV.A, normal tensors becoming
  injective after blocking.
- **Sanctioned bridge:**
  `Kraus.isNBlkInjective_iff_isInjective_block` in
  `QICLean/Kraus/Blocking.lean`.
- **Caveat:** no positivity condition on `N` is built into this predicate;
  `Kraus.IsNormal` explicitly requires a positive witness.
- **Spelling rule:** "injective after blocking `N` sites" is written
  `Kraus.IsNBlkInjective A N`. Its body is `Kraus.wordSpan A N = ⊤`, used by
  unfolding, with no translation lemma. The blocked spelling
  `Kraus.IsInjective (Kraus.block A N)` appears only where a one-site
  theorem is applied to the blocked tensor, through
  `Kraus.isNBlkInjective_iff_isInjective_block`.

#### `MPSChainTensor.IsInjective`, `MPSChainTensor.IsWindowInjective`, and `VaryingChainTensor.IsWindowInjective`

- **Declarations:** `MPSChainTensor.IsInjective A` in
  `TNLean/MPS/Tensor/Chain/Defs.lean`, `MPSChainTensor.IsWindowInjective A L` in
  `TNLean/PEPS/Injectivity/Region/CycleMPSChainArc.lean`, and
  `VaryingChainTensor.IsWindowInjective A L` in
  `TNLean/PEPS/FundamentalTheorem/Cycle/VaryingChainOverlapWindow.lean`.
- **Meaning:** the first requires one-site `Kraus.IsInjective` at every site
  of a non-translation-invariant chain. The second requires every cyclic window
  of length `L` of a uniform-dimension chain to have full arc-product span. The
  third requires every length-`L` arc product family `{A_{(s)}^w : |w| = L}` of
  a varying-dimension site-dependent periodic chain `A` (with site-dependent
  physical dimensions `d : Fin n → ℕ` and bond dimensions `D : Fin n → ℕ`) to
  span the full rectangular matrix space `M_{D(s) × D(s + L)}(ℂ)`.
- **Source:** arXiv:1804.04964 §2, lines 145--222, and the normal-window
  formulation in §3 `normal_alt`,
  `Papers/1804.04964/paper_normal.tex:1915-2255`.
- **Sanctioned bridges:**
  `MPSChainTensor.isWindowInjective_one_of_isInjective`,
  `MPSChainTensor.isWindowInjective_const`,
  `VaryingChainTensor.isWindowInjective_of_mpsChain`,
  `TNLean.PEPS.fundamentalTheorem_varyingNormalMPSChain_of_overlap`, and
  `TNLean.PEPS.fundamentalTheorem_normalMPSChain_of_overlap`.
- **Caveat:** window injectivity requires `[NeZero n]`; the varying-dimension
  overlapping-window Fundamental Theorem requires `n ≥ 2 * L + 1` and positive
  bond dimensions `∀ k, 0 < D k`.

### PEPS predicates

#### `QuantumCircuit.Party.SourceInventory.IsNormalized`

- **Defined in:** `QICLean/Circuit/Party/Syntax/Gates.lean` (QICLean dependency).
- **Meaning:** every recorded pair-source vector has norm one. The list records
  source occurrences separately, including repeated pairs of parties.
- **Source:** polynomial-PEPS manuscript, September 24, 2026, Lemma 5.1,
  `04-compression.tex`, lines 53–70 and 125–127.
- **Sanctioned bridges:** `QuantumCircuit.Party.SourceInventory.isAllowed_prepare_iff` and
  `QuantumCircuit.Party.Word.isNormalized_sources` identify normalization with allowed preparation
  and derive it from an allowed composition.

#### `QuantumCircuit.Party.SourceInventory.Expands`

- **Defined in:** `QICLean/Circuit/Party/Source/InventoryExpansion.lean` (QICLean dependency).
- **Meaning:** `G.Expands S` means that, beside any spectator registers,
  allowed local operations and register exchanges containing no pair-source
  preparations take the preparation of `G` exactly to the preparation of `S`.
- **Source:** the same Lemma 5.1, lines 125–127; the fresh-register argument
  in Theorem 5.2, `eq:compression-source-gate`, lines 233–251.
- **Sanctioned bridges:** `QuantumCircuit.Party.SourceInventory.exists_grouped` constructs a
  normalized `G` with one source for each unordered pair occurring in `S`.
  `QuantumCircuit.Party.Word.exists_grouped_source_preparation` gives the resulting exact
  factorization of an arbitrary allowed composition.
- **Further consequence:** `QuantumCircuit.Party.Word.exists_piKronecker_of_sources_eq_nil` collects the
  remaining operations into one contraction per party. `QuantumCircuit.Party.Word.exists_prepared_localOps`
  combines this with
  grouped preparation for a prescribed finite gate party type.
- **All pair slots:** `QuantumCircuit.Party.Word.exists_complete_prepared_localOps` also
  supplies a source on every unordered pair of distinct gate parties. Sources
  on pairs absent from the original monomial have one-dimensional halves.
  `QuantumCircuit.Party.SourceInventory.exists_complete_extension` retains the original inventory
  verbatim and supplies an allowed recovery of its preparation.
- **Caveat:** the finite type is the party set of the gate, not necessarily all
  parties in a larger construction. A bound on its cardinality and common
  source spaces across different monomials remain separate data or constructions.

#### `TNLean.PEPS.Approximation.RepaintingUses` and `JunctionUses`

- **Defined in:** `TNLean/PEPS/Approximation/Guides/DyadicActiveLabelParties.lean`,
  together with `OwnsLevelBlock` and the hierarchy forms `TNLean.PEPS.Approximation.DyadicSquare.Uses` and
  `TNLean.PEPS.Approximation.DyadicJunction.Uses`.
- **Meaning:** the block parties an event of the dyadic protocol uses.
  `OwnsLevelBlock j' Q x` says that `x` is the new party of the `2 ^ j'`-block `Q`
  or the old party of its parent block. A repainting uses the owners of the blocks
  within one index of its square; a junction resize uses the four blocks at its
  corner.
- **Source:** polynomial-PEPS manuscript, September 24, 2026, Section 7,
  `06-geometry.tex`, lines 82–90, 127–131 and 585–594.
- **Sanctioned bridges:** `repaintingUses_of_levelLabels` and
  `junctionUses_of_incidentLabels` derive use from the block labelling at the
  transition times between repaintings. `TNLean.PEPS.Approximation.RepaintingUses.near` and
  `TNLean.PEPS.Approximation.JunctionUses.near` turn use into the nearness predicates `BlockNear` and
  `CornerNear` of the lifetime-incidence count.
- **Caveat:** use is a property of the events, not of gates. That every gate of
  an event involves only parties the event uses is a separate hypothesis of
  `card_gates_le_of_uses`, because the protocol's gates are not constructed.

#### `TNLean.PEPS.IsVertexInjective`

- **Declaration:** `TNLean.PEPS.IsVertexInjective (A : Tensor G d) : Prop`.
- **Defined in:** `TNLean/PEPS/Tensor/Network/Defs.lean`.
- **Meaning:** at every vertex, the physical vectors indexed by incident virtual
  configurations are linearly independent; equivalently, the linearly extended
  virtual-to-physical tensor map has trivial kernel.
- **Source:** arXiv:1804.04964 §3,
  `Papers/1804.04964/paper_normal.tex:979-981`.
- **Sanctioned bridges:**
  `TNLean.PEPS.IsVertexInjective.localTensorMap_injective`,
  `TNLean.PEPS.regionBlockedTensorInjective_of_isVertexInjective`, and, on the
  cycle graph, `TNLean.PEPS.isVertexInjective_cycleTensorOfMPS_iff`: the cycle
  tensor carrying one copy of an MPS tensor `A` at every site is vertex injective
  iff `Kraus.IsInjective A`. The injectivity of a one-vertex region `{v}` is the
  vertex clause itself, linear independence of `A.component v`.
- **Caveat:** the region bridge requires
  `∀ e, 0 < A.bondDim e`. Function injectivity of the raw indexing function is
  strictly weaker and is not the sanctioned notion. Vertex injectivity alone
  admits zero-dimensional bonds; source-facing theorems take
  `TNLean.PEPS.Tensor.IsInjective` instead.

#### `TNLean.PEPS.Tensor.IsInjective`

- **Declaration:** `TNLean.PEPS.Tensor.IsInjective (A : Tensor G d) : Prop`, a
  structure with fields `isVertexInjective : IsVertexInjective A` and
  `bondDim_pos : ∀ e, 0 < A.bondDim e`.
- **Defined in:** `TNLean/PEPS/Tensor/Network/Defs.lean`.
- **Meaning:** an injective PEPS tensor: vertex injective, with every virtual
  bond space nonzero.
- **Source:** arXiv:1804.04964 §3, `Papers/1804.04964/paper_normal.tex:979-981`
  for injectivity, together with the section's standing convention that virtual
  bond spaces are nonzero; recorded as a Local fix in
  `docs/paper-gaps/peps_injective_ft_section3_route.tex`.
- **Sanctioned bridges:** the two field projections, the anonymous constructor,
  and `TNLean.PEPS.Tensor.IsInjective.transport`.
- **Caveat:** blocked, coarse, reindexed and transported tensors inside proofs
  keep `IsVertexInjective` with positivity derived or stated separately; only
  the source-facing theorems (the injective Fundamental Theorem, its uniqueness
  clause, their cycle and torus corollaries, and the parent-Hamiltonian
  support, rank and one-dimensionality results on general graphs) take this
  structure; the span and kernel descriptions of the parent ground space keep
  `IsVertexInjective` alone.

#### `TNLean.PEPS.Tensor.IsIsometric`

- **Declaration:** `TNLean.PEPS.Tensor.IsIsometric (A : Tensor Γ d) : Prop`, a
  structure with fields `bondDim_pos : ∀ e, 0 < A.bondDim e` and `isometry`.
- **Defined in:**
  `TNLean/PEPS/ParentHamiltonian/Injective/IsometricParentStability.lean`.
- **Meaning:** no bond space is zero, and at every vertex the physical vectors
  indexed by incident virtual configurations are orthonormal. The site tensors
  are normalized; a constant factor does not change the regional ground spaces.
- **Source:** arXiv:2011.12127, Section IV.C.3, line 2256; the injective case of
  `G`-isometry, arXiv:1001.3807, Definition `def:iso:isopeps`.
- **Sanctioned bridges:** `TNLean.PEPS.Tensor.IsIsometric.isInjective`.
- **Caveat:** `TNLean.PEPS.IsGIsometric` constrains one map on the invariant
  subspace of a representation and allows a positive factor.

#### `TNLean.PEPS.NormalPEPSPairHypotheses`

- **Declaration:** `TNLean.PEPS.NormalPEPSPairHypotheses (A B : Tensor G d)`, a
  structure extending `NormalPEPSBlockingHypotheses` at the doubly injective
  assignment of `A` and `B`, with fields `bondDim_pos_left` and
  `bondDim_pos_right`.
- **Defined in:** `TNLean/PEPS/FundamentalTheorem/Normal/NormalBondDimension.lean`.
- **Meaning:** two normal PEPS tensors in the setting of the general normal
  Fundamental Theorem: shared edge blockings and one-site comparison regions,
  each region injective for both tensors, and every virtual bond space of both
  tensors nonzero.
- **Source:** arXiv:1804.04964 §4, theorem labelled `normal`,
  `Papers/1804.04964/paper_normal.tex:1576-1583`, with normality as defined at
  line 1318; the nonzero bond spaces are recorded as a Local fix in
  `docs/paper-gaps/peps_injective_ft_section3_route.tex`.
- **Sanctioned bridges:** the structure projections and the structure-instance
  constructor.
- **Caveat:** it carries data (the blocking regions), so it is a `Type`, not a
  `Prop`. The one-edge and coherent-frame steps keep explicit positivity,
  because they see their tensors only through blocking data.

#### Regional conditions on a vector

- **Declarations:** `TNLean.PEPS.SatisfiesRegionCondition A R ψ` and
  `TNLean.PEPS.IsBoundaryCoefficient A R ψ X`, in
  `TNLean/PEPS/ParentHamiltonian/Normal/RegionGluing.lean`; the relation
  `TNLean.PEPS.AverageEq s f g`, in
  `TNLean/PEPS/ParentHamiltonian/Normal/BondAverage.lean`;
  `TNLean.PEPS.IsGridChart Γ φ B₁ B₂`, in
  `TNLean/PEPS/ParentHamiltonian/Normal/GridGrowth.lean`; and
  `TNLean.PEPS.SatisfiesOpenedRegionCondition A R F q ψ` and
  `TNLean.PEPS.IsOpenedCoefficient A R F q ψ X`, in
  `TNLean/PEPS/ParentHamiltonian/Normal/OpenedRegion.lean`.
- **Meaning:** all slices of `ψ` over the region `R` lie in the regional ground
  space of `A`; `X` is a function of the labels of the bonds leaving `R` and of
  the sites outside `R` whose contraction with `R` is `ψ`; `f` and `g` have the
  same average over the labels of the bonds in `s`; `φ` places a `B₁ × B₂`
  rectangle of integer points injectively in `Γ` so that adjacent sites share a
  coordinate. The opened versions concern the region `R` cut open along the
  internal bonds `q`: the ends of these bonds in `F` and in `R \ F` are separate
  boundary labels.
- **Source:** arXiv:2011.12127, Section IV.C,
  `Papers/2011.12127/TN-Review-main.tex:2003-2011,2048-2095`.
- **Sanctioned bridges:** `TNLean.PEPS.mem_regionParentGroundSpace_iff` identifies
  the common ground space of a family of regions with the vectors satisfying all
  their conditions; `TNLean.PEPS.SatisfiesRegionCondition.exists_isBoundaryCoefficient`
  supplies the coefficient. `TNLean.PEPS.SatisfiesRegionCondition.opened` passes to
  the region cut open, and `TNLean.PEPS.satisfiesRegionCondition_of_seams` returns
  from all cuts of a cyclic arrangement.
- **Caveat:** a boundary coefficient is not unique unless the region is injective.

#### Fixed-lattice normal tensor hypotheses

- **Declarations:** four `Prop` structures, each extending a region-family
  hypothesis at `regionInjectivityDataOf A` with the field
  `bondDim_pos : ∀ e, 0 < A.bondDim e`:
  - `TNLean.PEPS.IsNormalCycleArcMPS L A`, extending
    `NormalCycleArcInjectivityHypotheses`, in
    `TNLean/PEPS/FundamentalTheorem/Cycle/CycleFundamentalTheorem.lean`;
  - `TNLean.PEPS.IsNormalTorusRectanglePEPS A`, extending
    `NormalTorusRectangleInjectivityHypotheses`, in
    `TNLean/PEPS/Injectivity/Normal/NormalSquareInjectivity.lean`;
  - `TNLean.PEPS.IsNormalSquareLatticeRectanglePEPS A`, extending
    `NormalSquareLatticeRectangleInjectivityHypotheses`, in
    `TNLean/PEPS/FundamentalTheorem/Normal/NormalSquareUnconditionalFundamentalTheorem.lean`;
  - `TNLean.PEPS.IsNormalTorusArcWindowPEPS L K A`, extending
    `NormalTorusArcWindowInjectivityHypotheses`, in
    `TNLean/PEPS/FundamentalTheorem/Torus/Window/WindowComplement.lean`.
- **Meaning:** one normal tensor in the setting of a fixed-lattice corollary:
  the source's injective blocks (`L` consecutive sites on the closed chain,
  `2 × 3` and `3 × 2` rectangles on the torus or the open square lattice,
  cyclic `L × K` windows on the torus), with every virtual bond space nonzero.
- **Source:** arXiv:1804.04964 §3, `Papers/1804.04964/paper_normal.tex`: the
  closed-chain corollary at lines 1597-1622, Theorem 3 at lines 1453-1471, and
  the window corollary at lines 2297-2318; the nonzero bond spaces are recorded
  as a Local fix in `docs/paper-gaps/peps_injective_ft_section3_route.tex`.
- **Sanctioned bridges:** the structure projections and the anonymous
  constructor; `TNLean.PEPS.IsNormalCycleArcMPS.pairHypotheses` builds
  `NormalPEPSPairHypotheses` on the cycle, and
  `TNLean.PEPS.IsNormalTorusRectanglePEPS.isNormalTorusArcWindowPEPS` reads
  injective `2 × 3` rectangles as injective cyclic windows.
- **Caveat:** the region-family structures they extend are indexed by an
  injectivity assignment, not by a tensor, so they cannot carry the
  convention themselves. The source-facing existence, bond-dimension and
  uniqueness theorems take the tensor structures and state no separate
  positivity; this includes the torus uniqueness clauses
  `fundamentalTheorem_normalSquarePEPS_unique` (the first tensor through
  `IsNormalTorusRectanglePEPS`) and
  `torusGauge_unique_scalar_of_normalArcWindows` (the second tensor through
  `IsNormalTorusArcWindowPEPS`). Internal steps that see a tensor only through
  region data, such as `absorbedGauge_unique_scalar_of_region`, keep
  explicit positivity, because injectivity of regions does not force nonzero
  bonds; the source-facing theorems supply it.

#### `TNLean.PEPS.RegionBlockedTensorInjective`

- **Declaration:**
  `TNLean.PEPS.RegionBlockedTensorInjective (A : Tensor G d) (R : Finset V) : Prop`.
- **Defined in:** `TNLean/PEPS/Tensor/Region/RegionBlock.lean`.
- **Meaning:** the blocked tensor family indexed by virtual configurations on
  the boundary of `R` is linearly independent.
- **Source:** arXiv:1804.04964 §3, contraction and union of injective regions,
  `Papers/1804.04964/paper_normal.tex:1205-1210` and Lemma
  `injective_union`, lines 1324--1402.
- **Sanctioned bridges:**
  `TNLean.PEPS.regionBlockedTensorInjective_of_isVertexInjective` and
  `TNLean.PEPS.regionBlockedTensorInjective_union_disjoint`.
- **Caveat / paper gap:** both bridges require all virtual bond dimensions to be
  positive. Without that hypothesis an interior zero-dimensional bond can make
  the blocked tensor vanish. This source assumption and the failure without it
  are recorded in
  `docs/paper-gaps/peps_injective_ft_section3_route.tex`. Never cite either
  bridge as unconditional.

#### `TNLean.PEPS.HasConjugateEdgeInsertion`

- **Declaration:**
  `TNLean.PEPS.HasConjugateEdgeInsertion (A B : Tensor G d) (e : Edge G) : Prop`.
- **Defined in:** `TNLean/PEPS/FundamentalTheorem/Torus/TorusEdgeGaugeCovariance.lean`.
- **Meaning:** the bond dimensions of `A` and `B` at `e` agree, and for one invertible matrix `Z`
  and one region containing the first stored endpoint of `e` and not the second, inserting `M`
  into `A` and `Z M Z⁻¹` into `B` gives the same coefficients.
- **Source:** arXiv:1804.04964 §3, Lemma `inj_isomorph`,
  `Papers/1804.04964/paper_normal.tex:377-457`.
- **Sanctioned bridges:** `TNLean.PEPS.HasConjugateEdgeInsertion.of_transport` and
  `TNLean.PEPS.exists_torusCovariantAbsorbedGaugeFamily_of_referenceEdges`.
- **Missing equivalences / caveat:** the region is existential and need not be injective, so the
  predicate alone does not determine `Z` up to a scalar.

#### `TNLean.PEPS.IsCheckerboardPlaquette`

- **Declaration:**
  `TNLean.PEPS.IsCheckerboardPlaquette (R : Finset (TorusVertex width height)) (p : TorusVertex width height) : Prop`.
- **Defined in:** `TNLean/PEPS/Examples/CZX/CZXArbitraryRegionDensity.lean`.
- **Meaning:** plaquette `p` is a four-valent checkerboard pinch of region `R`,
  meaning its four corner sites alternate between membership in `R` and its
  complement.
- **Source:** arXiv:2011.12127, Appendix A (`Papers/2011.12127/TN-Review-main.tex`,
  CZX boundary-operator analysis); recorded in
  `docs/paper-gaps/rmp_peps_czx_boundary_chain.tex`.
- **Role / separation:** excluding checkerboard pinches is necessary and
  sufficient for the open-region PEPS map range to equal the actual reduced
  density support (`range_openRegionMap_eq_range_czxRegionBoundaryMatrix_of_noCheckerboard`),
  while the two-site checkerboard corner `czxCheckerboardCorner` exhibits a
  strict rank separation
  (`rank_czxNormalizedRegionReducedDensity_lt_finrank_openRegionMap_czxCheckerboardCorner`).

#### `TNLean.PEPS.IsGInjective`

- **Declaration:**
  `TNLean.PEPS.IsGInjective (ρ : Representation ℂ G W) (T : W →ₗ[ℂ] P) : Prop`.
- **Defined in:** `TNLean/Algebra/GInjective.lean`.
- **Meaning:** the virtual-to-physical map `T = 𝒫(A)` is invariant under `ρ`
  and injective on the `ρ`-invariant subspace.
- **Source:** arXiv:1001.3807, Definition `def:2d-Ug-inj`,
  `Papers/1001.3807/paper_v3.tex:1278-1296`.
- **Sanctioned bridges:** `TNLean.PEPS.isGInjective_iff_exists_leftInverse`
  (the source's left inverse with `L 𝒫(A) = Π_U`, for finite `G`),
  `TNLean.PEPS.isGInjective_trivial_iff` (trivial `ρ`: injectivity of `T`), and
  `TNLean.PEPS.siteMap_injective_iff` (injectivity of the map of a four-leg
  site tensor is linear independence of its physical vectors, the vertex-wise
  condition of `IsVertexInjective`).
- **Caveat / paper gap:** the source requires `ρ` semi-regular; here `ρ` is a
  parameter and each instance names its representation. Recorded in
  `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`. No bridge yet
  connects `IsGInjective` of a site map to `IsVertexInjective` of the torus PEPS
  `torusSiteTensor`.
- **Related scope note:** `docs/formalization/g-injective-mixed-projector-area-law.md`
  records the paper-proof mixed ground-projector max-information/area-law bounds
  and exact projector PEPO derived from the torus `IsGInjective` ground-space
  classifications.

#### `Representation.IsSemiRegular`

- **Declaration:** `Representation.IsSemiRegular (ρ : Representation ℂ G V) : Prop`,
  for `G : Type u`.
- **Defined in:** `QICLean/Representation/Character/Delta.lean`.
- **Meaning:** every finite-dimensional irreducible complex representation of
  `G` on a type in the universe of `G` admits a nonzero intertwining map into
  `ρ`.
- **Source:** arXiv:1001.3807, Definition 4.5,
  `Papers/1001.3807/paper_v3.tex:1010-1013`.
- **Sanctioned bridges:** `Representation.isSemiRegular_leftRegular` (the
  left-regular representation is semi-regular) and
  `Representation.irreducibleCharacters_eq_leftRegular_of_isSemiRegular` (a
  semi-regular representation has the irreducible characters of the regular
  representation), used in
  `Representation.trace_inv_comp_comp_deltaOperator_of_isSemiRegular`
  (Lemma 4.6).
- **Caveat:** irreducible representations of a finite group are
  finite-dimensional, so the restriction to finite-dimensional ones loses
  nothing; the universe restriction suffices because every irreducible
  representation is equivalent to one on a coordinate space. The trace
  identities of Lemmas 4.4 and 4.6 are stated with `ρ(h⁻¹)` in place of the
  source's `U_h†`; the two agree for unitary representations.

#### `TNLean.PEPS.IsGIsometric`

- **Declaration:** `TNLean.PEPS.IsGIsometric (ρ : Representation ℂ G (ι → ℂ))
  (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : Prop`.
- **Defined in:** `TNLean/Algebra/GInjective.lean`.
- **Meaning:** `IsGInjective ρ T` and `⟪T x, T y⟫ = c ⟪x, y⟫` for invariant
  `x, y` and one constant `c > 0`.
- **Source:** arXiv:1001.3807, Definition `def:iso:isopeps`,
  `Papers/1001.3807/paper_v3.tex:1692-1697`.
- **Caveat / paper gap:** the source asks for the left-regular representation
  and for `𝒫(A)` to be unitary between its domain and range, that is `c = 1`;
  the factor `c` absorbs the missing normalization of the source's
  quantum-double tensor (`c = |G|`), and the rescaling `T / √c` gives the
  printed notion. Recorded in
  `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.

#### `TNLean.PEPS.IsGIsometricMPS`

- **Declaration:** `TNLean.PEPS.IsGIsometricMPS (A : ι → Module.End ℂ (MonoidAlgebra ℂ G)) : Prop`.
- **Defined in:** `TNLean/PEPS/Injectivity/GInjective/GIsometric.lean`.
- **Meaning:** an MPS tensor with bond space `ℂ[G]` carrying the left-regular
  representation `L_g`, invariant (`L_g A^i L_g⁻¹ = A^i`), with
  `𝒫(A†) 𝒫(A) = c σ` for one constant `c > 0`, where `𝒫(A†)|i⟩ = (A^i)†` and
  `σ` is the twirl onto the commutant.
- **Source:** arXiv:1001.3807, Definition `def:iso:isopeps` in the form
  `𝒫(A)⁻¹ = 𝒫(A†)`, `Papers/1001.3807/paper_v3.tex:1668-1700`.
- **Sanctioned bridges:** `TNLean.PEPS.IsGIsometricMPS.isGInjective` (G-injectivity for
  the conjugation action of the left-regular representation);
  `TNLean.PEPS.IsGIsometricMPS.concatTensor` (Lemma 6.2 in one dimension).
- **Caveat / paper gap:** the constant `c` is the normalization Local fix of
  `IsGIsometric`. No bridge to the coordinate-space `IsGIsometric` is stated:
  the virtual system here is `End ℂ[G]` rather than a coordinate space.
  Recorded in `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.


#### `TNLean.PEPS.IsMultigraphRegionFlat`

- **Declaration:** `TNLean.PEPS.IsMultigraphRegionFlat tail head R α : Prop`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Regular/RegularMultigraphParentCommutation.lean`.
- **Meaning:** Regional flatness of a local half-edge group configuration `α` on a vertex region `R` of a finite directed multigraph `(V, E, tail, head)`: there exists a vertex gauge `k : R → G` with `(k (tail e))⁻¹ * α (tail e) (e, false) = (k (head e))⁻¹ * α (head e) (e, true)` on every internal edge `e` of `R` (including parallel edges and self-loops).
- **Source:** Schuch, Cirac, and Pérez-García, arXiv:1001.3807, Theorem 6.12 (multigraph generalization).

#### `TNLean.PEPS.IsMultigraphGlobalRegionFlat`

- **Declaration:** `TNLean.PEPS.IsMultigraphGlobalRegionFlat tail head R α : Prop`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Regular/RegularMultigraphParentCommutation.lean`.
- **Meaning:** Global half-edge flatness on `Endpoint E → G` for a vertex region `R` of a finite directed multigraph `(V, E, tail, head)`: there exists `k : R → G` with `(k (tail e))⁻¹ * α (e, false) = (k (head e))⁻¹ * α (e, true)` on every internal edge `e` of `R` (on a self-loop `tail e = head e ∈ R`, this forces `α (e, false) = α (e, true)` via `TNLean.PEPS.IsMultigraphGlobalRegionFlat.selfLoop_eq`).
- **Source:** Schuch, Cirac, and Pérez-García, arXiv:1001.3807, Theorem 6.12 (multigraph generalization).
#### `TNLean.PEPS.IsTorusDimerCovering`

- **Declaration:**
  `TNLean.PEPS.IsTorusDimerCovering (right up : TorusVertex width height → Bool) : Prop`.
- **Defined in:** `TNLean/PEPS/Examples/RVB.lean`.
- **Meaning:** the edges marked by `right` (the edge from `v` to its right
  neighbour) and `up` (the edge from `v` to its upper neighbour) form a
  nearest-neighbour dimer covering of the torus: every site lies on exactly one
  marked edge among its top, right, down and left edges.
- **Source:** arXiv:2011.12127, Appendix A, "The RVB state",
  `Papers/2011.12127/TN-Review-main.tex:2440-2448` ("all ways of covering the
  lattice with nearest neighbor singlets").
- **Sanctioned bridges:** `TNLean.PEPS.stateCoeff_rvbPEPS`, which writes the
  RVB PEPS as the sum over dimer coverings of the product of singlets on the
  covered edges.
- **Caveat:** the bridge is stated for tori of width and height at least three.
  At width or height two the right and left edges of a site coincide in the
  simple torus graph, so the predicate no longer counts the source's
  multigraph coverings; recorded in
  `docs/paper-gaps/rmp_peps_examples_small_torus.tex`.

#### `TNLean.PEPS.IsTorusParallelSection` and `TNLean.PEPS.IsTorusFlat`

- **Declarations:**
  `TNLean.PEPS.IsTorusParallelSection (a b f : TorusVertex width height → G) : Prop`
  and `TNLean.PEPS.IsTorusFlat (a b : TorusVertex width height → G) : Prop`.
- **Defined in:** `TNLean/PEPS/Graph/Holonomy/TorusParallelSection.lean`.
- **Meaning:** `f` is a parallel section of the horizontal transports `a` and
  the vertical transports `b` if `f (x + 1, y) = a (x, y) * f (x, y)` and
  `f (x, y + 1) = b (x, y) * f (x, y)` at every site; `a, b` are flat if
  `b (x + 1, y) * a (x, y) = a (x, y + 1) * b (x, y)` around every elementary
  square.
- **Source:** project combinatorics for the coloring superposition of
  arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex:2914-2923`; no source
  predicate.
- **Sanctioned bridges:** `TNLean.PEPS.exists_isTorusParallelSection_iff`
  (sections exist exactly for flat transports with trivial holonomy around the
  row and the column through the origin),
  `TNLean.PEPS.card_isTorusParallelSection` (there are `|G|` sections or none),
  `TNLean.PEPS.isTorusFlat_iff_bond` (flatness of `(p.1, fun v ↦ (p.2 v)⁻¹)` in
  terms of the torus bond-product commutation law in
  `TNLean/PEPS/Injectivity/TorusSector/TorusBondFlatConnection.lean`), and the
  bond-gauge closure equivalences `TNLean.PEPS.isTorusFlat_torusBondGauge_iff`,
  `TNLean.PEPS.isTorusFlat_closure_iff`, and
  `TNLean.PEPS.isTorusFlat_iff_exists_eq_gauge_closure`.

#### `TNLean.PEPS.IsQuantumDoubleGaussLaw` and `TNLean.PEPS.IsQuantumDoubleTrivialHolonomy`

- **Declarations:**
  `TNLean.PEPS.IsQuantumDoubleGaussLaw (s : TorusVertex width height → G × G × G × G) : Prop`
  and `TNLean.PEPS.IsQuantumDoubleTrivialHolonomy s : Prop`.
- **Defined in:** `TNLean/PEPS/Examples/QuantumDouble/QuantumDouble.lean`.
- **Meaning:** for the four physical spins `(s₁, s₂, s₃, s₄)` (top left, top
  right, bottom right, bottom left) of each site of the dual quantum-double
  network, Gauss' law is the vertex rule `s₂ s₁ = s₃ s₄` at every site together
  with the plaquette rule
  `s₁(v + (1, 0)) s₂(v) = s₄(v + (1, 1)) s₃(v + (0, 1))` around every corner;
  trivial holonomy asks that the ordered products of the transports
  `s₂ s₁` along the row `y = 0` and `s₄(v + (0, 1))⁻¹ s₁(v)` along the column
  `x = 0` are the identity.
- **Source:** arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex:2918-2921` (local
  and plaquette terms of the Hamiltonian), and arXiv:2011.12127,
  `Papers/2011.12127/TN-Review-main.tex:2452` (Gauss' law).
- **Sanctioned bridges:** `TNLean.PEPS.stateCoeff_quantumDoubleDualPEPS` (the
  coefficient of the contracted dual network is `|G|` on configurations obeying
  both predicates and `0` elsewhere).
- **Caveat:** the review identifies the network with the superposition of all
  Gauss-law configurations; on the torus only the trivial-holonomy sector
  occurs, and the bridge is stated for width and height at least three.
  Recorded in `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex` and
  `docs/paper-gaps/rmp_peps_examples_small_torus.tex`.

#### Actual CZX simple dual-boundary and rectangle coordinates

- **Declarations:** `TNLean.PEPS.SimpleDualBoundary`,
  `TNLean.PEPS.SimpleDualBoundary.coordinatesEquiv`,
  `TNLean.PEPS.SimpleDualBoundary.effectiveBoundaryConfig`,
  `TNLean.PEPS.SimpleDualBoundary.boundaryMatrix`,
  `TNLean.PEPS.czxRectangleSimpleDualBoundary`, and
  `TNLean.PEPS.czxWrappingRectangleSimpleDualBoundary`.
- **Defined in:** `TNLean/PEPS/Examples/CZX/CZXSimpleRegionBoundary.lean` and
  `TNLean/PEPS/Examples/CZX/CZXSimpleRegionSupport.lean`, specialized to
  bounded and cyclic coordinate rectangles in
  `TNLean/PEPS/Examples/CZXRectangleBoundary.lean`.
- **Meaning:** clockwise crossing-bond coordinates reverse the native
  bottom/left pairs (`czxBoundaryNeedsSwap`). Effective bits `c` impose the
  adjacent-pair constraint `(c_i,c_(i+1))`; the matrix column is the actual
  incident-only open-region contraction at that native boundary assignment,
  without an extra scalar.
- **Source:** Chen, Liu and Wen, arXiv:1106.4752, Section IV, boundary discussion
  lines 330–345 and 377–385; arXiv:2011.12127, Appendix A, printed CZX tensors.
- **Sanctioned bridges:** `TNLean.PEPS.SimpleDualBoundary.range_openRegionMap`
  identifies the exact span of the effective columns; `TNLean.PEPS.SimpleDualBoundary.regionPhysicalProductMatrix_boundaryMatrix_review`
  (specialized to `regionPhysicalProductMatrix_czxRectangle_review` and
  `regionPhysicalProductMatrix_czxWrappingRectangle_review`) identifies the
  physical symmetry with the printed boundary operator; and
  `TNLean.PEPS.SimpleDualBoundary.range_regionReducedDensity` (specialized to
  `range_regionReducedDensity_czxRectangle` and
  `range_regionReducedDensity_czxWrappingRectangle`) identifies the reduced
  density support and rank `2^P` (both before and after trace normalization).
- **Caveats:** torus periods are at least three (`width, height ≥ 3`); the
  effective dimension is `2^P`, not the unconstrained virtual dimension `4^P`.
  The printed operator's ordering sign disappears because every torus region
  perimeter is even (`even_card_regionBoundaryEdges`); normalized bra-ket
  factors are not silently substituted. Arbitrary regions (including
  checkerboard corners and full-width cylinders) and exact flat-spectrum
  entropies are handled in `CZXArbitraryRegionDensity.lean` and
  `CZXCylinderBoundary.lean`. See `docs/paper-gaps/rmp_peps_czx_boundary_chain.tex`.

#### `TNLean.PEPS.IsFermionicCovariance`, `TNLean.PEPS.IsPureFermionicCovariance`, `TNLean.PEPS.IsMomentumFermionicCovariance`, and `TNLean.PEPS.IsPureMomentumCovariance`

- **Declarations:** `TNLean.PEPS.IsFermionicCovariance (Γ : Matrix ι ι ℝ) : Prop`,
  `TNLean.PEPS.IsPureFermionicCovariance (Γ : Matrix ι ι ℝ) : Prop`,
  `TNLean.PEPS.IsMomentumFermionicCovariance (G : Matrix ι ι ℂ) : Prop`, and
  `TNLean.PEPS.IsPureMomentumCovariance (G : Matrix ι ι ℂ) : Prop`.
- **Defined in:** `TNLean/PEPS/Examples/GaussianFermionic/ChiralGaussianPEPS.lean`.
- **Meaning:** real Majorana covariance matrices satisfy `Γᵀ = -Γ` and
  `1 - Γ * Γᵀ ≥ 0`, and are pure when `Γᵀ = -Γ` and `Γ ^ 2 = -1`. Complex
  momentum-space fermionic covariance matrices satisfy `Gᴴ = -G` and
  `1 - G * Gᴴ ≥ 0`, and are pure when `Gᴴ = -G` and `G ^ 2 = -1`.
- **Source:** Cirac, Pérez-García, Schuch, and Verstraete, arXiv:2011.12127,
  Appendix A, "Free fermionic and chiral PEPS" (`TN-Review-main.tex:2538-2552`),
  and Wahl, Haßler, Tu, Cirac, and Schuch, arXiv:1405.0447
  (`resubmit_v05.tex:172-195, 1030-1050`).
- **Sanctioned bridges:** `TNLean.PEPS.IsPureFermionicCovariance.isFermionicCovariance` and
  `TNLean.PEPS.IsPureMomentumCovariance.isMomentumFermionicCovariance` (purity implies the
  general covariance inequality with `Γ * Γᵀ = 1` / `G * Gᴴ = 1`),
  `gaussianSchurReal_isPureFermionicCovariance` and
  `gaussianSchur_isPureMomentumCovariance` (purity preservation under real and
  momentum-space Gaussian Schur-complement contractions), and
  `chiralFiducialCov_isPure`, `chiralBondCov_isPure`, and
  `chiralPhysicalCov_isPure` (purity of the `χ = 1` chiral Gaussian fermionic
  PEPS fiducial, bond, and physical covariance matrices).
- **Caveat:** Appendix A of arXiv:2011.12127 (`TN-Review-main.tex:2548-2549`)
  omits the off-diagonal minus sign in each `2 × 2` block of `ω(k)`;
  `chiralBondCov` uses the anti-Hermitian pure bond covariance `-G_ω(k)` of
  arXiv:1405.0447. Recorded in
  `docs/paper-gaps/rmp_chiral_gaussian_peps_bond_sign.tex`.

#### `TNLean.PEPS.IsTorusLabelledPlaquetteParent`

- **Declaration:** `TNLean.PEPS.IsTorusLabelledPlaquetteParent a q P : Prop`, for a four-leg
  site tensor `a`, plaquette `q : TorusVertex width height` (`width, height ≥ 2`), and operator
  `P` on the four-corner plaquette region `torusLabelledPlaquetteRegion q`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledPlaquetteParent.lean`.
- **Meaning:** `P` is positive semidefinite and its kernel equals the local four-corner
  labelled-bond plaquette ground space `torusLabelledPlaquetteGroundSpace a q`, spanned by
  contracting `a` over the four internal labelled bonds of `q` with identity bond weights over
  every open perimeter assignment.
- **Source:** Schuch, Cirac, and Pérez-García, arXiv:1001.3807, Section 5 and Lemma 6.14
  (`Papers/1001.3807/paper_v3.tex`), extended to parallel-bond small tori (`w, h ≥ 2`).
- **Sanctioned bridges:** `isTorusLabelledPlaquetteParent_projector` (canonical orthogonal
  projector onto `(torusLabelledPlaquetteGroundSpace a q)ᗮ`),
  `place_torusLabelledPlaquetteProjector_eq_canonicalRegionParent` (exact agreement with
  simple-graph `canonicalRegionParentInteraction` for `w, h ≥ 3`),
  `torusLabelledPlaquetteParent_annihilates_of_holonomy_eq_one`,
  `TNLean.PEPS.IsGIsometric.torusLabelledDualFlux_plaquetteParent_detects_endpoint`,
  `TNLean.PEPS.IsGIsometric.torusLabelledPlaquetteHamiltonian_commutingClosure_iff`,
  `TNLean.PEPS.IsGInjective.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular`,
  `TNLean.PEPS.IsGInjective.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular`,
  `TNLean.PEPS.IsGInjective.torusLabelledPlaquetteHamiltonian_commutingClosure_iff_of_isSemiRegular`,
  and their regular specializations in `TorusLabelledParentGroundSpace.lean` (extending SCP10
  Theorems 5.7 and 5.9 to all `w, h ≥ 2` and semi-regular representations under `IsGInjective`
  alone, without unitarity or `G`-isometry).

#### `TNLean.PEPS.IsTorusLabelledDependentPlaquetteParent`

- **Declaration:** `TNLean.PEPS.IsTorusLabelledDependentPlaquetteParent D A q P : Prop`, for
  link-dependent virtual alphabets `D`, site-dependent physical alphabets `Phys`, nonuniform
  site tensors `A : (v : TorusVertex width height) → LocalConfig ... D v → Phys v → ℂ`,
  plaquette `q : TorusVertex width height`, and operator `P` on the dependent regional
  configuration space `ManyBody.RegionConfig Phys (torusLabelledPlaquetteRegion q)`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledNonuniformParent.lean`.
- **Meaning:** `P` is positive semidefinite and its kernel equals the local labelled-bond
  plaquette ground space `torusLabelledDependentPlaquetteGroundSpace D A q`, spanned by
  contracting `A` over the internal labelled bonds of `q` with identity bond weights over every
  open perimeter assignment. Unlike the uniform predicate `IsTorusLabelledPlaquetteParent`
  (which assumes one shared virtual alphabet, one shared physical alphabet, and one repeated
  four-leg tensor `a`), this predicate operates directly on `ManyBody.Config Phys` with
  link-dependent virtual dimensions/representations and site-dependent tensors/physical spaces
  without physical zero-padding.
- **Source:** Schuch, Cirac, and Pérez-García, arXiv:1001.3807, Section 5 and Theorems 5.5, 5.7,
  and 5.9 (`Papers/1001.3807/paper_v3.tex`, lines 1424–1621), lifted from simple-graph
  `w, h ≥ 3` tori to parallel-bond labelled tori for all `w, h ≥ 2`.
- **Sanctioned bridges:** `TNLean.PEPS.isTorusLabelledDependentPlaquetteParent_projector`
  (canonical orthogonal projector onto `(torusLabelledDependentPlaquetteGroundSpace D A q)ᗮ`),
  `TNLean.PEPS.torusLabelledDependentCommutingClosureSpan_le_parentKernel`,
  `TNLean.PEPS.ker_torusLabelledDependentPlaquetteParent_eq_commutingClosureSpan`,
  `TNLean.PEPS.finrank_ker_torusLabelledDependentPlaquetteParent`,
  `TNLean.PEPS.finrank_ker_torusLabelledDependentPlaquetteParent_eq_sum_card_centralizer`,
  `TNLean.PEPS.torusLabelledDependentPlaquetteHamiltonian_commutingClosure_iff`, and
  `TNLean.PEPS.ker_and_finrank_torusLabelledDependentPlaquetteProjector`.
- **Scope:** The definition accepts any positive periods (`[NeZero width] [NeZero height]`),
  while the parent-kernel classification theorems require `2 ≤ width` and `2 ≤ height` (with
  period-1 self-loop incidence remaining outside scope, as recorded in
  `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`).

#### `TNLean.PEPS.IsTorusLabelledCheckerboardColoring`

- **Declaration:** `TNLean.PEPS.IsTorusLabelledCheckerboardColoring c : Prop`, for a vertex
  coloring `c : TorusVertex width height → Bool`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledNonuniformParent.lean`.
- **Meaning:** Every labelled bond `e : TorusLabelledBond width height` connects endpoints of
  opposite color (`c (torusLabelledBondTail e) ≠ c (torusLabelledBondHead e)`), i.e. a proper
  two-coloring (bipartition) of the labelled torus multigraph.
- **Source:** Schuch, Cirac, and Pérez-García, arXiv:1001.3807, Section 7.1 (binary Kitaev
  checkerboard sublattice partition, `Papers/1001.3807/paper_v3.tex`), formalizing the parity
  obstruction recorded in `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
- **Sanctioned bridges:** `TNLean.PEPS.torusLabelledCheckerboardColoring` (canonical parity
  coloring on even-by-even tori), `TNLean.PEPS.isTorusLabelledCheckerboardColoring_parity`,
  `TNLean.PEPS.exists_torusLabelledCheckerboardColoring_iff` (existence holds iff
  `Even width ∧ Even height`), `TNLean.PEPS.not_exists_torusLabelledCheckerboardColoring_of_odd`,
  `TNLean.PEPS.exists_torusGraph_twoColoring_iff` (equivalence with proper two-colorings of the
  simple torus graph `torusGraph`), and
  `TNLean.PEPS.torusLabelledCheckerboardColoring_kitaevPeriodicTilingEquiv` (identification with
  the Kitaev sublattice partition on `(2 * width) × (2 * height)`).
- **Scope:** The biconditional `exists_torusLabelledCheckerboardColoring_iff` and odd-period
  obstruction require positive periods (`[NeZero width] [NeZero height]`), and the simple-graph
  equivalence `exists_torusGraph_twoColoring_iff` requires `2 ≤ width` and `2 ≤ height` (since
  period `1` has self-loops on the labelled multigraph that are absent from `torusGraph`).

#### `TNLean.PEPS.IsToricCodeBondCompatible`

- **Declaration:** `IsToricCodeBondCompatible σ`.
- **Defined in:** `TNLean/PEPS/Examples/ToricCode/ToricCodeTorusAmplitudes.lean`.
- **Meaning:** the virtual labels determined by the physical spins match on
  every oriented horizontal and vertical bond: the left label of the right
  neighbor equals the current right label, and the bottom label of the upper
  neighbor equals the current top label.
- **Source:** the literal primal toric-code tensor in the review,
  `Papers/2011.12127/TN-Review-main.tex`, lines 2451–2465,
  equation `eq:app:tcode-rep-primal`, and the torus closure construction of
  Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 5.9.
- **Sanctioned bridges:** `toricCodeTorusState_apply` gives the exact support
  indicator times the seam phases; `toricCodeTorusState_one_one_apply` is
  the identity-closure indicator; `toricCodeTorusState_ne_zero_iff` identifies
  this predicate with nonvanishing for each of the four closures.
- **Caveats:** this is a physical-configuration support condition for the
  oriented-bond contraction. Its native simple-graph interpretation uses
  both torus periods at least three; smaller positive periods are algebraic
  extensions. It does not assert parent-Hamiltonian kernel membership or
  kernel spanning, and it imposes no additional normalization factor.

#### `TNLean.PEPS.PairConjugacyClass.IsCommuting`

- **Declaration:**
  `TNLean.PEPS.PairConjugacyClass.IsCommuting (C : PairConjugacyClass G) : Prop`.
- **Defined in:** `TNLean/PEPS/Injectivity/Closure/PairConjugacy.lean`.
- **Meaning:** the representatives `(g, h)` of a class of pairs under
  simultaneous conjugation commute. Commutation is invariant under
  simultaneous conjugation, so the predicate is well defined on classes.
- **Source:** arXiv:1001.3807, Theorem 5.9 (`thm:2d:gs-struct`),
  `Papers/1001.3807/paper_v3.tex:1582-1621`, where the torus closures are
  indexed by commuting pairs up to simultaneous conjugation.
- **Sanctioned bridges:**
  `TNLean.PEPS.PairConjugacyClass.isCommuting_pairConjugacyClass` (the class of
  `p` is commuting exactly when `Commute p.1 p.2`); the subtype
  `TNLean.PEPS.CommutingPairConjugacyClass` indexes the sector families such as
  `TNLean.PEPS.IsGInjective.linearIndependent_torusGClosureClass_commuting_of_isSemiRegular`.
- **Caveat:** the independence theorem
  `TNLean.PEPS.IsGInjective.linearIndependent_torusGClosureClass_of_isSemiRegular`
  holds for all classes, commuting or not. Commutation is required to move the
  closure seams without changing the vector
  (`TNLean.PEPS.torusBondNetwork_closureAt_eq_torusGClosure` assumes
  `Commute g h`), and hence by every common-density statement built on seam
  deformation; it is also the source's ground-space condition, whose
  identification with the parent-Hamiltonian ground space is not formalized
  (see `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`).

#### `TNLean.PEPS.IsTorusClosureCompatible` and `TNLean.PEPS.IsTorusNonseamCompatible`

- **Declarations:**
  `TNLean.PEPS.IsTorusClosureCompatible (g h g' h' : G) (q : TorusVertex width height → G) : Prop`
  and `TNLean.PEPS.IsTorusNonseamCompatible (q : TorusVertex width height → α) : Prop`.
- **Defined in:** `TNLean/PEPS/Graph/Holonomy/RegularTorusCompatibility.lean`.
- **Meaning:** in the overlap of a bra network closed by `(g, h)` with a ket
  network closed by `(g', h')`, `IsTorusClosureCompatible g h g' h' q` says that
  the site translations `q v` carry the ket labels to the bra labels across
  every horizontal and vertical bond, where the closure element is inserted
  only on the bonds crossing the two seams. For a constant `q = x` this is
  `h x = x h'` and `g x = x g'`, that is, `x` conjugates `(g', h')` to `(g, h)`.
  `IsTorusNonseamCompatible q` says that neighbouring labels agree across every
  bond that does not cross a seam.
- **Source:** arXiv:1001.3807, `eq:2d:peps-with-ug-uh`,
  `Papers/1001.3807/paper_v3.tex:1515-1525`, and the local contraction argument
  of Theorem 5.9, lines 1560-1621.
- **Sanctioned bridges:** `TNLean.PEPS.IsTorusNonseamCompatible.eq_origin` and
  `TNLean.PEPS.IsTorusClosureCompatible.eq_origin` (the label is constant);
  `TNLean.PEPS.isTorusClosureCompatible_iff_exists_intertwiner` (closure
  compatibility is a constant `x` with `h x = x h'` and `g x = x g'`); and
  `TNLean.PEPS.sum_torusClosureCompatible_eq_sum_intertwiner`.
- **Caveat:** these are the local equations of the closure overlap calculation,
  not a statement about ground spaces. They hold for every circumference,
  including one.

#### `TNLean.PEPS.IsTwistedRegionLabelCompatible`

- **Declarations:**
  `TNLean.PEPS.IsTwistedRegionLabelCompatible (R : Finset V) (u w : Edge Γ → G) (q) (η θ) : Prop`.
- **Defined in:** `TNLean/PEPS/Graph/Holonomy/RegularRegionConnectivity.lean`.
- **Meaning:** in the regular-basis expansion of the Gram matrix of an open
  region, `η` (bra) and `θ` (ket) are group labels on the bonds incident to `R`. The
  predicate says that at every vertex `v ∈ R` each incident label of `η` is `q v`
  times the corresponding label of `θ`, after the bond operators `u` (bra) and
  `w` (ket) are inserted at the head of each oriented bond; at `u = w = 1` this is
  the plain regular-basis label condition.
- **Source:** arXiv:1001.3807, regular-basis contraction in the proof of
  Theorem 6.9, `Papers/1001.3807/paper_v3.tex:1935-1990`.
- **Sanctioned bridges:** `TNLean.PEPS.IsTwistedRegionLabelCompatible.exists_common_label`
  and `TNLean.PEPS.isTwistedRegionLabelCompatible_iff_exists_translation` (on a
  connected region the labels are one simultaneous translation);
  `TNLean.PEPS.IsTwistedRegionLabelCompatible.internalEdge_intertwining` (a connected
  subgraph of untwisted bonds forces one common translation).
- **Caveat:** the predicate is a local equation of a proof calculation and carries no
  connectivity; every bridge to a common translation assumes a connected
  induced region or a connected untwisted subgraph.

#### `TNLean.PEPS.IsTorusRegionIntegerLift`

- **Declaration:**
  `TNLean.PEPS.IsTorusRegionIntegerLift (R : Finset (TorusVertex width height)) (L : {v // v ∈ R} → ℤ × ℤ) : Prop`.
- **Defined in:** `TNLean/PEPS/Graph/Holonomy/TorusRegionLiftGauge.lean`.
- **Meaning:** `L` assigns to every site of the torus region `R` a point of the
  square lattice `ℤ × ℤ` projecting to that site, such that every rightward and
  upward native bond inside `R` is a unit step of the lift. It is a supplied
  combinatorial lift, independent of any group or closure operator.
- **Source:** no source predicate. It is a locally introduced device for the
  contiguous-block arguments of arXiv:1001.3807, Theorems 6.7-6.9,
  `Papers/1001.3807/paper_v3.tex:1931-2072`, used to gauge the native closure
  operators away inside the region.
- **Sanctioned bridges:**
  `TNLean.PEPS.exists_isTorusRegionIntegerLift_of_isSimplyConnected` (a lift
  exists when the closed-cell realization of `R` is simply connected),
  `TNLean.PEPS.exists_isTorusRegionIntegerLift_of_continuousLift`,
  `TNLean.PEPS.IsTorusRegionIntegerLift.injective`, and the gauge theorem
  `TNLean.PEPS.torusRegionLiftGauge_gradient`.
- **Caveat:** the predicate does not assert that `R` is a disk or simply
  connected; it is weaker, and only the first bridge derives it from simple
  connectedness. The lift statements are stated on tori with both periods at
  least three.

#### `TNLean.PEPS.IsSingleBondPair`

- **Declaration:** `TNLean.PEPS.IsSingleBondPair (R T S : Finset V) (e : Edge G) : Prop`.
- **Defined in:** `TNLean/PEPS/FundamentalTheorem/Normal/RegionInsertion/SingleBondPair.lean`.
- **Meaning:** the regions `R` and `T` are disjoint with union `S`, and `e` is
  the only edge between them.
- **Source:** no source predicate. It states the position of the red and blue
  regions around an edge in arXiv:1804.04964, Section 4, Theorem `thm:normal`.
- **Sanctioned bridges:** `TNLean.PEPS.NormalEdgeBlockingData.isSingleBondPair`
  (from one-edge blocking data whose only crossing edge is `e`),
  `TNLean.PEPS.isSingleBondPair_horizontalStaircaseEndWindows` (the end windows
  of a staircase on the torus), and the main consequence
  `TNLean.PEPS.IsSingleBondPair.existsUnique_virtualOperation`.
- **Caveat:** the predicate concerns the graph only. Injectivity of the regions
  and nonzero bonds are separate hypotheses of its consequences. The source does
  not state that `e` is the only edge between the regions; without it the
  theorem fails, by
  `TNLean.PEPS.ParallelBond.exists_connected_normalPEPS_sameState_not_gaugeEquiv`.

#### `TNLean.PEPS.IsTwistedBondConfig`

- **Declaration:** `TNLean.PEPS.IsTwistedBondConfig (u : E → G) (β : Endpoint E → G) : Prop`.
- **Defined in:** `TNLean/PEPS/Injectivity/Entropy/LabelledBondCutDensity.lean`.
- **Meaning:** on every labelled bond `e`, the label at the head is `u e` times
  the label at the tail.
- **Source:** no source predicate. It writes out the closures by group elements
  in the proof of arXiv:1001.3807, Theorem 6.9,
  `Papers/1001.3807/paper_v3.tex:1931-1990`.
- **Sanctioned bridges:** `TNLean.PEPS.twistedCutMatrix` sums over these
  configurations; its reduced density is given by
  `TNLean.PEPS.exists_twistedCutMatrix_common_density`.
- **Caveat:** bonds are labelled, so parallel bonds and loops are allowed and
  each carries its own twist.

#### `TNLean.PEPS.IsCrossingBond`

- **Declaration:** `TNLean.PEPS.IsCrossingBond (tail head : E → V) (D : Finset V) (e : E) : Prop`.
- **Defined in:** `TNLean/PEPS/Injectivity/Entropy/LabelledBondCutDensity.lean`.
- **Meaning:** exactly one end of the labelled bond `e` lies in `D`.
- **Source:** the bonds cut by the boundary of a region in arXiv:1001.3807,
  Section 6, `Papers/1001.3807/paper_v3.tex:1931-2076`.
- **Sanctioned bridges:** `TNLean.PEPS.card_torusCrossingBond` (for periods at
  least three their number is that of the boundary edges of the simple torus
  graph).
- **Caveat:** parallel bonds are counted separately. The predicate differs from
  `TNLean.PEPS.IsCrossingEdge`, which concerns an edge of a simple graph between
  two given regions.

#### `TNLean.PEPS.IsOuterIntertwiner`

- **Declaration:**
  `TNLean.PEPS.IsOuterIntertwiner (tail head : E → V) (D : Finset V) (u u' : E → G) (k : V → G) : Prop`.
- **Defined in:** `TNLean/PEPS/Injectivity/Entropy/LabelledBondCutDensity.lean`.
- **Meaning:** `u e * k (tail e) = k (head e) * u' e` for every labelled bond
  `e` with both ends outside `D`.
- **Source:** no source predicate. It is a device for the proof of
  arXiv:1001.3807, Theorem 6.9, `Papers/1001.3807/paper_v3.tex:1931-1990`.
- **Sanctioned bridges:** it enters the hypotheses of
  `TNLean.PEPS.exists_twistedCutMatrix_common_density`.
- **Caveat:** crossing bonds impose no condition, and the values of `k` inside
  `D` are unrestricted. The predicate does not say that `k` extends to an
  intertwiner on all bonds.

#### `TNLean.PEPS.ClosureIntertwinersExtend`

- **Declaration:**
  `TNLean.PEPS.ClosureIntertwinersExtend (G : Type*) [Group G] (R : Finset (ZMod width × ZMod height)) : Prop`.
- **Defined in:** `TNLean/PEPS/Injectivity/Entropy/TorusStripDensity.lean`.
- **Meaning:** for any two pairs of commuting group elements, an intertwiner of
  the two torus closures on the bonds outside `R` agrees outside `R` with an
  intertwiner on all bonds.
- **Source:** no source predicate. It is a device for the proof of
  arXiv:1001.3807, Theorem 6.9, `Papers/1001.3807/paper_v3.tex:1931-1990`.
- **Sanctioned bridges:**
  `TNLean.PEPS.closureIntertwinersExtend_of_isSimplyConnected` (regions with
  simply connected realization), `TNLean.PEPS.closureIntertwinersExtend_of_column`
  and `TNLean.PEPS.closureIntertwinersExtend_of_row` (sets of sites in one column
  or one row which miss a site of it), and the consequence
  `TNLean.PEPS.IsGIsometric.exists_common_density_of_closureIntertwinersExtend`.
- **Caveat:** the predicate quantifies over commuting closures only. It says
  nothing about closures by noncommuting elements, and no converse to the
  bridges is stated.

#### `TNLean.PEPS.IsIntegerCellNear`

- **Declaration:** `TNLean.PEPS.IsIntegerCellNear (q a : ℤ × ℤ) : Prop`.
- **Defined in:** `TNLean/PEPS/Graph/Cell/IntegerCellExteriorCollar.lean`.
- **Meaning:** the two integer centers differ by at most one in each
  coordinate, so their closed unit cells meet, possibly only at a corner.
- **Source:** no source predicate. It is locally introduced plane geometry for
  the exterior collar of a contiguous block in arXiv:1001.3807, proof of
  Theorem 6.9, `Papers/1001.3807/paper_v3.tex:1935-1990`.
- **Sanctioned bridges:**
  `TNLean.PEPS.isIntegerCellNear_of_integerClosedCell_inter_nonempty`
  (intersecting closed cells have near centers); the predicate defines the
  exterior band and collar graph used by
  `TNLean.PEPS.integerExteriorCollarGraph_connected_of_isSimplyConnected`.
- **Caveat:** nearness includes diagonal contact, so it is not the
  four-neighbor adjacency of the square lattice.

#### `ManyBody.regularizedPatchDomain` and `regularizedPatchMinimum`

- **Defined in:** `QICLean/ManyBody/Entropy/Filter/Regularized/Minimum.lean`.
- **Meaning:** the domain consists of independent positive semidefinite
  trace-one matrices on the physical spaces of a finite family of regions.
  For shift `b > 0`, the objective is the norm of the reverse index-ordered
  product of the identity-extended powers `(xⱼ + bI)^(-aⱼ/2)` applied to a
  unit global Euclidean vector. The minimum is the infimum of this actual
  objective image.
- **Source:** September 24, 2026 polynomial-PEPS manuscript,
  [`03-patches.tex`, lines 68–99](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/03-patches.tex#L68-L99),
  `eq:patch-variational-problem` and `eq:patch-elementary-norm-bounds`.
- **Sanctioned consequences:** compactness, nonemptiness derived from the unit
  vector, continuity, and `exists_isMinOn_regularizedPatchObjective` for
  arbitrary real weights. For nonnegative weights,
  `regularizedPatchObjective_bounds` applies to every feasible tuple;
  `regularizedPatchObjective_eq_minimum` identifies every feasible minimizer
  with the common value, and positivity permits unit normalization.
- **Caveats:** repeated regions retain independent variables; singular
  densities are shifted on the full regional space. No nestedness,
  inter-factor commutation, uniqueness, or smooth optimizer is assumed.
  Stationarity, energy, later regulator-growth and retained-rank estimates,
  and the full adaptive patch constraint are outside this result.
- **Scope:** see
  [the formalization scope](formalization/peps-regularized-patch-minimum.md).

#### `ManyBody.regularizedPatchCoordinateUpdate` and `regularizedPatchFirstVariation_eq_zero`

- **Defined in:** `QICLean/ManyBody/Entropy/Filter/Regularized/Coordinate.lean` and
  `RegularizedPatchStationarity.lean`.
- **Meaning:** unitary conjugation changes exactly one indexed feasible density.
  The actual output derivative along `exp(tB)`, for skew-Hermitian `B`, is the
  original reverse-product insertion of `BKⱼ − KⱼB`. Every feasible `IsMinOn`
  minimizer has zero real inner product of that insertion with its output.
- **Source:** the September 24, 2026 manuscript,
  [`03-patches.tex`, lines 134–149](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/03-patches.tex#L134-L149).
- **Sanctioned consequences:** feasibility of each coordinate curve, exact
  unitary covariance of the full-space shifted power, and the unstripped
  first variation. Arbitrary real weights and singular densities are allowed.
- **Caveats:** repeated regions retain independent variables. Feasibility alone
  does not imply stationarity. There is no optimizer choice, pairwise filter
  commutation, descending local commutation, or KKT conclusion.
- **Verification boundary:** see the exact-source gates and scope in
  [coordinate first variation](formalization/peps-regularized-patch-stationarity.md).

#### `ManyBody.normalizedRegularizedPatchMarginal`

- **Defined in:** `QICLean/ManyBody/Entropy/Filter/Regularized/Marginal.lean`.
- **Meaning:** `ManyBody.regionState` of the same normalized final filtered
  vector for every region, after the explicit univ-subtype/global configuration
  isometry. These are canonical reduced states, not freely supplied densities.
- **Source:** the September 24, 2026 manuscript,
  [`03-patches.tex`, lines 91–99](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/03-patches.tex#L91-L99).
- **Sanctioned consequences:** positivity and the complex-valued identity
  `⟨φ, ι_X(K)φ⟩ = Tr(ρ_X K)` for arbitrary complex `K`; trace one for a unit
  input, nonnegative weights, positive shift, and feasible tuple. Heterogeneous
  local dimensions and the empty region are included.
- **Caveats:** the coordinate variable `xⱼ` need not equal `ρ_Xⱼ`. Zero weight
  does not constrain that density to commute with the final marginal.
  No intermediate filtered vector is substituted for the final state.
- **Scope:** see
  [the source-facing scope](formalization/peps-regularized-patch-stationarity.md).

#### `TNLean.PEPS.IsRegionParentInteraction`

- **Declaration:**
  `TNLean.PEPS.IsRegionParentInteraction (A : Tensor Γ d) (R : Finset V) (h : Matrix _ _ ℂ) : Prop`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Region/RegionParentInteraction.lean`.
- **Meaning:** the operator `h` on the physical space of the region `R` is
  positive semidefinite and its kernel is exactly the regional PEPS space
  `TNLean.PEPS.regionGroundSpace A R`, spanned by the contractions of `R` with
  arbitrary boundary conditions. It need not be a projector.
- **Source:** arXiv:2011.12127, Section IV.C.1,
  `Papers/2011.12127/TN-Review-main.tex:2003-2011` (the terms of a parent
  Hamiltonian are positive semidefinite operators with kernel `𝒢_R`).
- **Sanctioned bridges:** `TNLean.PEPS.isRegionParentInteraction_canonical`
  (the orthogonal projector onto the complement of the regional space);
  `TNLean.PEPS.ker_hamiltonian_ofPlace` (for any such family of terms the
  ground space of their sum is the intersection of the regional conditions);
  `TNLean.PEPS.IsRegionParentInteraction.mul_regionReducedDensity_eq_zero`.
- **Caveat:** the predicate fixes only the kernel of each term. The resulting
  ground space is independent of the chosen terms, but spectral gaps and other
  spectral data are not.

`TNLean.PEPS.RegionBlockedTensorInjective` is a statement about one region and not
an alias for `IsVertexInjective`. New carrier-specific injectivity predicates should normally
be namespace-overloaded rather than adding another carrier name to the middle of
the identifier.

## Canonical form

There is no single universal canonical-form predicate. The following declarations
model different levels of data and different sources.

### Retained-block reconstruction and literal CPSV canonical form

- **Declarations:** `MPTensor.RetainedBlockReconstructionData A` and
  `MPTensor.CanonicalFormData A`.
- **Defined in:** `TNLean/MPS/CanonicalForm/Definitions.lean`; block inclusions
  in `TNLean/MPS/CanonicalForm/RetainedBlockReconstruction.lean`.
- **Meaning:** the common reconstruction is
  $A^i=C^\dagger(\bigoplus_k\mu_k A_k^i)C$ with nonzero weights and
  $CC^\dagger=1$. Literal CPSV data additionally require normal blocks and
  $\sum_k D_k\le D$, permitting an unused ambient zero complement.
- **Source:** arXiv:1606.00608, equation `II_CF1`, lines 214--245.
- **Caveat:** the common reconstruction imposes no normality or full-support
  condition. The nonzero-weight convention is recorded in
  `docs/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.tex`.

### `MPTensor.IsMPUCanonicalForm`

- **Declarations:** `MPTensor.MPUCanonicalFormData A` and
  `MPTensor.IsMPUCanonicalForm A`.
- **Defined in:** `TNLean/MPS/MPU/CanonicalForm/MPUCanonicalForm.lean`.
- **Meaning:** the same weighted reconstruction with irreducible blocks of
  transfer spectral radius one, nonzero weights, and full ambient support
  $\sum_k D_k=D$. Periodic blocks are permitted.
- **Source:** arXiv:1703.09188, canonical-form definition, lines 259--267.
- **Sanctioned result:** for an MPU whose original local tensor has this form,
  `MPOTensor.IsMPU.isNormalTensor_normalizedFlattening_of_mpuCanonicalForm`
  proves the normality conclusion of Proposition `prop:normal-tensor`.
- **Caveat:** the nonzero-weight and full-support conventions are recorded in
  `docs/paper-gaps/mpu_canonical_form_nonzero_weights.tex` and
  `docs/paper-gaps/mpu_canonical_form_full_support.tex`. Literal CPSV data keep
  their optional ambient complement. The PGVWC07 form has a distinct
  reconstruction using a bond-index equivalence and real weights.

### `MPSTensor.IsLeftCanonicalBNTPresentation`

- **Declaration:**
  `MPSTensor.IsLeftCanonicalBNTPresentation (P : MPSTensor.SectorDecomposition d)`.
- **Defined in:** `TNLean/MPS/CanonicalForm/BNTPresentation/LeftCanonical.lean`.
- **Meaning:** `P` is a presentation of its own assembled tensor `P.toTensor`
  by a basis of normal tensors (`extends MPSTensor.IsBNTSectorPresentation
  P.toTensor P`: nonempty basis, normal basis tensors, eventual linear
  independence) whose basis tensors are left-canonical. It retains each copy
  and the raw coefficient `∑q (μ[j,q])^N`; no normalization of the copy
  weights (arXiv:1606.00608, line 246) is imposed. Positive basis dimensions,
  irreducibility, normalized self-overlap and the separation of distinct basis
  tensors are theorems of the same names (`basis_dim_pos`, `basis_irreducible`,
  `basis_normalized_self_overlap`, `basis_distinct`).
- **Source:** arXiv:1606.00608 §II, lines 271--301, and arXiv:2011.12127
  Definition 4.2 and two-layer display, lines 1846--1884; left-canonicality is
  a gauge choice (arXiv:2011.12127, lines 1815--1837) that no source statement
  contains.
- **Sanctioned bridges:**
  `MPSTensor.IsBNTSectorPresentation.exists_leftCanonical_withBasis` brings
  every presentation into this gauge with the same sectors and weights.
  `MPSTensor.IsLeftCanonicalBNTPresentation.of_irreducible_selfOverlap` is the
  constructor from irreducible left-canonical basis tensors with normalized
  self-overlap. Further bridges are
  `MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.block`,
  `MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical`, and the
  supplier declarations
  `MPSTensor.isLeftCanonicalBNTPresentation_collapsedBntSectorDecomp` and
  `MPSTensor.exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized`.
- **Caveat:** the Fundamental Theorem is stated on presentations with no gauge
  condition (`MPSTensor.fundamentalTheorem_proportional_of_isBNTSectorPresentation`,
  `MPSTensor.fundamentalTheorem_equal_of_isBNTSectorPresentation`). On this
  predicate the similarities can be chosen unitary
  (`MPSTensor.fundamentalTheorem_proportional_canonicalForm_unitary`,
  `MPSTensor.fundamentalTheorem_equal_canonicalForm_unitary`, arXiv:1606.00608,
  Corollary A.6); see `docs/paper-gaps/tnlean_bnt_ft_theorem_surface.tex`.
  `MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.block` requires a strictly positive
  blocking length `0 < p`.
  `exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized` assumes a
  nonzero positive-length MPV family and states the line-246 weight
  normalization of its presentation explicitly in its conclusion, at the cost
  of a per-site scalar. This is the canonical predicate when multiplicities and
  raw sector weights matter; multiplicity recovery is genuine mathematical
  content, not a change of packaging.

### MPDO canonical-form predicates

- `MPTensor.IsCanonicalForm` is also the canonical form of the horizontal direction of an
  MPO tensor (arXiv:1606.00608, lines 237--244), read on the pair alphabet of its two
  physical indices.
- `MPOTensor.IsVerticalCF` in `TNLean/MPS/CanonicalForm/VerticalForm/VerticalCF.lean` is the vertical
  basis decomposition with positive multiplicities, positive diagonal weights,
  and a coisometry `U` satisfying `U * Uᴴ = 1` (equivalently, `Uᴴ` is an
  isometry), sourced to arXiv:1606.00608 lines 1895--1921 and 1952--1956. It
  requires both the compressed block identity and exact reconstruction by `Uᴴ`
  and `U`.
  Reconstruction still permits an omitted all-zero complement because `Uᴴ * U`
  is the retained-support projection; see
  `docs/paper-gaps/cpgsv17_vertical_isometry_zero_sector.tex`.
- `MPOTensor.CPSVVerticalDecomposition` in the same file is the decomposition as data, with
  labels, copies and weights. `MPOTensor.verticalCF_of_canonicalForm` in
  `TNLean/MPS/MPDO/Vertical/VerticalCanonicalForm.lean` is Proposition 4.13: a tensor in
  canonical form which generates density operators is in vertical canonical form.
- `MPOTensor.IsVerticalCompression` and `MPOTensor.IsSlicePositive` in
  `TNLean/MPS/MPDO/Vertical/VerticalCompression.lean` are the two properties of a tensor `T`,
  whose letters are the horizontal bond pairs, on which the proof of Proposition 4.13 rests:
  `T` is a positive multiple of a compression `Vᴴ M̃ V` of the vertical tensor, respectively
  every operator obtained by closing sites of `M` with `T` is positive. Vertical compressions
  of a density operator are slice positive (`MPOTensor.IsVerticalCompression.isSlicePositive`),
  and two slice-positive normal tensors with the same vectors up to phases are unitarily
  equivalent (`MPOTensor.exists_unitary_of_isSlicePositive`).
- `MPOTensor.CPSVVerticalDecomposition.Matched` in
  `TNLean/MPS/MPDO/Vertical/MatchedSectors.lean` relates two vertical decompositions by a
  bijection of their normal tensors, unitaries, and equal traces of the multiplicity matrices
  (Appendix C.4, lines 1995--2010 and 2048--2064). By `MPOTensor.isRFPViaTS_iff_matched`, a
  renormalization fixed point is a tensor whose one-site and two-site decompositions are
  matched.
- `MPOTensor.IsSimpleCanonicalForm` in `TNLean/MPS/CanonicalForm/SimpleMPO/SimpleTensor.lean` is
  the predicate of Appendix C.2, which fixes the tensor and not only its vectors: `M` generates
  density operators and is conjugate to the block sum of a left-canonical presentation whose
  basis tensors have nonnilpotent physical-trace transfers. Its sanctioned one-way bridge is
  `MPOTensor.IsSimpleCanonicalForm.isSimple`, which forgets the conjugation and supplies the
  one-site BNT presentation required by Definition 4.7. The normalization of the weights is
  discussed in `docs/paper-gaps/cpsv16_unit_weight_rfp_scale_tension.tex`.
- `MPOTensor.IsSimple` in `TNLean/MPS/CanonicalForm/SimpleMPO/Simple.lean` is the sole
  simplicity predicate: Definition 4.7 of arXiv:1606.00608 at lines 815--822
  read over the canonical blocks of lines 217--246. It existentially chooses a
  positive physical blocking whose doubled-index tensor has a BNT sector
  presentation (nonzero copy weights, positive multiplicities by definition) by
  a basis of normal tensors with nonnilpotent physical-trace transfers; see
  `docs/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.tex` for the
  nonzero-coefficient convention. The theorem
  `MPOTensor.IsSimple.exists_mpo_ne_zero` derives a nonzero closed MPO at some
  positive length from the presentation; this is not an additional defining
  assumption. Nonnilpotency is independent of the chosen presentation by
  `MPOTensor.bnt_basis_not_isNilpotent_iff`. The line-246 unit-weight witness
  is not part of the predicate, and there is no separate all-length
  nonvanishing variant: Definition 4.7 states neither clause.
- Scalar rescaling of a closed length-$N$ MPO obeys
  $\rho_N(cM)=c^N\rho_N(M)$ by `MPOTensor.mpo_smul`, not a
  $|c|^{2N}$ law. Accordingly, `MPOTensor.isMPDO_smul_ofReal_iff` and
  `MPOTensor.isSimple_smul_ofReal_iff` give invariance only under strictly
  positive real rescaling. They do not give arbitrary complex invariance or
  preservation of the same fixed-scale RFP equations after rescaling.

The `CF` spelling in these established MPDO names is retained for compatibility
and paper-local vocabulary. New public predicates should spell out
`CanonicalForm` unless a source-faithful established name requires otherwise.

## MPDO renormalization fixed points and zero correlation length

The following notions use different transfer objects and are not interchangeable.

### `MPOTensor.IsRFPViaTS`

- **Declaration:** `MPOTensor.IsRFPViaTS (M : MPOTensor d D) : Prop`.
- **Defined in:** `TNLean/MPS/Operator/DensityOperator/RFPViaTS.lean`.
- **Meaning:** there exist trace-preserving completely positive maps
  $\mathcal S$ and $\mathcal T$ on the physical indices satisfying the one-site
  and two-site equations $\mathcal S[M_2(X)]=M_1(X)$ and
  $\mathcal T[M_1(X)]=M_2(X)$ for every virtual insertion $X$.
- **Source:** CPSV16 Definition 4.1, label `RFPMixedTS`,
  `Papers/1606.00608/MPDO-22-12-17-2.tex:638-663`.
- **Caveat:** this is the source MPDO renormalization fixed-point predicate. It
  is distinct from pure MPS RFP, doubled-index transfer idempotence, and every
  physical-trace ZCL condition below.

### Twisted-dimer matching predicates

- **Declarations:** `MPOTensor.TwistedDimer.IsBondMatchedPair` in
  `TNLean/MPS/Examples/Dimer/TwistedDimerMPDO.lean`,
  `MPOTensor.TwistedDimer.IsOpenBondMatched` and
  `MPOTensor.TwistedDimer.IsCyclicBondMatched` in
  `TNLean/MPS/Examples/Dimer/TwistedDimerDensityOperator.lean`, and
  `MPOTensor.TwistedDimer.IsSameChannel` in
  `TNLean/MPS/Examples/Dimer/TwistedDimerCoefficients.lean`.
- **Meaning:** the first predicate requires one ordered pair of physical letters
  to match the right bit of the first against the left bit of the second; the
  next two quantify it over an open segment or around a ring. The last one selects the fusion channel $g = f + f'$ of two flag
  labels against its complement.
- **Source:** project-specific coordinate conditions for the twisted-dimer
  example; they are not predicates stated in arXiv:1606.00608.
- **Sanctioned bridges:** `isOpenBondMatched_succ` peels the first open bond
  and `isCyclicBondMatched_succ` separates the wraparound bond.
- **Caveat:** these are proof coordinates for this one tensor, not alternative
  definitions of `MPOTensor.IsRFPViaTS`. They imply no simplicity,
  basis-of-normal-tensors fusion law, or coefficient attachment.

### One-letter blocking up to virtual gauge

- **Declarations:** `MPOTensor.IsOneLetterRFPViaTSUpToVirtualGauge M` and
  `MPSTensor.IsPureOneLetterRFPViaTSUpToVirtualGauge A`.
- **Defined in:** `TNLean/MPS/RFP/GaugeBlockingCounterexample.lean`.
- **Meaning:** after restricting to one physical letter, the two-site blocked
  doubled tensor is virtually gauge equivalent to the original doubled tensor.
- **Source:** CPSV16 Appendix D, equation `RFP-gauge`, lines 2091--2110.
- **Caveat:** despite the source-derived name, these predicates do not contain
  the trace-preserving completely positive maps $\mathcal S$ and $\mathcal T$
  in `MPOTensor.IsRFPViaTS`. They encode only the one-letter virtual-gauge
  specialization of the Appendix D diagram.

### `TNLean.PEPS.IsRowTransferFixedPoint` and `TNLean.PEPS.IsPEPSBoundaryRFP`

- **Declarations:** `TNLean.PEPS.IsRowTransferFixedPoint A N ρ : Prop`,
  `TNLean.PEPS.IsPEPSHorizontalBlocking A U V B : Prop` and
  `TNLean.PEPS.IsPEPSBoundaryRFP A U V B : Prop`.
- **Defined in:** `TNLean/PEPS/Tensor/SquareLattice/SquareLatticeBoundaryRFP.lean`.
- **Meaning:**
  - `IsRowTransferFixedPoint A N ρ` asserts that `ρ` is a fixed point of the
    periodic length-`N` row-to-row transfer operator `rowTransferOperator A N`
    on `Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ`.
  - `IsPEPSHorizontalBlocking A U V B` packages a unitary `U` on two virtual legs,
    a physical isometry `V`, and the two-site horizontal PEPS blocking identity
    connecting `A` to `(V · A) ⊗ B` for an arbitrary virtual insert `B`.
  - `IsPEPSBoundaryRFP A U V B` adds the normalization `(B * Bᴴ).trace = 1`.
- **Source:** CPSV16, arXiv:1606.00608, lines 709--720 (`PEPSTransfer`,
  `FigureDavid0`); resolved specification in
  `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`.
- **Sanctioned bridges:**
  `TNLean.PEPS.isRowTransferFixedPoint_mpo_localBoundaryMPOTensor`,
  `TNLean.PEPS.pepsBoundaryCoarseGraining_isChannel`,
  `TNLean.PEPS.pepsBoundaryRefinement_isChannel`,
  `TNLean.PEPS.localBoundaryMPOTensor_isRFPViaTS` (to `MPOTensor.IsRFPViaTS`),
  `TNLean.PEPS.trace_insert_eq_one_of_isRFPViaTS`, and
  `TNLean.PEPS.localBoundaryMPOTensor_rescaled_isRFPViaTS_of_blocking`.
- **Caveat:** the unit-Frobenius-norm condition `(B * Bᴴ).trace = 1` is forced
  whenever `physTraceTransfer (localBoundaryMPOTensor A) ≠ 0`, and any nonzero
  insert `B` can be rescaled by `‖B‖_F⁻¹` via `isPEPSBoundaryRFP_rescaled_of_blocking`.

### `TNLean.PEPS.IsAxisSwapInvariantPEPS` and `TNLean.PEPS.IsUnitaryAxisSwapPEPS`

- **Declarations:** `TNLean.PEPS.IsAxisSwapInvariantPEPS A : Prop` and
  `TNLean.PEPS.IsUnitaryAxisSwapPEPS A Q : Prop`.
- **Defined in:**
  `TNLean/PEPS/Tensor/SquareLattice/SquareLatticeBoundaryRFPIsotropic.lean`.
- **Meaning:**
  - `IsAxisSwapInvariantPEPS A` asserts exact axis-swap (diagonal reflection)
    invariance of a square-lattice PEPS tensor with equal horizontal and
    vertical bond dimensions $D$: $A^s_{u,b,l,r} = A^s_{l,r,u,b}$ for all
    $l,r,u,b \in \mathrm{Fin}\,D$ and $s \in \mathrm{Fin}\,d$.
  - `IsUnitaryAxisSwapPEPS A Q` generalizes this to unitary-intertwined
    axis-swap symmetry with bond unitary $Q \in U(D)$ ($Q^\dagger Q = 1$),
    intertwining horizontal and vertical virtual legs via $Q$ and $Q^\dagger$.
- **Source:** `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`
  (CPSV16, arXiv:1606.00608, §4.2, lines 709--729).
- **Sanctioned bridges:**
  `TNLean.PEPS.IsAxisSwapInvariantPEPS.isUnitaryAxisSwapPEPS`,
  `TNLean.PEPS.IsUnitaryAxisSwapPEPS.radialBlocking_of_isPEPSBoundaryRFP`,
  `TNLean.PEPS.IsUnitaryAxisSwapPEPS.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul`,
  and `TNLean.PEPS.IsUnitaryAxisSwapPEPS.isRowTransferFixedPoint_iff_phase_idempotent`.

### `MPOTensor.IsPhysicalTraceIdempotent`

- **Declaration:**
  `MPOTensor.IsPhysicalTraceIdempotent (M : MPOTensor d D) : Prop`.
- **Meaning:**
  `MPOTensor.physTraceTransfer M * MPOTensor.physTraceTransfer M =
  MPOTensor.physTraceTransfer M`, characterized by
  `MPOTensor.isPhysicalTraceIdempotent_iff`.
- **Transfer object:** $\mathcal T_M=\sum_i M^{ii}$, obtained by closing the
  ket and bra physical indices of one MPO tensor.
- **Source:** CPSV16 Definition 4.2, label `DefinitionZCL`,
  `Papers/1606.00608/MPDO-22-12-17-2.tex:735-739`.
- **Sanctioned bridges:** `MPOTensor.isPhysicalTraceIdempotent_of_isRFPViaTS`
  gives the predicate from Definition 4.1. With $\mathcal T_M\ne0$,
  `MPOTensor.IsPhysicalTraceIdempotent.isSourceZCL` gives the separate
  scale-invariant relation.
- **Caveat:** this is neither `MPOTensor.IsSourceZCL` nor doubled-index
  transfer-map idempotence `MPSTensor.IsTransferIdempotent`, which use the
  up-to-scalar relation and doubled-index completely positive map,
  respectively.

### `MPOTensor.periodicTwoPointCorrelation`

- **Declaration:**
  `MPOTensor.periodicTwoPointCorrelation M O₁ O₂ middleGap wrapGap`.
- **Defined in:** `TNLean/MPS/MPDO/Entropy/Correlations.lean`.
- **Meaning:** the unnormalized periodic contraction
  $\tr(\mathbb E_{O_1}\mathcal T_M^{g_{\mathrm{mid}}}
  \mathbb E_{O_2}\mathcal T_M^{g_{\mathrm{wrap}}})$, where
  $\mathbb E_O=\sum_{i,j}O_{ji}M^{ij}$.
- **Source:** CPSV16 equation `Corr`, lines 490--496, and the mixed-state
  length-independence sentence following Definition 4.2, lines 735--742.
- **Sanctioned results:**
  `MPOTensor.periodicTwoPointCorrelation_positiveWrapGaps_independent`
  compares two positive wrapping gaps at an arbitrary fixed middle gap under
  literal physical-trace idempotence. This gives ring-length independence and
  includes an unchanged zero middle gap. The corollary
  `MPOTensor.periodicTwoPointCorrelation_positiveGaps_independent` compares
  any two pairs positive on both complementary arcs; equal gap sums give
  fixed-ring distance independence for nonadjacent observables.
- **Caveat:** the positivity of the varied gaps is necessary. On the ring of
  Bell pairs the correlation changes between wrapping gap zero and one, by
  `MPOTensor.CPSVExample410Operator.exists_isPhysicalTraceIdempotent_correlation_ne`,
  so the source sentence is false without it.
  The contraction is not normalized; the source introduces normalization
  later for entropic quantities. See
  `docs/paper-gaps/cpsv16_mpdo_zcl_correlation_length_boundary.tex`.

### `MPOTensor.IsSourceZCL`

- **Declaration:** `MPOTensor.IsSourceZCL (M : MPOTensor d D) : Prop`.
- **Defined in:** `TNLean/MPS/Operator/DensityOperator/ZCL.lean`.
- **Meaning:** $\mathcal T_M\ne0$ and
  $\mathcal T_M^2=\lambda\mathcal T_M$ for some real $\lambda>0$.
- **Source boundary:** this is a scale-invariant version of CPSV16 Definition
  4.2, whose fixed-tensor diagram has $\lambda=1$. The difference is recorded
  in `docs/paper-gaps/cpsv16_zcl_canonical_form_normalization.tex`.
- **Caveat:** it is neither literal physical-trace idempotence nor doubled-index
  transfer-map idempotence `MPSTensor.IsTransferIdempotent`.

### `MPOTensor.TransferRetractData`

- **Declaration:** `MPOTensor.TransferRetractData M n`.
- **Defined in:** `TNLean/MPS/MPDO/RFP/FusionIsometries.lean`.
- **Meaning:** the blocked doubled-index transfer map factors through a
  subspace $\mathcal A_n$ as $S_nT_n=E_n$ and $T_nS_n=\id_{\mathcal A_n}$.
- **Sanctioned bridges:** `MPOTensor.transferRetractData_one_iff_isTransferIdempotent`
  is the one-site criterion, and `MPOTensor.transferRetractData_of_isTransferIdempotent`
  supplies such data at every positive blocked size from doubled-index idempotence.
- **Caveat:** these are bond-space linear retracts, not the physical
  trace-preserving completely positive maps in CPSV16 Definition 4.1 and not
  the tensor-attached BNT data in Theorem 4.14(ii)--(iii).

## Commuting form of a matrix product density operator

### `MPOTensor.CommutingBond` and `MPOTensor.CommutingForm`

- **Declarations:** `MPOTensor.CommutingBond (d : ℕ)` and
  `MPOTensor.CommutingForm (M : MPOTensor d D)`, a structure extending
  `CommutingBond d` by the field `realizes_mpo`.
- **Defined in:** `TNLean/MPS/Operator/Simple/CommutingForm.lean`.
- **Meaning:** a commuting bond is one positive semidefinite two-site matrix
  $B$ whose translates $B_{i,i+1}$ pairwise commute on the periodic chain at
  every length $N\ge2$, with translates `bondAt hN i` and product
  `product hN` $=\prod_i B_{i,i+1}$. The commuting form of $M$ is a commuting
  bond with $\sigma^{(N)}(M)=c_N\prod_iB_{i,i+1}$, $c_N>0$, at every $N\ge2$.
- **Source anchor:** arXiv:1606.00608, Appendix C.2, equation `expression`,
  lines 1569--1594 (Proposition C.8), read as in Proposition `4to2`, lines
  1597--1619: one bond for every chain length, recorded in
  `docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`.
- **Sanctioned results:** `MPOTensor.exists_commutingForm_mpo_eq_product_of_isSAL`
  (Proposition C.8: injectivity and SAL),
  `MPOTensor.CommutingForm.isSAL_of_isSourceZCL` (Proposition `4to2`:
  injectivity and source ZCL), and their combination
  `MPOTensor.isSAL_iff_nonempty_commutingForm` (the equivalence announced at
  line 1567, under injectivity and source ZCL).
  `MPOTensor.CommutingForm.hasGSNNCHForm` gives the one-sector GSNNCH form.
- **Caveat:** a bond chosen separately at each length is not a commuting form;
  at one length such a presentation is the one-sector case of Definition 4.8
  (`MPOTensor.exists_oneSector_gsnnchData_iff`).

### `MPOTensor.GSNNCHData`, `MPOTensor.HasGSNNCHForm` and `MPOTensor.IsGSNNCH`

- **Declarations:** `MPOTensor.GSNNCHData d N`,
  `MPOTensor.HasGSNNCHFormAt (ρ : ChainOperator d N)`,
  `MPOTensor.HasGSNNCHForm (M : MPOTensor d D)`, `MPOTensor.IsGSNNCHAt`, and
  `MPOTensor.IsGSNNCH`.
- **Defined in:** `TNLean/MPS/Operator/Simple/CommutingForm.lean`.
- **Meaning:** an orthogonal sector sum
  $\rho^{(N)}\propto\bigoplus_xn_x\prod_j\tau_j(B^{(x)})$ at one chain length
  with positive supported bonds whose neighbouring translates commute; the
  `IsGSNNCH` forms add positivity and unit trace of the normalized operator.
- **Source anchor:** arXiv:1606.00608, Definition 4.8, lines 829--850.
- **Sanctioned results:** `MPOTensor.exists_oneSector_gsnnchData_iff`
  characterizes the one-sector presentations at one length;
  `MPOTensor.isGSNNCH_of_hasGSNNCHForm` adds the density normalization from
  nonvanishing traces;
  `MPOTensor.isMPDO_and_nonempty_orthogonalCommutingSectorFamily` gives, from the
  form at length four, one commuting bond for each canonical block, valid at
  every length;
  `MPOTensor.hasGSNNCHForm_of_isSAL_of_isSourceZCL` is Theorem 4.9,
  (ii) ⇒ (iii), `MPOTensor.isSAL_of_hasGSNNCHForm_of_isSourceZCL` is
  (iii) ⇒ (ii), and `MPOTensor.isSAL_iff_hasGSNNCHForm_of_isSourceZCL` is the
  equivalence.
- **Caveat:** the sector bonds may depend on the chain length; this is a
  different notion from the commuting form.

## Mutual information on a chain

### `MPOTensor.mutualInfoChain`

- **Declaration:** `MPOTensor.mutualInfoChain M N L hL hM : ℝ`, for
  `hL : L ≤ N` and `hM : (mpo M N).PosSemidef`.
- **Defined in:** `TNLean/MPS/Operator/DensityOperator/AreaLaw.lean`.
- **Meaning:** QICLean's bipartite mutual information
  $S(\rho_A)+S(\rho_B)-S(\rho_{AB})$ of the normalized state
  $\sigma^{(N)}(M)$, reindexed by `MPOTensor.bipartitionedNormalizedMPO` across
  the contiguous cut after the first $L$ spins. It is a named special case of
  `_root_.mutualInformation`, not a second notion.
- **Source:** CPSV16 Section 4.4, label `MixedMutual`,
  `Papers/1606.00608/MPDO-22-12-17-2.tex:789-799`, and Appendix C,
  lines 1338--1340.
- **Characterization:** `MPOTensor.mutualInfoChain_eq` (in
  `TNLean/MPS/Operator/DensityOperator/MutualInfoMonotone.lean`) proves the
  source's displayed formula $I_L=S_L+S_{N-L}-S_N$ with block entropies of
  the first $L$, first $N-L$, and all $N$ spins; translation invariance of the
  periodic operator enters only there.
- **Caveat:** QICLean's `ManyBody.regionMutualInformation` is a different
  quantity: it is stated for a vector and arbitrary regions. The two meet only
  on doubled tensors, through `mutualInfoChain_doubledTensor`.

## State-level gauging

### `GaussLaw.DefectMaps.IsCompletion`

- **Declaration:** `GaussLaw.DefectMaps.IsCompletion D R : Prop`.
- **Defined in:** `QICLean/Representation/UnitaryCompletionClass.lean`.
- **Meaning:** the whole family of unitaries $R=(U_{a,b})_{a,b\in G}$ agrees
  with the prescribed defect maps $D_{a,b}$ on every defect subspace
  $\mathcal K_{a,b}$.
- **Source:** arXiv:2502.20257, modified-fusion Lemma `lemma:modif` and the
  nonuniqueness observation at lines 4215--4326.
- **Sanctioned bridges:** `GaussLaw.DefectMaps.mem_completionClass_iff` identifies the
  predicate with membership in the full completion class. The transport
  theorems in the same module use exact prescribed-map covariance before
  applying the target completion's adjoint.
- **Caveat:** the predicate characterizes a supplied completion; it neither
  constructs one nor asserts that the completion class has more than one
  member. Nonuniqueness requires a nonspanning defect subspace.

### `MPOTensor.HasDefectSupport` and `MPOTensor.HasPrescribedDefectCovariance`

- **Declarations:** `MPOTensor.HasDefectSupport d G hN D Ψ : Prop` and
  `MPOTensor.HasPrescribedDefectCovariance d G hN D Ψ : Prop`.
- **Defined in:** `TNLean/MPS/MPU/Gauging/GaugeInvariantSubspace.lean`.
- **Meaning:** every two-site matter slice of $\Psi_\alpha$ lies in the defect
  subspace selected by the adjacent labels, and the prescribed defect maps
  carry these slices covariantly under $(a,b)\mapsto(ag^{-1},gb)$.
- **Source:** arXiv:2502.20257, lines 4325--4335.
- **Sanctioned bridge:** together with `GaussLaw.DefectMaps.IsCompletion`, these
  predicates imply invariance of the gauged vector under every placed Gauss
  operator and averaged projector through
  `MPOTensor.placedGaussOperator_mulVec_gaugedVector` and
  `MPOTensor.placedGaussProjector_mulVec_gaugedVector`.
- **Concrete instance:** both predicates hold for every
  `MPOTensor.LocallyOrthogonalDefectSystem`, and
  `MPOTensor.GroupFamily.IsRepresentation.exists_locallyOrthogonalDefectSystem`
  constructs such a system from a representation by matrix product unitaries and
  locally orthogonal injective blocks permuted by it. See
  `docs/paper-gaps/fbc25_state_level_gauging_covariance.tex`.

## States of the quasi-local algebra

### `SpinChain.IsPureQuasiLocalState`

- **Declaration:** `SpinChain.IsPureQuasiLocalState d ω : Prop`, for a continuous
  complex-linear functional `ω` on `SpinChain.QuasiLocalAlgebra d` with `d > 0`.
- **Defined in:** `TNLean/QCA/State/StateSpace.lean`.
- **Meaning:** `ω` is an extreme point, over the real numbers, of
  `SpinChain.quasiLocalStateSpace d`: the functionals of norm one with
  $\omega(I)=1$ and $\omega(X^*X)\geq0$ for every quasi-local observable $X$.
- **Source:** Nachtergaele, Commun. Math. Phys. 175 (1996),
  arXiv:cond-mat/9410110, lines 854--887 and 1469--1482.
- **Sanctioned bridges:**
  `SpinChain.isPureQuasiLocalState_of_unique_supported_state` proves purity from
  unique determination by expectation-one projections;
  `SpinChain.exists_eq_of_isPureQuasiLocalState_of_finite_decomposition` reads off
  a constituent of a finite convex decomposition; and
  `SpinChain.isPureQuasiLocalState_quasiLocalFunctionalCongr_iff` and
  `SpinChain.isPureQuasiLocalState_quasiLocalBlockingFunctional_iff` transport
  purity along star-algebra isomorphisms and site grouping.
- **Caveat:** purity is extremality among all states, not among
  translation-invariant states; a state that is extremal only among
  translation-invariant states need not satisfy this predicate.

## Parent Hamiltonians on the ring

### `MPSTensor.parentRingInteraction`

- **Declaration:** `MPSTensor.parentRingInteraction A L N`, for a tensor `A`, a
  window length `L` and a ring of `N ≥ 1` sites (`[NeZero N]`): the
  translation-invariant interaction
  `ManyBody.Interaction.translationInvariant N (LinearMap.toMatrix'
  (parentInteraction A L))` whose term with index `i` is, for `L ≤ N`, the local
  parent projector placed on the window of `L` consecutive sites starting at `i`
  (`ManyBody.placeAlong` along `ManyBody.ringWindow`), and zero for `L > N`.
- **Defined in:** `TNLean/MPS/Tensor/GroundSpace/ParentHamiltonian.lean`.
- **Meaning:** the local terms and the parent Hamiltonian are the terms and the
  Hamiltonian of this one interaction. The frustration-free ground vectors of
  the parent model, the vectors annihilated by every local term, are the
  vectors of its zero space `ManyBody.Interaction.zeroSpace`; the interaction
  is frustration free in the sense of `ManyBody.Interaction.IsFrustrationFree`
  whenever the periodic vector of `A` is nonzero. There is no separate TNLean
  predicate for frustration-freeness.
- **Source:** Pérez-García, Verstraete, Wolf and Cirac, quant-ph/0608197,
  `MPSarchive.tex`, lines 311–326; Cirac, Pérez-García, Schuch and Verstraete,
  arXiv:2011.12127, `TN-Review-main.tex`, line 537.
- **Sanctioned bridges:** `MPSTensor.toLp_mpv_mem_zeroSpace_parentRingInteraction`
  (the periodic vector lies in the zero space) and
  `MPSTensor.isFrustrationFree_parentRingInteraction`;
  `MPSTensor.zeroSpace_parentRingInteraction_eq_map_chainGroundSpace` and
  `MPSTensor.groundSpace_hamiltonian_parentRingInteraction_eq_map_chainGroundSpace`
  identify the zero space and the ground space at energy `0` with the cyclic
  chain ground space for `0 < N`, `L ≤ N`
  (`ManyBody.Interaction.zeroSpace_eq_groundSpace` for the positive terms
  `MPSTensor.posSemidef_parentRingInteraction_term`);
  `MPSTensor.groundSpace_hamiltonian_parentRingInteraction_eq_map_ker` reads the ground
  space in the function space `NSiteSpace d N`, where the terms and the Hamiltonian act as
  `Matrix.toLin'` of the matrices; there is no separate linear-map definition.
- **Caveat:** for `L > N` the terms are `0` by convention and the zero space is
  the whole space.

## Spectral gaps of parent Hamiltonians

### `HasGapAboveKernel`

- **Declaration:** `HasGapAboveKernel H γ`, for a square complex matrix `H` and
  a real number `γ`: every eigenvalue of `H` is zero or at least `γ`.
- **Defined in:** `TNLean/Algebra/HasGapAboveKernel.lean`.
- **Meaning:** the finite-volume gap above the kernel. For a positive
  semidefinite matrix and `γ > 0` it says that the first nonzero eigenvalue is
  at least `γ`. It is an abbreviation, so statements which write the condition
  out apply directly.
- **Source:** Nachtergaele, arXiv:cond-mat/9410110, Theorem 2.1.

### `TNLean.PEPS.RefinementModel.Step`

- **Declaration.** `TNLean.PEPS.RefinementModel.Step M N D` specifies a
  dilating placement, an isometric padding with local operator lifts, and
  a depth-bounded graph circuit carrying the old projection through the
  resulting isometry.
- **Defined in** `TNLean/PEPS/ParentHamiltonian/Gap/ExactRefinement.lean`.
- **Meaning.** All input vectors obey the intertwining identity. Mapping
  the entire old padded code onto the new code suffices.
- **Source.** Theorem `thm:peps_refinement` of the blueprint and
  [the research note](new-results/exact-physical-blocking/README.md).
- **Sanctioned bridges.** The theorem
  `TNLean.PEPS.RefinementModel.ground_mul_excited_mul_ground_eq_zero`
  gives strict separation of matrix elements through the excited space
  along an infinite tower with a uniform gap.
- **Caveat.** This is a physical circuit on spin systems. A double-layer
  boundary fixed point alone does not specify such an isometry. The
  entropy argument in the note uses the further disjoint-block form.

### `TNLean.PEPS.BandCompression.Split`

- **Declaration.** `TNLean.PEPS.BandCompression.Split a b` gives two
  representatives on the common band space and a factorization of the
  common projection.
- **Defined in** `TNLean/PEPS/ParentHamiltonian/Gap/RectangularSupports.lean`.
- **Meaning.** Each factor commutes with the corresponding representative.
  The two representatives commute as well.
- **Source.** Theorem `thm:peps_rectangle_compressions` of the blueprint.
- **Sanctioned bridges.** `TNLean.PEPS.BandCompression.commute_check`
  gives commutation of the two fixed-space projections with the stated
  band commutations. `TNLean.PEPS.BandCompression.check_eq_self_iff`
  identifies their constraints.
- **Caveat.** Arbitrary offset rectangle supports need not commute.
  The geometric construction of the splitting is in the proof note.

### `TNLean.PEPS.IsObliqueChain`

- **Declaration.** `TNLean.PEPS.IsObliqueChain T K n` describes a list of
  corrections on a finite-dimensional complex Hilbert space, padded by
  identities outside indices 1 through $n$.
- **Defined in** `TNLean/PEPS/ParentHamiltonian/Filtered/ObliqueChain.lean`.
- **Meaning.** The corrections are commuting idempotents of norm at most
  $K$. Corrections more than one index apart commute with one another's
  adjoints. Consecutive corrections need not be orthogonal projections.
- **Source.** The reverse correction estimate is proved in the blueprint,
  Theorem `thm:peps_oblique_chain`. It uses the nested projections of
  Nachtergaele, arXiv:cond-mat/9410110, Theorem 2.1.
- **Sanctioned bridges.** `TNLean.PEPS.IsObliqueChain.projection_loss_le`
  controls distance to the joint fixed space by the sum of squared defects.
  With an additional bounded commuting closing idempotent,
  `TNLean.PEPS.ObliqueStrip.projection_loss_le` gives the periodic estimate.
- **Caveat.** These algebraic hypotheses suffice for the estimate.
  A gapped chain need not come with any such corrections.

### `TNLean.PEPS.IsStripCover`

- **Declaration.** `TNLean.PEPS.IsStripCover S U F` compares the strip
  kernels of a finite family $S$ with the filtered spaces $V_i=F_i U_i$.
- **Defined in** `TNLean/PEPS/ParentHamiltonian/Filtered/StripGap.lean`.
- **Meaning.** Each strip kernel lies in $V_i$ and their intersections
  agree. The orthogonal projections onto the $U_i$ commute. Each center
  filter and its adjoint commute with the other filters and projections.
- **Source.** The buffered comparison is proved in the blueprint,
  Theorem `thm:peps_oblique_strip_parent`.
- **Sanctioned bridges.** `TNLean.PEPS.IsStripCover.commute` gives commuting
  projections onto the $V_i$. `TNLean.PEPS.ObliqueStrip.ker_eq_ground` and
  `TNLean.PEPS.ObliqueStrip.hasGapAboveKernel` identify the kernel of the
  summed penalties and bound the gap. With the stated kernel inclusion and
  energy comparison, `TNLean.PEPS.hasGapAboveKernel_of_stripCover` gives
  `HasGapAboveKernel` for another positive Hamiltonian.
- **Caveat.** The transport, intersection and commutation properties
  must be supplied for a specific PEPS. The criterion does not derive
  them from injectivity or a renormalization rule. No converse from a
  gap to the existence of a cover is claimed.

### `MPSTensor.HasPureCommutatorGap`

- **Declaration:** `MPSTensor.HasPureCommutatorGap h γ`, for a finite-range
  interaction `h` on the infinite chain and a real number `γ`.
- **Defined in:**
  `TNLean/MPS/ParentHamiltonian/QuasiLocalState/QuasiLocalParentGroundStateFace.lean`.
- **Meaning:** the infinite-volume gap. For every pure state `φ` of zero energy
  and every local observable `X` with `φ(X) = 0`, the energies
  `φ(X* [H_Λ, X])` converge when both margins of the interval `Λ` around the
  support of `X` diverge, and the limit is at least `γ φ(X* X)`.
- **Source:** Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2.
- **Caveat:** the limit is taken along the product filter on `ℕ × ℕ`. Composing
  with a pair of margins that both diverge gives the limit along any other
  filter, so nothing is lost by fixing this one.

## Gauge relations between blocks

### `MPSTensor.IsGaugeRelated`

- **Declaration:**
  `MPSTensor.IsGaugeRelated (A : MPSTensor d D₁) (A' : MPSTensor d D₂) : Prop`.
- **Defined in:** `TNLean/MPS/Operator/Fusion/ZipperUniqueness.lean`.
- **Meaning:** there are rectangular matrices `X : Fin D₁ × Fin D₂` and
  `Y : Fin D₂ × Fin D₁` with `X * Y = 1`, `Y * X = 1`, and
  `A i * X = X * A' i` for every letter, so that $A'^i = X^{-1}A^iX$. The bond
  dimensions may differ in the statement; the two-sided inverse forces
  `D₁ = D₂`.
- **Source:** the blocks $B_c$ of a fusion algebra are pairwise distinct blocks
  of a canonical form, arXiv:1511.08090, `AnyonsPEPS.tex` lines 155--166 and
  191--193; arXiv:2203.12563, lines 415--424. Blocks that are not gauge related
  are the hypothesis under which the zipper fusion and action tensors are unique
  up to the multiplicity gauge.
- **Sanctioned bridges:** `MPSTensor.eq_zero_or_isGaugeRelated_of_intertwines`
  shows that a letter intertwiner between normal tensors is zero or witnesses
  the predicate.
- **Caveat:** for equal bond dimensions this is `MPTensor.GaugeEquiv A A'`
  with the gauge `X⁻¹`; no bridge to `GaugeEquiv` is stated, because the
  predicate is only used to separate blocks of possibly different bond
  dimensions.

## Sequential preparation

### `OBCChainTensor.IsCanonicalForm`

- **Declaration:** `OBCChainTensor.IsCanonicalForm A lam`, for an open-boundary
  chain `A : OBCChainTensor d D N` and positive real bond weights
  `lam : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ`.
- **Defined in:** `TNLean/MPS/Preparation/Sequential/OBCCanonicalForm.lean`.
- **Meaning:** with $\Lambda_k = \operatorname{diag}(\lambda_k)$, every site
  satisfies $\sum_i A_m^i (A_m^i)^\dagger = \mathbf{1}$ and
  $\sum_i (A_m^i)^\dagger \Lambda_m A_m^i = \Lambda_{m+1}$, and at every cut
  $k$, $\lambda_k(\alpha) > 0$ for all $\alpha$ and $\sum_\alpha \lambda_k(\alpha) = 1$
  (forcing $\Lambda_0 = \Lambda_N = \mathbf{1}$, $\Lambda_k > 0$ of full rank
  $D_k = \operatorname{rank}_k c_A$, and unit norm of $c_A$).
- **Source:** arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal` (Theorem 1),
  conditions 1--3 and following remarks,
  `Papers/quant-ph_0608197/MPSarchive.tex:431-459`.
- **Sanctioned bridges:** `OBCChainTensor.exists_isCanonicalForm_of_cutRank_le`,
  `OBCChainTensor.exists_isCanonicalForm_pow_half`, and
  `MPSPreparation.exists_isCanonicalForm_iff_cutRank_le` construct canonical
  forms from `OBCChainTensor.exists_canonical_coeff_eq`;
  `OBCChainTensor.IsCanonicalForm.regionState_eq_schmidtLeftMatrix_mul_diagonal`
  and `OBCChainTensor.IsCanonicalForm.nonzero_eigenvalues_regionState_eq`
  identify $\Lambda_k$ with the nonzero spectrum of `ManyBody.regionState`;
  `OBCChainTensor.IsCanonicalForm.exists_unitary_gauge_of_coeff_eq` proves
  uniqueness up to unitary bond maps preserving Schmidt weights.
- **Caveat:** states in canonical form are necessarily normalized
  (`OBCChainTensor.IsCanonicalForm.star_coeff_dotProduct_self`); existence
  requires positive chain length $N \ge 1$.

### `MPSPreparation.IsProbabilisticallyGenerated`

- **Declaration:**
  `MPSPreparation.IsProbabilisticallyGenerated (D : ℕ) (ψ : (Fin N → Fin d) → ℂ) : Prop`.
- **Defined in:** `TNLean/MPS/Preparation/Sequential/Sequential.lean`.
- **Meaning:** `ψ` is the state
  $\bra{\varphi_F}A^{[N]}_{i_N}\cdots A^{[1]}_{i_1}\ket{\varphi_I}$ produced
  by arbitrary operations $A^{[k]}$ on a `D`-dimensional ancilla followed by a
  projection on $\ket{\varphi_F}$ (`MPSPreparation.seqAmplitude`). The vector is
  the unnormalized post-measurement vector. Configurations are indexed by ket
  position, so the matrix at position `p` is the source's $A^{[N-p]}$.
- **Source:** Pérez-García--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197,
  scheme 1 of section "Generation of MPS" and eq. `OBCMPSgen`,
  `Papers/quant-ph_0608197/MPSarchive.tex:1527-1552`.
- **Sanctioned bridges:** `MPSPreparation.isProbabilisticallyGenerated_iff`
  (for `0 < N` and `0 < D`, equivalent to `HasOBCRep D ψ`),
  `MPSPreparation.isProbabilisticallyGenerated_iff_cutRank_le` (for `0 < N`,
  equivalent to all cut ranks being at most `D`),
  `MPSPreparation.isLeast_isProbabilisticallyGenerated` (the least `D` is the
  largest cut rank), and
  `MPSPreparation.isDeterministicallyGenerated_iff_isProbabilisticallyGenerated`
  on normalized vectors.
- **Caveat:** the set equalities are for chains of positive length. At `N = 0`
  every open-boundary coefficient is the empty product `1`, and only the
  component theorems `exists_hasOBCRep_of_isProbabilisticallyGenerated` and
  `isProbabilisticallyGenerated_of_hasOBCRep`, stated up to a nonzero scalar,
  apply. Scheme 3 of Theorem `Thm:seqwith` (deterministic transition schemes) is
  characterized by `MPSPreparation.isDeterministicallyGenerated_iff_exists_transition`,
  and the schemes without an ancilla are
  `MPSPreparation.IsProbabilisticallyGeneratedWithoutAncilla` and
  `MPSPreparation.IsDeterministicallyGeneratedWithoutAncilla`.

### `MPSPreparation.IsDeterministicallyGenerated`

- **Declaration:**
  `MPSPreparation.IsDeterministicallyGenerated [NeZero d] (D : ℕ) (ψ : (Fin N → Fin d) → ℂ) : Prop`.
- **Defined in:** `TNLean/MPS/Preparation/Sequential/Sequential.lean`.
- **Meaning:** there are unitaries `U k` on ancilla ⊗ site and unit vectors
  $\varphi_I,\varphi_F\in\mathbb C^D$ such that, starting from
  $\ket{\varphi_I}\otimes\ket{0}^{\otimes N}$, the ancilla component of the
  joint state at every configuration `τ` is `ψ τ • φF`
  (`MPSPreparation.jointState`); that is, the ancilla decouples after the last
  step without measurement. The induced operations are
  $A_{i,\alpha\beta}=\bra{\alpha,i}U\ket{\beta,0}$
  (`MPSPreparation.stepMatrix`).
- **Source:** arXiv:quant-ph/0608197, scheme 2 of section "Generation of MPS",
  `Papers/quant-ph_0608197/MPSarchive.tex:1527-1554`.
- **Sanctioned bridges:** `MPSPreparation.isDeterministicallyGenerated_iff`
  (for `0 < N`, equivalent to normalization together with `HasOBCRep D ψ`),
  `MPSPreparation.isDeterministicallyGenerated_iff_exists_transition`
  (equivalence with scheme 3 deterministic transition generation using a fixed
  interaction satisfying `IsTransitionInteraction`),
  `MPSPreparation.isDeterministicallyGenerated_iff_cutRank_le` and
  `MPSPreparation.isLeast_isDeterministicallyGenerated` (the least ancilla
  dimension is the largest cut rank),
  `MPSPreparation.isDeterministicallyGenerated_pow_half` (every normalized state
  of `N ≥ 1` sites, with `D = d^{⌊N/2⌋}`),
  `MPSPreparation.isProbabilisticallyGenerated_of_isDeterministicallyGenerated`,
  and `MPSPreparation.star_dotProduct_self_of_isDeterministicallyGenerated`.
- **Caveat:** `NeZero d` is part of the definition, because each site starts in
  $\ket{0}$.

### `MPSPreparation.IsTransitionInteraction`

- **Declaration:**
  `MPSPreparation.IsTransitionInteraction [NeZero d] (T : Matrix ((Fin D × Fin d) × Fin d) ((Fin D × Fin d) × Fin d) ℂ) : Prop`.
- **Defined in:** `TNLean/MPS/Preparation/Sequential/SequentialTransition.lean`.
- **Meaning:** `IsTransitionInteraction T` says that `T` acts on ancilla
  `ℂ^D`, tag qudit, and site qudit by
  $\ket{\varphi}\ket{t}\ket{0}\mapsto\ket{\varphi}\ket{0}\ket{t}$ for every
  tag `t`; for `d = 2` these are the two printed relations
  $\ket{\varphi}\ket{1}\ket{0}\mapsto\ket{\varphi}\ket{0}\ket{1}$ and
  $\ket{\varphi}\ket{0}\ket{0}\mapsto\ket{\varphi}\ket{0}\ket{0}$
  (`MPSPreparation.isTransitionInteraction_two_iff`).
  A step on a site in $\ket{0}$ is `MPSPreparation.transitionStep`, and the
  resulting joint state is `MPSPreparation.transitionJointState`.
- **Source:** arXiv:quant-ph/0608197, scheme 3 (deterministic transition
  schemes) of section "Generation of MPS",
  `Papers/quant-ph_0608197/MPSarchive.tex:1555-1567`; the interaction is the
  `D`-standard map `T` of arXiv:quant-ph/0501096, eq. `IsofromT`, extended to
  qudits as in arXiv:quant-ph/0501096, lines 412--415 of
  `References/quant-ph_0501096/PhotoMPS.tex`.
- **Sanctioned bridges:**
  `MPSPreparation.transitionStep_eq_of_isTransitionInteraction` (a step equals
  the fixed interaction after the ancilla unitary, for any `T` satisfying
  `IsTransitionInteraction`) and
  `MPSPreparation.isDeterministicallyGenerated_iff_exists_transition` (existence
  of a deterministic transition scheme generating `ψ` is equivalent to
  `IsDeterministicallyGenerated D ψ`).
- **Caveat:** arXiv:quant-ph/0608197 states the scheme for qubit chains,
  `d = 2`; the predicate is stated for every `d`, as arXiv:quant-ph/0501096
  allows. The sources do not specify the interaction on site inputs other than
  $\ket{0}$, so `IsTransitionInteraction` constrains only site inputs
  $\ket{0}$, which are the only ones that occur.

### `MPSPreparation.IsProbabilisticallyGeneratedWithoutAncilla` and `MPSPreparation.IsDeterministicallyGeneratedWithoutAncilla`

- **Declarations:**
  `MPSPreparation.IsProbabilisticallyGeneratedWithoutAncilla [NeZero d] {n : ℕ} (ψ : (Fin (n + 2) → Fin d) → ℂ) : Prop`
  and
  `MPSPreparation.IsDeterministicallyGeneratedWithoutAncilla [NeZero d] {n : ℕ} (ψ : (Fin (n + 2) → Fin d) → ℂ) : Prop`.
- **Defined in:** `TNLean/MPS/Preparation/Sequential/SequentialNoAncilla.lean`.
- **Meaning:** `ψ = MPSPreparation.noAncillaState n U` for operations
  `U k` on $\mathbb C^d\otimes\mathbb C^d$, the source's $U^{[k+1]}$ acting on
  sites `k + 1` and `k + 2` of a chain of `n + 2` sites initially in
  $\ket{0}^{\otimes(n+2)}$; the operations are arbitrary in the probabilistic
  scheme (unnormalized output) and unitary in the deterministic one.
  Configurations are indexed by ket position, as for
  `MPSPreparation.IsProbabilisticallyGenerated`.
- **Source:** arXiv:quant-ph/0608197, section "Sequential generation without
  ancilla", `Papers/quant-ph_0608197/MPSarchive.tex:1580-1593`.
- **Sanctioned bridges:**
  `MPSPreparation.isProbabilisticallyGeneratedWithoutAncilla_iff` (equivalent to
  `HasOBCRep d ψ`), `MPSPreparation.isDeterministicallyGeneratedWithoutAncilla_iff`
  (equivalent to normalization together with `HasOBCRep d ψ`), and
  `MPSPreparation.noAncillaState_eq_jointState` (the scheme with a
  `d`-dimensional ancilla for the operations with swapped outputs, read out as
  the site at position `0`; the induced matrices are
  $A_{i,\beta\alpha}=\bra{i,\beta}U\ket{\alpha,0}$).
- **Caveat:** the chain has at least two sites, since the first operation acts
  on sites `1` and `2`; this is a **Local fix** recorded in
  `docs/paper-gaps/pgvwc07_sequential_no_ancilla_two_sites.tex`. The
  identification of the full chain state after `U^{[k]}` with
  $\ket{\chi_k}\otimes\ket{0}^{\otimes(N-k-1)}$ is the motivation for the
  recursive definition, not a proved statement.

### `MPSPreparation.HasOBCRep`

- **Declaration:**
  `MPSPreparation.HasOBCRep (D : ℕ) (ψ : (Fin N → Fin d) → ℂ) : Prop`.
- **Defined in:** `TNLean/MPS/Preparation/Sequential/Sequential.lean`.
- **Meaning:** `ψ = B.coeff` for some varying-bond open chain
  `B : OBCChainTensor d D N`, that is, `ψ` has an open-boundary MPS
  representation whose bond dimensions are all at most `D`.
- **Source:** "OBC MPS representation with maximal bond dimension $D$",
  arXiv:quant-ph/0608197, eq. `eq.vidal`,
  `Papers/quant-ph_0608197/MPSarchive.tex:419-429`, as used in Theorem
  `Thm:seqwith`, lines 1569--1573.
- **Sanctioned bridges:** `MPSPreparation.isProbabilisticallyGenerated_iff`,
  `MPSPreparation.isDeterministicallyGenerated_iff`,
  `MPSPreparation.hasOBCRep_iff_cutRank_le` (for `0 < N` and `0 < D`, equivalent
  to all cut ranks `ManyBody.cutRank (ManyBody.interval N 0 k) ψ` being at most `D`),
  `MPSPreparation.hasOBCRep_pow_half` (every vector on `N ≥ 1` sites, with
  `D = d^{⌊N/2⌋}`), `MPSPreparation.HasOBCRep.smul` and
  `MPSPreparation.hasOBCRep_zero` (on chains of positive length the predicate
  defines a cone), and the left-canonical representations
  `OBCChainTensor.exists_isometric_coeff_eq`,
  `OBCChainTensor.exists_isometric_coeff_eq_of_norm`, and
  `OBCChainTensor.exists_coeff_eq_of_cutRank_le` (bond `k` equal to the cut rank
  at `k`).
- **Caveat:** `D` is a common upper bound, not the least bond dimension; the
  least bond dimension at the cut `k` is `ManyBody.cutRank (ManyBody.interval N 0 k) ψ`
  (`OBCChainTensor.cutRank_coeff_le`). At `N = 0` the predicate holds only for
  the vector `1`, so the sequential-generation component theorems apply it to
  `c • ψ` with `c ≠ 0` to cover that length.

### `MPSPreparation.IsIsometryOn`, `MPSPreparation.IsSupportedBelow`, and `MPSPreparation.IsRowSupportedBelow`

- **Declarations:**
  `MPSPreparation.IsIsometryOn (b : ℕ) (Q : Fin d → Matrix (Fin D) (Fin D) ℂ) : Prop`,
  `MPSPreparation.IsSupportedBelow (b : ℕ) (v : Fin D → ℂ) : Prop`, and
  `MPSPreparation.IsRowSupportedBelow (a : ℕ) (M : Matrix (Fin D) (Fin D) ℂ) : Prop`.
- **Defined in:** `TNLean/MPS/Tensor/VaryingBond/IsometricChain.lean`.
- **Meaning:** `IsIsometryOn b Q` says that the stacked columns
  `(α, i) ↦ Q i α β`, `β < b`, are orthonormal; for `b = D` it is
  $\sum_i Q_i^\dagger Q_i=\mathbb 1$. `IsSupportedBelow b v` says that the
  coordinates `β ≥ b` of `v` vanish, and `IsRowSupportedBelow a M` that the rows
  `α ≥ a` of `M` vanish. Together they encode a varying-bond chain stored in
  square `D × D` matrices whose site `p` lives in the upper-left
  `b p × b (p + 1)` block.
- **Source:** the isometry condition $\sum_i A_i^\dagger A_i=\mathbb 1$ of
  arXiv:quant-ph/0608197, `Papers/quant-ph_0608197/MPSarchive.tex:1535-1537`,
  and of Schön--Solano--Verstraete--Cirac--Wolf, arXiv:quant-ph/0501096, before
  eq. `MPSiso`, restricted to the used bond levels. The support predicates are
  project definitions.
- **Sanctioned bridges:** `MPSPreparation.isIsometryOn_stepMatrix` (operations
  induced by a unitary), `MPSPreparation.exists_unitary_extension` (the
  converse extension), `MPSPreparation.sum_normSq_eval_mulVec` (norm
  preservation), and `OBCChainTensor.sum_conjTranspose_mul_ofSupported`, which
  turns block isometry into $\sum_i A_i^\dagger A_i=\mathbb 1$ for the cut-down
  rectangular chain.
- **Caveat:** these predicates are statements about square padded matrices. No
  bridge to the translation-invariant left-canonical or trace-preservation
  predicates on `MPSTensor` is stated; the rectangular condition is recovered only through
  `OBCChainTensor.ofSupported`.

### `MPSPreparation.HasMixedSequentialFactorization`

- **Declaration:** `MPSPreparation.HasMixedSequentialFactorization hD V : Prop`,
  for a positive bond dimension and a matrix from a finite input space to
  the physical configurations of a left chain, a central site, and a right chain.
- **Defined in:** `TNLean/MPS/Preparation/Polar/MixedSequentialFactorization.lean`.
- **Meaning:** $V=(E_L\otimes I_d\otimes E_R)C$, where each side is evaluated
  from its outer boundary inward using isometric site maps, both outer bonds
  have dimension one, every bond has dimension at most $D^2$, and $C$ is an
  isometry from the input to the two inward bonds and the central physical site.
- **Source:** arXiv:2307.01696, page 3, footnotes 3 and 4 to equations (13)--(15).
- **Sanctioned bridges:** `MPSPreparation.exists_mixed_isometric_factorization`
  for an isometric matrix product map;
  `MPSPreparation.exists_mixed_sequential_polarIsoMatrix` for an injective
  blocked chain on its full virtual-pair input; and
  `MPSPreparation.exists_mixed_sequential_polar_support` for every blocked
  chain on its actual polar support, with any chosen central site.
- **Caveat:** no monotonicity of bond dimensions is asserted. For a non-injective
  block, only the support-restricted polar map is an isometry; its extension
  to the full virtual-pair space remains a partial isometry. The original
  map is recovered by the adjoint of the support embedding. This is a local
  correction to the printed full-input pseudoinverse claim, whose nonzero
  rank-deficient witness remains in
  `docs/paper-gaps/mswc24_mixed_polar_injectivity_scope.tex`.

## Quantum circuits

The circuit layer is QICLean's; TNLean keeps no `Circuit/` directory. Its local
labels are `Fin d`. The notions that involve no
geometry (operators acting on a set of sites, expectations, product vectors,
placed operators, permutations of configurations and of sites, onsite
channels) are stated for any finite type of sites `ι`. Layers, unitary circuits,
products of gates and light cones are QICLean's (`QICLean/Circuit/Core`,
`QICLean/Circuit/Model/Unitary*`, `QICLean/Circuit/Compile`), stated for a geometry
`Γ : QuantumCircuit.Geometry S` of cells with costs; the ring is `QuantumCircuit.Geometry.ring N`
(cells `{k, k + 1}`, addition modulo `N`), the open chain is
`QuantumCircuit.Geometry.graph (SimpleGraph.pathGraph n)`, and the edges of a simple graph are
`QuantumCircuit.Geometry.graph G`. TNLean keeps no copy of them.
Measurement circuits, teleportation, GHZ-type states and the zero-register reflections are also
QICLean's (`QICLean/Circuit/Model/Measurement.lean`, `QICLean/Circuit/Protocol/`); TNLean uses
them on the ring. The blueprint chapter
`ch33_local_quantum_circuits.tex` keeps the definitions used here and cites QICLean's
blueprint for the results; the preparation of matrix product states
in `MPS/Preparation/` uses it.

### Local circuits and two-site gates

#### `ManyBody.supportedOperators` (QICLean)

- **Declaration:**
  `ManyBody.supportedOperators (X : V → Type*) (D : Finset V) : StarSubalgebra ℂ (Matrix (Config X) (Config X) ℂ)`.
- **Defined in:** QICLean, `QICLean/ManyBody/Sites/Support.lean`. TNLean has no
  copy; circuits on `d`-level sites use `ManyBody.supportedOperators (fun _ ↦ Fin d) S`.
- **Meaning:** the operators acting on the sites of `D`, that is `M^{⊗ D} ⊗ 1`.
  Its carrier is the matrix-entry condition `ManyBody.IsSupportedOn`
  (`ManyBody.IsSupportedOn` for a family of basis types), and
  `ManyBody.supportedOperators_toSubmodule_eq_span` identifies it with the span of
  the product operators `⊗ᵥ mᵥ` with `mᵥ = 1` off `D`.
- **Source:** arXiv:2307.01696, Supplemental Material, proof of Theorem 1 (the
  operators `𝒪₁` and `𝒪'ₛ` acting on sites of the chain).
- **Sanctioned bridges:** `ManyBody.piKronecker_mem_supportedOperators` (product
  operators that are the identity off `D`), `ManyBody.supportedOperators_mono`,
  `ManyBody.commute_of_mem_supportedOperators_of_disjoint`,
  `ManyBody.supportedOperators_induction`, and
  `ManyBody.placeAlong_mem_supportedOperators` (an operator placed along an
  injection acts on its image).
- **Caveat:** membership says nothing about unitarity; for `D = ∅` the
  subalgebra consists of the scalar multiples of the identity.

#### `QuantumCircuit.Geometry.neighbourhood` (QICLean)

- **Declaration:**
  `QuantumCircuit.Geometry.neighbourhood (Γ : Geometry S) [Fintype Γ.Cell] (R : Finset S) : Finset S`.
- **Defined in:** QICLean, `QICLean/Circuit/Geometry/Basic.lean`. TNLean has no copy.
- **Meaning:** `R` together with every cell of `Γ` meeting `R`; its `r`-fold
  iterate `Γ.neighbourhood^[r] R` is the light cone of radius `r`.
- **Source:** arXiv:2307.01696, Supplemental Material, proof of Theorem 1 (the
  light cone); arXiv:2103.13367, main text, paragraph "Quantum circuits and
  LOCC" and the graph distance before Proposition `propQCA2`.
- **Sanctioned bridges:** `QuantumCircuit.Geometry.iterate_neighbourhood_ring` (on the ring, the
  ring neighbourhood of radius `r`), `QuantumCircuit.Geometry.iterate_neighbourhood_pathGraph_subset`,
  `QuantumCircuit.Geometry.iterate_neighbourhood_graph` and their disjointness forms.
- **Caveat:** for the open chain only the inclusion in the metric ball is
  proved; on the ring and on a graph the equality holds.

#### `ManyBody.IsGraphSeparated` on the cycle (QICLean)

- **Declaration:** `ManyBody.IsGraphSeparated (G : SimpleGraph V) (S T : Finset V) (s : ℕ) : Prop`,
  used with `G = SimpleGraph.cycleGraph N` for the ring.
- **Defined in:** QICLean, `QICLean/ManyBody/Sites/GraphBall.lean`; it replaces
  TNLean's former ring separation predicate of the circuit layer.
- **Meaning:** every point of `S` is at graph distance larger than `s` from every
  point of `T`; on the cycle, ring distance larger than `s`.
- **Source:** arXiv:2307.01696, Supplemental Material, proof of Theorem 1
  (operators at a distance larger than `2T` have uncorrelated expectations in a
  state prepared by a local circuit of depth `T`).
- **Sanctioned bridges:** `ManyBody.IsGraphSeparated.symm`,
  `ManyBody.IsGraphSeparated.disjoint_graphNeighborhood`,
  `isGraphSeparated_cycleGraph_of_val_bounds` (two windows of consecutive sites
  with gaps of at least `s` on both sides of the ring), and, for nonempty sets,
  `ManyBody.isGraphSeparated_iff_lt_ringSupportDistance`.
- **Caveat:** the inequality is strict, so separation by `2T` excludes sets at
  ring distance exactly `2T`, whose light cones of radius `T` share a site.

#### `QuantumCircuit.IsUnitaryCircuit` and `QuantumCircuit.IsGateProduct` (QICLean)

- **Declarations:**
  `QuantumCircuit.IsUnitaryCircuit (Γ : Geometry S) (T : ℕ) (U : Matrix (Config X) (Config X) ℂ) : Prop`
  and `QuantumCircuit.IsGateProduct (Γ : Geometry S) (K : ℕ) (U : Matrix (Config X) (Config X) ℂ) : Prop`.
- **Defined in:** QICLean, `QICLean/Circuit/Model/Unitary.lean`. Common geometries: the ring
  `QuantumCircuit.Geometry.ring N`, the open chain
  `QuantumCircuit.Geometry.graph (SimpleGraph.pathGraph n)`, and windows of `m`
  consecutive sites `QuantumCircuit.Geometry.window n m`.
- **Meaning:** `U` is the operator of a unitary circuit of depth at most `T`,
  respectively of gate count at most `K`; one-site unitaries form layers of
  depth `0` and cost nothing.
- **Source:** arXiv:2307.01696, main text before Theorem 1 ("depth-`T` local
  quantum circuits") and caption of Fig. 1; arXiv:2103.13367, Definition
  "Depth-`ℓ` quantum circuits".
- **Sanctioned bridges:** `.mul` (series composition; the factor applied first
  is the right argument), `.conjTranspose`, `.mono`, `.pow`,
  `QuantumCircuit.IsGateProduct.isUnitaryCircuit`, the light cone
  `QuantumCircuit.IsUnitaryCircuit.conjTranspose_mul_mul_mem_supportedOperators`, and the
  universality results `isGateProduct_pathGraph_unitaryGateCount` and
  `isGateProduct_pathGraph_le_card_pow`.
- **Caveat:** both bounds are upper bounds; the matrix is the last argument.

#### `QuantumCircuit.IsPreparedInDepth` (QICLean)

- **Declaration:**
  `QuantumCircuit.IsPreparedInDepth (Γ : Geometry S) (T : ℕ) (ψ : Config X → ℂ) : Prop`.
- **Defined in:** QICLean, `QICLean/Circuit/Model/Unitary.lean`; TNLean's ring
  version is `IsPreparedInDepth (Geometry.ring N)`.
- **Meaning:** `ψ = U *ᵥ fun σ ↦ ∏ s, v s (σ s)` for a unitary circuit `U` of
  depth at most `T` on `Γ`.
- **Source:** arXiv:2307.01696, main text before Theorem 1 ("a sequence
  obtained from depth-`T` local quantum circuits applied to product states").
- **Sanctioned bridges:** `QuantumCircuit.IsPreparedInDepth.dotProduct_mul_eq` (vanishing
  connected correlations for disjoint light cones), its ring forms in
  `QICLean/Circuit/Model/UnitaryRing.lean`, and
  `QuantumCircuit.IsPreparedInDepth.exists_eq_smul_mulVec_prod_single` (a nonzero prepared
  vector is a multiple of a circuit of depth `T` applied to a product basis vector).
- **Caveat:** no normalization is imposed and `ψ` may be zero.

#### `QuantumCircuit.IsUnitaryCircuitOn` (QICLean)

- **Declaration:**
  `QuantumCircuit.IsUnitaryCircuitOn (Γ : Geometry S) (R : Finset S) (T : ℕ) (U : Matrix (Config X) (Config X) ℂ) : Prop`.
- **Defined in:** QICLean, `QICLean/Circuit/Model/UnitaryRegion.lean`.
- **Meaning:** `U` is the operator of a unitary circuit of depth at most `T`
  all of whose layers act inside `R`.
- **Source:** arXiv:2307.01696, paragraph "The sequential-RG circuit" (block
  unitaries applied in parallel on disjoint blocks).
- **Sanctioned bridges:** `QuantumCircuit.IsUnitaryCircuitOn.mul`, `QuantumCircuit.IsUnitaryCircuitOn.par`
  (depth `max T₁ T₂`, for nonempty cells), `QuantumCircuit.IsUnitaryCircuitOn.finset_noncommProd`,
  `QuantumCircuit.IsUnitaryCircuitOn.list_prod`, and `QuantumCircuit.IsGateProduct.isUnitaryCircuitOn_ring`
  (a product of `K` neighbouring gates on consecutive ring sites).
- **Caveat:** the cells must be nonempty for the parallel composition.

#### `QuantumCircuit.IsSpecialTwo`, `QuantumCircuit.IsTwoLevelWord`, and `QuantumCircuit.FixesOutside`

- **Declarations:**
  `QuantumCircuit.IsSpecialTwo (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop`,
  `QuantumCircuit.IsTwoLevelWord (K : ℕ) (X : Matrix ι ι ℂ) : Prop`, and
  `QuantumCircuit.FixesOutside (T : Finset ι) (X : Matrix ι ι ℂ) : Prop`.
- **Defined in:** `QICLean/Circuit/Gate/TwoLevel.lean` (`IsSpecialTwo`) and
  `QICLean/Circuit/Gate/Givens.lean` (QICLean dependency).
- **Meaning:** `IsSpecialTwo g` says that `g` is a real rotation `rotTwo z` or
  a diagonal phase `diagTwo ν` with `‖z‖ = ‖ν‖ = 1`. `IsTwoLevelWord K X` says
  that `X` is a product of at most `K` two-level operators `twoLevel a b g` with
  `a ≠ b` and `IsSpecialTwo g`. `FixesOutside T X` says that every entry of
  `X` in a row or column outside `T` is that of the identity, so `X` fixes the
  basis vectors outside `T` and preserves the span of `T`.
- **Source:** no separate source notion; these are the intermediate steps of
  the Givens elimination behind the caption of Fig. 1 of arXiv:2307.01696.
- **Sanctioned bridges:** `QuantumCircuit.isTwoLevelWord_of_det_eq_one` (every
  unitary of determinant one is a two-level word of bounded length) and
  `QuantumCircuit.isTwoLevelWord_of_fixesOutside`.
- **Caveat:** these predicates are proof-internal vocabulary for
  `isGateProduct_unitaryGateCount`; statements about circuits should use
  `IsGateProduct` or `IsUnitaryCircuitOn`.

#### `QuantumCircuit.AgreeOff`

- **Declaration:**
  `QuantumCircuit.AgreeOff {ι κ : Type*} (e : κ → ι) (x y : ι → Fin d) : Prop`.
- **Defined in:** `QICLean/ManyBody/Sites/PlacedConfiguration.lean`.
- **Meaning:** the configurations `x` and `y` of the sites `ι` agree at every
  site outside the range of `e`; for chains, `e : Fin m → Fin n`.
- **Source:** no separate source notion; it is the condition in the entries of
  the placement `ManyBody.placeAlong w X` of an operator on the sites `κ`
  (`ManyBody.placeAlong_apply`).
- **Sanctioned bridges:** `QuantumCircuit.sum_agreeOff` and
  `QuantumCircuit.eq_extend_of_agreeOff` (for injective `e`).
- **Caveat:** proof-internal vocabulary for coordinates of placed operators.

### Local circuits assisted by measurements

#### `QuantumCircuit.IsOneRoundConversion`

- **Declaration:**
  `QuantumCircuit.IsOneRoundConversion (Γ : Geometry S) (T₁ T₂ : ℕ) (φ ψ : Config X → ℂ) : Prop`,
  used here at the ring `QuantumCircuit.Geometry.ring N` with `X = Qudits (Fin N) d`.
- **Defined in:** `QICLean/Circuit/Model/Measurement.lean` (QICLean dependency).
- **Meaning:** `φ ≠ 0`, and a unitary circuit `U` of depth at most `T₁`, the
  measurement of a region `D` in the computational basis, single-site
  unitaries `V m s` chosen by the outcome `m`, and a unitary circuit `U'` of
  depth at most `T₂` independent of the outcome give
  `U' (⊗ₛ V m s) P_m U φ = z_m ψ` for every outcome `m` (`z_m = 0` for outcomes
  of probability zero). A preparation with measurements in depth `T` is
  `∃ v, IsOneRoundConversion (Geometry.ring N) T 0 (fun σ ↦ ∏ s, v s (σ s)) ψ`;
  a preparation with measurements and a circuit in depth `T` is
  `∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v, IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s)) ψ`.
- **Source:** arXiv:2103.13367, Definition "Transformations under QC and
  LOCC" (the class `QCcc_ℓ`, at `T₂ = 0`) and paragraph "State
  transformations with QC and LOCC"; arXiv:2307.01696, paragraph "Long-range
  MPS using measurements" ("First create `|χ_{N/q}⟩`, which can be done in
  constant depth with measurements ... Subsequently, apply in parallel the
  isometries `W`").
- **Sanctioned bridges:** `QuantumCircuit.IsUnitaryCircuit.isOneRoundConversion` (a unitary
  circuit is one round without measurements),
  `QuantumCircuit.IsOneRoundConversion.isMeasurementConversion`,
  `QuantumCircuit.IsOneRoundConversion.mulVec` (a unitary circuit after one round),
  `QuantumCircuit.isOneRoundConversion_withZeroAncillas_ghzState` (GHZ-type
  states in depth `2`), and in TNLean
  `MPSPreparation.exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn`,
  `MPSPreparation.exists_isOneRoundConversion_le_log_of_mpvState_ne_zero`
  and
  `MPSPreparation.exists_isOneRoundConversion_le_log`.
- **Caveat:** the measurement is fixed in advance and in the computational
  basis; the correction is one product of single-site unitaries applied after
  all the measurements; the circuit `U'` is one second round of the source's
  multi-round scheme, with no measurement in it. Each of these restricts the
  source's scheme. The light-cone bound of
  `QuantumCircuit.IsPreparedInDepth.dotProduct_mul_mul` has no analogue here:
  GHZ-type states, whose connected correlations do not decay, are prepared in
  depth `2`.

#### `QuantumCircuit.IsAsymptoticallyPreparedWithMeasurementsInDepth`

- **Declaration:**
  `QuantumCircuit.IsAsymptoticallyPreparedWithMeasurementsInDepth (f : ℕ → ℝ) (φ : (N : ℕ) → EuclideanSpace ℂ (Fin N → Fin d)) : Prop`.
- **Defined in:** `QICLean/Circuit/Model/AsymptoticPreparation.lean`.
- **Meaning:** there are unit vectors `ψ_N`, each converted for all large `N`
  from a product vector by `QuantumCircuit.IsOneRoundConversion (Geometry.ring N) T₁ T₂`
  with `T₁ + T₂ ≤ T` for some `T ≤ f N`, with
  `‖|ψ_N⟩⟨ψ_N| - |φ_N⟩⟨φ_N|‖₁ → 0`.
- **Source:** arXiv:2103.13367, paragraph "Phases of matter": `Ψ ↦ Φ` when
  compositions of `k` channels of `QCcc` of depth `f(M)` map `|ψ_M⟩` to states
  `σ_M` with `‖σ_M - |φ_M⟩⟨φ_M|‖₁ → 0`.
- **Sanctioned bridges:**
  `QuantumCircuit.isAsymptoticallyPreparedWithMeasurementsInDepth_of_one_sub_norm_inner_le`
  (overlap errors `1 - |⟨ψ_N|φ_N⟩|` tending to zero give trace-norm
  convergence, via `Matrix.traceNorm_vecMulVec_sub_le`) and
  `MPSPreparation.isAsymptoticallyPreparedWithMeasurementsInDepth_normalizedMPVState`
  (the normalized periodic states of a translation-invariant MPS in depth
  `C log N`).
- **Caveat:** the predicate is the relation `Ψ ↦ Φ` of the source only for
  `Ψ` the trivial sequence of product states, `k = 2` (a preparation with
  measurements, then a circuit), and `σ_M = |ψ_M⟩⟨ψ_M|` pure and prepared
  deterministically. The depth `f` is arbitrary; agreement with the source's
  relation requires `f` polylogarithmic. It is one direction only; the full
  two-sided fixed-block `QCcc` phase equivalence for arbitrary eventually
  nonvanishing translation-invariant MPS tensors (including the depth-`0`,
  `1`-block converse reset channel and removal of canonical-form hypotheses)
  is proved via `QuantumCircuit.IsQCccPhaseEquivalent` in
  `MPSPreparation.isQCccPhaseEquivalent_normalizedMPVState_trivialProduct` and
  `MPSPreparation.isQCccPhaseEquivalent_normalizedMPVState`
  (`TNLean/MPS/Preparation/Measurement/MPSQCccClassification.lean`;
  `docs/paper-gaps/psc21_mps_classification_scope.tex`, resolved).

#### `QuantumCircuit.IsLocalPerm`

- **Declaration:**
  `QuantumCircuit.IsLocalPerm (S : Finset V) (σ : Equiv.Perm (Config X)) : Prop`.
- **Defined in:** QICLean, `QICLean/ManyBody/Sites/ConfigurationMap.lean`.
- **Meaning:** the permutation `σ` of the configurations changes only the
  sites of `S`, and its new values on `S` depend only on the old values on
  `S`.
- **Source:** arXiv:2103.13367, Example 1 (the CNOT gates and Pauli
  corrections of the GHZ preparation, generalized to shifts of qudits).
- **Sanctioned bridges:** `QuantumCircuit.IsLocalPerm.permMatrix_mem_supportedOperators` (the
  permutation matrix is a unitary acting on `S`).
- **Caveat:** only permutations of the computational basis are covered; a
  permutation of the sites is QICLean's `ManyBody.sitePermOp`.

#### `QuantumCircuit.IsMeasurementConversion`

- **Declaration:**
  `QuantumCircuit.IsMeasurementConversion (Γ : Geometry S) (T : ℕ) (φ : Config X → ℂ) (ψ : Config Z → ℂ) : Prop`,
  used here at the ring `QuantumCircuit.Geometry.ring N`.
- **Defined in:** `QICLean/Circuit/Model/Measurement.lean` (QICLean dependency).
- **Meaning:** `φ ≠ 0`, and some measurement circuit `c` (its gates and onsite
  families satisfy `KrausFamily.IsUnitaryOrMeasurement`; later layers may
  depend on earlier outcomes) of depth at most `T` maps `φ` on every branch `p`
  to a scalar multiple of `ψ`. A preparation with measurement rounds in depth
  `T` is
  `∃ v, IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ s, v s (σ s)) ψ`;
  a list of rounds is one circuit composed by `QuantumCircuit.Circuit.comp`.
- **Source:** arXiv:2103.13367, paragraphs "State transformations with QC and
  LOCC" (one round, and "a more general scheme with multiple rounds of
  LOCC"); arXiv:2307.01696, paragraph "Tree-RG circuit with measurements".
- **Sanctioned bridges:** `QuantumCircuit.IsMeasurementConversion.trans` (depths add),
  `QuantumCircuit.IsMeasurementConversion.mono`, `QuantumCircuit.IsMeasurementConversion.ne_zero`,
  `QuantumCircuit.Circuit.IsImplementationOn.isMeasurementConversion`,
  `QuantumCircuit.IsMeasurementConversion.isAdaptiveConversion`,
  `MPSPreparation.exists_isMeasurementConversion_blockIsometryState` (unequal-block
  register trees in depth `O(h)`), and
  `MPSPreparation.exists_isMeasurementConversion_le_log_log` (all-length normal MPS
  in depth `O(log log(N/ε))`).
- **Caveat:** the depth counts the layers with a cell of positive cost;
  measurements, classical processing and single-site corrections are free.
  The number of rounds of measurements (`QuantumCircuit.Circuit.rounds`) is not bounded (the
  tree of `k` levels uses `2k` rounds), whereas in the class `QCcc^{(k)}_ℓ` of
  the paragraph "Phases of matter" of arXiv:2103.13367 the number `k` of
  composed transformations does not depend on the system size.

#### `QuantumCircuit.Circuit.IsImplementationOn`

- **Declaration:**
  `QuantumCircuit.Circuit.IsImplementationOn (ev : Interpretation G) (c : Circuit Γ G X Z) (E : Set (Config X → ℂ)) (W : Matrix (Config Z) (Config X) ℂ) : Prop`,
  used here with `ev = KrausGate.ev` on the ring.
- **Defined in:** `QICLean/Circuit/Model/Measurement.lean` (QICLean dependency).
- **Meaning:** for every `v ∈ E` and every branch `p`, the Kraus operator of
  `p` maps `v` to a scalar multiple of `W v`.
- **Source:** arXiv:2307.01696, paragraph "Tree-RG circuit with measurements"
  ("correcting (without postselection) based on the measurement outcomes").
- **Sanctioned bridges:** `QuantumCircuit.Circuit.IsImplementationOn.comp` (implementations
  compose), `QuantumCircuit.Circuit.IsImplementationOn.exists_smul_of_isometry` (one scalar
  per branch on a subspace), `QuantumCircuit.TeleportHop.isImplementationOn_round`
  (teleportation along chains of hops in one round of depth at most `2`),
  `QuantumCircuit.LongRangeGate.isImplementationOn_rounds` (a layer of two-site
  gates between distant sites in depth at most `5`), and
  `MPSPreparation.exists_rounds_blockLayerOp_treeLevelsOp`.
- **Caveat:** the scalar may depend on the branch and on `v`, and is not
  normalized; zero outputs, of probability zero, are allowed.

### Local channel conversions

#### `QuantumCircuit.IsProtocol`

- **Declaration:**
  `QuantumCircuit.IsProtocol (Γ : Geometry S) (T : ℕ) (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) : Prop`,
  used here at the ring `QuantumCircuit.Geometry.ring N`.
- **Defined in:** `QICLean/Circuit/Model/Protocol.lean` (QICLean dependency).
- **Meaning:** `Φ` is the map of an unbranched circuit on `Γ` of depth at most
  `T` whose gates and onsite families are trace preserving. On the ring this is
  $\Psi=\Phi_T\circ L_T\circ\Phi_{T-1}\circ\cdots\circ L_1\circ\Phi_0$: layers
  `L_t` of local channels on pairs of neighbouring sites alternate with onsite
  channels $\Phi_t$, layers without cells (`QuantumCircuit.IsProtocol.ofOnsite`)
  that may change the local bases. Attaching an ancilla in a fixed state
  (`KrausFamily.attach`) and discarding it (`KrausFamily.traceRight`) are onsite
  Kraus families. `QuantumCircuit.IsBoundedProtocol Γ B T Φ` adds a bound `B`
  on every basis along the circuit.
- **Source:** Piroli--Styliaris--Cirac, arXiv:2103.13367, main text, paragraph
  "Quantum circuits and LOCC" (the circuits
  $V'=U_\ell V_\ell\cdots U_1V_1U_0$ with local operations $U_n$ on each site
  and its ancillas between the layers $V_n$), with channels in place of
  unitaries.
- **Sanctioned bridges:** `QuantumCircuit.IsProtocol.isChannel` (the map is a channel),
  `QuantumCircuit.IsProtocol.comp` (protocols compose and depths add), `QuantumCircuit.IsProtocol.seq`
  (a sequence of layers is a protocol of at most its length), and
  `QuantumCircuit.IsProtocol.traceAdjointMap_mem_supportedOperators_graphNeighborhood` (light
  cone of radius `T` of the Heisenberg picture on the ring). Grouping `k` consecutive
  sites is QICLean's
  `QuantumCircuit.IsProtocol.block` with `QuantumCircuit.Geometry.ringBlocking`:
  for positive block count and nonempty input bases it gives depth at most
  `2T` for even block counts and `3T` in general, with exact equality on all
  operators. No dimension bound is carried through the blocking.
  `QuantumCircuit.IsConversion.block_trans` composes an unblocked conversion
  followed by a blocked conversion with bound `2T+U` or `3T+U`; the
  two-block bound is `2T`.
- **Caveat:** the depth `T` counts the two-site layers exactly; onsite channels
  are free. Onsite channels may enlarge the dimension, and a layer on the
  enlarged sites still costs one depth unit. No uniform intermediate-dimension
  bound is imposed. There is no classical feedforward. The source's intersite
  gates act only on fixed-dimensional physical qudits. A uniform-depth
  simulation there holds for protocols of uniformly bounded local dimension
  (`QuantumCircuit.IsBoundedProtocol.exists_portRing_isQCccBlock`) and is
  impossible without such a bound
  (`QuantumCircuit.not_exists_uniform_portRing_depth_bound`). See
  the QICLean note <https://sirui-lu.com/QICLean/paper-gaps/psc21_local_channel_phase_scope.pdf>.

#### `QuantumCircuit.IsAdaptiveProtocol`

- **Declaration:**
  `QuantumCircuit.IsAdaptiveProtocol (Γ : Geometry S) (T : ℕ) (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) : Prop`,
  used here at the ring `QuantumCircuit.Geometry.ring N`.
- **Defined in:** `QICLean/Circuit/Model/Protocol.lean` (QICLean dependency).
- **Meaning:** `Φ` is the map of a circuit of trace-preserving plain gates and
  onsite families, of depth at most `T`, whose later layers may depend on the
  outcomes of earlier ones. Onsite operations and communication of the
  outcomes cost zero depth; the map sums the unnormalized branches, including
  those of probability zero, and never divides by probabilities.
- **Source:** arXiv:2103.13367, paragraph "State transformations with QC and
  LOCC", motivates finite adaptive operations. The formal predicate uses
  enlarged-site gate costs rather than the source's fixed physical-qudit costs.
- **Sanctioned bridges:** `QuantumCircuit.IsAdaptiveProtocol.isChannel`,
  `QuantumCircuit.IsAdaptiveProtocol.comp` (additive depth bounds), `QuantumCircuit.IsAdaptiveProtocol.step`
  (classical feedforward), `QuantumCircuit.IsProtocol.adaptive` (deterministic protocols are
  included), and `QuantumCircuit.Circuit.isAdaptiveProtocol_map` (the average map of a
  measurement circuit has the same depth bound).
- **Caveat:** intermediate onsite dimensions are unrestricted; a two-site
  gate on the enlarged spaces still costs one layer, so this depth does not
  bound the depth in the source's physical-qudit model. Also,
  this is an upper bound on quantum depth. The source fixes the number of
  composed `QCcc` blocks independently of system size; a block can already
  contain sequential measurements/corrections at many sites. The circuit does
  not record a fixed-number source-block decomposition with the required
  internal measurement/control order and one-measurement-per-site rule. See
  `docs/paper-gaps/psc21_adaptive_channel_round_scope.tex`.

#### `QuantumCircuit.IsAdaptiveConversion`

- **Declaration:**
  `QuantumCircuit.IsAdaptiveConversion (Γ : Geometry S) (T : ℕ) (ρ : Matrix (Config X) (Config X) ℂ) (σ : Matrix (Config Z) (Config Z) ℂ) : Prop`.
- **Defined in:** `QICLean/Circuit/Model/Protocol.lean` (QICLean dependency).
- **Meaning:** there is a map `Φ` with `IsAdaptiveProtocol Γ T Φ` and
  `Φ ρ = σ`.
- **Source:** arXiv:2103.13367, paragraph "State transformations with QC and
  LOCC", with the enlarged-site and finite-round scope of
  `IsAdaptiveProtocol`.
- **Sanctioned bridges:** `QuantumCircuit.IsAdaptiveConversion.refl`,
  `QuantumCircuit.IsAdaptiveConversion.mono`, `QuantumCircuit.IsAdaptiveConversion.trans`,
  `QuantumCircuit.IsAdaptiveConversion.density`, and `QuantumCircuit.IsConversion.adaptive`.
- **Caveat:** exact, directed conversion on arbitrary input operators;
  positivity and unit trace of the output follow from those of the input.
  No symmetry or asymptotic phase classification is asserted.

#### `QuantumCircuit.IsConversion`

- **Declaration:**
  `QuantumCircuit.IsConversion (Γ : Geometry S) (T : ℕ) (ρ : Matrix (Config X) (Config X) ℂ) (σ : Matrix (Config Z) (Config Z) ℂ) : Prop`,
  used here at the ring `QuantumCircuit.Geometry.ring N`.
- **Defined in:** `QICLean/Circuit/Model/Protocol.lean` (QICLean dependency).
- **Meaning:** `σ = Φ ρ` for a map `Φ` with `IsProtocol Γ T Φ`.
- **Source:** arXiv:2103.13367, main text, paragraph "Quantum circuits and
  LOCC" (circuits with ancillas attached to each site) and paragraph "Phases
  of matter" (a protocol "where ancillas are traced out at the end, defines a
  quantum channel"), without measurements or classical communication.
- **Sanctioned bridges:** `QuantumCircuit.IsConversion.refl` (depth `0`),
  `QuantumCircuit.IsConversion.mono`, `QuantumCircuit.IsConversion.trans` (depths add),
  `QuantumCircuit.IsConversion.density` (a conversion of a density matrix is a density
  matrix), `QuantumCircuit.IsConversion.ofOnsite_seq` (attach, run a sequence
  of channel layers, discard), and
  `QuantumCircuit.IsConversion.trace_mul_mul_eq_of_isGraphSeparated` (vanishing
  connected correlations beyond ring distance `2T` from a product input).
- **Caveat:** the relation is directed and not symmetric: a channel need not be
  undone by another channel. Neither `ρ` nor `σ` is required to be a density
  matrix; positivity and unit trace of `σ` follow from those of `ρ` by
  `QuantumCircuit.IsConversion.density`. Conversions are exact; the approximate
  and asymptotic local-channel relations below extend this relation without
  classical feedforward. The full phase equivalence in arXiv:2103.13367 and
  blocking of sites are not formalized here.

#### Approximate and asymptotic local channel conversion

Approximate conversion in trace norm, asymptotic conversion in polylogarithmic depth and phase
equivalence of local channel protocols are QICLean's `QuantumCircuit.IsApproxConversion`,
`QuantumCircuit.IsAsymptoticConversion` and `QuantumCircuit.IsPhaseEquivalent`, defined in
`QICLean/Circuit/Model/Approximate.lean` (QICLean dependency) for a circuit geometry and used
here at the ring `QuantumCircuit.Geometry.ring N`, with the trace norm `Matrix.traceNorm` of
operators on the configurations. The scope of the local channel model relative to the source
`QCcc` relation is recorded in the QICLean note
<https://sirui-lu.com/QICLean/paper-gaps/psc21_local_channel_phase_scope.pdf>.

### Lieb–Robinson propagation on finite graphs

#### `ManyBody.heisenbergCommutatorNorm`

- **Declaration:**
  `ManyBody.heisenbergCommutatorNorm (H B : Matrix (Config X) (Config X) ℂ) (S : Finset V) (t : ℝ) : ℝ`,
  with `ManyBody.heisenbergEvolution H t A = e^{itH} A e^{-itH}`.
- **Defined in:** `QICLean/ManyBody/Dynamics/CommutatorRecursion.lean`.
- **Meaning:** the operator norm of `A ↦ [τ_t(A), B]` restricted to
  `ManyBody.supportedOperators X S`, for any finite system of sites `X`.
- **Source:** Hastings–Koma, arXiv:math-ph/0507008, Appendix A, (A.13); the
  function `F(X, t)` of OpenAI, *A two-dimensional area law from a global
  spectral gap*, Lemma 4.1 (`03-quasilocal.tex`, lines 70–74).
- **Sanctioned bridges:**
  `ManyBody.heisenbergCommutatorNorm_le_integral` (the local commutator
  recursion for an arbitrary finite interaction family),
  `ManyBody.norm_heisenberg_commutator_le_graphDistance` and
  `ManyBody.exists_graph_lieb_robinson` (graph-distance propagation with
  constants depending only on the support diameter, support size and per-site
  interaction budget), and
  `ManyBody.heisenberg_commutator_eq_zero_of_edist_eq_top` (exact
  vanishing between connected components). The finite-ring estimate
  `ManyBody.norm_heisenberg_commutator_le_ringSupportDistance` is a
  nearest-neighbor ring consumer of the same recursion.
- **Caveat:** the graph theorems take the per-support size bound and the
  per-site norm budget as hypotheses. On a finite induced square-lattice domain
  they are discharged in `QICLean/ManyBody/Hamiltonian/PlaneLocality.lean`:
  `ManyBody.IsAdmissibleSupport.card_le` gives the size bound
  `v_R = 1 + 2R(R + 1)`,
  `ManyBody.PlaneInteraction.sum_norm_term_containing_le` gives the
  budget `μ_R J`, and `ManyBody.exists_quasilocal_lieb_robinson` is
  the resulting Lemma 4.1 of the area-law manuscript.

#### `ManyBody.regionExpectation`

- **Declaration:**
  `ManyBody.regionExpectation (D : Finset V) (A : Matrix (Config X) (Config X) ℂ)`,
  with the linear map `ManyBody.regionExpectationLM`; QICLean,
  `QICLean/ManyBody/Sites/RegionExpectation.lean`. TNLean uses it at
  `X := fun _ ↦ Fin q`.
- **Meaning:** the normalized partial trace
  `E_K(B) = |X_{V∖K}|⁻¹ Tr_{V∖K}(B) ⊗ 1`, with the factors at their
  original sites.
- **Source:** OpenAI, *A two-dimensional area law from a global spectral gap*,
  `eq:quasilocal-ce` (`03-quasilocal.tex`, lines 17–29).
- **Sanctioned bridges:** none in TNLean. The spectator form
  `QuantumCircuit.spectatorSiteExpectation` is the region expectation of the
  system with one extra site carrying the spectator, by definition.

#### Positive quasi-local constraints (`ManyBody.Interaction.positiveTerm`)

- **Declaration:** `ManyBody.Interaction.positiveTerm Φ p J Δ Ω i`, the constraint
  `SpectralFilter.positiveConstraint c_* (SpectralFilter.centeredFilter p (Δ / 2) H Ω hᵢ)`,
  with its ball expectations
  `ManyBody.regionExpectation (ManyBody.graphBall G aᵢ l) kᵢ`.
- **Defined in:** `QICLean/ManyBody/Hamiltonian/PositiveTerm.lean`; the ball tails, the
  component support and the root channels of Lemma 4.4 in
  `QICLean/ManyBody/Hamiltonian/Constraint/PositiveConstraints.lean`.
- **Meaning:** `kᵢ = |Mᵢ| / c_*`, where `Mᵢ` is the term `hᵢ` filtered below the gap and
  centered at the ground vector; the positive contractions annihilate `Ω`, their sum
  dominates `c_*⁻¹ (H - E₀ I) ≥ (Δ / c_*) (I - |Ω⟩⟨Ω|)`, and the ball tails decay like
  `e^{-c l^{p/(p+1)}}`.
- **Source:** OpenAI, *A two-dimensional area law from a global spectral gap*,
  Proposition 4.3 (`prop:positive`) and Lemma 4.4 (`lem:quasilocal-roots`),
  `03-quasilocal.tex`, lines 220–389.
- **Sanctioned bridges:** `ManyBody.Interaction.positiveTerm_mulVec_eq_zero`,
  `ManyBody.Interaction.smul_one_sub_vecMulVec_le_sum_positiveTerm`,
  `ManyBody.IsUniformlyLocal.norm_positiveTerm_sub_regionExpectation_graphBall_le`,
  `ManyBody.Interaction.positiveTerm_mem_supportedOperators_component`,
  `ManyBody.quasilocalRoots`.
- **Caveat:** stated for a general finite graph with the support, multiplicity and
  sphere-growth hypotheses of the propagation estimate. On finite induced square-lattice
  domains these hypotheses are discharged in `QICLean/ManyBody/Hamiltonian/Constraint/LatticeConstraints.lean`:
  `ManyBody.latticePositiveConstraints` and
  `ManyBody.latticeQuasilocalRoots` are Proposition 4.3 and Lemma 4.4
  there, with constants depending only on `p`, `R`, `J` and `Δ`.

## Inhomogeneous short-range correlated chains

### `MPSTensor.IsInjectiveOn`

- **Declaration:**
  `MPSTensor.IsInjectiveOn (B : MPSTensor n D) (S : Set (Fin D × Fin D)) : Prop`.
- **Defined in:** `TNLean/MPS/Tensor/Physical/SupportedPolar.lean`.
- **Meaning:** every matrix `B^i` vanishes at the entries outside `S`, and the
  matrices `B^i` span every matrix unit `|α⟩⟨β|` with `(α, β) ∈ S`.
- **Source:** arXiv:2307.01696, footnote to the paragraph "Approximation
  through the fixed-point state" (the blocked tensors are assumed injective),
  applied to zero-padded blocked tensors of chains with bond dimensions at
  most `D`.
- **Sanctioned bridges:** `MPSTensor.isInjectiveOn_univ_iff` (for `S` the set
  of all pairs it is `Kraus.IsInjective`), `MPSTensor.polarSupportMatrix_eq_diagonal`
  (the support projector of `B = V P` is the coordinate projector onto `S`),
  `MPSTensor.sum_star_polarIsoMatrix_mul`, `MPSTensor.polarPosTensor_eq_zero`.
- **Caveat:** for a rectangle `S = [0, a) × [0, b)` the predicate may be read as
  injectivity of a zero-padded tensor with bond dimensions `a` and `b`; no
  rectangular tensor is defined and that reading is not proved.

### `VaryingBondChain.IsBlockInjective`

- **Declaration:**
  `VaryingBondChain.IsBlockInjective (A : VaryingBondChain d D N) (hN : ∑ k, ℓ k = N) : Prop`,
  for a ring of `N ≥ 1` sites with bond dimensions at most `D`, cut into `M`
  blocks of lengths `ℓ`.
- **Defined in:** `TNLean/MPS/Preparation/Inhomogeneous/VaryingBondBlocks.lean`.
- **Meaning:** for every block `k`, the blocked tensor of block `k` of the
  zero-padded chain (`VaryingBondChain.zeroPad`) spans every matrix unit
  `|α⟩⟨β|` with `α < D_{o_k}` and `β < D_{o_{k+1}}`, the dimensions of the bonds
  at the ends of the block.
- **Source:** arXiv:2307.01696, footnote to the paragraph "Approximation
  through the fixed-point state" (the blocked tensors are assumed injective),
  for the chains of the paragraph "Inhomogeneous short-range correlated MPS".
- **Sanctioned bridges:** `VaryingBondChain.isBlockInjective_iff_forall_isInjectiveOn`
  (for blocks of at least one site, the predicate holds iff each padded blocked
  tensor is `MPSTensor.IsInjectiveOn` its rectangle) and its forward direction
  `VaryingBondChain.IsBlockInjective.isInjectiveOn`.
- **Caveat:** the source's condition concerns the rectangular blocked tensor;
  the identification of the corner of the padded blocked tensor with the
  rectangular product is not proved. For a block of length zero the padded
  blocked tensor is the identity `1_D`, and the predicate differs from the
  rectangular reading; every theorem using it assumes blocks of at least one
  site. See `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

### `VaryingBondChain.IsPairApproximable`

- **Declaration:**
  `VaryingBondChain.IsPairApproximable (A : VaryingBondChain d D N) (hN : ∑ k, ℓ k = N) (δ : ℝ) : Prop`,
  for a ring of `N ≥ 1` sites with bond dimensions at most `D`, cut into `M`
  blocks of lengths `ℓ`.
- **Defined in:** `TNLean/MPS/Preparation/Inhomogeneous/InhomogeneousPreparation.lean`.
- **Meaning:** the state `|φ_pos⟩` of the positive parts is nonzero, and there
  are unit vectors `ω^k` on `ℂ^{D_j} ⊗ ℂ^{D_j}`, `j` the bond joining block `k`
  to block `k + 1`, whose product `|Ω⟩ = ⊗ₖ |ω^k⟩_{R_k L_{k+1}}` has error
  `1 - |⟨Ω|φ_pos⟩| ≤ δ` against the normalized state `|φ_pos⟩` of the positive
  parts of the polar decompositions of the blocked tensors. The blocked
  tensors, positive parts and pairs are those of the chain padded with zeros
  to bond dimension `D` (`VaryingBondChain.zeroPad`,
  `VaryingBondChain.padPairs`).
- **Source:** arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated
  MPS" (finite correlation length of a sequence of states "with bond dimension
  at most `D`"), for one member of the sequence.
- **Sanctioned bridges:**
  `MPSPreparation.exists_isPreparedInDepth_of_isPairApproximable` (preparation
  in depth at most `C L` with error at most `δ` against the normalized state of
  the chain, when the block lengths lie between `2 ⌈log_d D⌉` and `L`; the blocked
  tensors need not be injective).
- **Caveat:** the source's condition is asymptotic, an error tending to `0` as
  `N → ∞` after blocking `q = O(log N)` sites; the predicate fixes one ring and
  one cutting into blocks; see
  `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

## Inhomogeneous long-range correlated chains

### `MPSPreparation.IsInhomogeneousLongRangeSectorMixing`

- **Declaration:**
  `MPSPreparation.IsInhomogeneousLongRangeSectorMixing {d D N : ℕ} (A : MPSChainTensor (Fin d) (Fin D) N) (K r c₀ : ℝ) : Prop`.
- **Defined in:** `TNLean/MPS/Preparation/Inhomogeneous/InhomogeneousLongRangeClass.lean`.
- **Meaning:** the site-dependent chain `A` decomposes as a weighted block sum
  `MPSPreparation.inhomogeneousBlockSum Aj ι μ` of `b` sectors with injective
  disjoint-range coordinate embeddings `ι j : Fin (Dj j) → Fin D`, site weights
  satisfying `‖μ j i‖ ≤ 1` and total squared ring-weight lower bound
  `c₀ ≤ ∑ j, ‖∏ i, μ j i‖ ^ 2`, and site-dependent density matrices `σ j i`
  (`(σ j i).PosSemidef`, `(σ j i).trace = 1`) such that on every nonempty
  nonwrapping interval `[a, a + n)` of length `n`:
  1. each sector transfer matrix is within `K * Real.exp (-(r * n))` in operator
     norm of the rank-one reset onto `σ j ⟨a, _⟩`;
  2. each inter-sector mixed transfer map (`j ≠ j'`) has operator norm at most
     `K * Real.exp (-(r * n))`.
  The sector count `b`, sector bond dimensions `Dj`, embeddings `ι`, complex
  weights `μ`, and density matrices `σ` may vary with `N` and across sites.
- **Source:** Malz–Styliaris–Wei–Cirac, arXiv:2307.01696v2, concluding
  inhomogeneous long-range remark after eq. (19) (sufficient condition for
  the coherent-pair approximation defining that class).
- **Sanctioned bridges:**
  `MPSPreparation.chainState_ne_zero_of_isInhomogeneousLongRangeSectorMixing`
  (automatic nonvanishing for sufficiently large `N`),
  `MPSPreparation.exists_isCoherentPairApproximable_of_isInhomogeneousLongRangeSectorMixing`
  and `MPSPreparation.exists_uniform_coherentPair_rate_of_isInhomogeneousLongRangeSectorMixing`
  (uniform exponential coherent-pair rate `(C, r / 2)` depending only on
  `(D, K, r, c₀)`), and the resulting depth bounds
  `MPSPreparation.exists_inhomogeneousLongRange_depth_le_log_of_sectorMixing`,
  `MPSPreparation.exists_inhomogeneousLongRange_depth_le_log_log_of_sectorMixing`,
  `MPSPreparation.exists_inhomogeneousLongRange_depth_le_log_eventually_of_sectorMixing`,
  and `MPSPreparation.exists_inhomogeneousLongRange_depth_le_log_log_eventually_of_sectorMixing`.
  In the reverse direction from local window data,
  `MPSPreparation.exists_isInhomogeneousLongRangeSectorMixing_of_windowClass`
  places every member of `MPSPreparation.IsInhomogeneousLongRangeWindowClass`
  into this class.
- **Caveat:** this predicate is a quantitative sufficient class, not an
  equivalence with the source paper's class, which is defined by coherent-pair
  approximation; no converse (necessity) is asserted, and the class does not cover
  chains whose inter-sector mixed maps fail to decay exponentially. See
  `docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.

### `MPSPreparation.IsInhomogeneousLongRangeWindowClass`

- **Declaration:**
  `MPSPreparation.IsInhomogeneousLongRangeWindowClass {d D N : ℕ} (A : MPSChainTensor (Fin d) (Fin D) N) (s : ℕ) (η c₀ : ℝ) : Prop`.
- **Defined in:** `TNLean/MPS/Preparation/Inhomogeneous/InhomogeneousLongRangeWindow.lean`.
- **Meaning:** the chain `A` decomposes as a weighted block sum
  `MPSPreparation.inhomogeneousBlockSum Aj ι μ` of `b` nonempty sectors
  (`0 < Dj j`) along injective disjoint-range coordinate embeddings `ι`, with
  `‖μ j i‖ ≤ 1` and `c₀ ≤ ∑ j, ‖∏ i, μ j i‖ ^ 2`, such that every sector tensor
  `Aj j i` has a trace-preserving transfer map, every contiguous `s`-site
  window of each sector satisfies a Choi minorization
  `choiMatrix ≥ (η / Dj j) • (τ ⊗ₖ 1)` for a density matrix `τ`, and every
  contiguous `s`-site inter-sector mixed transfer map (`j ≠ j'`) has operator
  norm at most `1 - η`.
- **Source:** local checkable sufficient criterion for the concluding
  inhomogeneous long-range remark of arXiv:2307.01696v2, combining Wolf
  Theorem 8.17 (Dobrushin contraction from Choi minorization) with `s`-window
  inter-sector contraction.
- **Sanctioned bridges:**
  `MPSPreparation.exists_isInhomogeneousLongRangeSectorMixing_of_windowClass`
  (with `K, r > 0` depending only on `(d, D, s, η)`, implying
  `MPSPreparation.IsInhomogeneousLongRangeSectorMixing`),
  `MPSPreparation.exists_inhomogeneousLongRange_depth_le_log_log_of_windowClass`,
  `MPSPreparation.exists_inhomogeneousLongRange_depth_le_log_log_eventually_of_windowClass`,
  and the explicit non-translation-invariant witness
  `MPSPreparation.isInhomogeneousLongRangeWindowClass_skewedGHZChainTensor` /
  `MPSPreparation.exists_skewedGHZChain_measurement_depth_le_log_log`
  (separating `O(log(log(N / ε) + 1))` measurement-tree depth from
  `O(log(N / ε))` unitary depth).
- **Caveat:** this predicate is strictly stronger than
  `MPSPreparation.IsInhomogeneousLongRangeSectorMixing` (it requires sitewise
  trace-preserving sectors and uniform fixed-window Choi minorization rather
  than asymptotic transfer convergence), and both are sufficient criteria rather
  than characterizations of the source paper's inhomogeneous class.
  See `docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.

## Efficient approximation of one-dimensional families

### `TNLean.MPS.AreaLaw.IsEfficientlyApproximableByMPS`

- **Declaration:**
  `TNLean.MPS.AreaLaw.IsEfficientlyApproximableByMPS {q : ℕ} {lengths : Set ℕ} (ψ : ∀ N : lengths, EuclideanSpace ℂ (Fin N.val → Fin q)) : Prop`,
  for a family of vectors on open chains indexed by an arbitrary set of chain
  lengths.
- **Defined in:** `TNLean/MPS/AreaLaw/EntropyScaling/VonNeumannObstruction.lean`.
- **Meaning:** for every accuracy `δ > 0` there are `C > 0` and `m : ℕ`,
  chosen after `δ` and uniform over all chain lengths in the index set, such
  that each `ψ N` has an open-boundary matrix product approximant `φ` of bond
  dimension `D ≤ C (N + 1)^m` with
  `‖|ψ N⟩⟨ψ N| - |φ⟩⟨φ|‖₁ ≤ δ`. The error is the full trace norm, without a
  factor one half. The approximant need not be normalized, and no consistency
  between different chain lengths is required; finitely many exceptional
  lengths are absorbed into `C`.
- **Source:** Schuch–Wolf–Verstraete–Cirac, arXiv:0705.0292v2,
  `paper_v2.tex`, lines 198–210 (definition) and lines 160–173 (unnormalized
  approximants).
- **Sanctioned bridges:**
  `TNLean.MPS.AreaLaw.isEfficientlyApproximableByMPS_of_renyiEntropy_le`
  (the source's sufficient condition, lines 271–276: for unit vectors, a
  bound `S_α ≤ c log N + c'` at a fixed order `0 ≤ α < 1` on every internal
  prefix marginal implies the predicate; the construction supplies normalized
  approximants). The finite-chain inputs are
  `exists_normalized_isOpenMPS_of_renyiEntropy_le` for `0 < α < 1` and
  `isOpenMPS_of_regionState_rank_le` for order zero.
- **Caveat:** no converse is asserted. The predicate fixes the accuracy before
  the polynomial; it is not a statement about a single chain length, and it is
  not the half-trace-norm convention.

### `TNLean.MPS.AreaLaw.IsIntervalSpanWithRankBound`

- **Declaration:**
  `TNLean.MPS.AreaLaw.IsIntervalSpanWithRankBound (L q p r count : ℕ) (xi : ℝ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) : Prop`.
- **Defined in:** `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTrimming/IntervalGenerators.lean`.
- **Meaning:** there are `n ≤ count` vectors `u i` on the interval `[p, r]`
  whose span is exactly `S`, and every internal cut `j < r - p - 1` of every
  `u i` has Schmidt rank `R` with `xi² R ≤ count`.
- **Source:** Arad–Landau–Vazirani–Vidick, arXiv:1602.08828v2, collective
  trimming, lines 646–697 (the count and per-vector rank bounds retained by
  `lem:trimming`), used in the degenerate-ground-space construction,
  lines 1777–1817.
- **Sanctioned bridges:**
  `TNLean.MPS.AreaLaw.IsIntervalSpanWithRankBound.finrank_le` (the recorded count bounds
  `finrank S`); `isIntervalSpanWithRankBound_intervalTrimSubspace` (the
  collective trim of an orthonormal basis of size `n ≤ count` satisfies the
  predicate).
- **Caveat:** the cutwise rank bound is a property of an existentially chosen
  spanning family, not of every vector in `S`. A linear combination of the
  generators can have Schmidt rank up to the sum of their ranks, so no uniform
  rank bound on the whole span follows.

## Truncated Hamiltonians and improving families (ALVV)

These predicates state hypotheses and conclusions shared by the constructions of
Arad–Landau–Vazirani–Vidick on an open chain cut into five regions. Each is a
conclusion proved from the interactions by the theorem named in the last column,
unless it is said to be a hypothesis.

| Declaration | Mathematical meaning | Source | Bridges and caveats |
|---|---|---|---|
| `TNLean.MPS.AreaLaw.IsTwoWindowFamily a b F` | The operators `F` are the nearest-neighbour terms of two windows of `2ℓ` bonds starting at `a` and `b`, with three bulk operators supported to the left, between and to the right of the windows | arXiv:1602.08828v2, equation H-mid-cut, lines 810–821 | The hypothesis of the two-window rank bounds, such as `TNLean.MPS.AreaLaw.operatorSchmidtRank_aeval_two_window_le_pow`. It records supports only; positivity and norms are separate hypotheses. |
| `TNLean.MPS.AreaLaw.IsThreeCutForm T E F u v HL HM HR UL VR` | In the coordinates of `T`, `E` and the exterior, every term of `F` except `F u` and `F v` is a sum of three regional operators, and the two crossing terms act on two adjacent regions with factors of operator Schmidt rank at most `q ^ 2` | arXiv:1602.08828v2, equation H-mid-cut, lines 810–821, and Proposition 5.7, lines 1324–1332 | `TNLean.MPS.AreaLaw.exists_threeCut_two_window_factors_with_collars` obtains it from `IsTwoWindowFamily`. The regional operators are not unique. |
| `TNLean.MPS.AreaLaw.TwoWindowCore L q ell a b B` | Two windows of nearest-neighbour terms and an operator between them that is an open-boundary matrix product operator with bond at most `B` | arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333 | Data, not a predicate; `TNLean.MPS.AreaLaw.IsOpenMPO` and `TNLean.MPS.AreaLaw.IsIntervalMPO` state the matrix product form on a chain and on an interval in its increasing coordinates. |
| `TNLean.MPS.AreaLaw.IsMiddleCombination J W X` | `X` is a sum of products of operators on the complement of `J` with the members of `W` on `J` | arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333 | `TNLean.MPS.AreaLaw.IsMiddleCombination.exists_middleFirst` gives the form with the middle factor first. The exterior factors are arbitrary and carry no norm or bond bound. |
| `TNLean.MPS.AreaLaw.TwoWindowCore.IsPolynomialFamily S k χ W` | One family `W`, of bounded cardinality and bond at most `χ`, represents every polynomial of degree at most `k` in the two-window Hamiltonian, for all exterior operators | arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333 | `TNLean.MPS.AreaLaw.exists_common_physical_polynomial_mpo_family` constructs one; `TNLean.MPS.AreaLaw.TwoWindowCore.IsPolynomialFamily.chebyshev_viable` derives the Chebyshev viability estimate. |
| `TNLean.MPS.AreaLaw.HasClippedLowCluster Φ h0 a b ell t mu g tau` | If the least energy `mu` has a gap `g`, the Hamiltonian clipped at `t` on three bulks has a separated low cluster of the original ground-space dimension, `tau / 200`-close to the ground space in both directions | arXiv:1602.08828v2, Corollary 4.6 | `TNLean.MPS.AreaLaw.exists_five_region_independent_scaled_low_cluster` proves it under an exponential tail condition. The spectral gap is a hypothesis inside the predicate. |
| `TNLean.MPS.AreaLaw.SoftWindowComparison eta w delta rho t m` | Uniformly in the chain, the interval and the Hamiltonian, each low-energy window of width `eta` of the original or softly truncated Hamiltonian is `delta`-close to the window of width `eta + w` of the other | arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255 | `TNLean.MPS.AreaLaw.exists_interval_physical_scaled_soft_low_energy_closeness`. It does not assert the printed uniform energy estimate; see `docs/paper-gaps/alvv16_soft_truncation_energy_estimate.tex`. |
| `TNLean.MPS.AreaLaw.ALVV.HasSoftReplacements k1 k2 k3 k4 Φ P` | The soft replacement of any of five regions, its ground energies and eigenbases, the two exponentially small residuals, and a further clause `P` | arXiv:1602.08828v2, `def:soft-trunc` and `lem:exp-approx`, lines 1178–1255 | `TNLean.MPS.AreaLaw.ALVV.exists_five_region_soft_residuals` is the case of trivial `P`; `TNLean.MPS.AreaLaw.ALVV.exists_five_region_soft_clusters` has the cluster comparison as `P`. See `docs/paper-gaps/alvv16_soft_regional_residuals.tex`. |
| `TNLean.MPS.AreaLaw.ALVV.HasSoftApproximants ell m k t xi a b hab hb Φ e P` | The soft Hamiltonians at all admissible centres have approximants within `xi` whose polynomials of degree at most `k` are combinations of one family of matrix product operators, and a further clause `P` holds | arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333 | `TNLean.MPS.AreaLaw.ALVV.hasSoftApproximants_of_minima`. Close operators need not have close spectral spaces; such comparisons belong to `P`. |
| `TNLean.MPS.AreaLaw.ALVV.HasUniformSoftFamily ell m k g tau t a b hab hb Φ h0` | `HasSoftApproximants` with the clause that, for a ground energy with gap at least `g`, the family improves viability for the low cluster of the approximant | arXiv:1602.08828v2, `prop:Cheby-AGSP-eff` and `t:aisefficient`, lines 1311–1420 | `TNLean.MPS.AreaLaw.ALVV.exists_uniform_physical_soft_improving_family` proves it under explicit scale conditions, and `TNLean.MPS.AreaLaw.ALVV.exists_calibrated_uniform_physical_soft_improving_family` chooses the scales. The parameters differ from the source; see `docs/paper-gaps/alvv16_soft_regional_residuals.tex`. |
| `TNLean.MPS.AreaLaw.ALVV.HasSoftWindows` | The low-energy spaces of a Hamiltonian and of its three soft truncations are close in buffered windows, with loss set by the two residuals | arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437 | Supplied by `TNLean.MPS.AreaLaw.ALVV.exists_soft_low_density_polynomial_core` and used by `TNLean.MPS.AreaLaw.ALVV.soft_ld_tree_window_closeness_and_viability`. No spectral gap is assumed. |
| `TNLean.MPS.AreaLaw.ALVV.HasLowEnergyWindow` | At one energy cutoff, words in a family of operators take a viable subspace for an upper target space to a more viable one for a lower target space, both close to the low-energy spaces of the Hamiltonian | arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437 | Obtained from `HasSoftWindows` by `TNLean.MPS.AreaLaw.ALVV.soft_ld_tree_window_closeness_and_viability`; part of `TNLean.MPS.AreaLaw.ALVV.IsSoftLDLongIntervalWordFamily`. |
| `TNLean.MPS.AreaLaw.HasBufferedLowEnergyTargets a b ell t etaLD w delta M Φ` | The low-energy spaces of the clipped five-region Hamiltonian bracket those of the original, up to `delta` and buffers of width `w`, at all cutoffs from `3w` to `etaLD` | arXiv:1602.08828v2, `t:aisgapless`, lines 1027–1041 | `TNLean.MPS.AreaLaw.exists_five_region_independent_low_energy_targets_of_residual_budget_at_error`. The hard-truncation counterpart of `HasSoftWindows`; neither implies the other. |
| `TNLean.MPS.AreaLaw.HasMeasurableParent parent` | The parent map of an interval tree gives a retained space whose projection is jointly measurable in a measurable candidate space and in the coordinate of the interval | arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817 | A hypothesis of the failure bounds for independent interval trees; `TNLean.MPS.AreaLaw.IntervalParent` is the type of the parent map. |
| `TNLean.MPS.AreaLaw.FixedChildFailureLE` | If the two midpoint children determined by the other coordinates have the required property, the parent fails to have it on a set of its own coordinate of measure at most `β` | arXiv:1602.08828v2, Figure `fig:algo1`, lines 1777–1817 | The hypothesis of `TNLean.MPS.AreaLaw.measure_guarded_independentIntervalTree_update_le`. It is conditional on the children and does not bound the failure of the whole tree. |
| `TNLean.MPS.AreaLaw.ALVV.CanonicalNodeFailureLE` | For all `δ`-viable children of dimension at most `count`, the canonical parent of `[p, r)` with cut `j` fails to be `δ`-viable on a set of coordinates of measure at most `β` | arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878 | The node hypothesis of the canonical word-trimming tree. The factorization of the improving operators and the viability of the children remain separate obligations. |

## Ground-state algorithm oracles

These predicates record what a solver of the one-dimensional ground-state
algorithm of Landau–Vazirani–Vidick (LVV13, arXiv:1307.5143v1, `algo53.tex`) must
return for the correctness and cost theorems to apply. Each is satisfied by the
chosen honest construction. The cost model is recorded in
`docs/paper-gaps/lvv13_cost_model.tex`.

### `TNLean.MPS.AreaLaw.IsBoundaryProgramSolution`

- **Defined in:** `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/FiniteBoundarySelection.lean`.
- **Meaning:** `σ` is a feasible density of the size-trimming convex program at the
  boundary point `X` (positive semidefinite, trace one, supported on `span S ⊗ ℂᵐ`,
  with partial trace within trace-norm distance `η` of `X`) of least left energy
  among all feasible densities, and `u` is a unit eigenvector of `σ` for its
  largest eigenvalue `μ > 0`, fixed by the span projection.
- **Source:** LVV13, `algo53.tex`, equation `eq:conv` and lines 477–478.
- **Sanctioned bridges:** `isAdmissibleLeadingVector_boundaryLeadingVector` (the
  chosen minimizer and its leading vector solve the program).
- **Caveat:** optimality is exact; an approximate solver of the convex program is
  not covered.

### `TNLean.MPS.AreaLaw.IsAdmissibleLeadingVector`

- **Defined in:** `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/FiniteBoundarySelection.lean`.
- **Meaning:** at every boundary point with a nonempty feasible set, the assignment
  returns the leading vector of some `IsBoundaryProgramSolution`.
- **Source:** LVV13, `algo53.tex`, lines 219 and 484–487 (any solver of the convex
  programs).
- **Sanctioned bridges:** `isAdmissibleLeadingVector_boundaryLeadingVector`; it is
  the `leadingVector` field of `TNLean.MPS.AreaLaw.LinearAlgebraQuery.IsValidOracle`.
- **Caveat:** nothing is asserted at infeasible boundary points.

### `ManyBody.ChainInteraction.IsAdmissibleNet` and `IsAdmissibleSolver`

- **Defined in:** `TNLean/MPS/AreaLaw/GroundStateAlgorithm/ViableVector/Selection.lean`.
- **Meaning:** `IsAdmissibleNet` says that for every bond dimension `m` up to the
  uniform cut bound, the net covers the trace-norm unit ball of boundary densities
  within `c / (2L)`, `c = (Δ / 169)²`. `IsAdmissibleSolver` says that at every bond
  dimension the solver is an `IsAdmissibleLeadingVector` for the left part of the
  Hamiltonian at tolerance `c / (2L)`.
- **Source:** LVV13, `algo53.tex`, equation `eq:conv`, lines 472–478, and Claim
  `c:2`, lines 520–527.
- **Sanctioned bridges:** `ManyBody.ChainInteraction.sizeTrimmingSelectionWith_subset_span`
  (the selection of an admissible solver lies in the span of the input family);
  `isAdmissibleNet_oracleNets` and `isAdmissibleSolver_oracleSolver` (a valid
  oracle supplies both).
- **Caveat:** `IsAdmissibleNet` bounds no cardinality; the point count used by the
  cost bound is the separate `boundaryNet_card` field of `IsValidOracle`.

### `TNLean.MPS.AreaLaw.IsAdmissibleFilterFactors`

- **Defined in:** `TNLean/MPS/AreaLaw/GroundStateAlgorithm/GaussianFilter/ViableFilter.lean`.
- **Meaning:** a finite family `F` of left factors at cut `i` contains, for every
  Gaussian filter approximant, the left factors of some cut decomposition
  `∑ₜ Aₜ ⊗ Bₜ` of that approximant.
- **Source:** LVV13, `algo53.tex`, error reduction, with the Gaussian filter of the
  Huang route.
- **Sanctioned bridges:** `isAdmissibleFilterFactors_gaussianFilterFactors` (the
  chosen factors are admissible);
  `isViable_errorReductionSet_of_isAdmissibleFilterFactors` (error reduction with
  admissible factors is viable).
- **Caveat:** the predicate bounds neither the number of factors nor their Schmidt
  ranks; those bounds are the `gaussianFilterFactors_card` and
  `gaussianFilterFactors_rank` fields of `IsValidOracle`.

### `TNLean.MPS.AreaLaw.LinearAlgebraQuery.IsValidOracle`

- **Defined in:** `TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/ValidOracle.lean`.
- **Meaning:** an oracle for the linear-algebra queries of the ground-state program
  that answers the deterministic queries (site extension, Schmidt trimming,
  applying a factor, feasibility) exactly, returns trace-norm nets with the
  standard cover and point bound, admissible leading vectors, admissible filter
  and sampled factors with the standard count and rank bounds, and a unit vector
  of least energy for the final program.
- **Source:** LVV13, `algo53.tex`, lines 219 and 484–487, and the proof of
  Theorem 1, lines 652–678.
- **Sanctioned bridges:** `TNLean.MPS.AreaLaw.LinearAlgebraQuery.isValidOracle_honestOracle`;
  correctness `groundStateProgram_spec_of_valid`, `sweepProgram_spec_of_valid` and
  the sampled variants `sampledGroundStateProgram_spec_of_valid`,
  `measureReal_sampledGroundStateProgram_success_of_valid`; cost
  `cost_groundStateProgram_le_of_valid`,
  `exists_groundStateProgram_cost_polynomial_of_valid`, and on the sampled route
  `cost_sampledGroundStateProgram_le_of_valid` and
  `exists_sampledGroundStateProgram_success_cost_polynomial_of_valid`; Theorem 1
  with explicit accuracy `exists_theorem_one_of_valid`, and with the printed
  exponent `exists_theorem_one_exponent_of_valid`.
- **Caveat:** feasibility answers must equal the honest ones, and optimal convex
  solutions are exact; numerical tolerance in the solver is not modelled.

## The projected Schrödinger equation

### `ProjectedSchrodinger.IsSolution`

- **Declaration:** `ProjectedSchrodinger.IsSolution H P ψ : Prop`, for a bounded operator `H` on a
  complex inner product space, a family `P : ℝ → E →L[ℂ] E` and a curve `ψ : ℝ → E`.
- **Defined in:** `TNLean/Algebra/ProjectedSchrodinger.lean`.
- **Meaning:** `ψ` is differentiable, every `P t` is symmetric, and
  $i\psi'(t)=P(t)H\psi(t)$.
- **Source:** arXiv:2011.12127, line 677 (the time-dependent variational principle).
- **Caveat:** `P t` is arbitrary. That it is the projection onto the tangent space of the matrix
  product states at `ψ t` is not part of the predicate.

### `MPSTensor.IsVariationalEvolution`

- **Declaration:** `MPSTensor.IsVariationalEvolution H A : Prop`, for a bounded operator `H` on the
  states of `N` sites and a curve `A : ℝ → MPSTensor d D`.
- **Defined in:** `TNLean/MPS/Tensor/VariationalEvolution.lean`.
- **Meaning:** the periodic state `ψ` of `A t` satisfies $i\psi'(t)=P(t)H\psi(t)$, where $P(t)$ is the
  orthogonal projection onto the tangent space `MPSTensor.tangentSpace (A t) N`.
- **Source:** arXiv:2011.12127, line 677 (the time-dependent variational principle).
- **Bridge:** `MPSTensor.IsVariationalEvolution.isSolution` gives `ProjectedSchrodinger.IsSolution`.

## Worked examples

### `MPSTensor.IsPeriodicWState`

- **Declaration:** `MPSTensor.IsPeriodicWState (A : MPSTensor 2 D) (N : ℕ) : Prop`.
- **Defined in:** `TNLean/MPS/Examples/PVBS/WStatePeriodic.lean`.
- **Meaning:** the trace contraction
  $\operatorname{tr}(A^{\sigma_1}\cdots A^{\sigma_N})$ equals the unnormalized
  W-state amplitude on every configuration of $N$ sites, that is, $A$ is a
  translationally invariant periodic representation of $\ket{W_N}$.
- **Source:** the notion of a translationally invariant representation of the
  W state in arXiv:2011.12127, Appendix A, "The W state", line 2362. The
  predicate itself is a project definition.
- **Sanctioned bridges** At a single length,
  `MPSTensor.le_sq_of_isPeriodicWState` gives $N\le D^2$.
  `MPSTensor.WClock.isPeriodicWState_ofGap` constructs a representation from
  a period and a minimum gap. The printed open-boundary tensor realizes W by
  `MPSTensor.wTensor_openState_eq_wIndicator`.
- **Caveat** The obstructions `MPSTensor.not_isPeriodicWState_of_lt` and
  `MPSTensor.exists_not_isPeriodicWState_le` concern one tensor at several
  lengths.

### `MPSTensor.periodicWBond`

- **Defined in** `TNLean/MPS/Examples/Dicke/Minimum.lean`.
- **Meaning** The least $D$ for which `MPSTensor.IsPeriodicWState` holds at
  the specified length. For $N>0$ the minimum is attained by
  `MPSTensor.exists_isPeriodicWState_periodicWBond` and
  `MPSTensor.tendsto_periodicWBond_div_sqrt` gives $D_W(N)/\sqrt N\to1$.
- **Caveat** The matrices can change with length. A boundary represented by one
  insertion costs at most this factor by `MPSTensor.exists_mpv_eq_cyclic_boundary`.
  The additive error above the integer square root is bounded by
  `MPSTensor.periodicWBond_error_pow`. For commuting letters the exact
  minimum is $N$ by `MPSTensor.exists_commuting_isPeriodicWState_iff`.

### `MPSTensor.IsBondMinimalAt`

- **Defined in** `TNLean/MPS/CanonicalForm/Periodic/ActiveBlocks.lean`.
- **Meaning** A homogeneous periodic tensor has minimum bond dimension among
  all tensors with the same amplitudes at one specified length. Multiplicities,
  normal forms and positivity are unrestricted. The zero state admits bond zero.
- **Sanctioned bridges** `MPSTensor.exists_bondMinimalAt` minimizes a given
  representation. `MPSTensor.exists_minimal_mpv_of_middle_cut` constructs a
  minimum representation of any cyclic state at positive length and bounds
  the bond in terms of the middle Schmidt rank and the W cost.

### `MPSTensor.HasTensorRankLE`

- **Defined in** `TNLean/MPS/Tensor/ProductRank/Basic.lean`.
- **Meaning** The state is a sum of at most $K$ product vectors. Their factors
  may vary from site to site. This is ordinary complex tensor rank.
- **Sanctioned bridges** `MPSTensor.HasTensorRankLE.cutRank_le` bounds every
  Schmidt rank. `MPSTensor.HasTensorRankLE.exists_mpv_eq` realizes a cyclic
  state at bond at most $K$ if $N>4K^2$. See also
  `MPSTensor.exists_minimal_mpv_of_all_cuts`.
- **Caveat** Bounding every Schmidt rank does not bound tensor rank uniformly
  in $N$, as witnessed by `MPSTensor.cutRank_wIndicator_le_two` and
  `MPSTensor.hasTensorRankLE_wIndicator_iff`.

### `MPSTensor.CyclicWord.IsSpanning`

- **Defined in** `TNLean/MPS/Examples/Dicke/CyclicWord.lean`.
- **Meaning** Words in the physical letters of one fixed length $L$ span the
  finite-dimensional complex algebra. For $L>0$ this persists at longer
  lengths by `MPSTensor.CyclicWord.IsSpanning.mono`.
- **Sanctioned bridges** For a cyclic linear functional and a positive
  spanning length, `MPSTensor.CyclicWord.bounded_mpv_iff_vanishes_jacobson`
  characterizes bounded periodic bond along arbitrarily large lengths by
  vanishing on the Jacobson radical. Generation by words of mixed lengths
  alone does not suffice.

## Scalar L-symbols of group matrix product operators

### `StabilizerRepresentatives.solutionSetoid`

- **Declaration:** `StabilizerRepresentatives.solutionSetoid ω`, on
  permutation-coefficient two-cochains
  `F : G × G → PermutationCochains.representation G X ℂˣ` solving
  `groupCohomology.d₂₃ (PermutationCochains.representation G X ℂˣ) F = PermutationCochains.constCochain ω`
  for a group `G` acting on a set `X`.
- **Defined in:** `QICLean/Algebra/Cohomology/StabilizerCocycleReconstruction.lean`.
- **Meaning:** `F₁ - F₂ ∈ groupCohomology.coboundaries₂ (PermutationCochains.representation G X ℂˣ)`,
  that is, `F₁ = F₂ - groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) c`
  for some permutation one-cochain `c`. In label coordinates via
  `PermutationCochains.twoCochainEquiv` and `PermutationCochains.oneCochainEquiv`,
  $L_1{}^x_{g,h}=\gamma^x_{gh}(\gamma^{hx}_g\gamma^x_h)^{-1}L_2{}^x_{g,h}$
  with the fusion-tensor gauge held equal to one.
- **Source:** arXiv:2203.12563, `gdgroup` with the fusion gauge fixed as at
  line 761, `Papers/2203.12563/REsubmission.tex:716-721,761`.
- **Sanctioned bridges:**
  `StabilizerRepresentatives.isMulCoboundary₂_div_iff_inducedLSymbol_sub_mem_coboundaries₂`
  and `StabilizerRepresentatives.add_inducedLSymbol_sub_mem_coboundaries₂_iff`
  identify the coboundary relation on induced L-symbols with cohomology of
  stabilizer cocycles; on the classes of
  `StabilizerRepresentatives.solutionSetoid`,
  `StabilizerRepresentatives.solutionAddAction`,
  `StabilizerRepresentatives.h2EquivSolutionClasses`, and
  `StabilizerRepresentatives.existsUnique_vadd_eq` give the torsor under
  Mathlib's `groupCohomology.H2`.
- **Caveat:** the label-coordinate joint gauge formula
  `PermutationCochains.twoCochainEquiv_symm_gauge` is the reciprocal of the
  source's `gdgroup`; with trivial fusion gauge this replaces `γ` by `γ⁻¹` and
  defines the same equivalence relation. Allowing fusion gauges that preserve
  `ω` gives a coarser relation, under which the classes collapse to the
  quotient of `H²(H, ℂˣ)` by the restriction of `H²(G, ℂˣ)`; that coarser
  relation is not formalized. See
  <https://sirui-lu.com/QICLean/paper-gaps/glm23_eq20_fusion_gauge.pdf>.

### `MPSTensor.IsMixedSymmetricState`

- **Declaration:** `MPSTensor.IsMixedSymmetricState t r U A : Prop`, for parities
  `t r : G →* SymmetryParity`, matrices `U : G → Matrix (Fin d) (Fin d) ℂ` and a tensor
  `A : MPSTensor d D`.
- **Defined in:** `TNLean/MPS/Symmetry/OnSite/MixedSymmetryClasses.lean`.
- **Meaning:** for every $g$ and $N\ge1$ the matrix $U_g^{\otimes N}$, combined with complex
  conjugation if $t(g)$ is odd and with reversal of the sites if $r(g)$ is odd, maps the
  periodic vector of $A$ on $N$ sites to a multiple of itself.
- **Source:** arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, lines 1114–1120.
- **Sanctioned bridges:** `MPSTensor.IsMixedSymmetricState.exists_isBalanced_cocycles` (for a
  normal tensor, phases and unitary gauges in the sense of `MPSTensor.IsMixedSymmetric`) and
  `MPSTensor.IsMixedSymmetricState.of_mpv_eq_smul` (the property depends only on the states).
- **Caveats:** the converse, that `MPSTensor.IsMixedSymmetric` implies invariance of the states,
  is not stated.

### `MPSTensor.IsBalanced`

- **Declaration:** `MPSTensor.IsBalanced A σ : Prop`.
- **Defined in:** `TNLean/MPS/CanonicalForm/NormalBlocks/BalancedGauge.lean`.
- **Meaning:** $\sigma>0$ is fixed by the transfer map $X\mapsto\sum_iA^iXA^{i\dagger}$ and by
  its adjoint $X\mapsto\sum_iA^{i\dagger}XA^i$.
- **Source:** the two-sided form of the canonical form of arXiv:2011.12127, lines 1084–1120;
  see `docs/paper-gaps/rmp_reflection_unitary_gauge.tex`.
- **Sanctioned bridges:** `MPSTensor.exists_isBalanced_gauge_of_isNormal` (every normal tensor has a
  balanced gauge) and `MPSTensor.IsBalanced.exists_unitary_gauge` (gauges between balanced tensors
  are unitary up to a factor).
- **Caveats:** a balanced tensor is left-canonical only if $\sigma$ is a multiple of the identity.

### `MPSTensor.IsOnSiteSymmetricUpToPhase`

- **Declaration:** `MPSTensor.IsOnSiteSymmetricUpToPhase A U : Prop`, for a tensor
  `A : MPSTensor d D` and an on-site representation `U : G →* Matrix (Fin d) (Fin d) ℂ`.
- **Defined in:** `TNLean/MPS/Tensor/Gauge/OnSiteSymmetry.lean`.
- **Meaning:** for every $g$ and chain length $N$ there is a scalar
  $\lambda_{g,N}$ with $U_g^{\otimes N}|\psi_N\rangle=\lambda_{g,N}|\psi_N\rangle$; the
  scalars may depend on both $g$ and $N$, and no relation between them is assumed.
- **Source:** arXiv:1010.3732, `Papers/1010.3732/paper_v3.tex`, lines 655–657 (a
  symmetry $U_g^{\otimes N}$ of the MPS), 1313–1314 and 2590–2593 (an MPS with a
  $U_g$-invariant parent Hamiltonian is invariant under $U_g$ up to a phase).
- **Sanctioned bridges:** `MPSTensor.IsOnSiteSymmetric.isOnSiteSymmetricUpToPhase`
  (exact symmetry is symmetry with the trivial phase) and
  `MPSTensor.exists_norm_eq_one_sum_trace_evalWord_rotatePhysical_eq_pow_mul`
  (for unitary $U$ and blocks spanning jointly at one site, the phases are powers
  $c^N$ of one scalar with $|c|=1$).
- **Caveat:** the scalar is not required to be unimodular or nonzero; for a
  unitary $U$ and a nonzero vector it is unimodular automatically, and results that
  need this derive it.

## Fusion symmetries of matrix product operators

The periodic-boundary layer of non-invertible matrix product operator symmetry.
The operator-level predicates `IsMPOFusionAlgebra`, `IsMPOSymmetricFamily`,
`IsMPOSymmetric` and `MPOTensor.GroupFamily.IsNormalRepresentation` impose their
identities only with identity boundaries; for the symmetric-state predicates that
restriction is recorded in `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.
The remaining entries are conditions on structure constants or on words and
involve no boundary.

### `MPOTensor.IsMPOFusionAlgebra`

- **Declaration:** `MPOTensor.IsMPOFusionAlgebra O N : Prop`, for a family
  `O : ∀ a, MPOTensor d (χ a)` and structure constants `N : ι → ι → ι → ℕ`.
- **Defined in:** `TNLean/MPS/Operator/Fusion/MPOSymmetry.lean`.
- **Meaning:** the periodic operators obey the fusion rules
  $O_aO_b=\sum_cN_{ab}^cO_c$ at every positive chain length.
- **Source:** arXiv:2203.12563, `Papers/2203.12563/REsubmission.tex`,
  lines 321–361 (matrix product operator algebras and their fusion rules).
- **Sanctioned bridges:** `MPOTensor.GroupFamily.IsNormalRepresentation.isMPOFusionAlgebra`
  (a normal group representation satisfies the group fusion rules) and
  `MPOTensor.IsMPOFusionAlgebra.exists_fusionTensors` (fusion tensors with
  multiplicity, for normal tensors of positive bond dimension).
- **Caveat:** nothing is asserted at length zero, and neither normality of the
  tensors nor associativity of `N` is part of the definition; results add them
  where they use them.

### `MPOTensor.IsFusionUnit` and `MPOTensor.IsInvertibleLabel`

- **Declarations:** `MPOTensor.IsFusionUnit N e : Prop` and
  `MPOTensor.IsInvertibleLabel N e a : Prop`.
- **Defined in:** `TNLean/MPS/Operator/Fusion/MPOSymmetry.lean`.
- **Meaning:** conditions on the structure constants alone:
  $N_{eb}^c=N_{be}^c=\delta_{bc}$ for the unit, and some $b$ with
  $N_{ab}^c=N_{ba}^c=\delta_{ce}$ for an invertible label $a$.
- **Source:** arXiv:2203.12563, line 660 (the trivial block $e$ and inverses
  $g^{-1}$ with $O_{g^{-1}}O_g=O_gO_{g^{-1}}=O_e$).
- **Sanctioned bridges:** `MPOTensor.IsInvertibleLabel.exists_isInvertibleLabel`
  (the inverse is invertible), `MPOTensor.IsFusionCharacter.eq_one_of_isInvertibleLabel`,
  and `MPOTensor.IsNIMRep.exists_equiv_of_isInvertibleLabel` (an invertible
  label acts on the blocks by a permutation).
- **Caveat:** these are statements about `N`, not about the operators; the
  unit operator $O_e$ need not be the identity and in the source is in general
  a projector (line 660).

### `MPOTensor.IsMPOSymmetricFamily`

- **Declaration:** `MPOTensor.IsMPOSymmetricFamily O A M : Prop`, for block
  tensors `A : ∀ x, MPSTensor d (D x)` and complex coefficients
  `M : ι → κ → κ → ℂ`.
- **Defined in:** `TNLean/MPS/Operator/Fusion/MPOSymmetry.lean`.
- **Meaning:** $O_a\ket{\psi_{A_x}}=\sum_yM_{a,x}^y\ket{\psi_{A_y}}$ at every
  positive chain length, with coefficients independent of the length.
- **Source:** arXiv:2203.12563, lines 567–568, restated at line 1801; the
  multiplicities are introduced at lines 429–460.
- **Sanctioned bridges:** `MPOTensor.exists_nat_eq_of_isMPOSymmetricFamily`
  (the coefficients are nonnegative integers) and
  `MPOTensor.exists_isNIMRep_of_isMPOSymmetricFamily` (they form a
  nonnegative integer representation), both for admissible blocks that are
  pairwise not gauge related.
- **Caveat:** **Scope restriction (periodic boundary)**: the source defines
  symmetry by invariance of the arbitrary-boundary subspace under the
  arbitrary-boundary algebra (lines 431–434); only the identity-boundary
  consequence is formalized
  (`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`). The coefficients are
  complex in the definition; integrality is a theorem.

### `MPOTensor.IsMPOSymmetric`

- **Declaration:** `MPOTensor.IsMPOSymmetric O A c : Prop`.
- **Defined in:** `TNLean/MPS/Operator/Fusion/MPOSymmetry.lean`.
- **Meaning:** the periodic vector of a single tensor is a common eigenvector,
  $O_a\ket{\psi_A}=c_a\ket{\psi_A}$ at every positive length, with
  length-independent eigenvalues.
- **Source:** arXiv:2203.12563, lines 567–568 with one block (the setting of
  line 610; compare line 1797).
- **Sanctioned bridges:** `MPOTensor.exists_isFusionCharacter_of_isMPOSymmetric`
  (for a normal block on which the unit acts trivially, the eigenvalues are a
  fusion character in `ℕ`),
  `MPOTensor.not_isMPOSymmetric_of_forall_not_isFusionCharacter`, and
  `MPOTensor.mpo_mulVec_eq_of_isInvertibleLabel`. `MPOTensor.GroupFamily.FixesMPV`
  is the single-operator case $c_a=1$, by unfolding.
- **Caveat:** the source's single-block subsection also assumes
  $M_{a,x}^x=1$ (line 610); that clause is **not** carried by this predicate.
  The periodic-boundary scope restriction of `IsMPOSymmetricFamily` applies.

### `MPOTensor.IsFusionCharacter`

- **Declaration:** `MPOTensor.IsFusionCharacter N e χ : Prop`, for `χ : ι → R`
  in a semiring.
- **Defined in:** `TNLean/MPS/Operator/Fusion/MPOSymmetry.lean`.
- **Meaning:** a one-dimensional representation of the fusion ring:
  $\chi_e=1$ and $\chi_a\chi_b=\sum_cN_{ab}^c\chi_c$.
- **Source:** project-introduced; the source does not use this notion.
- **Sanctioned bridges:** `MPOTensor.exists_isFusionCharacter_of_isMPOSymmetric`,
  `MPOTensor.IsStrongMPOSymmetry.isFusionCharacter`, and
  `MPOTensor.perronFrobeniusDim_eq_of_isFusionCharacter` (a positive real
  character is the Perron–Frobenius dimension).
- **Caveat:** the obstruction it yields
  (`not_isMPOSymmetric_of_forall_not_isFusionCharacter`) differs from the
  source's no-multiplicity obstruction at line 634: it detects only fusion
  rings without a nonnegative integer character, such as the Fibonacci ring,
  and says nothing about group-like algebras.

### `MPOTensor.IsNIMRep`

- **Declaration:** `MPOTensor.IsNIMRep N M : Prop`, for
  `M : ι → κ → κ → ℕ`.
- **Defined in:** `TNLean/MPS/Operator/Fusion/MPOSymmetry.lean`.
- **Meaning:** $\sum_cN_{ab}^cM_{c,x}^y=\sum_zM_{b,x}^zM_{a,z}^y$ for all
  labels and blocks: the matrices $M_a$ represent the fusion ring.
- **Source:** arXiv:2203.12563, lines 564–565, from the associativity of lines
  491–492; for groups, line 683.
- **Sanctioned bridges:** `MPOTensor.exists_isNIMRep_of_isMPOSymmetricFamily`
  and `MPOTensor.IsNIMRep.exists_equiv_of_isInvertibleLabel`.
- **Caveat:** the definition does not require the unit to act as the identity;
  the permutation result adds `M_e = 1` as a hypothesis, matching line 683.
  With input block as row and output block as column the multiplication law
  reads `M_ab = M_b * M_a`. Ordinary matrix representations use the transpose,
  with output block as row. `MPOTensor.FusionRing.nimRepHom` uses this convention
  and requires the additional unit condition explicitly.

### `MPOTensor.GroupFamily.IsNormalRepresentation`

- **Declaration:** `MPOTensor.GroupFamily.IsNormalRepresentation F : Prop`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/OperatorProduct/MPOProduct.lean`.
- **Meaning:** every doubled-index tensor $T_g$ is normal and
  $U_gU_h=U_{gh}$ holds exactly on every nonempty periodic chain.
- **Source:** arXiv:2502.20257, `main.tex` lines 1403–1407 (the representation
  law); arXiv:2203.12563, line 1211 (the fusion-tensor lemma for an injective,
  not necessarily unitary, representation).
- **Sanctioned bridges:** `MPOTensor.GroupFamily.IsRepresentation.isNormalRepresentation`
  (from the matrix product unitary representation bundle),
  `MPOTensor.GroupFamily.IsNormalRepresentation.exists_fusionTensors`,
  `MPOTensor.GroupFamily.IsNormalRepresentation.nonempty_fusionData`, and
  `MPOTensor.GroupFamily.IsNormalRepresentation.isMPOFusionAlgebra`.
- **Caveat:** weaker than the source's injectivity, and it carries neither
  unitarity, simplicity, nor the identity law $U_e=\mathbb 1$. The lemma at
  `REsubmission.tex` line 1211 lists $U_e=\mathbb 1$, but the fusion-tensor
  statement it rests on (line 1001) assumes only $U_gU_h=U_{gh}$ and
  injectivity, and line 1216 allows $U_e$ to be a projector. The anomaly
  three-cocycle is defined under this hypothesis alone.

### `MPOTensor.GroupFamily.FusionData`

- **Declaration:** `MPOTensor.GroupFamily.FusionData F : Type`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/OperatorGroup/Associator.lean`.
- **Meaning:** a choice, for every pair $g,h$, of a reduction
  $(F^<_{g,h},F^>_{g,h})$ of the stacked product of $T_g$ and $T_h$ onto
  $T_{gh}$.
- **Source:** arXiv:2502.20257, `eq:fusion_1` and `eq:fusion_2`, `main.tex`
  lines 1403–1497; arXiv:2203.12563, equation `fusiontensorG2`.
- **Sanctioned bridges:** `MPOTensor.GroupFamily.IsNormalRepresentation.nonempty_fusionData`
  and `MPOTensor.GroupFamily.IsRepresentation.nonempty_fusionData`
  (existence); `MPOTensor.GroupFamily.FusionData.omega` is the anomaly
  three-cochain, and `MPOTensor.GroupFamily.FusionData.isMulCoboundary₃_omega_div` shows its class
  does not depend on the choice; `MPOTensor.GroupFamily.FusionData.rescale`
  performs reciprocal scalar rescaling (`eq:scalar_fus_ten`); and
  `TNLean/MPS/MPU/Representation/ReductionCommonBlocking.lean` equips
  `FusionData` directly with `interior`, `nilpotencyLength`,
  `HasExteriorBufferLength`, `block`, `commonBufferLength`,
  `hasExteriorBufferLength_rescale`, and `block_rescale`.
- **Caveat:** data, not a proposition; the nilpotent-remainder clause of the
  existence theorem is not stored.

### `MPTensor.IsDressedProportional`

- **Declaration:** `MPTensor.IsDressedProportional B X Y z : Prop`.
- **Defined in:** `TNLean/MPS/Operator/ReductionComposition.lean`.
- **Meaning:** $XB^{\mathbf w}=z\,YB^{\mathbf w}$ for every sufficiently long
  word $\mathbf w$.
- **Source:** Molnár–Ge–Schuch–Cirac, arXiv:1706.07329v2, Theorem 22,
  `cornerproblem.tex` lines 3156–3162; the definition of the anomaly
  three-cocycle, arXiv:2502.20257, `main.tex` lines 1506–1535.
- **Sanctioned bridges:** `MPTensor.IsReduction.exists_isDressedProportional`
  (two reductions onto a normal tensor are dressed proportional with a nonzero
  scalar), `MPTensor.IsDressedProportional.refl` and `.trans`, and
  `MPTensor.IsDressedProportional.of_forall_mul_mul`.
- **Caveat:** the scalar is not required to be nonzero in the definition, and
  the threshold length is existential.

## Invariant states of matrix product operators

### `MPOTensor.GroupFamily.FixesMPV`

- **Declaration:** `MPOTensor.GroupFamily.FixesMPV T A : Prop`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/OperatorGroup/AnomalyObstruction.lean`.
- **Meaning:** the periodic operator $O_N(T)$ fixes the periodic vector
  $\ket{V^{(N)}(A)}$ for every chain length $N\geq1$; nothing is asserted at
  $N=0$.
- **Source:** arXiv:2203.12563, line 1064, the relation
  $U_g\ket{\psi_{A_x}}=\ket{\psi_{A_y}}$ with $y=x$.
- **Sanctioned bridges:** it is the single-operator, unit-eigenvalue case of
  `MPOTensor.IsMPOSymmetric` (eigenvalue $c_a=1$). `MPOTensor.GroupFamily.FixesMPV.mulTensor` closes
  it under operator products, and `MPOTensor.GroupFamily.FixesMPV.sameMPV₂Pos_actTensor` turns it into
  positive-length vector equality of the action tensor with `A`, which is the
  input of `MPOTensor.GroupFamily.nonempty_actionData`.
- **Caveat:** no equivalence with `IsMPOSymmetric` at `c = 1` is stated as a
  theorem; the two definitions agree by unfolding.

### `MPOTensor.GroupFamily.CarriesMPV`

- **Declaration:** `MPOTensor.GroupFamily.CarriesMPV T B B' : Prop`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/OperatorGroup/PermutedBlocks.lean`.
- **Meaning:** the periodic operator $O_N(T)$ carries the periodic vector
  $\ket{V^{(N)}(B)}$ to $\ket{V^{(N)}(B')}$ for every chain length $N\geq1$;
  nothing is asserted at $N=0$. The two tensors may have different bond
  dimensions.
- **Source:** arXiv:2203.12563, line 1064, the relation
  $U_g\ket{\psi_{A_x}}=\ket{\psi_{A_y}}$ for blocks permuted by the group.
- **Sanctioned bridges:** `FixesMPV T A` is the case $B=B'=A$, by unfolding.
  `MPOTensor.GroupFamily.CarriesMPV.sameMPV₂Pos_actTensor` turns it into positive-length vector
  equality of the action tensor with $B'$, the input of
  `MPOTensor.GroupFamily.nonempty_blockActionData`.
- **Caveat:** no theorem states the equivalence with `FixesMPV` at $B=B'$; the
  definitions agree by unfolding.

### `MPOTensor.GroupFamily.IsOnSite`

- **Declaration:** `MPOTensor.GroupFamily.IsOnSite F : Prop`.
- **Defined in:** `TNLean/MPS/Symmetry/MPOSymmetry/Fusion/ClosedFusion.lean`.
- **Meaning:** there are one-site matrices $u_g$ with
  $O_N(T_g)=u_g^{\otimes N}$, entrywise
  $\langle\sigma|O_N(T_g)|\tau\rangle=\prod_n (u_g)_{\sigma_n\tau_n}$, for
  every chain length $N\geq1$; nothing is asserted at $N=0$.
- **Source:** arXiv:2203.12563, lines 658 and 842 ($O_g=(u_g)^{\otimes n}$).
- **Sanctioned bridge:** `MPOTensor.GroupFamily.isOnSite_of_closed_fusion`
  derives it from injectivity, $U_e=\Id$ and closed fusion, through
  `MPOTensor.GroupFamily.bondDim_eq_one_of_closed_fusion`.
- **Caveat:** the matrices $u_g$ are not required to form a representation;
  for a representation, $u_gu_h=u_{gh}$ follows from the operator law at
  $N=1$.

### `MPOTensor.GroupFamily.FusionData.IsClosed`

- **Declaration:** `MPOTensor.GroupFamily.FusionData.IsClosed fd : Prop`, for
  a choice of fusion tensors `fd : FusionData F`.
- **Defined in:** `TNLean/MPS/Symmetry/MPOSymmetry/Fusion/ClosedFusion.lean`.
- **Meaning:** closed fusion: the stacked tensor decomposes exactly, letter by
  letter, $(T_gT_h)^{ij}=F^>_{g,h}\,T_{gh}^{ij}\,F^<_{g,h}$ for all $g,h$ and
  all physical indices, with no remainder. Together with
  $F^<_{g,h}F^>_{g,h}=\mathbf 1$, carried by `FusionData`, this is the zipper
  case of the reduction.
- **Source:** arXiv:2203.12563, equation `fusiontensorG`, lines 641--656, with
  the fusion tensors of `fusiontensorG2`, lines 1002--1026.
- **Sanctioned bridge:** `MPOTensor.GroupFamily.FusionData.IsClosed.mulTensor_apply` restates it in
  the two physical indices of the operator tensors.
- **Caveat:** for an injective representation with $U_e=\Id$ it forces bond
  dimension one (`MPOTensor.GroupFamily.bondDim_eq_one_of_closed_fusion`), so
  the anomalous examples (CZX, $\mathbb Z_3$, $\mathbb Z_2\times\mathbb Z_2$)
  satisfy only the reduction with a nilpotent remainder, never this predicate.

### `MPOTensor.IsMPOFusionUpToQCA`

- **Declaration:** `MPOTensor.IsMPOFusionUpToQCA O N e dual U V : Prop`, a
  structure with fields `isFusionRing`, `isAdmissible`, `isMPUPos_channel`,
  `isMPUPos_adjoint`, `mpo_unit`, `mpo_mul_mpo` and `conjTranspose_mpo`.
- **Defined in:** `TNLean/MPS/Symmetry/MPOSymmetry/Integrality/QCAFusion.lean`.
- **Meaning:** at every length $L\geq1$ the periodic operators satisfy
  $O_aO_b=\sum_c\sum_{j\leq N_{ab}^c}U_{ab}^c(j)\,O_c$,
  $O_a^\dagger=V_a\,O_{a^*}$ and $O_e=\mathbf 1$ for a fusion ring $N$ and
  matrix product unitaries $U_{ab}^c(j)$, $V_a$.
- **Source:** the fusion rule up to quantum cellular automata of
  arXiv:2602.12053, Section 2; see
  `docs/paper-gaps/inamura26_automata_scope.tex`.
- **Sanctioned bridges:** `MPOTensor.IsMPOFusionUpToQCA.of_mul_right` for automata
  to the right of $O_c$; `MPOTensor.IsMPOFusionUpToTranslation.exists_isMPOFusionUpToQCA`
  for lattice translations; `MPOTensor.IsMPOFusionUpToQCA.index_mul` for the index
  and `MPOTensor.IsMPOFusionUpToQCA.sq_perronFrobeniusDim_eq` for the dimensions.
- **Caveat:** $O_e=\mathbf 1$ on tensor product sites is essential. The Ising and
  Fibonacci operators whose unit label is a projector satisfy
  `MPOTensor.IsMPOFusionAlgebra` and not this predicate.

### `MPOTensor.indexValuation` and `MPOTensor.indexDegree`

- **Defined in:** `Integrality/WeakIntegrality.lean` and
  `Integrality/IndexLattice.lean`, under `TNLean/MPS/Symmetry/MPOSymmetry/`.
- **Meaning:** `densityValuation` lists the prime exponents of a rational
  rank density. `indexValuation` subtracts the adjoint's list, giving the
  exponents of the squared index. `indexDegree` takes its class modulo
  twice the subgroup of allowed correction valuations.
- **Source:** the index identity of arXiv:2605.15194v1, (2.20), under
  that paper's physical assumptions. The periodic statement uses
  `MPOTensor.IsMPOFusionUpToQCA.index_mul`.
- **Sanctioned bridges:** `MPOTensor.IsMPOFusionUpToQCA.squareClass_rank_le`
  bounds the independent square classes of dimension squares.
  `KWExample.isingFusionUpToQCA_iff` and
  `KWExample.isingFusionUpToTranslation_iff` classify the possible
  site dimensions for the Ising fusion ring.
- **Caveat:** `rationalDensity` recovers a rational representative when
  one exists. The interpretation requires rationality and positivity,
  proved here for the labels and corrections. The index convention
  gives a translation by one site index $d^{-1}$.

### `MPOTensor.IsFusionRing`

- **Declaration:** `MPOTensor.IsFusionRing (N : ι → ι → ι → ℕ) (e : ι)
  (dual : ι → ι) : Prop`, a structure with fields `assoc`, `isFusionUnit`,
  `dual_dual`, `apply_unit` and `dual_anti`.
- **Defined in:** `TNLean/MPS/Symmetry/MPOSymmetry/Fusion/FusionRing.lean`.
- **Meaning:** the structure constants `N_{ab}^c` of a fusion ring: they are
  associative, `e` is a two-sided unit (`MPOTensor.IsFusionUnit`), and the
  duality `a ↦ a*` is an involution with `N_{ab}^e = δ_{b,a*}` and
  `N_{b*a*}^{c*} = N_{ab}^c`.
- **Source:** arXiv:2203.12563, line 1236 (the identity element and dual
  elements of the fusion category of a physical symmetry); the source uses the
  fusion category at lines 1801–1803 to obtain a positive common eigenvector of
  the multiplicity matrices.
- **Sanctioned bridges:** `MPOTensor.IsFusionRing.exists_pos_regular` gives a
  positive regular element with the Perron–Frobenius dimensions
  (`MPOTensor.perronFrobeniusDim`) as eigenvalues;
  `MPOTensor.IsNIMRep.exists_pos_left_eigenvector` transfers it to every
  nonnegative integer representation on which the unit acts as the identity.
- **Caveat:** only the fusion ring of a fusion category is recorded; the
  `F`-symbols, the pivotal structure and the rigidity maps are not. The
  predicate is independent of `MPOTensor.IsMPOFusionAlgebra`, which constrains
  periodic operators rather than structure constants.

### `MPOTensor.FusionRing`

- **Declaration:** `MPOTensor.FusionRing ι`, with natural `constants`, a `unit`
  label, a `dual` map and `laws : MPOTensor.IsFusionRing constants unit dual`.
- **Defined in:** `TNLean/MPS/Symmetry/MPOSymmetry/Fusion/BasedRing.lean`.
- **Meaning:** finite fusion data whose integer combinations `F.Carrier` carry
  convolution multiplication and unit `F.basis F.unit`. The faithful regular
  action recovers each coefficient from the column at the unit label.
- **Source:** project construction from `MPOTensor.IsFusionRing`; its fusion
  data are anchored at arXiv:2203.12563, line 1236.
- **Sanctioned bridges:** `F.lift` extends a compatible ring-valued family;
  `F.nimRepHom` extends legacy multiplicities with the explicit unit law to
  integer matrices using output rows and input columns; `F.characterHom`
  extends ring-valued characters. Each extension has the prescribed basis
  values, and NIM-rep basis images have nonnegative entries.
- **Caveats:** the legacy predicates and consumers have not been migrated.
  Uniqueness of the extension, the duality anti-involution and the identification
  of the group case with `MonoidAlgebra` remain to be formalized. Characters
  into general semirings are outside the integer RingHom construction.

## Domain walls of permuted blocks

### `MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction`

- **Declaration:** `ad.IsDomainWallAction g hx hy e e' c : Prop` for action tensors
  `ad : BlockActionData F A`, a group element `g`, a domain wall `e` between the blocks `x` and
  `y`, a domain wall `e'` between `x' = g • x` and `y' = g • y`, and a scalar `c`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/OperatorGroup/DomainWall.lean`.
- **Meaning:** `e ≠ 0`, `e' ≠ 0`, `c ≠ 0`, and the action tensors of `g`, applied to `O_g`
  acting on `A_x^u e^i A_y^v`, give `c A_{x'}^u e'^i A_{y'}^v` for all words `u`, `v` longer
  than a fixed buffer.
- **Source boundary:** arXiv:2405.00439, `eq:localcdef` and `eq:localcdefG`; the source draws
  the relation with one site on each side of the wall at the renormalization fixed point and
  does not state the nonzero conditions. Both conventions are recorded in
  `docs/paper-gaps/gs24_domain_wall_nondegenerate.tex`.
- **Sanctioned bridges:** `MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction.physAct_eq` (configuration-indexed form),
  `MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction.mul` (composition, with L-symbols), `MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction.phase_eq`
  (uniqueness of the phase), `MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction.pair` (a string over a pair of walls),
  `MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction.mpo_mulVec_twoWallMPV` (the periodic state with two walls),
  `MPOTensor.GroupFamily.BlockActionData.IsDomainWallAction.exists_mul_evalWord_eq` (the relation without the right
  action tensor, against long words).

### `MPOTensor.GroupFamily.BlockActionData.Absorbs`

- **Declaration:** `Absorbs B R N : Prop` for a tensor `B : MPSTensor d D₀`, a family `R` that
  assigns to each length `r` and each word `ν` of that length a matrix with `D₀` rows, and a
  length `N`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/OperatorGroup/DomainWallHalfChain.lean`.
- **Meaning:** `R (μ ν) = B^μ R (ν)` for all words `μ` and all words `ν` of length at least `N`.
  `N` counts the sites that must remain in `R`; the length of `μ` is arbitrary.
- **Source boundary:** a project notion, not named in arXiv:2405.00439. It isolates what the
  half-chain exchange (`eq:z2int`, `DWstat`) uses of the right end of an open chain.
- **Sanctioned bridges:** `MPOTensor.GroupFamily.BlockActionData.Absorbs.physAct` (if `R` absorbs `B` from `N`
  on, then the word of `T · B` can be pulled out of `T · R`, with the same `N`),
  `MPOTensor.GroupFamily.BlockActionData.Absorbs.actTail` (if `R` absorbs `A_x` from `N` on, then
  `V_{g,x} (O_g · R)` absorbs `A_{gx}` from `D_g D_x + N` on),
  `MPOTensor.GroupFamily.BlockActionData.absorbs_wallTail` (the case `R (ν) = A_x^ν`, from `D_g D_x` on),
  `MPOTensor.GroupFamily.BlockActionData.Absorbs.apply_halfConfig` (moving the split of a state to a later site).
- **Caveat:** the length `N` is sufficient, not claimed to be least, and no converse is stated.

### `MPOTensor.GroupFamily.BlockActionData.IsDomainWallFamily`

- **Declaration:** `ad.IsDomainWallFamily e B : Prop` for domain walls
  `e : (y z : X) → Fin d → Matrix (Fin (D y)) (Fin (D z)) ℂ` and phases `B : G → X → X → ℂ`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/OperatorGroup/DomainWallFamily.lean`.
- **Meaning:** every `g` carries `e_{yz}` to `e_{gy,gz}` with phase `B^g_{y,z}`, in the sense of
  `IsDomainWallAction`; in particular all walls and phases are nonzero.
- **Source boundary:** arXiv:2405.00439, line 1894 and `eq:localcdefG`, with the conventions of
  `docs/paper-gaps/gs24_domain_wall_nondegenerate.tex`.
- **Sanctioned bridges:** `MPOTensor.GroupFamily.BlockActionData.IsDomainWallFamily.mul_eq` (`PentLB`),
  `MPOTensor.GroupFamily.BlockActionData.IsDomainWallFamily.prod_eq_inv_cyclicInvariant` (`Intequiv`),
  `MPOTensor.GroupFamily.BlockActionData.IsDomainWallFamily.mul_eq_of_fixed` (projective action of Mathlib's `fixingSubgroup` of the two
  blocks).

### `MPOTensor.GroupFamily.IsSeparatingLeftInverse`

- **Declaration:** `IsSeparatingLeftInverse Âx Ây Ax Ay : Prop` for one-site families
  `Âx`, `Ây` of square matrices on the bond spaces of the tensors `Ax`, `Ay`.
- **Defined in:** `TNLean/MPS/FundamentalTheorem/OperatorGroup/DomainWallString.lean`.
- **Meaning:** `physPairing Âx Ax = 1`, `physPairing Âx Ay = 0`, `physPairing Ây Ay = 1` and
  `physPairing Ây Ax = 0`, where `physPairing P Q = ∑_σ P^σ_{αβ} Q^σ_{γδ}`: each family is a left
  inverse of its tensor, read as a map from the virtual to the physical space, and annihilates
  the other tensor.
- **Source boundary:** arXiv:2405.00439, lines 1422--1425 (the left inverses `Â`, `B̂` in the
  endpoint tensors of `eq:defEndT`, with orthogonal supports at the renormalization fixed point).
- **Sanctioned bridges:** `MPOTensor.GroupFamily.BlockActionData.wallString_mulVec_mpv_left` and
  `MPOTensor.GroupFamily.BlockActionData.wallString_mulVec_mpv_right` (`eq:DWophys`),
  `MPOTensor.GroupFamily.BlockActionData.wallString_mul_wallString_mulVec_mpv` (`signphysop`), and
  `MPOTensor.GroupFamily.BlockActionData.wallString_mul_wallString_mulVec_mpv_swap_left_far` and
  `MPOTensor.GroupFamily.BlockActionData.wallString_mul_wallString_mulVec_mpv_swap_left_near` (`eq:z2int`, glued
  half-chains), the last three in `TNLean/MPS/FundamentalTheorem/OperatorGroup/DomainWallStringExchange.lean`.

## Symmetries of matrix product density operators

### `MPOTensor.IsMPDOWithBoundary` and `MPOTensor.commutingBoundaryAlgebra`

- **Declarations:** `MPOTensor.IsMPDOWithBoundary M X : Prop` and
  `MPOTensor.commutingBoundaryAlgebra M`.
- **Defined in:** `TNLean/MPS/Operator/Boundary/Boundary.lean`.
- **Meaning:** the operator with entries
  $\operatorname{tr}(X M^{i_1j_1}\cdots M^{i_Lj_L})$ is positive semidefinite
  at every positive length. The commuting boundaries form the complex
  subalgebra centralizing every tensor letter.
- **Source:** arXiv:2504.16985, `References/2504.16985/main.tex:175–182`.
- **Sanctioned bridges:** `MPOTensor.mem_commutingBoundaryAlgebra_iff`,
  `MPOTensor.commute_evalWord_of_mem_commutingBoundaryAlgebra`, and
  `MPOTensor.isMPDOWithBoundary_one_iff`.
- **Caveat:** positivity and membership of the commuting-boundary algebra
  are stated separately. At identity boundary the positivity predicate
  is the ordinary MPDO predicate.

### `Matrix.IsStrongSymmetry`

- **Declarations:** `Matrix.IsStrongSymmetry (O ρ : Matrix n n ℂ) : Prop`; weak symmetry is
  `Commute O ρ`.
- **Defined in:** `QICLean/Algebra/Hermitian/StateSymmetry.lean` (QICLean dependency).
- **Meaning:** $O\rho=\lambda\rho$ for some complex $\lambda$ (strong), and
  $[O,\rho]=0$ (weak), at one system size.
- **Source:** arXiv:2504.16985, `References/2504.16985/main.tex:182`.
- **Sanctioned bridges:**
  `Matrix.IsStrongSymmetry.commute_of_conjTranspose` and
  `Matrix.IsStrongSymmetry.commute_of_unitary`.
- **Caveat:** the eigenvalue is not required to be a phase and may be zero;
  `Matrix.IsStrongSymmetry.norm_eq_one` gives modulus one only for unitary `O`
  and nonzero `ρ`. Strong implies weak only for Hermitian `ρ` with `O†` also a
  strong symmetry.

### `MPOTensor.IsStrongMPOSymmetry` and `MPOTensor.IsWeakMPOSymmetry`

- **Declarations:** `MPOTensor.IsStrongMPOSymmetry O M X c : Prop` and
  `MPOTensor.IsWeakMPOSymmetry O M X : Prop`.
- **Defined in:** `TNLean/MPS/Operator/Fusion/DensityOperatorSymmetry.lean`.
- **Meaning:** the periodic operators $O_a^{(L)}$ of a family of matrix
  product operators satisfy $O_a^{(L)}\rho^{(L)}=\lambda_a^{(L)}\rho^{(L)}$
  (strong) or $[O_a^{(L)},\rho^{(L)}]=0$ (weak) for every label and every
  positive length, where $\rho^{(L)}=\rho^{(L)}(X,M)$ is the
  boundary-weighted periodic operator. Source-admissible `X` belongs to
  `MPOTensor.commutingBoundaryAlgebra M`, the centralizer of the letters.
- **Source:** arXiv:2504.16985, `References/2504.16985/main.tex:182`.
- **Sanctioned bridges:** `MPOTensor.IsStrongMPOSymmetry.isWeakMPOSymmetry`,
  `MPOTensor.IsStrongMPOSymmetry.isFusionCharacter`, and
  `MPOTensor.isStrongMPOSymmetry_iff_purification`.
- **Caveat:** more general than the source, where the $O_a$ are normal matrix
  product operators forming a fusion algebra (lines 125–137) and $\rho$ is
  positive; results add these hypotheses where they use them. Commutation
  of `X` with the letters does not imply positivity; this is the separate
  predicate `MPOTensor.IsMPDOWithBoundary M X`. The arbitrary-boundary
  purification theorem uses an actual global purification, rather than
  assuming that `X` factors on a doubled virtual space.

### `MPOTensor.IsStrongOnSiteSymmetry` and `MPOTensor.IsWeakOnSiteSymmetry`

- **Declarations:** `MPOTensor.IsStrongOnSiteSymmetry M X U c : Prop` and
  `MPOTensor.IsWeakOnSiteSymmetry M X U : Prop`, for a monoid homomorphism
  `U : G →* Matrix (Fin d) (Fin d) ℂ`.
- **Defined in:** `TNLean/MPS/Operator/Fusion/DensityOperatorSymmetry.lean`.
- **Meaning:** the MPO-family predicates above for the on-site family
  $U_g^{\otimes L}$ (the periodic operators of `MPOTensor.onSite (U g)`).
- **Source:** arXiv:2504.16985, `References/2504.16985/main.tex:182`; the
  eigenvalue-one strong form $U\rho=\rho$ and the weak form $[U,\rho]=0$ are
  arXiv:2603.28349, line 362.
- **Sanctioned bridges:**
  `MPOTensor.isWeakOnSiteSymmetry_iff_mpvWithBoundary` and
  `MPOTensor.isStrongOnSiteSymmetry_iff_mpvWithBoundary`
  characterize the boundary-weighted vectorized state. At identity boundary,
  `MPOTensor.isWeakOnSiteSymmetry_iff_isOnSiteSymmetric` gives the ordinary periodic
  vector identity; `MPOTensor.exists_isStrongOnSiteSymmetry_iff_of_isNormalTensor`
  characterizes normal periodic local purifications, also at identity boundary.
- **Caveat:** the eigenvalues `c g L` are arbitrary complex numbers in the
  definition; they are phases, multiplicative in `g`, and equal to $1$ at the
  identity only under unitarity and $\rho^{(L)}\neq 0$
  (`MPOTensor.IsStrongOnSiteSymmetry.norm_eq_one`, `.map_mul`, `.map_one`).

### `MPSTensor.SymmetricGappedInteractionPath`

- **Declaration:** `SymmetricGappedInteractionPath U h₀ h₁`.
- **Defined in:** `TNLean/MPS/Operator/Interaction/GappedInteractionPath.lean`.
- **Meaning:** a continuous path of Hermitian two-site interactions of
  operator norm at most one, with prescribed endpoints, whose periodic
  Hamiltonians commute with the fixed on-site unitary symmetry and have a
  common positive spectral gap for every parameter and every length at
  least two. The ground energy may vary, and ground-state degeneracy is allowed.
- **Source:** arXiv:1010.3732, Sections II.C.1–2, lines 407–453.
- **Sanctioned constructions:** `MPSTensor.SymmetricGappedInteractionPath.reverse`,
  `MPSTensor.SymmetricGappedInteractionPath.trans`,
  `MPSTensor.canonicalInjectiveGappedPath`,
  `MPSTensor.polarGappedInteractionPath`, and
  `MPSTensor.commonPhysicalInjectiveGappedPath` (the path between two injective
  tensors with the same virtual factor system). The canonical construction uses a
  continuous one-site injective tensor path with fixed unitary symmetry up to
  virtual gauge. The polar construction starts from an injective tensor whose
  covariance is expressed by unitary bond conjugation; it joins its canonical
  parent to the parent of its isometric form on the original physical space.
  `MPSTensor.exists_prepared_polarGappedInteractionPath_of_isOnSiteSymmetric`
  derives these data from an on-site symmetric injective tensor: nonzero
  rescaling and gauge give a unital representative with identical canonical
  parent interactions, and the unitary virtual covariance is then obtained
  from the symmetry.
- **Caveat:** this describes a path on a common physical space. Endpoint
  blocking and symmetry-preserving embeddings are separate mathematical
  operations. It does not impose an MPS description of intermediate ground
  spaces, which is required for the source's converse classification argument.

- **Virtual class of the prepared path:**
  `MPSTensor.exists_prepared_polarGappedInteractionPath_with_virtual_class`
  retains the original cohomology class and supplies one unitary projective
  representation implementing symmetry throughout the polar deformation.
- **Ordered comparison:** `MPSTensor.orderedGappedInteractionPath` constructs
  affine interpolation of positive interactions of norm at most one when
  the smaller interaction has a uniform gap and the periodic zero modes
  are common. Endpoint commutation with the fixed on-site representation
  suffices for symmetry of the entire path.

### `MPSTensor.IsSameSymmetricGappedPhase`

- **Declaration:** `IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁`.
- **Defined in:** `TNLean/MPS/Symmetry/SPTClassification/GappedPhaseClassification.lean`.
- **Meaning:** after blocking a common number of sites to injective tensors,
  and in a common physical space containing the two on-site representations,
  up to characters, as orthogonal subrepresentations, the two-site parent
  interactions are joined by a continuous path of symmetric
  interactions with a uniform gap on the rings of at least two sites. Nothing
  is assumed of the ground states inside the path.
- **Source:** arXiv:1010.3732, Section II.A, lines 326–355, and Section II.C,
  lines 407–466.
- **Classification:** for normal tensors,
  `MPSTensor.isSameSymmetricGappedPhase_iff_cohomologous` identifies the
  relation with equality of the classes in $H^2(G,\mathbb C^\times)$;
  `MPSTensor.not_isSameSymmetricGappedPhase_productTensor` separates a
  nontrivial class from every product state. For Hamiltonians that need not be
  parent Hamiltonians, use the theorems on gapped paths in
  `TNLean/MPS/Symmetry/QuasiLocalFlow/GappedPath.lean`: they ask for the gap and
  for the endpoint ground states (`MPSTensor.IsEventuallyUniqueGroundLine`) on
  long rings only.
- **Ground states that are not matrix product states:**
  `MPSTensor.IsArcSequence.existsUnique_isEdgeClass` gives the unique ground
  states of a gapped symmetric interaction a class, and
  `MPSTensor.IsArcSequence.isEdgeClass_eq_of_continuousOn` shows that it is
  constant along continuous gapped symmetric paths
  (`TNLean/MPS/Symmetry/QuasiLocalFlow/GroundStateCohomology.lean`). This class
  is defined along a sequence of rings and an ultrafilter; its independence of
  them is proved only for normal tensors.
- **Common physical space:** `MPSTensor.RelatedInCommonPhysicalSpace R`
  (`TNLean/MPS/Symmetry/GappedPath/CommonPhysicalSpace.lean`) blocks a common
  number of sites, includes the two physical representations, up to characters
  of modulus one, as orthogonal subrepresentations of one representation, and
  asks for the relation `R` between the two included tensors.

### `MPSTensor.IsSamePointwiseExactMPSGappedPhase`

- **Declarations:** `MPSTensor.IsSamePointwiseExactMPSGappedPhase`,
  `MPSTensor.PointwiseExactMPSGroundPath`, `MPSTensor.ExactMPSGroundPath` and
  `MPSTensor.SamePositiveMpvRay`.
- **Defined in:**
  `TNLean/MPS/Symmetry/SPTClassification/GappedPhaseClassification.lean` and
  `TNLean/MPS/Symmetry/GappedPath/ExactMPSGappedPhase.lean`.
- **Meaning:** the relation of a common physical space in which the canonical
  two-site parents are joined by a symmetric gapped path whose unique ground
  lines, at every parameter and on every ring of at least two sites, are spanned
  by the periodic vectors of one-site injective tensors of bounded bond
  dimension (`PointwiseExactMPSGroundPath`). The tensors need not depend
  continuously on the parameter. `ExactMPSGroundPath` is the stronger statement
  that a continuous tensor family of fixed bond dimension represents the ground
  lines; the constructed paths have it.
- **Source:** arXiv:1010.3732, Sections II.C.1–2, lines 404–466, and
  Section II.F.2, lines 923–991. The comparison clause by clause is in
  `docs/paper-gaps/spc11_spt_classification_continuous_realization.tex`.
- **Sanctioned bridges:**
  `MPSTensor.isSamePointwiseExactMPSGappedPhase_iff_cohomologous` is the
  classification by the class in $H^2(G,\mathbb C^\times)$, for injective tensors
  and characters of modulus one.
  `MPSTensor.IsSamePointwiseExactMPSGappedPhase.isSameSymmetricGappedPhase`
  forgets the ground states.
- **Caveat:** the relation contains no virtual representation, factor system, or
  continuous canonical bond data. For ground states that need not be matrix
  product states use `MPSTensor.IsSameSymmetricGappedPhase`.

### MPO-symmetric gapped ground paths and action-`L` gauge equivalence

- **Declarations:**
  - `MPSTensor.GappedMPSGroundLinePath` in
    `TNLean/MPS/Symmetry/GroundPath/ExactGroundPathGaussianFilter.lean`;
  - `MPSTensor.MPOSymmetricGappedPath` in
    `TNLean/MPS/Operator/Interaction/GappedInteractionPath.lean`;
  - `MPSTensor.IsUniqueGroundLine` in
    `TNLean/MPS/Operator/Interaction/GappedInteractionPath.lean`, and
    `TNLean.MPS.MPOPointwiseGroundPathClass.MPOPointwiseNormalMPSGroundPath` in
    `TNLean/MPS/Symmetry/MPOSymmetry/Anomaly/MPOPointwiseGroundPathClass.lean`;
  - `MPOTensor.GroupFamily.ActionData.exists_lSymbol_eq_coboundary_mul_of_sameMPV₂Pos` in
    `TNLean/MPS/Symmetry/MPOSymmetry/Anomaly/LSymbolComputation.lean`;
  - `MPOTensor.ActionLMatrixGaugeEquiv` and
    `MPOTensor.UnitaryActionLMatrixGaugeEquiv` in
    `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/ActionLMatrixGaugeEquiv.lean`;
  - `MPOTensor.NonunitalWeakHopfRepresentation` in
    `TNLean/MPS/Operator/Boundary/WeakHopfRepresentation.lean` (extended by
    `MPOTensor.WeakHopfRepresentation`, with isometric lifting in
    `TNLean/MPS/Operator/Boundary/NonunitalWeakHopfRepresentation.lean`).
- **Meaning:**
  - `GappedMPSGroundLinePath` packages a symmetry-free uniformly gapped
    nearest-neighbour Hamiltonian path together with an exact MPS
    realization of its unique ground lines ($N \ge 2$, without assuming
    continuity of the interaction or ambient tensors), supplying uniform
    Gaussian filtering and exponential window clustering for both on-site and
    MPO-symmetric paths.
  - `IsUniqueGroundLine` states that the periodic matrix product vector of a
    tensor spans the unique least-energy eigenspace of the
    translation-invariant nearest-neighbour Hamiltonian generated by a local
    two-site interaction on every ring $N \ge 2$.
  - `MPOPointwiseNormalMPSGroundPath` equips a uniformly gapped Hamiltonian path
    commuting with an MPO family with pointwise normal bounded-bond ground-line
    representatives (`IsUniqueGroundLine`) for $N \ge 2$, with no continuity of
    the tensors and no $N = 1$ hypothesis, yielding
    `TNLean.MPS.MPOPointwiseGroundPathClass.MPOPointwiseNormalMPSGroundPath.relative_lSymbol_endpoints_H2π_eq_zero`
    for a normal representation of a finite group, and the arbitrary split-index
    MPS obstructions in `ControlledZSimpsLSymbol.lean`.
  - `MPOTensor.GroupFamily.ActionData.exists_lSymbol_eq_coboundary_mul_of_sameMPV₂Pos`
    transports dressed action-tree scalars from any (possibly non-normal)
    invariant lifting to any normal positive-dimensional MPS realization up to
    a scalar two-coboundary.
  - `ActionLMatrixGaugeEquiv` and `UnitaryActionLMatrixGaugeEquiv` state
    multiplicity-gauge (respectively, unitary multiplicity-gauge) equivalence of
    two action `L`-matrix families over shared fusion labels, block indices, and
    multiplicities.
  - `NonunitalWeakHopfRepresentation` relaxes `φ(1) = 1` so `φ(1)` is any
    orthogonal projection, and `MPOTensor.WeakHopfRepresentation.isometricLift` realizes
    `φ(1) = J Jᴴ` for an isometry `J`.
- **Source:** arXiv:2502.20257 (controlled-`Z` combined phase, line 3970)
  and arXiv:2203.12563v3 Section 5 (MPO-symmetric phases).
- **Sanctioned bridges:**
  `MPSTensor.ExactMPSGroundPath.toGappedMPSGroundLinePath`,
  `TNLean.MPS.MPOPointwiseGroundPathClass.MPOPointwiseNormalMPSGroundPath.relative_lSymbol_endpoints_H2π_eq_zero`,
  `MPOTensor.exists_actionLMatrixGaugeEquiv_of_hasDerivAt`, and
  `MPSTensor.MPOSymmetry.isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_of_isFusionRing`.
- **Caveat:** `MPOPointwiseNormalMPSGroundPath` still assumes pointwise bounded-bond
  normal MPS ground lines ($N \ge 2$) along the interior of the path; removing
  the interior exact-MPS hypothesis altogether remains open (documented in
  `docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`).

### `SingleBlockLSymbolGaugeEquiv`, `SingleBlockCoupledPentagon`, and `SatisfiesFusionSynthesisFMove`

- **Declarations:** `MPSTensor.MPOSymmetry.SingleBlockLSymbolGaugeEquiv`,
  `MPSTensor.MPOSymmetry.IsInvertibleSingleBlockLSymbol`,
  `MPSTensor.MPOSymmetry.SingleBlockCoupledPentagon`, and
  `MPSTensor.MPOSymmetry.SatisfiesFusionSynthesisFMove`.
- **Defined in:**
  `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionPointwiseSpectralBasis.lean`,
  `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/SingleBlockCoupledPentagon.lean`,
  and `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionFSymbols.lean`.
- **Meaning:**
  - `SingleBlockLSymbolGaugeEquiv L₀ L₁`: the two families of single-block action
    `L`-symbols differ by a change of basis in each multiplicity space.
  - `IsInvertibleSingleBlockLSymbol L`: every matrix `L a b` has a two-sided inverse.
  - `SingleBlockCoupledPentagon F L`: the coupled pentagon equation between `L` and
    the fusion `F`-symbols.
  - `SatisfiesFusionSynthesisFMove WF F`: the right-associated triple fusion maps
    expand in the left-associated ones with coefficients `F`.
- **Source:** arXiv:2203.12563v3, Section 3, lines 517–605.
- **Sanctioned bridges:**
  `MPSTensor.MPOSymmetry.singleBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv`,
  `MPSTensor.MPOSymmetry.singleBlockLSymbolGaugeEquiv_iff_multiBlock`,
  `MPSTensor.MPOSymmetry.realizedSingleBlockLSymbols_subset_coupledPentagon`, and
  `MPSTensor.MPOSymmetry.exists_singleBlockLSymbolGaugeEquiv_repS3Canonical`.
- **Caveat:** rigidity is stated for any number of blocks; use the multi-block
  predicates below with one block.

### `IsInvertibleMultiBlockLSymbol`, `MultiBlockCoupledPentagon`, `MultiBlockLSymbolGaugeEquiv`, `UnitaryMultiBlockLSymbolGaugeEquiv`, `LocallyRigidMultiBlockLSymbols`, `IsUnitaryMultiBlockLSymbol`, `IsUnitarizableMultiBlockLSymbol`, and `HasMultiBlockHaarCointegral`

- **Declarations:**
  `MPSTensor.MPOSymmetry.IsInvertibleMultiBlockLSymbol`,
  `MPSTensor.MPOSymmetry.MultiBlockCoupledPentagon`,
  `MPSTensor.MPOSymmetry.MultiBlockLSymbolGaugeEquiv`,
  `MPSTensor.MPOSymmetry.UnitaryMultiBlockLSymbolGaugeEquiv`,
  `MPSTensor.MPOSymmetry.LocallyRigidMultiBlockLSymbols`,
  `MPSTensor.MPOSymmetry.IsUnitaryMultiBlockLSymbol`,
  `MPSTensor.MPOSymmetry.IsUnitarizableMultiBlockLSymbol`, and
  `MPSTensor.MPOSymmetry.HasMultiBlockHaarCointegral` (with companion locus sets
  `MPSTensor.MPOSymmetry.MultiBlockCoupledPentagonLocus` and
  `MPSTensor.MPOSymmetry.MultiBlockHaarCoupledPentagonLocus`).
- **Defined in:**
  `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/MultiBlockCoupledPentagon.lean`,
  `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionMultiBlockWeightedHaar.lean`,
  and `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionMultiBlockHaarCointegral.lean`.
- **Meaning:**
  - `IsInvertibleMultiBlockLSymbol L` asserts that for every `(a, b, x, y)`, the
    multi-block action `L`-matrix block `L a b x y` admits a two-sided matrix
    inverse between the sequential-action and fusion-then-action multiplicity
    spaces.
  - `MultiBlockCoupledPentagon F L` asserts the multi-block ($s \ge 1$) GLM23
    coupled pentagon coherence identity linking sequential `L`-symbols to the
    fusion `F`-symbols `F : FusionFSymbols Nf` across all intermediate blocks
    `z, w : Fin s`; `MultiBlockCoupledPentagonLocus F M` is the locus of
    invertible solutions.
  - `MultiBlockLSymbolGaugeEquiv L₀ L₁` (resp.
    `UnitaryMultiBlockLSymbolGaugeEquiv L₀ L₁`) asserts that `L₀ = G · L₁` for
    an invertible (resp. unitary) multi-block multiplicity gauge family
    `G : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ`.
  - `LocallyRigidMultiBlockLSymbols S` asserts that `S` is `GL`-gauge invariant
    and every `L ∈ S` has an open neighbourhood `U` whose intersection with `S`
    lies inside the `GL`-orbit of `L`.
  - `IsUnitaryMultiBlockLSymbol L` asserts that every block `L a b x y` is
    unitary, and `IsUnitarizableMultiBlockLSymbol L` asserts that `L` is
    `GL`-gauge equivalent to a unitary multi-block `L`-symbol.
  - `HasMultiBlockHaarCointegral Nf M d L` asserts that `L` admits a two-sided
    inverse `K` whose extended module-endomorphism coproduct
    `multiBlockExtCoprod` satisfies the right-partial-trace Haar cointegral
    identity `P_R(Δ̃_{L,K}(X)) = ι(τ_*(X) • 1)` for every `X` in the extended
    algebra `MultiBlockExtAlg M`; `MultiBlockHaarCoupledPentagonLocus F M d`
    carves out the Haar coupled-pentagon locus.
- **Source:** GLM23, arXiv:2203.12563v3, Sections 3 and 5 (`#11240`, `#8050`);
  blueprint Section `sec:mpo_cap_multi_block_ocneanu_rigidity`.
- **Sanctioned bridges:**
  `MPSTensor.MPOSymmetry.multiBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv`,
  `MPSTensor.MPOSymmetry.unitaryMultiBlockLSymbolGaugeEquiv_iff_unitaryActionLMatrixGaugeEquiv`,
  `MPSTensor.MPOSymmetry.actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_isNormal_mpo`,
  `MPSTensor.MPOSymmetry.hasMultiBlockHaarCointegral_of_isUnitary`,
  `MPSTensor.MPOSymmetry.hasMultiBlockHaarCointegral_of_isUnitarizable`,
  `MPSTensor.MPOSymmetry.unitaryMultiBlockLSymbolGaugeEquiv_iff_multiBlockLSymbolGaugeEquiv_of_isUnitary`,
  `MPSTensor.MPOSymmetry.unitaryActionLMatrixGaugeEquiv_iff_actionLMatrixGaugeEquiv_of_isUnitary`,
  `MPSTensor.MPOSymmetry.exists_open_nhds_multiBlockGaugeEquiv_of_mem_haarCoupledPentagon`, and
  `MPSTensor.MPOSymmetry.closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_haar`.
- **Caveat:** the multi-block Haar locus contains all unitary and unitarizable
  multi-block `L`-symbols on arbitrary fusion rings, without indecomposability
  or transpose duality, but is in general a proper subset of the
  coupled-pentagon locus (`exists_not_hasMultiBlockHaarCointegral_of_isFusionRing`).
  Rigidity on the whole coupled-pentagon locus of a fusion ring with identity
  unit channels is the next entry
  (`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`).

### `canonicalMultiBlockCointegralWeight` and `canonicalMultiBlockGlobalDim`

- **Declarations:**
  `MPSTensor.MPOSymmetry.canonicalMultiBlockCointegralWeight` and
  `MPSTensor.MPOSymmetry.canonicalMultiBlockGlobalDim`.
- **Defined in:**
  `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionMultiBlockFrobeniusReciprocity.lean`.
- **Meaning:** for a fusion ring `hN : IsFusionRing Nf e dual` and identity-channel
  multiplicities `hMe : ∀ x y, M e x y = if x = y then 1 else 0`, every
  invertible coupled-pentagon solution `L ∈ MultiBlockCoupledPentagonLocus F`
  satisfies multi-block Frobenius reciprocity `M (dual b) x w = M b w x` and has
  invertible pairing blocks `C_{a,x,z}` and `B_{a,x,z}`. The weight is
  `canonicalMultiBlockCointegralWeight hN hMe L c x t = ((B_{c*,x,t} C_{c*,x,t})ᵀ)⁻¹`,
  and the block global dimension is
  `canonicalMultiBlockGlobalDim hN hMe L t = ∑_{c,x} Tr(\widetilde U_{c,x,t}(L))`.
- **Source:** GLM23, arXiv:2203.12563v3, Sections 3 and 5; Etingof–Nikshych–Ostrik
  2005, Theorems 2.3 and 2.28 (`#8050`); blueprint Section
  `sec:mpo_cap_multi_block_ocneanu_rigidity`.
- **Sanctioned bridges:**
  `MPSTensor.MPOSymmetry.isTransposeDual_of_mem_multiBlockCoupledPentagonLocus`,
  `MPSTensor.MPOSymmetry.multiBlockMatPartialTraceRight_coprod_canonical`,
  `MPSTensor.MPOSymmetry.canonicalMultiBlockGlobalDim_eq_of_isFusionRing`,
  `MPSTensor.MPOSymmetry.canonicalMultiBlockGlobalDim_real_ge_one`,
  `MPSTensor.MPOSymmetry.canonicalMultiBlockGlobalDim_ne_zero`,
  `MPSTensor.MPOSymmetry.ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_isFusionRing`,
  `MPSTensor.MPOSymmetry.exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing`,
  `MPSTensor.MPOSymmetry.locallyRigidMultiBlockLSymbols_coupledPentagonLocus_of_isFusionRing`,
  `MPSTensor.MPOSymmetry.closure_orbit_inter_multiBlockCoupledPentagon_eq_of_isFusionRing`,
  `MPSTensor.MPOSymmetry.isClopen_multiBlockGaugeOrbit_of_isFusionRing`,
  and `MPSTensor.MPOSymmetry.MultiBlockFusionPointwiseNormalMPSGroundPath.actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing`.
- **Caveat:** the block global dimensions are real and at least one, a
  finite-dimensional form of ENO Theorem 2.3, so rigidity holds on the whole
  coupled-pentagon locus. It covers solutions without a Haar cointegral, such as
  `yangLeeLSymbols` (`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`).

### `IsMultiBlockGroundSpace`, `MultiBlockLSymbolPermGaugeEquiv`, `UnitaryMultiBlockLSymbolPermGaugeEquiv`, `ActionLMatrixPermGaugeEquiv`, and `UnitaryActionLMatrixPermGaugeEquiv`

- **Declarations:**
  `MPSTensor.MPOSymmetry.IsMultiBlockGroundSpace`,
  `MPSTensor.MPOSymmetry.MultiBlockLSymbolPermGaugeEquiv`,
  `MPSTensor.MPOSymmetry.UnitaryMultiBlockLSymbolPermGaugeEquiv`,
  `MPSTensor.MPOSymmetry.ActionLMatrixPermGaugeEquiv`, and
  `MPSTensor.MPOSymmetry.UnitaryActionLMatrixPermGaugeEquiv`.
- **Defined in:**
  `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/MultiBlockDegenerateTransferBound.lean`
  and `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/MultiBlockBlockPermutation.lean`.
- **Meaning:**
  - `IsMultiBlockGroundSpace h A` asserts that for every ring length `N ≥ 2`,
    there exists a real ground-state energy `E₀` in the spectrum of the
    translation-invariant periodic Hamiltonian `hamiltonian h N` minimizing real
    parts whose ground eigenspace equals the linear span of the periodic matrix
    product state vectors `blockPeriodicMpvMapES A N`.
  - `MultiBlockLSymbolPermGaugeEquiv L₀ L₁` (resp.
    `UnitaryMultiBlockLSymbolPermGaugeEquiv L₀ L₁`) asserts that there exist a
    block permutation `σ : Equiv.Perm (Fin s)` and a multiplicity transport
    equality `hM : M₀ = permuteMultiplicity σ M₁` such that `hM ▸ L₀` is
    `GL`-gauge equivalent (resp. unitarily gauge equivalent) to
    `permuteMultiBlockLSymbols σ L₁`.
  - `ActionLMatrixPermGaugeEquiv` (resp. `UnitaryActionLMatrixPermGaugeEquiv`)
    is the corresponding block-permutation-plus-gauge equivalence relation for
    concrete `(WF, VA, WA)` action `L`-matrix families.
- **Source:** GLM23, arXiv:2203.12563v3, Section 5, and SPGC11, Section II.F and
  Appendix C (`#11240`, `#8050`); blueprint Section
  `sec:mpo_cap_multi_block_pointwise_stability`.
- **Sanctioned bridges:**
  `MPSTensor.MPOSymmetry.isMultiBlockGroundSpace_of_samePositiveMpvRay`,
  `MPSTensor.MPOSymmetry.exists_uniform_unital_transfer_bound_of_multiBlock_gapped_path`,
  `MPSTensor.MPOSymmetry.injective_limit_block_matching_of_uniform_gap`,
  `MPSTensor.MPOSymmetry.multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv`,
  `MPSTensor.MPOSymmetry.unitaryMultiBlockLSymbolPermGaugeEquiv_iff_unitaryActionLMatrixPermGaugeEquiv`,
  `MPSTensor.MPOSymmetry.exists_regauged_tendsto_multiBlockActionLMatrix`, and
  `MPSTensor.MPOSymmetry.exists_perm_regauged_tendsto_multiBlockActionLMatrix_of_uniform_gap`.
- **Caveat:** proves uniform non-unit transfer contraction, anti-translation-invariant
  domain-wall block non-collision, multiplicity and phase locking, and entrywise
  convergence of regauged multi-block action `L`-matrices along any uniformly
  gapped multi-block sequence; combined with multi-block local Ocneanu rigidity
  and `MultiBlockFusionEndpointEmbedding` into the varying-bond multi-block phase
  classification below (`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`).

### `MultiBlockFusionPointwiseNormalMPSGroundPath`, `MultiBlockFusionEndpointEmbedding`, and `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF`

- **Declarations:**
  `MPSTensor.MPOSymmetry.MultiBlockFusionPointwiseNormalMPSGroundPath`,
  `MPSTensor.MPOSymmetry.MultiBlockFusionEndpointEmbedding`, and
  `MPSTensor.MPOSymmetry.IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF`.
- **Defined in:**
  `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/MultiBlockPointwisePhaseInvariance.lean`,
  `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/MultiBlockFusionEndpointEmbedding.lean`,
  and `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/MultiBlockUnconditionalPhaseClassification.lean`.
- **Meaning:**
  - `MultiBlockFusionPointwiseNormalMPSGroundPath s P` is a pointwise-normal,
    unital, pairwise gauge-phase-inequivalent `s`-block MPS realization of a
    `MPOSymmetricGappedPath` `P` with a uniform bond-dimension ceiling
    `D_max ≥ 1` and exact biorthogonal MPO action decompositions at each point
    of `[0, 1]`.
  - `MultiBlockFusionEndpointEmbedding` packages an isometric physical embedding
    `E` (`Eᴴ * E = 1`) together with virtual retractions `P_a * I_a = 1`
    intertwining an endpoint MPO fusion family `(O₀, WF₀)` and `s`-block MPS
    family `A₀` into an ambient `(O, WF)` while preserving `actionLMatrix`
    verbatim.
  - `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF` is the fixed-`F`
    varying-bond multi-block pointwise exact-MPS phase equivalence relation:
    there exist an ambient fusion family of normal MPOs with the same `F`-symbols,
    isometric multi-block endpoint embeddings into it, and a
    `MultiBlockFusionPointwiseNormalMPSGroundPath` joining the canonical
    two-site parent interactions of the embedded endpoint block families.
- **Source:** GLM23, arXiv:2203.12563v3, Sections 3 and 5 (`#11240`, `#8050`);
  blueprint Sections `sec:mpo_cap_multi_block_phase_classification` and
  `sec:mpo_crossing_metric`.
- **Sanctioned bridges:**
  `MPSTensor.MPOSymmetry.MultiBlockFusionPointwiseNormalMPSGroundPath.actionLMatrixPermGaugeEquiv_endpoints_of_hasMultiBlockHaarCointegral`,
  `MPSTensor.MPOSymmetry.MultiBlockFusionPointwiseNormalMPSGroundPath.actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing`,
  `MPSTensor.MPOSymmetry.MultiBlockFusionPointwiseNormalMPSGroundPath.unitaryActionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing_isUnitary`,
  `MPSTensor.MPOSymmetry.IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixPermGaugeEquiv_of_isFusionRing`,
  `MPSTensor.MPOSymmetry.isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_of_isFusionRing`,
  `MPSTensor.MPOSymmetry.ExactGroupMPOEndpoint.isSamePhase_iff_isMulCoboundary₂`,
  `MPSTensor.MPOSymmetry.repS3Regular_isSamePhase_iff_actionLMatrixPermGaugeEquiv`,
  and `MPSTensor.MPOSymmetry.exists_not_hasMultiBlockHaarCointegral_of_isFusionRing`.
- **Caveat:** the classification assumes a fusion ring whose unit acts with
  multiplicities `M e x y = δ_{x,y}`, blocks spanning at one site, and normal
  operators whose periodic adjoints lie in the family. The ground spaces along a
  path are exact matrix product states, as in lines 1267–1272 of the source.

## Exact circuits with initialized auxiliaries

### `QuantumCircuit.IsUnitaryDilation` on `QuantumCircuit.Geometry.portRing`

- **Declaration:** `QuantumCircuit.IsUnitaryDilation (Geometry.portRing N W) D d T Φ : Prop`,
  for a set `D` of wires and a map `Φ` between operators on the wires.
- **Defined in:** `QICLean/Circuit/Compile/Dilation.lean` and
  `QICLean/Circuit/Geometry/Port.lean` (QICLean dependency).
- **Meaning:** `Φ` is the partial trace over output environments of an unbranched circuit of
  unitary gates of depth at most `T` on the ring with ports, applied after the preparation of
  basis vectors on input environments. The environments at wires outside `D` have at most one
  element, and every wire outside `D` has dimension at most `d` throughout. The ring with
  ports has `W` wires per site; the cells of all wires of a site cost `0`, and only the cells
  of two neighbouring ports cost `1`. This is the physical-port protocol of blueprint chapter
  33.
- **Source:** the physical-qudit/onsite-ancilla distinction in arXiv:2103.13367, Supplement
  pp. 7–8 (proof of Proposition 2).
- **Sanctioned bridges:** `isUnitaryDilation_id`, `QuantumCircuit.IsUnitaryDilation.mono`,
  `QuantumCircuit.IsUnitaryDilation.comp`, `QuantumCircuit.Layer.isUnitaryDilation`, `QuantumCircuit.Circuit.isUnitaryDilation`,
  `QuantumCircuit.IsProtocol.isUnitaryDilation`, `QuantumCircuit.Layer.exists_portRing_sites` (operations on whole sites are
  free), `QuantumCircuit.Layer.exists_portRing` (one matching layer costs `2k`), and the pure-output estimate
  `QuantumCircuit.IsUnitaryDilation.exists_unit_product_approx`.
- **Caveat:** the environments are finite bases at the wires of `D`, not appended qudits;
  they need not reset. Source pure-state conditions and the fixed number of composed `QCcc`
  blocks with their internal measurement/control rules remain separate.

### `QuantumCircuit.IsBoundedProtocol`

- **Declaration:** `QuantumCircuit.IsBoundedProtocol Γ B T Φ : Prop`.
- **Defined in:** `QICLean/Circuit/Model/Protocol.lean` (QICLean dependency).
- **Meaning:** a protocol (`QuantumCircuit.IsProtocol`) every basis along which has between
  `1` and `B` elements.
- **Source:** a resource-refined abstraction for comparing the enlarged-site channel model
  with the physical-qudit convention in arXiv:2103.13367, Supplement pp. 7–8. The paper does
  not state this predicate.
- **Sanctioned bridges:** `.isProtocol`, `.dimension_bounds`, `.mono_bound`, `.comp`,
  `.exists_seq_encoded` (a sequence of layers on one fixed alphabet), `.exists_portRing` (on
  the data embedding into the ring with ports, depth `2kT` for `B ≤ d ^ k`),
  `.exists_portRing_of_code` (between any codes on the wires, in particular the port codes,
  which give output on the original ports and zero designated memory) and
  `.exists_portRing_unit_product_approx` (pure and approximately pure outputs). A protocol on
  nonempty input bases admits some bound via `QuantumCircuit.IsProtocol.exists_dimension_bound`.
- **Caveat:** an existential bound separately for each chain length is not a uniform family
  bound; a uniform constant requires `B` and `d` chosen independently of `N`. The compiled
  channel identity holds on the codes, which fix every wire of a site; no identity with an
  arbitrary state of the port and scratch wires carried along as a reference is available. The
  bound does not count onsite operations as extra layers.

### `QuantumCircuit.IsCleanImplementation`

- **Declaration:** `IsCleanImplementation J C Z`.
- **Defined in:** QICLean, `QICLean/Circuit/Model/CleanWorkspace.lean`.
- **Meaning:** the matrix identity $CJ=JZ$. When $J$ includes a logical
  register with its workspace initialized, this identity says that the
  workspace returns to its initialized state on every logical input.
- **Source:** `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 5.
- **Sanctioned constructions:** `QuantumCircuit.IsCleanImplementation.mul` composes
  implementations using the same workspace; TNLean's
  `QuantumCircuit.IsCleanImplementation.placeAlong` places one in a larger register; `exists_isGateProduct_isCleanImplementation`
  constructs a product of gates for an included logical unitary, given that
  every unitary on the register is such a product.
- **Caveat:** the identity alone does not assert unitarity. It specifies the
  initialized subspace, rather than the action on arbitrary workspace inputs.

### `MPUCircuit.IsIntervalInteriorInitialized`

- **Declaration:** `IsIntervalInteriorInitialized j k x z`.
- **Defined in:** `TNLean/MPS/MPU/Circuit/Registers/IntervalRegisterLayout.lean`.
- **Meaning:** each auxiliary site strictly inside the interval from cut $j$
  to cut $k$ has computational label $z$. Physical and outside sites remain
  unrestricted.
- **Source:** the interval registers in Section 5 of the same circuit note.
- **Sanctioned bridge:** `isIntervalInteriorInitialized_split` separates the
  two child conditions and the initialization of the joining auxiliaries.

### `MPUCircuit.IsIntervalPartition`

- **Declaration:** `IsIntervalPartition start length tree`.
- **Defined in:** `TNLean/MPS/MPU/Circuit/Bounds/BalancedIntervalTree.lean`.
- **Meaning:** an ordered binary subdivision of a positive-length interval
  into single-site leaves, with each internal node labelled by its actual
  joining cut.
- **Source:** the balanced interval recursion in Section 5 of the circuit note.
- **Sanctioned construction:** the midpoint tree provides this partition
  without a supplied tree or joining-cut witness.

### `MPUCircuit.IsMinimalIntervalColumnImplementation`

- **Declaration:** `IsMinimalIntervalColumnImplementation ... j k ... Z`.
- **Defined in:** `TNLean/MPS/MPU/Circuit/Interval/MinimalIntervalColumns.lean`.
- **Meaning:** on the prescribed initialized interval input, $Z$ gives the
  weighted minimal interval isometry, with its two outer bond encodings,
  and the identity on every outside logical configuration.
- **Source:** the weighted interval columns in Section 5 of the circuit note.
- **Sanctioned bridges:** exact supported child columns determine the joint
  columns; the actual joining contraction determines the parent columns.
- **Caveat:** this is an initialized-column identity, not a circuit-existence
  or resource assertion by itself.

### `MPUCircuit.IsMinimalIntervalCircuitImplementation`

- **Declaration:** `IsMinimalIntervalCircuitImplementation ... j k ... K Z C`.
- **Defined in:** `TNLean/MPS/MPU/Circuit/Interval/MinimalIntervalCircuit.lean`.
- **Meaning:** $Z$ is a logical unitary supported on the interval and has the
  preceding initialized-column identity. A neighboring-pair circuit $C$ has
  at most $K$ gates and implements $Z$ with the shared workspace returned to
  zero on every logical input.
- **Source:** the full interval circuit conditions in Section 5 of the note.
- **Sanctioned constructions:** the actual leaf construction and
  `exists_minimalInterval_merging_circuit` supply this predicate. The final
  bounded-cut-rank theorem constructs every intermediate datum from $U$.
- **Caveat:** minimal bases, metrics, and child implementations occur only
  in intermediate statements; the final existence theorem does not assume
  them as additional witnesses.

## Periodic MPO fusion and two-sided zippers

All declarations here are in `MPOTensor`. See [the proof and the four
boundary orientations](new-results/mpo-two-sided-zippers.md).

### `MPOTensor.IsLocalizedAt` and `MPOTensor.IsStableAt`

- In `Integrality/Localization.lean`, localization specifies every matrix
  element of an extra site beyond the range $k$. Stability specifies only
  their normalized diagonal sum. `MPOTensor.IsLocalizedAt.stable` gives one implication.
  There is no converse in general.
- `MPOTensor.HasLocalizedEnds`, `MPOTensor.HasStableEnds` and `MPOTensor.HasFixedEnds` in
  `Integrality/LocalizedEnds.lean` package the four orientations for two
  positive definite forms. Fixed ends require localization and the two
  transfer equations with eigenvalue $d$.
- `MPOTensor.HasTopologicalEnds` records the two-site and eigenvector equations
  of Inamura arXiv:2602.12053v3 (IV.6), (IV.10) and (IV.11) with nonzero
  eigenvalue. It omits injectivity. `MPOTensor.HasTopologicalEnds.fixed` gives fixed
  ends of range one. `MPOTensor.HasFixedEnds.mulTensor` gives stable ends of the
  product at the common range.

### `MPOTensor.IsSupportedAfter` and `MPOTensor.PullsThrough`

- `Integrality/StationaryCut.lean` expresses support of long words by two
  annihilator conditions. The averaged positive forms satisfy them by
  `MPOTensor.isSupportedAfter_siteAverage` in `Integrality/LocalizedEnds.lean`.
- `MPOTensor.PullsThrough` expresses word intertwining after multiplication by a
  boundary form. `MPOTensor.PullsThrough.gram` gives the corresponding Gram
  contraction. When the form is singular this condition allows an
  intertwining error on the kernel.

### `MPOTensor.IsZipperEnd` and `MPOTensor.HasZippers`

- `Integrality/TwoSidedZipper.lean` gives the two Gram identities at one
  end with a transported positive definite fixed point. The family
  condition includes both ends, all-word reduction, broken zippers,
  biorthogonality and simultaneous completeness, Inamura (V.2)–(V.6).
- `MPOTensor.exists_zippers_of_periodic_fusion` gives the one-site bound. Under
  `MPOTensor.IsMPOFusionUpToQCA`, `MPOTensor.IsMPOFusionUpToQCA.exists_zippers` gives
  a common finite range for regular representatives. Neither result
  supplies strict zipper (V.7) or a map on arbitrary boundary matrices.

### `MPOTensor.ZipperPair.Complete` and `MPOTensor.ZipperPair.Relift`

- `Integrality/ZipperOverlap.lean` expresses completeness as
  (V.3) of Inamura, arXiv:2602.12053v3, with outside words of length
  at least the common range. `MPOTensor.ZipperPair.comparison_inverse`
  gives inverse comparisons with just one spectator of that range.
- `Integrality/ZipperLift.lean` keeps the supported maps and the
  transported forms fixed. A lift is complete and has orthogonal
  distinct slots. Its overlaps without the spectator can change.

### `MPOTensor.cutDefect` and `MPOTensor.HasProbeRank`

- `Integrality/CutDefect.lean` counts the maximum number of states
  in a common zero direct summand of length-$k$ words.
  `MPOTensor.ZipperPair.exists_relift_iff_rank_le` gives the exact
  joint rank bound for the change in bare comparison.
- `Integrality/ProbeRank.lean` tests whether the empty-word pairing on
  the common left and right kernels has rank at least $n$.
  `MPOTensor.exists_relift_iff_hasProbeRank` in
  `Integrality/Intervention.lean` applies the test to physical matrix
  elements with two marks between separately injective MPO layers.
  The unmarked product alone does not determine the count.
  See [the proof and example](new-results/mpo-zipper-overlaps.md).

### `MPOTensor.separatedTable` and `MPOTensor.fullTable`

- `MPOTensor.separatedTable_eq_iff` determines every two-mark response
  from ring lengths two and three for separately injective layers.
  `MPOTensor.ThreeMarks.two_marks` and `MPOTensor.ThreeMarks.three_marks`
  show that one more Hermitian operation can distinguish such pairs.
- `MPOTensor.full_tables_iff_all_insertions` in
  `Integrality/MarkedLayers.lean` uses fully marked rings at the same
  lengths. For injective positive-bond pairs this determines all
  between-layer operations. The separate bond gauges and reciprocal
  scalar freedom are given by `MPOTensor.gauges_of_full_tables`.
- `MPOTensor.two_marks_iff_all_insertions` in
  `Integrality/FullSupport.lean` reduces this to two marks if the two
  physical legs meeting between layers have full support.
  `MPOTensor.layerPartition_rank_iff` tests this by rank on the
  three-site data. `MPOTensor.HasTopologicalEnds.full_support` proves
  that the two-site end tests imply this support condition.

## Arbitrary-boundary MPO algebras and actions

### `FibonacciCompression.PairStack.OffPathDual`

For a selection of path rows, `FibonacciCompression.PairStack.OffPathDual`
means that the selected rows of the edge-$\tau$ matrix admit a right
inverse supported on columns outside the paths. This is a linear
independence test on open entries in the full pair alphabet. The
definition and certificates are in
`TNLean/MPS/Examples/Fibonacci/PairStackCertificates.lean`. The single-layer
data come from Bultinck et al., arXiv:1511.08090, Appendix D.1.1.

`FibonacciCompression.PairStack.dual_two` selects three rows at two layers.
`FibonacciCompression.PairStack.dual_all` covers all path rows from three
layers on. With the unit edge retained as well,
`FibonacciCompression.PairStack.inputDim_eq_add` relates this extra rank
to `MPTensor.inputDim`, the least fixed linear right input for all
nonempty words. `FibonacciCompression.PairStack.evalWord_cap` instead reads
the right boundary through a map depending on the last letter. Neither
statement assumes access to a physical operation that sets a virtual bond.

### `MPOTensor.IsBoundaryClosed`

- **Declaration:** `MPOTensor.IsBoundaryClosed T`.
- **Defined in:** `TNLean/MPS/Operator/Boundary/BoundaryClosedness.lean`.
- **Meaning:** for every pair of boundary matrices `X,Y`, there is one
  boundary matrix `Z` such that the product of the corresponding closed
  operators equals the operator with boundary `Z` at every positive length.
  The order is `∀ X Y, ∃ Z, ∀ L > 0`; `Z` cannot depend on `L`.
- **Source:** arXiv:2203.12563v3, `algcond`,
  `Papers/2203.12563/REsubmission.tex:321-330`, and Appendix A, lines 2307-2309.
- **Sanctioned bridges:** `isBoundaryClosed_iff_exists_linearMap` derives
  one linear boundary map on the full stacked matrix space, valid at all
  positive lengths; `mpoWithBoundary_eq_physCloseN` identifies the existing
  physical closure; `MPOTensor.IsBoundaryClosed.mul_mem_range` gives closure of its
  range at each positive length. Exact biorthogonal data imply the predicate
  through `isBoundaryClosed_of_biorthogonalDecomposition`.
- **Caveat:** closure at each length alone does not supply a common boundary
  choice. No converse from independent lengthwise range closure is asserted.
  `MPOTensor.IsBoundaryClosed.exists_blockFusionDecomposition_of_isNormal` now
  constructs exact fusion decompositions from an unweighted block presentation
  with positive-dimensional, individually normal, gauge-scalar-separated
  blocks. The common positive spanning length is derived, not assumed.

### `MPOTensor.IsBoundaryCompatible`

- **Declaration:** `MPOTensor.IsBoundaryCompatible T A`.
- **Defined in:** `TNLean/MPS/Operator/Boundary/BoundaryClosedness.lean`.
- **Meaning:** every operator boundary and state boundary admit one output
  state boundary realizing their action at all positive chain lengths.
  Again the existential boundary precedes the universal positive length.
- **Source:** arXiv:2203.12563v3, `eq:compatible`,
  `Papers/2203.12563/REsubmission.tex:431-469`, and Appendix A.
- **Sanctioned bridges:** `isBoundaryCompatible_iff_exists_linearMap`
  supplies a length-independent linear map on the complete product boundary
  matrix space. `MPSTensor.mpvWithBoundary_eq_groundSpaceMap` and
  `MPOTensor.IsBoundaryCompatible.mulVec_mem_groundSpace` identify the boundary state
  map and prove ground-space invariance. Exact action data give compatibility
  through `isBoundaryCompatible_of_biorthogonalDecomposition`.
- **Caveat:** separate ground-space invariance at each length does not assert
  a common boundary transport.
  `MPOTensor.IsBoundaryCompatible.exists_blockActionDecomposition_of_isNormal`
  constructs exact action tensors from unweighted operator/state block
  presentations and positive-dimensional, individually normal,
  gauge-scalar-separated target state blocks. Operator-block normality is
  unnecessary. The predicate itself does not assume those data or their laws.

### `MPSTensor.IsBiorthogonalDecomposition`

- **Declaration:** `MPSTensor.IsBiorthogonalDecomposition B A V W`.
- **Defined in:** `TNLean/MPS/Operator/Boundary/BoundaryTransport.lean`.
- **Meaning:** each letter satisfies `B i = ∑ c, W c * A c i * V c`,
  with `V c * W c = 1` and `V c * W e = 0` for distinct labels.
  The rectangular synthesis maps `W` and analysis maps `V` need not be
  adjoints; ambient completeness `∑ c, W c * V c = 1` is not a field.
- **Source:** the exact fusion/action and orthogonality equations
  `fusiontensors`, `eq:orthoW`, `fusiontensors2`, `eq:orthoV` in
  arXiv:2203.12563v3, and its Appendix A.
- **Sanctioned bridges:** the predicate's `evalWord`,
  `trace_mul_evalWord`, and `mpvWithBoundary` theorems transport every
  nonempty word and its arbitrary boundary exactly. `evalWord_of_complete`
  extends this to the empty word under the explicit ambient-completeness
  identity. The MPO product/action constructors in `BoundaryClosedness.lean`
  turn suitable data into arbitrary-boundary closedness/compatibility.
- **Caveat:** this is exact local reconstruction, stronger than a periodic
  trace reduction with a nilpotent remainder. Neither periodic equality nor
  nilpotent-remainder reduction supplies this predicate automatically.
  Empty-word transport without ambient completeness is not claimed, nor is
  reconstruction from closedness/compatibility without further block hypotheses.
  The source-block construction is in `BoundarySourceDecomposition.lean`;
  `BoundaryZipperBlocked.lean` retains its exact unblocked maps and packages
  the same maps into a complete zipper family after a derived common blocking.
  `MPSTensor.IsBiorthogonalDecomposition.multiplicity_eq_of_isNormal` proves uniqueness
  of multiplicities under positive dimensions and normal block separation.

## Local observations and boundary spectra

### `MPOTensor.Rectangle.IsSiteProduct`

In `TNLean/MPS/Operator/Boundary/IntervalReadout.lean` the value for a
nonempty interval factors as the value at its first site times the value
on the remaining sites when those sites are nonempty. Index zero refers
to one site. The [interval test](new-results/symmetry-boundary/intervals.md)
uses the ordered product from MPO word evaluation, as proved by
`MPOTensor.Rectangle.isSiteProduct_evalWord` and
`MPOTensor.Rectangle.isSiteProduct_mark`.
`MPOTensor.Rectangle.IsStackCoproduct.readoutAlgebra_eq_all_iff`
requires this identity on both sides, a spanning one-site reference
and a stacking coproduct on the reference. It compares the algebras on
every interval by three tests. It does not infer adjoints, a physical
support or a seam from closed traces.

### `MPOTensor.Rectangle.HasBoundaryRepair`

In `TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryEnergyWindow.lean`
each unit vector with a definite nonempty violation set can be replaced
by a legal unit vector without increasing the total energy away from terms
of summed bound at most $C$ per violation. The source is the
[disk construction](new-results/symmetry-boundary/disk.md).
`MPOTensor.Rectangle.HasBoundaryRepair.eigenspace_eq_map` gives
eigenspace equality through a window of width $W$ for penalty $J>2C+W$.
It also needs commuting checks, conservation by the local terms, the term
bounds, the legal energy lower bound and the injective identification
of the legal sector. A constraint code alone supplies no repair estimate
or full-spectrum equivalence.

### `MPOTensor.IsOpenPairing`

The [untwisted ring argument](new-results/symmetry-boundary/minimum.md)
uses two open insertions for each label. Their equal-side Gram operators
are the dimension times the identity and their mixed Gram operator is
the closed MPO. These are the three identities in
`TNLean/MPS/Symmetry/MPOSymmetry/Action/VacuumProjection.lean`.
For a representation of the fusion ring,
`MPOTensor.IsOpenPairing.invariant_iff` and
`MPOTensor.IsFusionRing.fusionAverage_eq_self_iff` identify agreement
at the cut with simultaneous dimension eigenvalues.
`MPOTensor.IsOpenPairing.distance_sq` gives the quantitative version
under the same hypotheses. A fusion table on
closed operators need not specify either open insertion.

### `MPOTensor.HasEnergyThreshold`

The [charged trial argument](new-results/symmetry-boundary/charged.md)
bounds the real energy form of each pair in a given relation below by
$g$ times the squared norm after subtracting the squared overlap with
a specified vector. In
`TNLean/MPS/Symmetry/MPOSymmetry/Action/ChargedThreshold.lean`
the zero vector omits the subtraction. Given the separation, channel
weight, disjointness and energy data of `MPOTensor.ChargeInsertion`,
`MPOTensor.ChargeInsertion.lower` transfers the bound through one
fusion step and `MPOTensor.ChargeInsertion.gap_le_return_mul` iterates it.
To interpret the relation as a Hamiltonian gap one must justify the
domain, the vacuum and the core of trial vectors independently.

### `MPOTensor.ChargeResolution.Edge` and `MPOTensor.ChargeResolution.Reaches`

In `TNLean/MPS/Symmetry/MPOSymmetry/Action/ChargePath.lean` an edge
joins comparable boundary algebras below a count cap when the second
has no tracked soft labels absent at the first. A directed walk may
use the reverse of inclusion for equal sets. In
`TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryObstruction.lean` a
vertex reaches a target set if some finite walk ends there. An empty
walk is allowed. See blueprint `def:mpo_boundary_graph`.
`MPOTensor.ChargeResolution.walk_of_fusion` requires a closed embedding
test at positive resolution and persistence of positive thresholds.
`MPOTensor.ChargeResolution.finite_obstruction_iff` uses in addition
the stated realizability and sector separation hypotheses at the
observed point. See [the directed test](new-results/symmetry-boundary/persistent.md).

### `MPOTensor.ChargeResolution.SectorCorner`

In `TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryChargeTest.lean`
the trial pairs of a simple charge embed into the closure of triples
of local readings with the whole vector in an excluded subspace.
The insertion can be unnormalized. See `def:mpo_excluded_sector`.
For a nonzero insertion,
`MPOTensor.ChargeResolution.SectorCorner.threshold` transfers a
uniform energy bound on the excluded component with no loss in the
constant. `MPOTensor.ChargeResolution.embedding_closed` still needs
an algebraic separation property for compatible extensions, including
mixed states, as explained in [the limit proof](new-results/symmetry-boundary/resolution_limit.md).

### `MPOTensor.BoundaryLevelCount.DetectsContacts`

Measure the mixed difference of a log partition function when one
binary contact changes at each end of a strip. In
`TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryLevelCount.lean`
the gain at a facing pair exceeds the possible losses in that row by
at least $\delta$, allowing either direction at other contacts.
`MPOTensor.BoundaryLevelCount.DetectsContacts.overlap_le` gives a
bound exponential in the Hamming distance by summing the differences.
`MPOTensor.BoundaryLevelCount.DetectsContacts.count_levels` also needs
unit trial vectors, an exponential energy moment and the stated
comparison of their Gram entries. The [strip estimates](new-results/symmetry-boundary/strip.md)
supply the geometric input separately.

### `MPOTensor.TransferRow.RowGrowth`

In `TNLean/MPS/Operator/Boundary/TransferInversion.lean` a row of
order $n$ is an entire scalar function bounded by $B(1+|z|)^n$
for some nonnegative $B$. Finite sums preserve the order and products
add orders. For positive even $n$,
`MPOTensor.TransferRow.energy_momentum_bound` additionally requires
reflection, the inversion equation, the fused boundary norm bound
and the value and logarithmic derivative conditions at zero.
The [Heisenberg argument](new-results/symmetry-boundary/xxx_lower.md)
obtains those hypotheses from transfer matrices. The growth bound
alone does not constrain the energy.

## Virtual regular group boundaries

The state here is `TNLean.PEPS.regularBoundaryDensity`, with $n+1$
copies of the left regular representation, as in the virtual calculation
of [Schuch, Cirac and Pérez-García, Theorem 6.9](https://arxiv.org/abs/1001.3807).
The [finite boundary calculation](new-results/regular-boundary.md) gives
the conventions and proofs. A physical cut with the same spectrum alone
does not identify the individual virtual sites.

- `TNLean.PEPS.RegularBoundary.separable` is bipartite separability in
  finite bases. `TNLean.PEPS.RegularBoundary.separable_iff` unpacks
  positive product sums. For this noisy family and a nontrivial cut,
  `TNLean.PEPS.RegularBoundary.separable_noisy_cut_iff` identifies it with
  positive partial transpose on one side.
- `TNLean.PEPS.RegularBoundary.FullySeparable` is the cone generated by
  positive products over **all individual registers**.
  `TNLean.PEPS.RegularBoundary.FullySeparable.grouped` allows grouping
  factors in either part of a cut. The reverse implication is not assumed.
  `TNLean.PEPS.RegularBoundary.AbelianSet` presents an abelian subgroup
  as a finite set. `TNLean.PEPS.RegularBoundary.fullySeparable_of_cover`
  gives a sufficient bound from such subgroups with uniform overlap.
  `TNLean.PEPS.RegularBoundary.CentralCover.fullySeparable_iff` proves
  sharpness under the order, central commutator and cover conditions of
  `TNLean.PEPS.RegularBoundary.CentralCover`.
- `TNLean.PEPS.RegularBoundary.radical` tests whether every commutator
  with a given element acts trivially in an irrep. For central commutators
  `TNLean.PEPS.RegularBoundary.degree_radical` gives its index as the
  squared degree. `TNLean.PEPS.RegularBoundary.kills` tests trivial action
  on the entire image of a map. Its probability under Plancherel weights
  is the reciprocal subgroup size for an injectively parametrized
  central subgroup by `TNLean.PEPS.RegularBoundary.central_mass`.
- `TNLean.PEPS.RegularBoundary.Pencil.Distinct` requires nonzero pairwise
  independent directions, and `TNLean.PEPS.RegularBoundary.Pencil.cone`
  is membership in the union of their lines.
  `TNLean.PEPS.RegularBoundary.Pencil.image_line` gives the necessary
  condition on an isomorphism used in
  `TNLean.PEPS.RegularBoundary.Pencil.joint_counterexample`. Neither
  equality of the two diagnostics nor just equality of degree counts
  implies isomorphism.

## Mutual information near points

The [point-contact estimate](new-results/information-near-points.md)
gives the definitions and the descending-scale argument. The starting
hypothesis is `TNLean.PEPS.Approximation.IsRangeSquareGroundState`
on the **same** finite square throughout.

- `TNLean.PEPS.Approximation.Tips.NearPairs` asks that at each scale
  $t\ge1$ the first endpoints of pairs at distance at most $t$ fit
  in $k$ boxes of radius $Dt$. Fixed marks and bounded relative
  diameter suffice by `TNLean.PEPS.Approximation.Tips.NearPairs.of_marks`
  and `TNLean.PEPS.Approximation.Tips.NearPairs.of_diameter`. The
  converse is unnecessary, as the centers can move with the scale.
- `TNLean.PEPS.Approximation.Tips.Profile` requires a nonnegative
  Lipschitz height with controlled sublevel sets. `TNLean.PEPS.Approximation.Tips.Separated`
  bounds heights using the distances across the two regions.
  For nonempty sets, `TNLean.PEPS.Approximation.Tips.NearPairs.profile`
  and `TNLean.PEPS.Approximation.Tips.height_separated` give both
  conditions using the sum of the distances divided by eight.
- `TNLean.PEPS.Approximation.Tips.Propagates` bounds the commutator
  of an evolved one-site unitary with a distant operator.
  `TNLean.PEPS.Approximation.Tips.doubled_propagates` proves it for the
  doubled finite-range plane Hamiltonian. `TNLean.PEPS.Approximation.Tips.Collar`
  specifies inner regions, outer regions and a lower clearance
  at each inner site. `TNLean.PEPS.Approximation.Tips.Collar.information`
  bounds the information increment under a weighted clearance budget.
  `TNLean.PEPS.Approximation.Tips.Precise` packages the scalar bounds
  at one scale. `TNLean.PEPS.Approximation.Tips.exists_precision`
  supplies them uniformly above a threshold.
- `TNLean.PEPS.Approximation.Tips.near_pair_information` and
  `TNLean.PEPS.Approximation.Tips.near_pair_product` give exponential
  decay in the separation of disjoint sets and a uniform bound at
  contact. The latter uses the full trace norm. Neither conclusion
  compares the states of two different systems.

## Finite-domain area law and open-grid PEPS approximation

The September 24, 2026 OpenAI manuscripts use two different Hamiltonian
classes. Their precise hypothesis comparison and present proof status are
recorded in [the finite-domain and PEPS statement audit](formalization/openai-area-law-peps.md).

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `ManyBody.IsAdmissibleSupport` | A nonempty support whose pairs are joined by induced-domain walks of length at most the interaction range | Area-law `eq:hamiltonian`; definition, with the extended-distance equivalence proved. |
| `ManyBody.PlaneInteraction` (QICLean) | One supported term per admissible support; Hermiticity and the bound `‖h_X‖ ≤ J` are the hypotheses `∀ X, (h.term X).IsHermitian` and `∀ X, ‖h.term X‖ ≤ J` of the statements that use it | Area-law `eq:hamiltonian`; no unrestricted multiplicity of terms. |
| `ManyBody.exists_quasilocal_lieb_robinson` | Positive constants `C, v, c`, chosen before the domain and the Hamiltonian, giving exponential decay in induced-graph distance of commutators of evolved supported operators with on-site operators (exact zero between components), and of their distance from graph-ball partial-trace expectations | Area-law Lemma 4.1 (`lem:quasilocal-lr`); proved with the source's hypotheses, the constants depending only on `R` and `J`. |
| `ManyBody.latticePositiveConstraints` | Positive contractions `kᵢ` annihilating the gapped ground vector, whose sum dominates the gap and whose graph-ball expectations converge stretched-exponentially, with constants chosen before the domain and the Hamiltonian | Area-law Proposition 4.3 (`prop:positive`) on induced lattice domains; constants depend only on `p, R, J, Δ`. |
| `ManyBody.latticeQuasilocalRoots` | Square roots `(I - kᵢ)^{1/2}`, `kᵢ^{1/2}` and their graph-ball truncations, with stretched-exponential tails and the induced unital local channels | Area-law Lemma 4.4 (`lem:quasilocal-roots`) on induced lattice domains; constants depend only on `p, R, J, Δ`. |
| `ManyBody.latticeFiniteSetTruncation` | Constraints truncated near a finite set `S₀` of at most `C₀ n²` sites at radius `⌈C₁ (log n)²⌉`, within `ε_n` of the positive Hamiltonian, with a ground vector, unique up to a scalar, and gap at least half | Area-law Proposition 4.5 (`prop:truncation`), first part, on induced lattice domains, with `p = 1`; `C₁` depends only on `R, J, Δ, C₀`. |
| `ManyBody.latticeCrossingCount`, `ManyBody.cutLogBudget_le_latticeCutCoefficient` | Crossing constraints of a cut are balls about their anchors, number at most `C b_X (r₀ + 1)²` and have log-dimension at most `C (r₀ + 1)²`; the cut budget is at most `C (1 + b_X) (r₀ + 1)⁶` | Area-law `eq:quasilocal-crossing-count` and `eq:quasilocal-cut-budget`; `C` depends only on `q` and `R`. |
| `ManyBody.latticeCutBudget_le_log` | The cut budget at radius `⌈C₁ (log n)²⌉` is at most `C n D (log n)¹²` when `b_X ≤ C₂ n D` | Area-law Proposition 4.5, last sentence; `C` depends only on `q, R, C₁, C₂`. |
| `ManyBody.IsGapped`, `ManyBody.groundSpace` (QICLean) | `H` is gapped at `E₀` with gap `Δ`: its ground space at `E₀` is nonzero and every other eigenvalue is at least `E₀ + Δ`. A unique gapped ground vector is stated by the hypotheses `‖Ω‖ = 1`, `IsGapped H E₀ Δ` and `groundSpace H E₀ = span {Ω}`, with `H.IsHermitian` only for a bare matrix; `isGapped_and_groundSpace_eq_span_iff` identifies them, for `0 < Δ`, with the projector-gap inequality `H − E₀ ≥ Δ (1 − \|Ω⟩⟨Ω\|)` | Area-law Theorem 1.1, polynomial-PEPS `eq:global-gap`, the one-dimensional note `eq:gap`. |
| `ManyBody.IsSiteInvariant` | An operator `H` on the configurations of the sites `V` commuting with every site-permutation unitary `P_g` of a group `G` acting on `V`; for the translations of a lattice, a translation-invariant Hamiltonian. `isSiteInvariant_of_conj` gives it from the conjugation form `P_g H P_g† = H`. `isSiteInvariant_sum_of_covariant` gives it for a sum `∑_k h_k` of covariant terms `h_{g•k} = P_g h_k P_g†`, and `isSiteInvariant_sum_conj` for the sum of the translates of one term over a finite group | Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 862–863 and 1603–1613 ("the Hamiltonian is invariant under translation"); definition in `QICLean/ManyBody/Sites/SupportedUnitary.lean` (QICLean dependency). The converse of `isSiteInvariant_of_conj` (invariance implies `P_g H P_g† = H`) holds since `P_g` is unitary, but it is not stated as a separate lemma; it is the hypothesis under which `gaussianFilteredTerm_sitePermOp_conj` moves a site permutation through the filter. Invariance of `H` alone does not make its terms covariant, so the supercell results in `QICLean/ManyBody/Hamiltonian/TranslationCommutator.lean` take covariance as a separate hypothesis. |
| `ManyBody.norm_groundCompression_truncated_commutator_le_finite_translation_exp` | The low-energy commutator of the actual truncated Gaussian terms is bounded by `(2^m−1)(4vObs+4)J² exp(γ(2ρ+2)) exp(−γN/[4(m+1)])`, with `m=max(1,n₀²)` for ground-space dimension at most `n₀`. | Hastings, arXiv:cond-mat/0508554v3, lines 1603–1654. Only the original Hamiltonian is invariant; graph translations preserve the geometry. There is no assumption on momentum denominators, covariance of the local decomposition or retained sets, polynomial growth, or the gap of an approximating Hamiltonian. The proof uses Cayley–Hamilton on the actual ground-space operator algebra; see <https://sirui-lu.com/QICLean/paper-gaps/hastings05_translation_supercell.pdf>. |
| `ManyBody.LowEnergyExample.IsGround` | Example-specific: a configuration of the `m + 3`-site spin-1/2 chain of Hastings' Appendix B example with spin `1` up, every spin `i ≥ 2` down and spin `0` free; `energy_eq_groundEnergy_iff` and `hamiltonian_mulVec_eq_iff` identify these with the ground space of `H = −S^z_1 + ∑_{i≥2} S^z_i` | Hastings, arXiv:cond-mat/0508554v3, lines 1655–1676, with the corrected sum (<https://sirui-lu.com/QICLean/paper-gaps/hastings05_low_energy_example.pdf>); not a general lattice predicate, and no bridge to `ManyBody.IsGapped` is stated. |
| `ManyBody.relabelVector` | The same physical vector in configuration coordinates transported by a site bijection | Area-law Section 2; Euclidean norm is preserved, reductions are covariant and regional entropy is invariant when the bijection preserves the cut. |
| `TNLean.PEPS.AreaLaw.UniformAreaLaw` | A uniform boundary entropy bound over every finite induced domain and cut | Area-law Theorem 1.1; proved, with the source's hypotheses, as `TNLean.PEPS.AreaLaw.uniformAreaLaw`. |
| `ManyBody.IsFrustrationFreeGapped` | The frustration-free model on a planar domain: every term of a `ManyBody.PlaneInteraction` satisfies `0 ≤ h_X ≤ J`, `Ω` is a unit vector, `H` is gapped at energy zero (`IsGapped H 0 Δ`), and the zero space `ManyBody.Interaction.zeroSpace` (the common kernel of the terms) is `span {Ω}`. The ground space at energy zero is `span {Ω}` (`groundSpace_eq`) and each `h_X Ω = 0` follows (`mulVec_eq_zero`), so the interaction is `ManyBody.Interaction.IsFrustrationFree` (`isFrustrationFree`); for `0 < Δ` the model is equivalent to `0 ≤ h_X ≤ J`, `h_X Ω = 0`, `‖Ω‖ = 1`, `Δ (1 − \|Ω⟩⟨Ω\|) ≤ H` (`iff_model`). The ground space at energy zero is the line through `Ω` (`groundSpace_eq`); with `0 ≤ J`, `‖h_X‖ ≤ J` (`norm_term_le`); so with `0 < J, Δ` it is a special case of the hypotheses of `UniformAreaLaw`; the converse fails, since a gapped instance need not have positive terms annihilating `Ω` | Frustration-free area-law note (`docs/audits/2026-11-18_finite_range_frustration_free_area_law.tex`), `eq:model`; the positivity `0 ≤ h_X` and the annihilation are what the gap and the sweep consequences use. |
| `TNLean.PEPS.AreaLaw.FrustrationFree.FrustrationFreeAreaLaw` | The uniform boundary entropy bound of `UniformAreaLaw` restricted to instances of `IsFrustrationFreeGapped`, with the constant chosen before the domain, the Hamiltonian and the cut | Frustration-free note, `eq:goal`. `TNLean.PEPS.AreaLaw.UniformAreaLaw.frustrationFreeAreaLaw` derives it from `UniformAreaLaw`. It is proved by the note's sweep route, which does not use the general amplification (`frustrationFreeAreaLaw`). |
| `ManyBody.innerBoundary` | Sites of a region adjacent to its complement, for any graph; the induced domain uses `innerBoundary (planeDomainGraph Λ) A` | Area-law Corollary 1.2; defined in `QICLean/ManyBody/Sites/GraphBoundary.lean` (QICLean dependency); in a graph of degree at most four every cut has at most four crossing edges per inner-boundary site. |
| `ManyBody.endpointBoundary` | Both endpoints of every edge of the edge boundary, with repetitions removed | Area-law Corollary 1.2; defined in `QICLean/ManyBody/Sites/GraphBoundary.lean` (QICLean dependency); `two_mul_card_edgeBoundary_le_mul_card_endpointBoundary` gives `2 |∂A| ≤ 4 |Z_A|` on the induced domain. |
| `TNLean.PEPS.AreaLaw.UniformAreaLaw.vertex_boundary_bounds` | Inner-boundary and endpoint entropy bounds with constants four and two times the edge-boundary constant | Area-law Corollary 1.2; proved conditionally on `UniformAreaLaw`, with the same uniform quantifiers. The unconditional form is `TNLean.PEPS.AreaLaw.uniformAreaLaw_vertex_boundary_bounds`. |
| `ManyBody.regionEntropy_eq_zero_of_edgeBoundary_eq_empty` | A cut with no crossing edge has zero regional entropy in a gapped ground vector | Area-law Lemma 2.2 (`lem:zero-boundary`), `01-preliminaries.tex`, lines 123–134; proved, using only the gapped ground-vector hypothesis with `Δ > 0`. |
| `ManyBody.graphBall` | The closed ball `N_l(a) = {x : d_G(a,x) ≤ l}` of a finite graph in the extended graph distance | Area-law `03-quasilocal.tex`, line 17; sites in other connected components are at infinite distance and never belong to a ball. Defined in `QICLean/ManyBody/Sites/GraphBall.lean`, with the neighbourhood `ManyBody.graphNeighborhood G S l` of a region. |
| `ManyBody.cutLogBudget` | The parameter `ℬ_A = 1 + ∑ log²(e d_X)` of a cut for a family of supports `D` and local dimensions `n`, summed over the supports meeting both `A` and its complement; the lattice budget is `cutLogBudget (fun X : AdmissibleSupport Λ R ↦ X.1) (fun _ ↦ q) A`, the chain budget uses `ChainSupport L R`, the truncated constraints use the designated supports | Area-law Lemma 3.1 (`lem:tail`), `02-initial.tex`, lines 47–55; defined in `QICLean/ManyBody/Entropy/SupportedMarginalTails.lean` (QICLean dependency), bounded by the number of crossing supports in `cutLogBudget_le_card`. |
| `Entropy.concentrationWidth` | The width `32 √((1 + ϑ) ℬ) (M log(n+2) + e/2 + log 2)` at which the marginal tail of Lemma 3.1 is at most `(n+2)^{-M}`; on the lattice `ϑ = J/Δ` and `ℬ = ℬ_A` | Area-law `02-initial.tex`, lines 207–212; defined in `QICLean/ManyBody/Entropy/Filter/PlaneMarginalTails.lean` (QICLean dependency), used in `ManyBody.PlaneInteraction.one_sub_rpow_le_typicalMass_regionState` at `Entropy.concentrationWidth (J / Δ) (cutLogBudget Λ q R A) n M`. |
| `TNLean.PEPS.AreaLaw.tailParameterConstant` | The constant `C = v_R μ_R log²(e q^{v_R})`, with `v_R = 1 + 2R(R+1)` and `μ_R = 2^{v_R - 1}`, in `ℬ_A ≤ C(1 + |∂_Λ A|)` | Area-law `eq:initial-local-tail-parameter`, `02-initial.tex`, lines 202–206; depends only on `q` and `R`, at least one for `q ≥ 1`; the bound is `cutLogBudget_le_edgeBoundary`. |
| `TNLean.PEPS.AreaLaw.typicalWidthConstant` | The constant `C_M = 32 √((1 + J/Δ) C) (M + (e/2 + log 2)/log 2)` with `C = tailParameterConstant q R` | Area-law `02-initial.tex`, lines 207–212; depends only on `q, R, J, Δ, M`; bounds the concentration width by `C_M √(1 + |∂_Λ A|) log(n+2)` in `concentrationWidth_le`. |
| `ManyBody.IntRect` | A product `[x₀,x₁] × [y₀,y₁]` of two nonempty finite integer intervals, with `size` the larger number of sites along an axis and `dilate d` the rectangle `Q^{+d}` | Area-law `02-initial.tex`, lines 222–232; an ambient rectangle, not a set of sites of the domain. |
| `ManyBody.IntRect.card_mixedDyadicIndices_toFinset_le` | At every dyadic scale, the number of cells meeting both an integer rectangle and its complement, multiplied by the cell side, is at most `4 * size Q + 8 * 2^k` | Auxiliary boundary-line count for Area-law Proposition 9.5, `08-scanner.tex`, lines 717–729; holds for every native integer rectangle, including thin rectangles and negative coordinates. |
| `ManyBody.IsSafe` | The sup-norm distance from the rectangle `Q` to every endpoint of an edge crossing `A` exceeds `D₀ · size Q` | Area-law `02-initial.tex`, lines 220–228; vacuous when no edge crosses `A`, matching the source's infinite distance to the empty set. The source's standing condition `D₀ > 2R + 10` is a hypothesis of the theorems, not of the predicate. |
| `ManyBody.rectRegion` | The physical region `A ∩ Q` of an ambient rectangle | Area-law `02-initial.tex`, lines 232–233; sites of `Q` missing from the domain or from `A` are absent. |
| `TNLean.PEPS.AreaLaw.boxEntropy` | The supremum `F_box(r)` of `S_Ω(A ∩ Q)` over all domains, admissible Hamiltonians with gapped ground vectors, cuts, and safe rectangles of size at most `r`, at fixed `q, R, J, Δ, D₀` | Area-law Proposition 3.3 (`prop:initial-box`), `02-initial.tex`, lines 590–594; a real supremum, bounded above by `r² log q` for `q ≥ 1` and estimated in `exists_boxEntropy_le_rpow`. |
| `TensorPower.markedScalarSymbol` | The scalar `f(t) = ⟨θ, ρ_P^{[t]} ρ_Y^{[-t]} h ρ_P^{[-t]} ρ_Y^{[t]} θ⟩` for regions `P, Y` of a finite domain, with `ρ^{[s]}` the real power of a regional state taken as zero on its kernel | Area-law Lemma 5.3 (`lem:skew`), `04-conditional.tex`, lines 495–500; the lemma is QICLean's `markedScalarSymbol_skew_le`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerHypotheses` | The scale-`n` source hypotheses of Proposition 9.2 (gapped local Hamiltonian, collar scan, target, entropy bounds) | Area-law Proposition 9.2 (`prop:scanner`), `08-scanner.tex`, lines 349–397; proved unconditionally as `TNLean.PEPS.AreaLaw.Scan.CollarScan.scannerStatement`, with output-coefficient convention recorded in `docs/paper-gaps/arealaw2d_scanner_inputs.tex`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.HistoryProperties`, `TNLean.PEPS.AreaLaw.Scan.eventually_historyProperties` | The four assertions of Lemma 9.1 for an actual collar scan, with explicit constants: splitting designated supports are graph `r₀`-balls inside `A` that terminally split one band on one side, distinct-band metrics commute on the symmetric replica space, assigned leads are at most `j + D + r₀`, prefix comparisons differ by `3nD` sites, status cuts have at most `40nD` edges, at most `10bKnD` terms split, split probabilities are at most `10D/m`, bad histories have probability at most `n^(-p)`, and good-history sampling has probability at least `1/(2(C₁+1)nD)`. The theorem proves them at the source scales for all sufficiently large `n`. | Area-law Lemma 9.1 (`scanner:histories`), `08-scanner.tex`, lines 195–347; hypotheses are `scanner:scales`, `scanner:test-geometry`, a bound `b` on labels per anchor and the padding condition `3b ≤ C₁`. The threshold is chosen before the domain, cut, target, labels and scanner; all probabilities are classical history weights. |
| `TNLean.PEPS.Approximation.IsSquareGroundState` | Unit gapped ground vector of an interaction `ManyBody.SquareInteraction L q` (one supported term per site and edge) with Hermitian total and terms of norm at most `J` | Polynomial-PEPS `eq:model`; individual Hermiticity is not assumed. |
| `TNLean.PEPS.Approximation.HasPEPSApproximation` | Nonzero native PEPS, positive polynomially bounded bonds, and normalized global error at most the inverse side length, up to phase | Polynomial-PEPS Theorem 1.1; a predicate defining the desired approximation. |
| `TNLean.PEPS.Approximation.PolynomialPEPSApproximation` | Constants chosen before every square size, Hamiltonian, and ground vector | Polynomial-PEPS Theorem 1.1; proved, with the source's hypotheses, as `TNLean.PEPS.Approximation.polynomialPEPSApproximation`. |
| `ManyBody.Template` | A nonempty finite ambient lattice union sampled from the permitted rectangles and triangles, with the source size conditions | Area-law Definition 9.3; distinct from induced-graph support geometry. |
| `TNLean.PEPS.AreaLaw.HasTwoFamilyPartition` | The conclusion of Proposition 11.2 for one cut at a lower scale threshold and a constant: separated templates, a bound on the residual sites and the sum of the inverse hundredth powers of the scales | Area-law `prop:two-families`; `TwoFamilyDecomposition` asserts it for every cut with positive boundary with one constant. |
| `ManyBody.OrderedTwoFamilyPartition` | A finite disjoint partition with residual sites and two ordered families | Area-law Lemma 11.1; contains no entropy or separation assumption. |
| `ManyBody.dyadicNeighborhood`, `dyadicLayer` | Actual translated half-open cell unions and their successive differences at nonnegative dyadic scales | Area-law Section 11; nesting, exact layer-cell unions, closed-cell formulas, uniform cell counts, endpoint-distance bounds, and nonadjacent-layer separation proved. Exhaustion holds for a nonempty endpoint set and radius at least two. |
| `ManyBody.dyadicLayer_infDist_bounds`, `dyadicLayer_dist_nonadjacent` | The source's lower and upper sup-distance bounds to the endpoints, and separation of closed layers whose scales differ by at least two | Area-law `geometry:layer-distance` and `geometry:nonadjacent`; proved for arbitrary origin and nonnegative integer radius. The nonadjacent lower bound is positive when the radius is at least two; the full two-family partition is `TNLean.PEPS.AreaLaw.twoFamilyDecomposition`. |
| `ManyBody.fineLayerIndices`, `fineScaleIndex`, `pitchScaleIndex`, `exists_sparse_dyadic_belt_shift` | Actual fine-cell layer indices, the fixed rounded fine and pitch scales, and selection of sparse coordinate belts | Area-law `geometry:belt-count`; exact fine-cell unions and counts, scale divisibility, and the bound `64*(2*C₀+1)^2*b*2^(-δ₀*k/2)` proved, including empty layers. The constant is uniform in domain, cut, origin, and scale. The two-family construction is `TNLean.PEPS.AreaLaw.twoFamilyDecomposition`. |
| `TNLean.PEPS.AreaLaw.Geometry.dyadicScale_side_ratios` | An explicit threshold for each fixed factor separates the fine-cell side, layer-cell side, and belt pitch at every later scale | Area-law Section 11, lines 200–207; proved uniformly in all physical and geometric data. The later geometric construction is `TNLean.PEPS.AreaLaw.twoFamilyDecomposition`. |
| `TNLean.PEPS.AreaLaw.Geometry.exists_polynomial_dyadic_absorption`, `summable_polynomial_dyadic_decay`, `exists_uniform_polynomial_dyadic_sum_bound` | Absorption of every fixed real power into the exponential belt decay, convergence of the resulting series, and one positive bound on arbitrary finite scale sums | Auxiliary numerical estimates for Area-law `geometry:total-repairs`, lines 668–692, uniform in all physical and geometric data. They feed the repair counts of `TNLean.PEPS.AreaLaw.twoFamilyDecomposition`. |
| `ManyBody.latticeRow` | Horizontal integer coordinates at a fixed vertical coordinate | Lemma 9.4 proof; this is a horizontal section, not a dilation depth layer. |
| `ManyBody.template_card_le` | The template area is at most `9*n*s₀` when `Ctpl ≥ 1` | Area part of Lemma 9.4; distinct from the dilation depth-layer bound. |
| `ManyBody.template_layer_card_le` | Each ambient dilation layer has at most `n` sites for `Ctpl ≥ 24` and `1 ≤ j ≤ s₀` | Geometric depth-layer part of Lemma 9.4, derived from the actual polygon model; no added row regularity. See [validation status](formalization/template-rows.md). |
| `ManyBody.ambientBoundary` | Unordered ambient nearest-neighbor crossing edges, using the existing finite-domain boundary on a one-step enclosure | Exact ambient edges, distinct from physical cut intersections; [boundary proof status](formalization/template-boundary.md). |
| `ManyBody.template_cut_boundary_card_le` | Physical unordered crossing edges of `A ∩ T_j` number at most `4n`; the core and shell have bounds `4n` and `8n` | Lemma 9.4; avoidance is derived from actual separation for `D₀ ≥ 1`, `Ctpl ≥ 24`, and `j ≤ s₀`. [Validation status](formalization/template-cut-boundary.md). |
| `TNLean.PEPS.AreaLaw.Geometry.IsIsolatedStar` | An assignment of the eight elementary triangles of the closed square of half-side ρ about v to region identifiers. Each open triangle lies in its region, and each region closure meets the square in exactly its triangles. The frontiers in the square are exactly the directed axis and diagonal rays at changes of identifier. Successive triangles have equal labels exactly when their identifiers agree, and without a change the square lies in one region | Area-law `geometry:initial-stars`, lines 340–349; definition only. |
| `TNLean.PEPS.AreaLaw.Geometry.RepairStage.HasIsolatedStars` | Mark occurrences of a repair stage separated by `a₀` times the larger scale, each with an isolated star of half-side `a₀ S` in the current regions | Area-law `geometry:initial-stars` and `geometry:repair-induction`, lines 332–349 and 471–485; definition only. At the initial stage it holds with `a₀ = 1/128` (`initialRepairStage_hasIsolatedStars`); at every generation it is part of Lemma 11.4. |
| `TNLean.PEPS.AreaLaw.Geometry.initialMarks_isolatedStars` | For arbitrary belt residues, the deduplicated marks of selected belt cells, each with a positive scale realized by an incident selected cell, are separated by `a₀` times the larger scale, with `a₀ = 1/128`. Each mark of scale `S` has an isolated star of half-side `a₀ S` in the actual initial regions | Area-law Lemma 11.3 (`geometry:initial-stars`, lines 325–370); proved with the source's hypotheses, for every endpoint set and every `k₀ ≥ 50000000`. |
| `TNLean.PEPS.AreaLaw.Geometry.IsUniformRepairInduction` | For the actual repair stages, a constant `a₀` giving at every generation isolated stars and separated marks, star squares avoiding earlier closed terminal squares, disjoint removal squares, same-label contacts of replacements only at next-generation marks, descendants within `2 d(S)`, and finite termination of each branch | Conclusion of area-law Lemma 11.4 (`geometry:repair-induction`), lines 471–485. Proved with `a₀ = 1/128`, for `S_*` and `k₀` above explicit thresholds, by `isUniformRepairInduction_of_le`. |
| `TNLean.PEPS.AreaLaw.Geometry.RepairMetricHypotheses` | The scale margin `d(S) ≤ (a₀/1000) S` above `S_*`, initial scales at least `S_*`, and initial separation with constant `0 < a₀ ≤ 1` | Area-law `geometry:trim-margins` and the first item of Lemma 11.3; discharged by `repairMetricHypotheses_of_le` for `a₀ ≤ 1/4` and `S_*`, `k₀` above explicit thresholds. |
| `TNLean.PEPS.AreaLaw.Geometry.beltAtom`, `IsBeltArrangementPoint` | In coordinates where a belt cell is `[0, 4]²`, the elementary triangles of the squares of side two centred at points with odd coordinates, and the points of the lines `x₁ = m`, `x₂ = m`, `x₁ ± x₂ = 2m` that bound them | Area-law `geometry:birth-separation`, lines 597–604, the belt case of the finite local patterns; auxiliary. Each closed convex set bounded by these lines contains with each point an atom through it; `birthTemplateSeparationConstant` is the resulting separation constant. |
| `TNLean.PEPS.AreaLaw.Geometry.IsInitialBirthSeparated`, `IsRepairBirthSeparated` | The closed birth of every initial belt tile of side `u = t_k`, respectively of every replacement whose removal square has half-side `u`, is at distance at least `c₁ u^ρ₀` from the final actual region of every other identifier of its label which is a primary or an initial belt tile, respectively which belongs to the same generation | The two cases of area-law Lemma 11.5 (`geometry:birth-separation`), lines 573–659; proved with `c₁ = 1/112` by `isInitialBirthSeparated_birthTemplateSeparationConstant` and with `c₁ = 1/28` by `isRepairBirthSeparated_of_le`. |
| `TNLean.PEPS.AreaLaw.Geometry.birthSeparated_of_le` | For every stopping scale `S_* ≥ repairMarginThreshold (1/128)`, every width `C₀ ≥ 2` and every lower layer index `k₀ ≥ 50000000` with `k₀ ≥ fineScaleIndexThreshold S_*`, the births of the initial belt tiles and of the replacements are at distance at least `u^ρ₀ / 112` from the final actual regions of earlier and peer identifiers of the same label | Area-law Lemma 11.5 (`geometry:birth-separation`, lines 573–582). The thresholds are the source's choices of large `S_*` and `k₀` (lines 380–393). |
| `TNLean.PEPS.AreaLaw.Geometry.repairSectorSet`, `repairActiveRaySet`, `isIsolatedStar_of_model` | The closed sector of an identifier under a wedge assignment about a point and the active rays between wedges of different identifiers; a local radial model in a larger open square gives an isolated star | Area-law Lemma 11.3, lines 340–349; conversely `TNLean.PEPS.AreaLaw.Geometry.IsIsolatedStar.exists_model` reads the model off a star. |
| `TNLean.PEPS.AreaLaw.Geometry.IsRepairChildConeCompatible` | For a child `v + d e` of a removal square, each child wedge in the open square of half-side `d/2` lies in its tabulated parent wedge and inside or outside the removal square according to its kind | Area-law Lemma 11.4 proof, lines 497–514; proved for all nine children by `isRepairChildConeCompatible_holds`. |
| `TNLean.PEPS.AreaLaw.Geometry.descendant_birthTemplate_cutClearance_of_le` | One explicit stopping-scale threshold such that, for every `S_*` beyond it, every width `C₀ ≥ 2` and all real `D₀`, `C_B`, every large lower layer index gives each replacement, with removal half-side `u`, an initial ancestor in a layer `k ≥ k₀` with `u ≤ t_k`, birth region at endpoint distance at least `(C₀ - 1) 2^k` (also inside the dummy region), and, for every template in that birth region with `s₀ ≤ 2u` and `n ≤ ⌈C_B u⌉`, the clearances `dist_∞(T, Z) > 4 D₀ s₀` and `dist_∞(T, Z) > 2 n^β` | Area-law Section 11, `10-geometry.tex` lines 742–750, with the replacement scales of lines 735–737; proved from `isUniformRepairInduction_of_le`. The threshold on `k₀` is chosen after `C₀`, `D₀` and `C_B`, so every `D₀` is allowed. |
| `TNLean.PEPS.AreaLaw.Geometry.initialBelt_birthTemplate_cutClearance_of_le` | For all real `D₀`, `C_B` and every large lower layer index, a belt tile of a layer `k ≥ k₀` has birth region at endpoint distance at least `C₀ 2^k`, and every template in it with `s₀ ≤ 2 t_k` and `n ≤ ⌈C_B t_k⌉` satisfies `dist_∞(T, Z) > 4 D₀ s₀` and `dist_∞(T, Z) > 2 n^β` | Area-law Section 11, lines 742–744 and 748–750, with the belt scales of lines 732–733; no premise beyond the source's large `k₀`. |
| `TNLean.PEPS.AreaLaw.Geometry.initialBelt_exists_template`, `repairReplacement_exists_template` | For `C_tpl ≥ 1`, an initial belt tile of layer `k` meeting the lattice has a template with `s₀ = u = t_k`, `n = ⌈C_B u⌉` and at most eight fan triangles when `C_B ≥ 16 C_tpl`; for `S_* ≥ 1`, a replacement of any generation with removal half-side `u` whose birth region meets the lattice has a template with `s₀ = 2u`, `n = ⌈C_B u⌉` and at most eight triangles from the square's center to its corners and side midpoints when `C_B ≥ 32 C_tpl`, wide sectors and homogeneous squares included. In each case the template's points are exactly the lattice points of the region | Area-law Section 11, `10-geometry.tex` lines 731–739. The lattice point supplies the nonemptiness of Definition 9.3; `S_* ≥ 1` is part of the source's large stopping scale. The replacement case transports the normalized fan run by `cellFanRunRegion_centered_image`. The outputs match the `s₀ ≤ 2u`, `n ≤ ⌈C_B u⌉` inputs of `descendant_birthTemplate_cutClearance_of_le`. |
| `TNLean.PEPS.AreaLaw.Geometry.beltScannerConstant`, `beltReplacementScaleLimit_of_beltReplacementScaleThreshold_le` | One constant `C_B = 32 C_tpl > 0`, fixed before `S_*` and `k₀`, for both belt and replacement templates; and `⌊⌈C_B u⌉^(1-ℓ)⌋ ≤ ε u` for every large `u`, that is `L = o(u)` | Area-law Section 11, lines 737–740 and the order of constants, lines 761–762. The threshold order and the final assembly are in `TNLean.PEPS.AreaLaw.twoFamilyDecomposition`. |
| `TNLean.PEPS.AreaLaw.Geometry.repairStage_exists_integerPoint_mem_birth_of_oldInclusion`, `repairStage_retained_exists_integerPoint_mem_birth` | If an identifier of some repair generation, retained to a later generation, has a current region there containing a site of the cut `A`, then its remembered birth contains a lattice point; births are unchanged under retention (`repairStage_birth_oldInclusion`) | Area-law Section 11, `10-geometry.tex` lines 776–779, with lines 398–409 and 558–561. This discharges the lattice-point premise of `initialBelt_exists_template` (generation zero) and `repairReplacement_exists_template` (the birth generation of the replacement) for every region the source uses. |
| `ManyBody.NormComparison.ComparatorsStatement` | The upper and lower norm comparisons from an auxiliary pair for a positive Hamiltonian with unit ground vector, ground energy `E₀` and gap `g > 0` on a finite product of local spaces, a target `X` and a typical Schmidt set (`IsTypicalSchmidtSet`): one label sequence whose vectors `pre_k = π_R^{λ_k}(Ω ⊗ Bell_{CR})^{⊗k}` are nonzero, symmetric, of norm at most one, exact mean-energy eigenvectors and carry `λ_k` on both auxiliary systems; the entropy identity for every partition; and, for every nested status family (`IsStatusFamily`), `g^pre ≥ 0` and, for every `0 < a ≤ a₀` and mean tree with leaves `A_j = ∏_g A_{j,g}` (`meanRoot`), the rough upper bound under prefix data (`IsPrefixData`), the rough lower bound, and under moment data (`IsMarginalMomentData`) with `a ≤ c/√𝓑` the sharp upper and lower bounds. Each `o_k(1)` is one sequence uniform in the tree, its terminal probabilities and the symmetric coordinates; the lower bounds hold for every symmetric vector of norm at most one with label `λ_k` on both auxiliary systems. | Area-law Proposition 8.1 (`prop:comparators`), `07-comparators.tex` lines 125–214; proved by `comparatorsStatement` with `a₀ = 1/10`, rough constant `4`, sharp constant `4 + 25 C₀` and `c = c₀/10`. The hypotheses are those of the source; the labels are chosen before the statuses and the weight. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerStatement` | The physical scanner conclusion: one truncated ground vector with its trace-distance bound to the original vector, typical Schmidt set of mass `0 < 1 - n⁻¹⁰⁰ ≤ z ≤ 1` and one label sequence whose positive-copy prevectors are nonzero with Euclidean norm at most one; the comparator budgets and terminal rough upper bound; and, for every sufficiently large copy count, one charge round and interpolation parameter giving the selected-density and defect-energy bounds and all four norm comparisons. The sharp comparisons retain their marginal smallness condition. | Area-law Proposition 9.2 (`prop:scanner`), `08-scanner.tex` lines 349–397; proved by `scannerStatement` from the Hamiltonian, geometric and entropy hypotheses, with the truncation coefficient chosen before the local dimension. The output coefficients may be enlarged after the input entropy coefficient is fixed, as recorded in `docs/paper-gaps/arealaw2d_scanner_inputs.tex`; this is a local fix. No supplied transport or norm-comparison hypothesis remains. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.TargetTypicalWindowBounds` | Definitional (`abbrev`) target typical-set bounds for a state `Ωt` on region `X` at width `w` and failure threshold `δ`: positive mass `1 - δ ≤ z ≤ 1`, nonemptiness of the typical set, and every typical eigenvalue in `[exp(-S(X) - w), exp(-S(X) + w)]`. | Area-law `07-comparators.tex` lines 37–53 and `08-scanner.tex` lines 400–414; defined in `TNLean/PEPS/AreaLaw/Scanner/Statuses/TargetTypicalWindow.lean`. Sanctioned bridge: `TNLean.PEPS.AreaLaw.Scan.CollarScan.target_typicalSet_bounds` proves it from the marginal concentration width; it occurs in `TNLean.PEPS.AreaLaw.Scan.CollarScan.TargetTypicalWindowAt` and `TNLean.PEPS.AreaLaw.Scan.CollarScan.HasSourceReplicaWitness`. Caveat: describes spectral typicality of one supplied state `Ωt` on `X`, not truncated-Hamiltonian closeness or global scanner hypotheses; no equivalence with `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerStatement`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.TargetTypicalWindowAt` | Definitional (`abbrev`) universal quantitative truncated ground-state and target typical-window statement at explicit size threshold `N` and target-budget constant `C_B`. | Area-law `08-scanner.tex` lines 400–414 and `07-comparators.tex` lines 37–53; defined in `TNLean/PEPS/AreaLaw/Scanner/Statuses/TargetTypicalWindow.lean`. Sanctioned bridges: proved at the explicit threshold by `TNLean.PEPS.AreaLaw.Scan.CollarScan.truncated_target_typical_window_explicit`. Caveat: fixes a specific threshold `N` and target-budget constant `C_B`; stronger thresholds imply weaker ones, not conversely, and it covers only the truncation/typical-window stage of `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerStatement`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallSourceChargeScan` | Definitional (`abbrev`) universal quantifier wrapper over finite planar domains, admissible gapped local Hamiltonians, ground vectors, targets, and physical collar scans at exponents `F`, radius constant `Ctr`, charge constant `C₁`, target-volume coefficient `C_T`, anchor multiplicity `multiplicity`, and size threshold `N`. | Area-law `08-scanner.tex` lines 21–59 and 349–397; defined in `TNLean/PEPS/AreaLaw/Scanner/Statuses/TargetTypicalWindow.lean`. Sanctioned bridges: universal domain-and-scan header shared by `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughDensityEnergyAt`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughComparisonAt`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedDensityEnergyAt`, and `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallFinalSharpEntropyScan`. Caveat: encodes the scale-and-geometry premise layer (including `C₁` and `multiplicity`) rather than the full source-entropy assumptions of `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerHypotheses`, which are added downstream by `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedDensityEnergyAt` and `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallFinalSharpEntropyScan`; no equivalence with `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerHypotheses`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.HasSourceReplicaWitness` | Definitional (`abbrev`) existential continuation-passing witness at arbitrary collar depth `L` asserting `0 < m`, `0 < M`, `8 K m ≤ L`, compact collar truncation geometry, one quantitative truncated ground vector `(e, Ωt)` with target cut-budget constant `Ctarget` and `TNLean.PEPS.AreaLaw.Scan.CollarScan.TargetTypicalWindowBounds` at width `n^(3/5)` and failure `n^(-100)`, and one global Schmidt–Bell label sequence `ell` whose positive-copy prevectors are nonzero and unit-bounded, with the projected-mass lower bound and the asymptotic label-dimension rate. | Area-law `08-scanner.tex` lines 399–533 and `07-comparators.tex` lines 37–53 and 130–166; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/SourceRoughSelection.lean`. Sanctioned bridge: witness prefix of `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughDensityEnergyAt`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughComparisonAt`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedDensityEnergyAt`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedSharpEnergyAt` and `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceActualMutualInformationAt`. Caveat: fixes the paper's width and failure exponents, says nothing about the size of `K`, and does not contain marginal moments or norm comparisons, which enter through the continuation `P`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughIntervalPoints` | Definitional (`abbrev`) selected-point charge-entropy-defect density bound over every interval `[p₀, p₁] ⊂ (0, 1)`, passing each selected `(k, defect, normSq)` together with its energy-cap, positive-norm, and rough upper norm-comparison propositions to a postcondition `Post`. | Area-law `08-scanner.tex` lines 399–533 and 693–769; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/SourceRoughSelection.lean`. Sanctioned bridge: instantiated by conjoining the three passed propositions in `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughDensityEnergyAt` and by adding `0 ≤ defect` and the rough lower norm comparison at weight `4` in `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughComparisonAt`. Caveat: depends on the weight `W` and postcondition `Post`; the rough lower bound holds only in the weight-four specialization of `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughComparisonAt`, not for arbitrary `Post`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughDensityEnergyAt` | Definitional (`abbrev`) general-weight physical charge-selection, density, energy-cap, and rough upper norm-comparison conclusion at scanner exponents `F`, size threshold `N`, target-budget constant `Ctarget`, transport constants `ct, Cent, eent`, and energy-cap constants `C, Cl`. | Area-law Proposition 9.2, `08-scanner.tex` lines 349–397 and 399–533; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/SourceRoughSelection.lean`. Sanctioned bridges: proved by `TNLean.PEPS.AreaLaw.Scan.CollarScan.sourceTarget_selected_actualCharge_density_energy_explicit`. Caveat: omits the rough lower norm comparison (provided at weight four by `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughComparisonAt`) and omits sharp comparisons and source-entropy input elimination. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceRoughComparisonAt` | Definitional (`abbrev`) weight-four rough physical charge selection and two-sided rough norm-comparison conclusion at scanner exponents `F`, size threshold `N`, target-budget constant `Ctarget`, transport constants `ct, Cent, eent`, and energy-cap constants `C, Cl`. | Area-law `08-scanner.tex` lines 399–533 and 693–769; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/SourceRoughSelection.lean`. Sanctioned bridges: proved by `TNLean.PEPS.AreaLaw.Scan.CollarScan.sourceTarget_selected_actualCharge_rough_comparison_explicit`. Caveat: fixes weight `4` and covers only rough norm comparisons, not the sharp comparisons of `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedSharpEnergyAt` or `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerStatement`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedDensityEnergyAt` | Definitional (`abbrev`) selected-density, energy-defect and rough upper norm-comparison conclusion on `[ε(n)/2, ε(n)]` at scanner exponents `F`, target and prefix entropy coefficient `Ce`, common constants `Cδ, Clδ`, radius smallness threshold `c` and size threshold `N`, together with the derived radius separation and `8 ≤ K`. | Area-law Proposition 9.2, `08-scanner.tex` lines 349–397 and 475–533; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/SourceSelectedEnergy.lean`. Sanctioned bridge: proved for suitable constants by `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_selected_actualCharge_source_density_energy`. Caveat: carries only the rough upper norm comparison, not the lower or the sharp ones of `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerStatement`; unlike `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallFinalSharpEntropyScan`, it derives radius separation instead of assuming it. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SharpTerminalComparisonBound` | Definitional (`abbrev`) sharp terminal-entropy comparison inequality at stage `s`, interpolation parameter `p`, smoothing parameter `τ`, and normalized energy-defect bound `u`, for the actual terminal partition of a collar scan and truncated state `Ωt` with typical set `E` and label sequence `ell`. | Area-law `08-scanner.tex` lines 839–911; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/SourceSelectedSharpEnergy.lean`. Sanctioned bridge: conclusion clause inside `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedSharpEnergyAt`. Caveat: states a single-instance comparison inequality for supplied `(Ωt, E, ell, s, p, τ, u)`; it does not imply unconditional mutual-information bounds without the selected-density and energy-defect controls. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallFinalSharpEntropyScan` | Definitional (`abbrev`) universal quantifier wrapper at `TNLean.PEPS.AreaLaw.Scan.finalSharpScannerExponents` extending `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallSourceChargeScan` with target and positive-depth prefix entropy inputs at coefficient `Ce` and explicit radius-separation premises `2 r₀ ≤ D`, `1 ≤ D`, and `4 D ≤ m`. | Area-law `08-scanner.tex` lines 353–357, 399–533 and 839–941; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/SourceSelectedSharpEnergy.lean`. Sanctioned bridges: shared final-scale quantifier header of `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedSharpEnergyAt`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceActualMutualInformationAt`, and `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceFinalScaleMutualInformationAt`. Caveat: carries explicit radius-separation premises and fixes `TNLean.PEPS.AreaLaw.Scan.finalSharpScannerExponents`; not identical to `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerHypotheses`, which bundles the full source statement of Proposition 9.2. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceSelectedSharpEnergyAt` | Definitional (`abbrev`) paper-rate selected density (`n^(-8 ν)`), normalized energy defect (`n^(-1/2000)` plus replica remainder), and strengthened `TNLean.PEPS.AreaLaw.Scan.CollarScan.SharpTerminalComparisonBound` at `TNLean.PEPS.AreaLaw.Scan.finalSharpScannerExponents`, size threshold `N`, budget constants `Ctarget, CB`, and source entropy coefficient `Ce`. | Area-law `08-scanner.tex` lines 353–357, 399–533 and 839–911; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/SourceSelectedSharpEnergy.lean`. Sanctioned bridges: proved by `TNLean.PEPS.AreaLaw.Scan.CollarScan.sourceTarget_selected_actualCharge_sharp_energy_explicit`. Caveat: fixes the literal final scales and explicit threshold `N`; downstream collar mutual-information bounds follow via `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceActualMutualInformationAt`, not by a converse equivalence. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceActualMutualInformationAt` | Definitional (`abbrev`) conditional actual collar mutual-information bound at `TNLean.PEPS.AreaLaw.Scan.finalSharpScannerExponents`, size threshold `N`, budget constants `Ctarget, CB`, and source entropy coefficient `Ce`. | Area-law `08-scanner.tex` lines 868–911 and 936–941; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/CollarInformation/SourceFinalInformation.lean`. Sanctioned bridges: proved by `TNLean.PEPS.AreaLaw.Scan.CollarScan.sourceTarget_actual_mutualInformation_bound_explicit`. Caveat: retains the truncated-state witness and the transport smallness hypothesis, whereas `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceFinalScaleMutualInformationAt` transfers the bound to the original ground state `Ω` with one power constant `C`; no equivalence between them without the truncation-to-original transfer step. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SourceFinalScaleMutualInformationAt` | Definitional (`abbrev`) final-scale original-state collar mutual-information power bounds at `TNLean.PEPS.AreaLaw.Scan.finalSharpScannerExponents`, size threshold `N`, information constant `C`, and source entropy coefficient `Ce`. | Area-law `08-scanner.tex` lines 868–941; defined in `TNLean/PEPS/AreaLaw/CollarEntropy/CollarInformation/SourceFinalInformation.lean`. Sanctioned bridges: proved by `TNLean.PEPS.AreaLaw.Scan.CollarScan.sourceTarget_finalScale_mutualInformation_explicit`, feeding the final scanner assembly in `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerStatement`. Caveat: states the mutual-information conclusion at explicit `(N, C, Ce)` under `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallFinalSharpEntropyScan`, without asserting the other comparator clauses bundled in `TNLean.PEPS.AreaLaw.Scan.CollarScan.ScannerStatement`. |

## A pure patch from empirical counts

[Empirical patches, Sections 2 and 5](new-results/empirical-patches.md) describes
the extraction problem and the assumptions needed at each step.

- `TNLean.PEPS.Approximation.Empirical.IsGroundReduction` means a labelled
  reduction of a normalized unique ground vector on some finite ambient
  system. Terms have arity at most $k$, their norms at each site sum to
  at most $J$, and the gap parameter is $\delta$.
  `TNLean.PEPS.Approximation.Empirical.HasMarginals` specifies one common
  labelled marginal on the chosen physical factor at every placement.
  Neither hypothesis supplies an entropy bound or a low-bond approximation.
- `TNLean.PEPS.Approximation.Empirical.Measurement` requires Hermitian
  contractions on pairwise disjoint supports. `TNLean.PEPS.Approximation.Empirical.Shift`
  bounds the spectral distances between blocks coupled by a second
  operator. `TNLean.PEPS.Approximation.Empirical.Measurement.shift` gives
  the shift bound for two counts, and `TNLean.PEPS.Approximation.Empirical.Tests`
  requires Hermitian contractions with pairwise bounded shifts.
  `TNLean.PEPS.Approximation.Empirical.Layer` gives orthogonal projections
  on short paths. `TNLean.PEPS.Approximation.Empirical.Layer.tests` supplies
  the analytic conditions for their scaled, centered counts.
  `TNLean.PEPS.Approximation.Empirical.IsLayer` only asks for an affine
  count of idempotents on a path partition, sufficient for the
  tensor construction in `TNLean.PEPS.Approximation.Empirical.IsLayer.filter`.
- `TNLean.PEPS.Approximation.Empirical.Bond` bounds a vector's PEPS bonds
  on a given graph. `TNLean.PEPS.Approximation.Empirical.OperatorBond`
  bounds a common tensor for both physical indices of an operator.
  `TNLean.PEPS.Approximation.Empirical.OperatorBond.act` multiplies bond
  bounds, and `TNLean.PEPS.Approximation.Empirical.OperatorBond.column` gives
  a vector bound for every column. No converse from separate columns
  to a common tensor with that bond is used.
- `TNLean.PEPS.Approximation.Empirical.FilterScale` gives sufficient scalar
  inequalities for inverse accuracy $t$, including $t^4\le m$.
  `TNLean.PEPS.Approximation.Empirical.filterScale_eventually` supplies
  admissible scales. With a path coloring
  (`TNLean.PEPS.Approximation.Empirical.Coloring`), the entropy bound,
  and a trace-norm approximation within $1/8$ having bounded column
  bonds, `TNLean.PEPS.Approximation.Empirical.ground_mean` produces one
  normalized PEPS controlling the **mean** of its marginals.
  `TNLean.PEPS.Approximation.Empirical.Square.pure_patch` specializes this
  to square patches. Individual placements need not be accurate.
  Uniform compression of arbitrary large ambient samples remains a
  separate input.

## Distributed PEPS compression: finite incidence and choice costs

### Corrected source positions and whole-lifetime gate participation

- **Declarations:** `GateIncidence.sourceEndpoints`, `correctedParties`,
  `incidentGates` and `gatesTouching` in the same namespace.
- **Defined in:** `QICLean/Algebra/Combinatorics/GateIncidence.lean` (QICLean dependency).
- **Meaning:** A source position has two party endpoints. For a finite set `S`
  of corrected positions, `correctedParties` is their endpoint union. The gate
  identifiers distinguish occurrences; repeated uses of an identical operation
  remain distinct. `incidentGates` filters the entire finite nonprivate gate
  list by party participation. `gatesTouching` includes every gate meeting the
  corrected party set, including gates with no corrected source of their own.
- **Source:** OpenAI, *Polynomial PEPS approximation of gapped square-grid ground
  states*, September 24, 2026, proof of Theorem 5.2, corrected-position expansion,
  `04-compression.tex:342–381`,
  [immutable manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/04-compression.tex#L342-L381).
- **Sanctioned bridges:** `card_correctedParties_le` gives at most `2 * S.card`
  parties. `card_gatesTouching_correctedParties_le` gives at most
  `2 * b * S.card` affected gates from the actual whole-lifetime bound of `b`
  gates per corrected party. `owner_mem_gatesTouching_correctedParties` uses
  explicit slot-owner incidence; `disjoint_participants_of_not_mem_gatesTouching`
  proves exterior gates contain no corrected party.
- **Caveat:** These are finite incidence statements, not a distributed quantum
  circuit model or a density expansion. Coincident endpoints are permitted by
  the counting lemmas. The eventual source-position model must supply its
  owner/endpoint incidence, and the gate list must use occurrence identifiers.
  No private-memory or source-Schmidt-rank bound is imposed.

### Star and pair-sample virtual links

- **Declarations:** `TNLean.Network.pairSampleLabels`, `gateLinkLabels`,
  `gateLinkParties`, `linksAtGate`, `distributedLinks`, `distributedLinkParties`,
  `incidentDistributedLinks`, `incidentGateLinkLabels` and `incidentLinksAtGate`.
- **Defined in:** `TNLean/Network/DistributedContraction/DistributedOperatorContraction.lean`.
- **Meaning:** Each gate has a star rooted at a chosen participant and a sample
  link for every unordered pair of distinct participants. Summand tags keep
  star and sample links distinct, while gate-occurrence tags preserve parallel
  links from different gates. Endpoint sets and incidence lists are derived
  from this actual construction.
- **Source:** The same September 24 manuscript, proof of Theorem 5.2,
  `04-compression.tex:565–588`,
  [immutable manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/04-compression.tex#L565-L588).
- **Sanctioned bridges:** `card_pairSampleLabels` gives `choose n 2` sample
  links at a gate of arity `n`; `card_gateLinkLabels` gives `n - 1 + choose n 2`
  total labels when the star root participates. `distributedLinkParties_subset` and
  `exists_common_gate_of_mem_distributedLinkParties` derive original-gate
  locality. `card_incidentDistributedLinks_le` gives degree at most
  `2 * b * (b - 1)` from gate arity at most `b` and whole-lifetime participation
  at most `b`.
- **Caveat:** Star-root membership is explicit and must come from a chosen
  participant of a nonprivate gate. This family has no local tensors, virtual
  dimensions or evaluation map. Contraction and parallel-link combination
  remain separate results; these links alone do not represent the compressed
  density operator.

### Weighted cost of affected coefficient and physical-entry choices

- **Declarations:** `GateIncidence.ketBraCoefficientCost` and
  `correctedPositionChoiceCost`.
- **Defined in:** `QICLean/Algebra/Combinatorics/GateIncidence.lean` (QICLean dependency).
- **Meaning:** `ketBraCoefficientCost` is the square of the sum of nonnegative
  absolute coefficient weights. `correctedPositionChoiceCost` multiplies these
  quantities over affected gates and the squares of intended physical
  dimensions over corrected parties. Exterior coefficients and dimensions
  do not occur in these products.
- **Source:** The same September 24 manuscript, `eq:compression-polynomial-bounds`
  and `eq:compression-choice-cost`, `04-compression.tex:269–277,356–381`,
  [immutable manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/04-compression.tex#L356-L381).
- **Sanctioned bridges:** `ketBraCoefficientCost_eq_sum` identifies the square
  with the double ket/bra coefficient sum. For `B,d ≥ 1`, actual coefficient
  sums at affected gates at most `B`, physical dimensions at corrected parties
  at most `d`, and lifetime participation at most `b`,
  `correctedPositionChoiceCost_le` proves the bound `(B^(4*b) * d^4)^S.card`.
  `compressionChoiceBase_le_of_monomial_bounds` gives
  `Q ≤ C^(4*b) * D^4 * L^(4*b*a + 4*c)` when `B ≤ C*L^a` and `d ≤ D*L^c`.
- **Caveat:** Coefficients are supplied as nonnegative weights; the circuit
  expansion must identify them with actual complex coefficient norms. The
  theorem bounds a finite choice cost, not an expected trace error. The full
  circuit expansion, local tensor evaluation, virtual dimension estimates,
  approximate-expansion case and composition with the quantum/sampling results
  remain open in [#8769](https://github.com/LionSR/TNLean/issues/8769).

### Individual coefficients and pair-effect counts

- **Declaration:** `QuantumCircuit.Party.EffectCircuit.IsTermwiseBounded r C`.
- **Defined in:** `QICLean/Circuit/Party/Compression/GateExpansion/CoefficientBounds.lean`
  (QICLean dependency).
- **Meaning:** Every monomial in each prescribed nonprivate gate expansion has
  at most $r$ pair effects and scalar coefficient of norm at most $C$.
  Composition combines these conditions on the two chronological subcircuits;
  adjoining a spectator register preserves them.
- **Source:** Polynomial-PEPS Theorem 5.2, assumption 3 and the approximate
  expansion clause, `04-compression.tex:143–149,199–208,590–600`, revision
  `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
- **Sanctioned bridge:** `isExpansionBounded_of_isTermwiseBounded` derives the
  bound $\sum_t |c_t|\le K C$ when each gate has at most $K$ monomials and
  $C\ge0$. `exists_one_le_isExpansionBounded_of_termwise_power_bounds` derives
  a polynomial coefficient-sum bound from polynomial bounds on counts and
  individual coefficients.
- **Caveat:** Local allowedness, contraction of the original operators, and
  approximation error are separate conditions. This predicate contains no
  coefficient-sum assumption or global density comparison.

### Message-containing approximation of the original gates

- **Declaration:**
  `QuantumCircuit.Party.EffectCircuit.IsMessageGateApproximation δ lists G`.
- **Defined in:** `QICLean/Circuit/Party/Compression/GateExpansion/MessageGateLists.lean`
  (QICLean dependency).
- **Meaning:** Each original private map and each prescribed original gate is
  a contraction. At a nonprivate gate occurrence the participant index has
  cardinality different from one, every listed message monomial is allowed,
  and the literal sum of the listed terms differs from that original gate
  by at most $\delta$ in operator norm. The conditions are imposed separately
  at each occurrence of the same chronology.
- **Source:** Polynomial-PEPS Theorem 5.2, `04-compression.tex:32–43,137–149,590–600`,
  revision `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
- **Sanctioned bridges:** `QuantumCircuit.Party.EffectCircuit.IsMessageGateApproximation.mono` enlarges the local
  error budget. `isGateApproximation_expandMessageGateLists` exactly expands
  the messages and retains the comparison with the prescribed original
  operators, under the occurrence-preserving gate assignment.
- **Caveat:** The predicate states local errors. It assumes no whole-circuit
  norm estimate or comparison between physical densities. A zero budget
  expresses exact local equality.

### Counts and dimensions before expanding messages

- **Declaration:**
  `QuantumCircuit.Party.EffectCircuit.IsMessageResourceBounded r m K D C lists`.
- **Defined in:** `QICLean/Circuit/Party/Compression/GateExpansion/MessageGateLists.lean`
  (QICLean dependency).
- **Meaning:** Each original nonprivate gate list has at most $K$ monomials.
  Each term has at most $r$ pair effects, a scalar coefficient of norm at
  most $C$, and at most $m$ message occurrences, each transferring an actual
  register of dimension at most $D$. Repeated occurrences are counted
  separately; empty lists and zero-dimensional messages are permitted.
- **Source:** Polynomial-PEPS Theorem 5.2, `04-compression.tex:32–43,137–149,199–208`,
  revision `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
- **Sanctioned bridges:** With $D\ge1$, `monomialCount_expandMessageGateLists_le`
  bounds the expanded count by $\lceil K D^m\rceil$.
  With D ≥ 1, C ≥ 0, and `IsMessageGateApproximation` supplying allowedness,
  `isTermwiseBounded_expandMessageGateLists` bounds each expanded coefficient
  by K C D^m and retains the original pair-effect bound.
  `QuantumCircuit.Party.EffectCircuit.IsMessageResourceBounded.mono_dimension` enlarges the dimension bound on
  the same original message lists.
  `QuantumCircuit.Party.EffectCircuit.IsTermwiseBounded.mono_coefficient` enlarges the coefficient majorant of
  a termwise bound on the same circuit, preserving its pair-effect bound.
- **Caveat:** This predicate does not impose allowedness or contraction; these
  belong to `IsMessageGateApproximation`. It bounds individual coefficients,
  rather than assuming a bound on their sum. It has no private-memory or
  source-Schmidt-rank dimension bound.

## A single tensor from a finite open patch

[Periodic patches](new-results/periodic-patch.md) gives a
finite-to-periodic construction for the local question in
arXiv:1903.09439, Section 2.2.

- `TNLean.PEPS.Approximation.Periodic.Next` allows one clock step
  or a reset after a permitted length. `TNLean.PEPS.Approximation.Periodic.Legal`
  matches the phases on the four edges. `TNLean.PEPS.Approximation.Periodic.ValidAt`
  imposes this at a site. `TNLean.PEPS.Approximation.Periodic.Grid.realize`
  recovers two cyclic clocks from validity everywhere.
  `TNLean.PEPS.Approximation.Periodic.Grid.Separated` asks for a physical
  marker discrepancy off the test. `TNLean.PEPS.Approximation.Periodic.Grid.separated`
  obtains it for distinct grids on sufficiently large tori.
- `TNLean.PEPS.Approximation.Periodic.OpenBonds.Ends` pins
  absent outgoing edges. `TNLean.PEPS.Approximation.Periodic.OpenBonds.Allowed`
  also enforces the actual virtual ranges. `TNLean.PEPS.Approximation.Periodic.OpenBonds.value`
  recovers the original open coefficients with padding.
  `TNLean.PEPS.Approximation.Periodic.Test.Fits` fixes the ket and bra
  letters at tested sites and identifies them elsewhere.
  `TNLean.PEPS.Approximation.Periodic.Test.Match` tests the record letters
  when a label is absent from the patch. `TNLean.PEPS.Approximation.Periodic.Test.one_patch`
  evaluates a test supported inside one patch.
- `TNLean.PEPS.Approximation.Periodic.HasLocalLimit` requires
  convergence to a single labelled marginal along every choice of
  positions. `TNLean.PEPS.Approximation.Periodic.Entry.Realizes` also
  requires the repeated tensor to be eventually nonzero.
  `TNLean.PEPS.Approximation.Periodic.Entry.Approximates` asks instead
  for eventual nonvanishing and a common limit of the full trace-norm
  errors at most the prescribed tolerance. It does not require
  convergence of the target itself.
  `TNLean.PEPS.Approximation.Periodic.synthesize` gives a tensor realizing
  the patch construction's limit. `TNLean.PEPS.Approximation.Periodic.synthesize_approximation`
  uses a target limit to bound the error by the interior mean error
  plus a boundary term.

## Nested regional cylinders

### `ManyBody.dependentRegionCylinder`

- **Declaration:** `dependentRegionCylinder R S`.
- **Defined in:** `QICLean/ManyBody/Sites/Cylinder/Cylinder.lean`.
- **Meaning:** the global vectors all of whose complementary coordinate slices
  lie in the inside subspace `S`; in tensor notation, `S ⊗ H_(V\R)`.
- **Source:** the September 24, 2026 polynomial-PEPS manuscript,
  [`03-patches.tex`, lines 563–603](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/03-patches.tex#L563-L603).
- **Sanctioned identifications:** `range_place` identifies
  the range of an identity extension with a cylinder;
  `coordinateRangeProjector_dependentRegionCylinder` identifies the orthogonal
  projector. The `sup`, `iSup`, `subregion`, and `map` theorems give finite-sum,
  containing-region, and image identities in the existing physical coordinates.
- **Caveat:** inside rank means `dim S`, not the global dimension of the
  cylinder. No cancellation of a possibly zero-dimensional outside factor
  is used. The empty region still has inside Hilbert space `ℂ`.

### `ManyBody.nestedCylinderInnovation`

- **Declaration:** `nestedCylinderInnovation R hR S j`, where `hR` states
  that the finite family of regions is monotone.
- **Defined in:** `QICLean/ManyBody/Sites/Cylinder/NestedCylinder.lean`.
- **Meaning:** the inside image `(I − P_(Wⱼ)) Sⱼ`, where
  `nestedCylinderEarlierInside` constructs `Wⱼ` by lifting the original earlier
  inside projectors into the current region and taking the sum of their ranges.
- **Source:** the variable-radius orthogonalization at the manuscript passage
  linked above.
- **Sanctioned consequences:** `nestedCylinderInnovation_prefix_span` and
  `nestedCylinderInnovation_span` identify all prefix and total spans;
  `nestedCylinderInnovation_pairwise_orthogonal` proves orthogonality in the
  actual global Hilbert space; `nestedCylinderInnovation_projector_sum` gives
  the sum of the lifted inside projectors. The individual and summed
  `finrank` bounds compare inside dimensions directly, in natural and integer
  form. `nestedCylinder_projector_supported` gives support on any containing
  region, and that support result does not require nesting.
- **Caveat:** the image need not equal `Sⱼ ∩ Wⱼ⊥`; the sandwich
  `(I − P_(Wⱼ)) P_(Sⱼ) (I − P_(Wⱼ))` need not be a projector. Neither
  commutation of the original projectors nor a spectral rank estimate is
  assumed. This is the orthogonalization step, not the approximation-error
  or full adaptive-patch theorem. See
  [the construction and scope note](formalization/peps-nested-cylinder-orthogonalization.md).

## Two-family regional entropy

- `ManyBody.regionEntropy` (QICLean): canonical von Neumann entropy of the actual
  regional reduced pure-state matrix, for arbitrary finite dependent local bases.
- `ManyBody.regionEntropy_le_remainder_add_half_sum` (QICLean): exact normalized
  pure-state two-family cancellation, with coefficient `1/2` and the entire
  exterior-plus-earlier-same-family mutual-information assumptions.
- `ManyBody.OrderedTwoFamilyPartition.entropy_le_residual_add_half_sum`: the finite-domain
  specialization using the existing `OrderedTwoFamilyPartition` and regional
  entropy. It assumes no Hamiltonian, gap, geometry, nonempty family, or separate
  nonnegative error bound. Source: OpenAI (September 24, 2026), area-law Lemma 11.1.
- `ManyBody.conditionalMutualInformation` (QICLean): the physical regional
  entropy combination. Generic difference, finite-chain and pure-duality
  identities are available; canonical tripartite identification, exceptional-site
  dimension bounds and the full PEPS conditional-cell theorem remain separate.

## Partial template row entropy

- `ManyBody.template_partial_row_entropy_le` states the
  absolute entropy cost at most `n * log q` for any subset of one template
  depth row, the partial-row step of area-law Lemma 9.4.

## Safe dyadic template rectangles

- `ManyBody.latticeDyadicRect` interprets an existing
  lattice dyadic cell as the native `IntRect`, with the same sites and size `2^k`.
- `ManyBody.Template.IsSeparated.isSafe_of_subset_ambientDilation`
  derives native rectangle safety from actual template separation, containment
  in `T_j`, `j ≤ s₀`, and rectangle size at most `s₀`, for `D₀ ≥ 1`.
- `ManyBody.Template.IsSeparated.isSafe_cappedDyadicPartition_core`
  and `isSafe_cappedDyadicPartition_shell` derive those containment and size
  premises from the selected cells themselves when `2^K ≤ s₀`. These are the
  clearance step of Lemma 9.4, not its conditional entropy conclusion.
## Weighted template shell coverings

- `ManyBody.Template.card_shell_le` bounds the actual
  ambient shell by `n*j` for `Ctpl ≥ 24` and `j ≤ s₀`.
- `ManyBody.Template.card_cappedDyadicPartition_shell_at_cap_le`
  bounds total cap-side length by `2*n` when `j ≤ L ≤ s₀` and `L < 2^(K+1)`.
- `ManyBody.Template.sum_rpow_cappedDyadicPartition_shell_le`
  states the weighted shell-covering bound with constant `2 + 14/(2^e - 1)`
  for `e > 0` and `2^K ≤ L < 2^(K+1)`. This is the geometric summation step
  of Lemma 9.4, not safe clearance or a regional entropy theorem.

## Conditional entropy of template regions

- `biUnion_rectRegion_cappedDyadicPartition` and
  `pairwiseDisjoint_rectRegion_cappedDyadicPartition` identify the actual
  disjoint physical rectangle cover, including missing sites and disconnected domains.
- `ManyBody.Template.regionEntropy_core_le_of_safe_box`,
  `ManyBody.Template.regionEntropy_shell_le_of_safe_box`, and
  `ManyBody.Template.regionEntropy_prefix_le_of_safe_box` compose actual regional
  subadditivity, derived safety, and the weighted covering estimates. A partial
  final row costs at most `n * log q`.
- `exists_template_entropy_bounds_of_arbitrary_safe_box` assumes the safe-box
  estimate for every exponent in `(0,1)` and every safe native rectangle. It
  chooses the corresponding constant before the template and scales. This is
  the conditional entropy component of Lemma 9.4, not a derivation of the
  arbitrary-exponent input or a completion marker for the full source lemma.
- `ManyBody.template_entropy_bounds_of_real_safe_box`
  (`TemplateBoxEntropyReal.lean`) assumes the box estimate at one exponent
  `e > 0` and for one real clearance `D₀ ≥ 1`, for every integer rectangle
  `Q` with `dist_∞(Q, Z) > D₀ size(Q)`. It proves the core, shell and prefix
  bounds for every template with `C_tpl ≥ 24` and `dist_∞(T, Z) > 4 D₀ s₀`,
  with coefficients depending only on `C`, `e` and, for the partial row, `q`.
  It matches the hypotheses of the three conditional estimates of Lemma 9.4
  more closely than the natural-clearance family above, which it does not
  replace. It is likewise conditional on the box estimate and is not a
  completion marker for the full source lemma.

## Binary-entropy cost of the rounded bootstrap bands

- **Declaration:** `TNLean.PEPS.AreaLaw.Scan.bootstrap_binEntropy_cost_bound_of_scaleFactsThreshold_le`.
- **Defined in:** `TNLean/PEPS/AreaLaw/CollarEntropy/BoxExponent/BootstrapComparisonBudget.lean`.
- **Meaning:** one threshold, chosen for a fixed scanner exponent tuple before
  the auxiliary fraction and all physical data, gives positive rounded band
  count `K = ⌊L/(8m)⌋`, positive metric weight `a = 4/K`, and
  `Real.binEntropy τ / a ≤ (Real.log 2 / 4) n` for every real `τ`. The
  coefficient is absolute.
- **Source:** OpenAI's September 24, 2026 area-law manuscript,
  [the collar scales, `08-scanner.tex`, lines 32–41](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/build/sections/08-scanner.tex#L32-L41).
- **Scope:** the numerical binary-entropy cost in the proof of Proposition
  9.5; not the physical norm comparison or the exponent-improvement
  implication.

### Nested closed-square patches

The [nested-square patch geometry](formalization/peps-nested-patch-geometry.md)
records the geometric part of the polynomial-PEPS patch construction. For the
existing finite induced lattice domain, `ManyBody.closedSquareSample Λ c r`
samples the closed coordinate square at any real centre and clips it to `Λ`.
`ManyBody.nestedPatch Λ c u j` uses radius `u + 2j`, with
`ManyBody.nestedPatchCount u = floor(u / 2) + 1` for nonnegative `u`.
These patches use `ManyBody.planeDomainGraph` and the unordered `ManyBody.edgeBoundary`;
they are not graph-distance balls. The crossing-edge and two-site-support
results are geometric statements, not an energy estimate or a proof of the
source's Proposition 4.1.

### Common-label initial vectors in physical coordinates

| Declaration | Mathematical content | Source and scope |
|---|---|---|
| `ManyBody.exists_global_schmidtBellPrevector` | An actual positive-mass spectral restriction chooses one label sequence; the initial vector built from the original exact eigenvector has nonzero norm at most one, exact mean energy, simultaneous copy symmetry and both literal auxiliary projection equations. The same labels have polynomial selected-vector mass and the auxiliary entropy asymptotic. | Area-law `comparator:prevector` and `comparator:high-label`, lines 130–147 and 240–281. Identification of the transported auxiliary operators with singleton site-label projectors is separate. |

## Weighted rectangle-shell covering

- **Declarations:** the finite summation theorem
  Geometry.sum_weighted_dyadic_rpow_le, the grouping identity
  Geometry.sum_cappedDyadicPartition_by_scale, and
  IntRect.sum_rpow_cappedDyadicPartition_shell_le, all in
  TNLean.PEPS.AreaLaw.
- **Meaning:** for j ≤ L ≤ size(Q), 2^K ≤ L < 2^(K+1), and e > 0,
  the actual capped partition of Q.dilate(j) minus Q has
  sum of side lengths to the power 1+e at most
  (24 + 64/(2^e−1)) * size(Q) * L^e. Its scale counts are derived
  from the rectangle-shell counting estimates.
- **Source:** OpenAI (September 24, 2026), the covering argument in
  Proposition 9.5, 08-scanner.tex, lines 717–729, at the immutable
  revision adc7f1241b42e322a6451854ab7e4b4c146bf78a.
- **Scope:** arbitrary aspect ratio and negative coordinates, including
  cap zero and an empty shell. The grouping identity permits every
  real-valued weight without a sign condition. The weighted sum permits
  signed weights and an arbitrary cap budget; its lower-scale budget
  is nonnegative.
- **Caveat:** this is the geometric covering estimate. The safety of the
  selected squares, their physical entropy estimate, and the one-step
  improvement of the safe-box exponent are separate results.

## Safe rectangle-shell entropy

- **Declarations:** Geometry.latticeDyadicRect and its three rectangle identities;
  Geometry.biUnion_rectRegion_cappedDyadicPartition,
  Geometry.pairwiseDisjoint_rectRegion_cappedDyadicPartition,
  Geometry.regionEntropy_filter_le_sum_rectRegion,
  Geometry.regionEntropy_filter_le_weighted_cover_of_forall,
  Geometry.regionEntropy_filter_le_weighted_cover,
  IsSafe.isSafe_cappedDyadicPartition_shell, and
  IntRect.regionEntropy_shell_le_of_safe_box, all in
  TNLean.PEPS.AreaLaw.
- **Meaning:** the actual capped dyadic partition of Q.dilate(j) minus Q
  consists of safe integer squares when j ≤ L, 2^K ≤ L and
  D₀ * L + L ≤ D₀ * size(Q). If the original unit vector satisfies the
  pointwise safe-rectangle estimate C * size(R)^(1+e), then its entropy on
  A intersect this shell is at most
  C * (24 + 64/(2^e - 1)) * size(Q) * L^e, assuming also e > 0,
  C ≥ 0, L ≤ size(Q) and L < 2^(K+1).
- **Source:** OpenAI, *A two-dimensional area law from a global spectral gap*,
  Lemma 9.4, lines 641–667, and the proof of Proposition 9.5,
  08-scanner.tex, lines 717–729, at
  openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a.
- **Scope:** the rectangle identities and physical partition allow negative
  coordinates, holes and disconnected domains. The weighted entropy-cover
  lemma itself permits arbitrary real C and e. The final shell theorem
  assumes the pointwise safe-box estimate and derives the selected squares'
  safety and covering; it does not prove the physical exponent improvement.

## Fixed-scale replica limit in the entropy bootstrap

- **Declarations:** `TNLean.PEPS.AreaLaw.Scan.entropy_le_of_replica_comparisons`
  and `TNLean.PEPS.AreaLaw.Scan.bootstrap_comparison_loss_of_threshold_le`.
- **Defined in:** `TNLean/PEPS/AreaLaw/CollarEntropy/BoxExponent/BootstrapReplicaAbsorption.lean`.
- **Meaning:** two eventual rough scalar comparisons share one nonnegative
  entropy independent of the replica count. Three vanishing remainders can be
  removed at the fixed physical scale, then the coefficient margin gives the
  bound by the sum of the two additive budgets. The comparison value and defect
  sequence need not converge.
- **Scale threshold:** the fixed bootstrap error exponent gives one threshold
  with `0 < τ < 1/2` and coefficient loss at most one for
  `τ = n^(-nu(e₀)/4)` and `E = Cₑ*n^(-nu(e₀)/2)`.
- **Source:** the fixed-scale limit and coefficient absorption in
  [the proof of Proposition 9.5, lines 744–769](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/build/sections/08-scanner.tex#L744-L769).
- **Scope:** a conditional scalar implication and a numerical threshold.
  Actual norm comparisons, their common physical vector, and substitutions of
  typical entropy and auxiliary dimension remain separate proof obligations.
  Those substitutions must already occur in the additive budgets; no uniform
  replica convergence rate over physical scales is supplied or needed.

## Hastings' high-temperature cluster expansion

The cluster expansion of Hastings, *Solving gapped Hamiltonians locally*
(arXiv:cond-mat/0508554v3, `References/cond-mat_0508554/proj3new.tex`, Section IV), is
formalized in QICLean's `Analysis/ClusterExpansion` and `ManyBody/Hamiltonian/ClusterExpansion`. The terms `h k` of `H = ∑_k h_k` are indexed by
a finite type `κ`, and a graph `G` on `κ` says which terms overlap. For terms acting on sets of
sites `acts k`, it is `overlapGraph acts` (adjacent when the supports meet). The truncation,
the bounds take a predicate `large` on sets of terms. The product form is defined on an
arbitrary finite set of sites with a locality relation `near`; the metric case is
`near i j ↔ dist i j ≤ l_proj`. Its largeness predicate then agrees with the diameter
predicate used in the analytic estimates. No planar embedding is assumed.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `ManyBody.IsLocalCoefficient near i f` | `f` depends only on the indices at sites `j` satisfying `near i j` | Lines 1037–1039. For a metric lattice of range `l`, use `dist i j ≤ l`; walk locality on a finite graph is another instance. Enlargement of the coefficient neighborhoods is `ManyBody.IsLocalCoefficient.mono`. |
| `ManyBody.HasProductForm d near ρ` | `ρ = ∑_α (∏_i F_i(α)) ⊗_j ρ_j(α_j)` with each `F_i` local for `near i` | Eq. `mpf`, lines 1024–1039, on arbitrary finite sites. The finite index type and the physical dimension `d j` may vary with the site; a common dimension `q` is `fun _ ↦ q`. Products and powers preserve the neighborhoods. `exists_productForm_lie_card_index_eq` gives, for sweeps with one factor per centre, an index set at `j` with exactly `(d_j²)^(n c_j)` values, where `n c_j` factors act at `j`. The Trotter product is QICLean's `ProductFormula.lie` at `z = -β`. `exists_productForm_truncatedExp_card_index` gives at most `q²(1+2^M_i)` values, where `M_i` counts interaction centres within `l+R` of site `i`; powers raise this bound to the number of factors. Polynomial ball growth yields the source's exponential dimensional bounds, and `IntegerLatticeBallCount` derives this growth for distinct centres in the coordinate maximum metric on the integer lattice. |
| `ClusterExpansion.IsCluster G A C` | `C ⊆ A` is connected in `G` and no other term of `A` is adjacent to it: a connected component of `A`, a cluster of the words with letter set `A` | Lines 1096–1102 (active bonds and clusters). The boundary is the set of overlap neighbours, not the source's `B(C)` (lines 1131–1134); see <https://sirui-lu.com/QICLean/paper-gaps/hastings05_cluster_boundary.pdf>. `exists_isCluster_mem`, `biUnion_clusters` and `pairwise_clusters` show the clusters of `A` partition it and are pairwise non-adjacent. |
| `ClusterExpansion.IsAdmissible G U` | The union of a family `U` of sets of terms avoids the union of their boundaries, so all members can be clusters of one set | Lines 1197–1225 (inclusion and exclusion). For connected members, `pairwiseDisjoint_of_admissible` gives disjointness; the admissible families index `truncatedExp_eq_sum`. |
| `ClusterExpansion.NoLargeCluster G large A` | No cluster of `A` satisfies `large` | Lines 1103–1107 (the terms kept in `ρ(β, l_proj)`); it defines `truncatedExp`. `noLargeCluster_iff_filter` shows that terms acting on no site do not affect it. |
| `ClusterExpansion.IsLargeDiam acts l_proj C` | The supports of the terms of `C`, in a pseudometric space of sites, contain two sites at distance greater than `l_proj` | Lines 1103–1107; used for eq. `perc2` in source terms (`norm_trace_mul_exp_sub_truncatedExp_le_isLargeDiam`). A connected large set has at least `⌊l_proj/(2R)⌋ + 1` terms (`card_ge_of_isLargeDiam`; <https://sirui-lu.com/QICLean/paper-gaps/hastings05_percolation_cluster_size.pdf>). |
| `ManyBody.ClusterExpansion.IsLargeSupport near acts C` | The supports of the terms of `C` contain two sites `i,j` for which `near i j` fails | Lines 1103–1107. The product form `hasProductForm_truncatedExp` holds for every reflexive locality relation. For `near i j ↔ dist i j ≤ l`, the predicate is equivalent to `IsLargeDiam acts l`; `hasProductForm_truncatedExp_of_dist_le` states the metric result with the same truncation as the analytic estimates. The actual cluster index ranges are bounded locally in QICLean's `ManyBody/Hamiltonian/ClusterExpansion/IndexCount`; the dimensional interpretation requires polynomial volume growth, as recorded in <https://sirui-lu.com/QICLean/paper-gaps/hastings05_planar_domain_scope.pdf>. |
| `ManyBody.ClusterExpansion.IsValidCluster acts near C` | Every term of `C` acts on some site, `C` is connected in the overlap graph, and `C` is not `IsLargeSupport near acts` | Internal to the product-form construction (lines 1259–1272); the clusters that a site index may record. The members of a family of valid clusters with disjoint supports are the clusters of its union (`isCluster_of_mem_validFamilies`), and `sum_clusterOp_apply` identifies the sets of terms acting on sites with no large cluster with such families. |
| `ManyBody.ClusterExpansion.IsClusterAssignment acts near c` | Every cluster recorded at a site is valid, contains the site in its supports, and is recorded at every site of its supports | Internal to the product-form construction (lines 1259–1272); the index functions with nonzero coefficient product. `recordedClusters` and `clusterAssignment` identify consistent assignments with families of valid clusters with disjoint supports. |

## Hard-core sector certificate for the tree example

The reusable ingredients, now QICLean's `QICLean/ManyBody/Hamiltonian/HardCore/` in the
namespace `ManyBody.HardCore`, concern the tree example recorded in
<https://sirui-lu.com/QICLean/paper-gaps/hastings05_tree_basis_counterexample.pdf>.

| Declaration | Mathematical meaning | Scope |
|---|---|---|
| `quadraticLift s A` | The positive linear lifting `∑ᵤᵥ Aᵤᵥ sᵤ* sᵥ` | Positivity and the rectangular Gram identity hold for any finite operator family. No bosonic commutation relations are assumed. |
| `lowering v`, `numberOperator` | The actual qubit matrix `\|0⟩⟨1\|` at site `v`, and the sum `∑ᵥ sᵥ* sᵥ` | The number operator is proved equal to the diagonal count of occupied qubits on `ι → Fin 2`. Each lowering is a contraction. |
| `IsParticleSector m φ` | `numberOperator φ = m φ` on the actual physical configuration space | The sum of squared lowering norms is derived as `m‖φ‖²`; this identity is a consequence of the number eigenspace. |
| `hardCore_sector_energy_ge` | The lifted energy is at least `(735/2048)‖φ‖²` on every particle sector with `m≥2` | Assumes a normalized collective mode with tail mass at most `1/64` and the coefficient-matrix lower bound `(49/64)(I−conj(w)wᵀ)`. It derives the multi-particle energy estimate without assuming a many-body gap. |

The specific tree incidence estimate and the complete vacuum-plus-mode ground-space
classification remain mathematical arguments in the note, rather than conclusions of these
Lean modules.

## Hastings' periodic one-dimensional hierarchy

The one-dimensional construction in Hastings, *Solving gapped Hamiltonians locally*
(arXiv:cond-mat/0508554v3, lines 609–743), acts on the original physical cycle
`Fin M`. QICLean's `ManyBody/Sites/Lattice/RingBlocks.lean` places the remainder of
the division by `2ℓ` in the last block; `RoundedPeriodicCoarsening.lean` derives the pair estimates;
`RoundedPeriodicApproximation.lean` chooses the integer radius and constructs the
retained space. No divisibility condition on `M` is imposed.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `roundedPeriodicBlockCount M ℓ` | `max 1 (M/(2ℓ))`, the number of coarse blocks | Lines 609–628, with the rounding made explicit. Blocks have width `2ℓ`, except that the last contains the remainder; short chains form one block. The original Hilbert space is unchanged. |
| `roundedPeriodicEdge hN i`, `roundedPeriodicOperator ℓ a j` | Assign a physical centre to an adjacent coarse pair and sum the assigned local terms | Cyclic radius-`ℓ` locality implies the actual pair support, including the periodic closing edge. Each edge receives at most `4ℓ` terms, so local norm `J` gives centred norm `8ℓJ`, and local residual `ε` gives pair residual `4ℓε`, independently of physical chain length. |
| `roundedPeriodicProjection ℓ a ψ J r` | The corrected periodic hierarchy constructed from those actual pair operators | The window bound is `K=8ℓJ`. For `r=ηℓ`, it equals `J_eff r` with `J_eff=8J/η`; this is derived from local norms rather than supplied as a pair-operator hypothesis. |
| `roundedPeriodicProjectionRadius M J η Δ` | The ceiling of `(512/η)(clog₂ M+2)²(1+max(0,log((8J/η)/Δ)))` | Positive for `η>0`. Its physical range is explicitly quadratic in `log M`, and it satisfies the hierarchy length inequality for the block count determined by this same radius. |
| `exists_unit_mem_roundedPeriodicProjection_of_chosen_radius` | A unit vector close to the reference ground state and retained at every node of the tree | Assumes the source's local residual estimate (low), local Hermiticity, support and norm bounds. The distance is at most `2(3^(h+1)−1) exp(−ηℓ/8)`. No separate length or centred pair-norm inequality is assumed. |
| `card_le_two_mul_re_trace_of_roundedPeriodicProjection_of_chosen_radius` | Every finite orthonormal family in the final retained space has at most twice the physical ground-space dimension | Uses the original Hamiltonian's gap and the preceding Gaussian-localization estimate. The comparison is between each full Gaussian-filtered term and its truncated approximation; the full filtered terms sum exactly to the original Hamiltonian. It assumes no gap for the truncated sum and no small difference from the unfiltered local interaction. |

The additional closing window and corrected deficiency are recorded in
`docs/paper-gaps/hastings05_hierarchical_energy.tex` and
`hastings05_hierarchical_projection.tex`. Every vector kept by that window remains
in every lower retained space. This is the source's hierarchical tree
representation; no bound on the dimensions of the intermediate spaces or on a
conventional matrix product bond dimension is asserted. The regular-block
construction in `PeriodicCoarsening.lean` and `PeriodicChainApproximation.lean`
has the sharper constants `4ℓJ` and `J_eff=4J/η`.

The source-facing construction in `PeriodicPhysicalHierarchy.lean` starts from
the original interactions. QICLean's `ManyBody.cyclicMetricSpace M` is the actual cyclic
metric; `ManyBody.card_metricRangeBall_cyclicMetricSpace_le` proves the uniform ball bound
`2⌈R⌉+1`. `periodicPhysicalTruncatedTerm c₁ R Δ ℓ g i` is the normalized Gaussian
filter with `q=c₁ℓΔ` under the terms centred within `ℓ−R` of `i`.
`exists_periodicPhysicalTruncatedTerm_localization` derives its support,
Hermiticity, norm and full-filter error bounds, including the exact zero-range
case. The radius `physicalPeriodicProjectionRadius` is the maximum of `⌈R⌉`
and the chosen quadratic logarithm, with coefficient `J_b=max(J,JC)`.
`exists_periodicPhysicalHierarchy` then proves unit-vector existence, nearness,
retention at every node and the original-gap count. Its local ground-vector
premise is source (low); it assumes no separate localization, centred pair-norm,
length, total-error or approximating-gap estimate.

## Hastings' coordinate-slice hierarchy

The coordinate-slice option of Hastings, *Solving gapped Hamiltonians locally*
(arXiv:cond-mat/0508554v3, lines 609–730 and 745–756), is constructed in
`TNLean/MPS/AreaLaw/LocalSolution/CoordinateSliceHierarchy.lean` and
`CoordinateSliceApproximation.lean`.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `edgePartition f a j` | Sum of the physical terms `a i` assigned to coarse edge `j` by `f` | Lines 628–639. The total sum is preserved; local residuals and norms give bounds for the actual coarse operators. |
| `coordinateSliceOperator z ℓ hN a j` | Coarse operator assigned to edge `j`, for slices of width `2ℓ` in coordinate `z` | Lines 609–628 and 745–756. Coordinate locality derives its support on adjacent slices. Metric-ball locality implies this condition under a coordinate map that does not increase distances; the implication is proved for maximum-metric balls in full coordinate boxes. |
| `coordinateSliceProjection z ℓ hN a ψ J r` | Corrected periodic hierarchy determined by the actual coarse operators, with depth `max 2 (Nat.clog 2 N)` and coupling bound `2 N_phys J` | Lines 705–743. The explicit logarithmic length gives a retained unit vector within `2(3^(h+1)-1) exp(-r/8)` of the reference state, assuming the source's local residual estimate. The physical Hamiltonian's gap and its approximation by the finite physical sum give the retained-family count. |
| `IsRetainedHierarchy P h k φ` | `φ` belongs to every retained block space below block `k` at level `h` | Lines 668–704 and Figure 1(b). Every state retained by the corrected closing window satisfies this predicate. |
| `HasPeriodicHierarchyTTN ℓ a ψ Jb r B` | Quantitative isometric binary-tree TTN realization of `roundedPeriodicProjection ℓ a ψ Jb r` with isometric merge tensors, internal bond dimensions `D_{m,k} = dim V_{m,k} ≤ d^{|B_{m,k}|}`, isometric root cap of range `ran(P_close)`, capped root bond dimension `D_root = dim ran(P_close) ≤ B`, and unit vector `φ` retained across the tree within `2(3^(h+1)-1) exp(-r/8)` of `ψ` | Lines 596–743 (`DegeneratePhysicalHierarchyTTN.lean`). Sanctioned bridges: `exists_periodicPhysicalHierarchy_isometricTTN` gives `B = 2 n` for an `n`-dimensional gapped ground space assuming Hastings' local residual premise `(low)`; `exists_periodicPhysicalHierarchy_of_isGapped_isometricTTN` derives `(low)` unconditionally for a unique ground state (`n = 1`, `B = 2`). Uses the corrected deficiency recurrence and extra closing-link window (`docs/paper-gaps/hastings05_hierarchical_projection.tex`, `docs/paper-gaps/hastings05_hierarchical_energy.tex`), corrected Gaussian variance normalization (`https://sirui-lu.com/QICLean/paper-gaps/hastings05_truncated_dynamics.pdf`), and summed off-diagonal basis control for `n > 1` (`https://sirui-lu.com/QICLean/paper-gaps/hastings05_two_dim_ground_basis.pdf`). |

For full rectangular boxes in arbitrary dimension, `CoordinateSliceBox.lean` derives the
coverage and coarse-count assumptions. The sufficient dimensionless projection length
is at most `512(clog₂ N_phys+2)^3(1+max(0,log(2J/Δ)))`. The coordinate scope and the
corrected recurrence and closing window are recorded in
`docs/paper-gaps/hastings05_coordinate_slices.tex`.

## Viable sets of Landau, Vazirani and Vidick

The viable sets of Landau, Vazirani and Vidick, *A polynomial-time algorithm for the ground state
of 1D gapped local Hamiltonians* (arXiv:1307.5143v1, `References/1307.5143/algo53.tex`), are
formalized in `TNLean/MPS/AreaLaw/ViableSet/`. Vectors live on the chain `Fin L → Fin q`, and a
vector on the first `i` sites is a function of the left-block configurations of the cut after
`i` sites. `leftSupportSubmodule S` is `Span(S) ⊗ H_R`, the vectors whose columns across that
cut lie in `Span(S)`, that is, whose reduced density on the first `i` sites is supported on
`Span(S)`.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `TNLean.MPS.AreaLaw.IsViable Γ δ S` | Some unit vector `φ ∈ Span(S) ⊗ H_R` has `‖⟨φ, Γ⟩‖ ≥ 1 - δ` | Definition `def:viable`, lines 240–242, with the overlap itself (not its square) bounded below. For `δ < 1`, `isViable_iff_le_norm_starProjection` makes it `‖P_{Span(S) ⊗ H_R} Γ‖ ≥ 1 - δ`; at `δ = 1` with `Span(S) = 0` this fails. For a unit `Γ`, `TNLean.MPS.AreaLaw.IsViable.forall_mem_span_singleton` (all `δ ≤ 1`) and `isViable_iff_forall_mem_span_singleton` (`δ < 1`) identify it with the vector form of QICLean's `Submodule.IsCloseTo (1 - (1 - δ)²)` for `span {Γ}`, the squared-overlap closeness of arXiv:1602.08828v2 (Definitions `d:vs`, `d:close`); the parameter changes from `δ` to `1 - (1 - δ)²`. |
| `TNLean.MPS.AreaLaw.IsLeftOpenMPS b v` | The vector `v` on the first `k` sites, read on `Fin k → Fin q`, is an open-boundary matrix product state of bond dimension at most `max 1 b` | Line 243. Bond dimension `0` is read as `1`, a local fix recorded in `docs/paper-gaps/lvv13_bond_dimension_zero.tex`; it makes `TNLean.MPS.AreaLaw.IsLeftOpenMPS.extendSite` hold with no hypothesis `0 < b`. |
| `TNLean.MPS.AreaLaw.IsViableMPS Γ s b δ S` | `S` has at most `s` members, each `IsLeftOpenMPS b`, and is `IsViable Γ δ` | Definition `def:viable`, lines 240–244. Claim `c:ext` (lines 379–400) is `TNLean.MPS.AreaLaw.IsViableMPS.extend`: appending one site in every basis state gives an `(i, q s, b, δ)`-viable set with the same witness. |

## The physical AKLV filter sequence

The following predicates record the actual polynomial and normalized-vector
relations in AKLV, arXiv:1301.1162v1. They are derived from the original
nearest-neighbour interactions by the construction theorems; they are not
additional hypotheses of the final entropy or MPS approximation theorems.

| Declaration | Mathematical meaning | Source and qualification |
|---|---|---|
| `IsAKLVSequenceInitialization` | The initial vector is the phase-aligned normalized polynomial image of a product vector for the clipped ground state. | Lines 1016–1024. The product overlap is with that clipped ground state. |
| `IsAKLVSequenceStep` | One subsequent vector is the normalized Chebyshev image of the preceding vector for the next clipped Hamiltonian, retaining its ground state, gap and phase. | Lemma `l:5`, lines 1025–1052. |
| `IsAKLVAccuracyFilteredOutput` | A vector is the actual filtered image of the initialized vector in an enlarged window at the same physical cut. | Lines 1503–1517. When the window does not fit, the final theorem uses the exact ground vector and the finite-dimensional rank bound instead. |

The construction uses an actual first excitation gap. The final entropy
estimate retains its inverse-gap logarithms. Regional support and normalization
corrections are documented in `docs/paper-gaps/aklv13_two_block_robustness.tex`.

## Unique commuting ground states on tori

[Commuting square tori, Sections 1–4](new-results/commuting-torus-grounds.md)
explains how exact local stabilization uses a common eigenvalue of
the translated interactions.

- `TNLean.PEPS.CommutingTorus.Compatible` requires pairwise
  commuting orthogonal projections. `TNLean.PEPS.CommutingTorus.LayerOf`
  allows identities and repetitions from the given family. It does
  not ensure that a layer contains every constraint.
  `TNLean.PEPS.CommutingTorus.Joined` means each test on the
  joined system is a test on one copy, possibly moved by the seam
  permutation. `TNLean.PEPS.CommutingTorus.Joined.project_ne_zero`
  and `TNLean.PEPS.CommutingTorus.Joined.rank_le_one` compare the
  joint spaces under their respective hypotheses.
- `TNLean.PEPS.CommutingTorus.UniqueSquares` assumes one
  Hermitian interaction, commuting translates and a unique ground
  line on every sufficiently large square torus.
  `TNLean.PEPS.CommutingTorus.SimpleTori` instead requires the
  joint projection of translated tests to have rank one on **all**
  sufficiently large rectangles.
  `TNLean.PEPS.CommutingTorus.UniqueSquares.select_level`
  obtains the latter condition for the common local spectral
  projection. The chosen level need not be the lowest local level.
- `TNLean.PEPS.CommutingTorus.UniqueSquares.stable_ground_marginal`
  gives exact equality at labelled placements past the size threshold.
  `TNLean.PEPS.CommutingTorus.UniqueSquares.translate_ground`
  fixes ground vectors including their phase. These bridges use
  commutation and give no corresponding statement from a gap alone.

## Open-boundary square-lattice flux strings and endpoint immobility

Dual flux-string deformation, endpoint immobility, avoiding-detour existence,
and vacuum reduced-density identities on finite open-boundary
`(W + 1) × (H + 1)` square lattices (arXiv:1001.3807, Section 6.6: Definition
6.13, Lemma 6.14, Theorem 6.15) are formalized in
`TNLean/PEPS/Graph/DualHomotopy/SquareDualHomotopy.lean`,
`TNLean/PEPS/Graph/DualHomotopy/SquareDualHomotopyAvoidance.lean`,
`TNLean/PEPS/Injectivity/FluxString/SquareOpenFluxDeformation.lean`,
`TNLean/PEPS/Injectivity/FluxString/SquareOpenFluxDetection.lean`,
`TNLean/PEPS/Injectivity/FluxString/SquareOpenBoundaryDensity.lean`, and
`TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledFluxDetection.lean`.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `TNLean.PEPS.SquareDualHomotopy` | Homotopy equivalence of dual flux-string paths on the `W × H` interior plaquette lattice via a discrete interior vertex potential vanishing on the entire outer boundary | arXiv:1001.3807, Section 6.6 (Definition 6.13, Lemma 6.14). `TNLean.PEPS.squareDualPath_homotopy` proves unconditional completeness for any two paths with the same endpoints. |
| `TNLean.PEPS.IsSquareBulkRegion`, `TNLean.PEPS.exists_squareDualPath_avoiding_of_isSimplyConnected`, `TNLean.PEPS.connected_squareDualUncrossedGraph_compl` | Margin-2 bulk hypothesis keeping the exterior collar of `TNLean.PEPS.squareIncidentDualPlaquettes R` inside the open rectangle, simple avoiding dual-path existence from planar simple connectedness, and connectedness of the uncrossed complementary primal graph | arXiv:1001.3807, Section 6.6 (Lemma 6.14); closes the open-square avoiding-detour gap in `docs/paper-gaps/scp10_dual_flux_string_deformation.tex`. |
| `TNLean.PEPS.squareDualPath_openCoefficient_eq`, `TNLean.PEPS.squareDualPath_correlatedBoundary_eq` | Open-boundary 4-leg square-lattice PEPS contraction invariance under path deformation for any group `G`, any representation `U`, tensors invariant only on `TNLean.PEPS.squareInteriorVertices`, and any correlated joint boundary tensor | arXiv:1001.3807, Section 6.6 (Lemma 6.14); genuine open-boundary contraction with dangling perimeter legs and no torus embedding. |
| `TNLean.PEPS.IsGIsometric.torusLabelledDualFlux_endpoint_immobile`, `TNLean.PEPS.squareDualFlux_endpoint_immobile` | Endpoint immobility: distinct flux-string endpoints produce distinct 4-spin normalized reduced density matrices on plaquette neighborhoods and non-proportional physical PEPS states | arXiv:1001.3807, Section 6.6 (Lemma 6.14, Theorem 6.15); proved on both periodic tori (`w, h ≥ 2`) and open square lattices (`W, H ≥ 1`). |
| `TNLean.PEPS.squareOpenBoundaryState`, `TNLean.PEPS.squarePerimeterAverage`, `TNLean.PEPS.squareOpenBoundaryState_vacuum_ne_zero_iff` | Open-boundary regular-representation PEPS state contracted against an arbitrary perimeter boundary tensor `B`, its `G`-orbit average `Π_G B`, and exact vacuum nonvanishing equivalence `ψ₁(B) ≠ 0 ↔ Π_G B ≠ 0` | arXiv:1001.3807, Section 6.6 (Lemma 6.14, Theorem 6.15). |
| `TNLean.PEPS.squareOpenBoundary_flux_normalized_density_eq_vacuum_of_isSimplyConnected`, `TNLean.PEPS.squareOpenBoundary_flux_normalized_density_independent_of_boundary`, `TNLean.PEPS.squareFlux_normalized_density_eq_vacuum_of_isSimplyConnected` | Unconditional vacuum reduced-density equality and distant-boundary independence for arbitrary (central or noncentral) flux strings avoiding a simply connected bulk region `R` (or its envelope `E`), plus closed-graph avoiding-detour closure | arXiv:1001.3807, Section 6.6 (Lemma 6.14, Theorem 6.15); resolves `docs/paper-gaps/scp10_dual_flux_string_deformation.tex`. |
| `TNLean.PEPS.squareCentralFlux_normalized_density_eq_vacuum`, `TNLean.PEPS.squareAvoidingFlux_normalized_density_eq_vacuum`, `TNLean.PEPS.squareAnnularFlux_normalized_density_ne_vacuum` | Vacuum reduced-density equality on avoiding regions for central or deformable fluxes, and explicit open `7 × 7` annular reduced-density obstruction | arXiv:1001.3807, Section 6.6 (Lemma 6.14, Theorem 6.15); see `docs/paper-gaps/scp10_dual_flux_string_deformation.tex`. |

## Unblocked symmetry path criterion and conjugation gate paths

The path criterion `lem:equivalent-symmetry` (arXiv:1703.09188, lines
1369--1379) with blocking,
`MPOTensor.exists_strictlyEquivalentUnderSymmetry_blockOp_iff_exists_gate_path`,
is in `TNLean/MPS/MPU/Symmetry/Phases/SymmetryPathCriterion.lean`. The
refutation of its unblocked (`k = 1`) forward direction, together with the odd-rank unblocked conjugation
criterion and even-rank gate-path characterization, live in
`TNLean/MPS/MPU/Symmetry/Phases/RangeThreeDiagonalPath.lean`,
`TNLean/MPS/MPU/Symmetry/Phases/SymmetryPathCriterionCounterexample.lean`,
`TNLean/MPS/MPU/Symmetry/Phases/ConjugationDeterminantInvariant.lean`,
`TNLean/MPS/MPU/Symmetry/Phases/ConjugationCaseEquivalence.lean`, and
`TNLean/MPS/MPU/Symmetry/Phases/ConjugationGatePathDeterminant.lean`.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `MPOTensor.rangeThreeDiagonalPath`, `MPOTensor.rangeThreePathSymmetry` | Continuous bond-eight diagonal range-three MPU path joining `parityIdentityTensor` (`I`) to `pauliZTensor` (`Z`), and a continuous unitary-preserving symmetry at all `N > 0` whose nonzero fixed points are exactly the path image | Counterexample construction for arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1379. |
| `MPOTensor.exists_counterexample_unblocked_symmetry_path_criterion` | `I` and `Z` (and their two-site blocks) are strictly equivalent under `MPOTensor.rangeThreePathSymmetry`, yet no continuous unblocked (`k = 1`) symmetric standard-form gate path exists for any ranks `ℓ, r` | Formally refutes unblocked Lemma `lem:equivalent-symmetry` for general `MPOTensor.FiniteChainOperatorSymmetry`; see `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. |
| `MPOTensor.strictlyEquivalentUnderSymmetry_conjugation_iff_exists_unblocked_gate_path_of_odd` | Unblocked (`k = 1`) path criterion holds for complex conjugation when `ℓ` or `r` is odd | arXiv:1703.09188, Lemma `lem:equivalent-symmetry` and Theorem `conjphs`. |
| `MPOTensor.same_case_of_strictlyEquivalentUnderSymmetry_blockOp_two_conjugation`, `MPOTensor.exists_unblocked_conjugation_gate_path_iff_same_case_and_det_eq_of_even` | Strict conjugation equivalence of two-site blocks unconditionally preserves Case I/II; for even ranks, existence of an unblocked conjugation-invariant gate path is equivalent to same Case I/II plus `det u₁ = det u₂` and `det v₁ = det v₂` | The separate determinants of Theorem `prop:conjsym-strict-equiv` classify paths of gates; strict equivalence sees only the case and `det u · det v` (`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`). |

### `MPOTensor.AntiInvPhase`

- **Declaration:** `MPOTensor.AntiInvPhase (isConj : Bool) (c : ℂ) : Prop`.
- **Defined in:** `TNLean/MPS/MPU/Symmetry/TimeReversal/TimeReversalGateCertificate.lean`.
- **Meaning:** Unified local scalar phase constraint governing anti-involution
  gate certificates for matrix product unitaries parameterized by
  `isConj : Bool` via `MPOTensor.applyAntiInvolution` (`Mᴴ` when `true`,
  `Mᵀ` when `false`):
  - `isConj = true` (Hermitian adjoint / time-reversal): `c = 1 ∨ c = -1`,
    matching the binary sign of the time-reversal certificate.
  - `isConj = false` (transpose / transposition): `‖c‖ = 1`, allowing any
    unit-modulus complex phase.
- **Source:** Cirac--Perez-Garcia--Schuch--Verstraete 2017,
  arXiv:1703.09188, `UUdaggertrick` and `UUtransposetrick`, lines 1214--1288.
- **Sanctioned bridges:**
  `MPOTensor.TwoSiteStandardFormData.even_antiInv_iff_exists_certificate` gives the unified
  even-length standard-form criterion parameterized by `isConj`, specializing
  directly to `MPOTensor.TwoSiteStandardFormData.even_timeReversal_iff_exists_certificate` at
  `isConj = true` and `MPOTensor.TwoSiteStandardFormData.even_transposition_iff_exists_certificate` at
  `isConj = false`; companion algebraic operations are
  `MPOTensor.applyAntiInvolution`, `MPOTensor.antiInvScalar`,
  `MPOTensor.antiInvConj`, and `MPOTensor.physicalAntiInvTensor`.
- **Conditional / missing equivalences:** The unified local gate criterion
  characterizes even-length chain operators via a supplied two-site
  standard-form decomposition; for `isConj = true` the local sign `±1` is
  intrinsic and preserved along continuous symmetric paths, whereas for
  `isConj = false` the phase is continuous on the unit circle and does not
  split into discrete sign classes.

## Fixed-block local circuits with classical communication (QICLean)

Fixed-block `QCcc` protocols, pure-output branch rigidity, cut Schmidt-rank
entanglement capacity, and the quantitative port-ring separation (arXiv:2103.13367)
live in QICLean (`QICLean/Circuit/Model/QCcc.lean`,
`QICLean/Circuit/Model/QCccOneRound.lean`,
`QICLean/Circuit/Compile/QCccPort.lean`,
`QICLean/Circuit/Compile/PortCode.lean`,
`QICLean/Circuit/Compile/PortEntanglementBound.lean`,
`QICLean/Circuit/Compile/PortEntanglementSeparation.lean`) and are synced into
Chapter 33 of the TNLean blueprint.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `QuantumCircuit.IsQCccProtocol`, `QuantumCircuit.IsQCccPhaseEquivalent` (QICLean) | Fixed-block `QCcc` channel protocols (alternating bounded-depth local unitary layers and sequential one-measurement-per-site LOCC subcircuits) and the induced mutual asymptotic phase-equivalence relation with size-independent block count `k` | arXiv:2103.13367; see `docs/paper-gaps/psc21_adaptive_channel_round_scope.tex` and, together with original-ring `< 2q²` blocked-gate compilation in `QICLean/Circuit/Compile/BlockedGateCompile.lean` and direct physical-port-ring unblocking in depth `≤ q(q-1) < q²` (`q ≥ 1`, 1-block), `≤ q²+q < 2q²` (`q ≥ 2`, 2-block; depth `≤ 1 < 2` for `q = 1` unitary layers), and `≤ max(q(q-1), (q²+q)T)` (`< 2q²T` for `q ≥ 2, T ≥ 1`) for `B`-bounded protocols with `B ≤ d^q`, plus matching `≥ 2q²` sequential swap-count lower bounds in `QICLean/Circuit/Compile/UnblockPort{Perm,Gate,,LowerBound}.lean`, the QICLean note <https://sirui-lu.com/QICLean/paper-gaps/psc21_local_channel_phase_scope.pdf>. |
| `ManyBody.cutRank`, `QuantumCircuit.IsBoundedProtocol.exists_portRing_isQCccBlock`, `QuantumCircuit.not_exists_uniform_portRing_depth_bound` (QICLean) | Bipartite cut Schmidt rank, environment rigidity, 1-block `QCcc` port-ring compilation of uniformly `B`-bounded protocols (`B ≤ d^k`), and quantitative separation between unbounded enlarged-site protocols and fixed-physical-port circuits | arXiv:2103.13367; see `docs/paper-gaps/psc21_physical_port_simulation_scope.tex`. |

## Fermionic $\mathbb{Z}_2$-graded matrix product states

### `MPSTensor.IsGradedMPSTensor`

- **Declaration:** `MPSTensor.IsGradedMPSTensor pPhys pVirt A : Prop` for
  physical grading `pPhys : α → ZMod 2`, virtual grading `pVirt : β → ZMod 2`,
  and tensor `A : MPTensor α β`.
- **Defined in:** `TNLean/MPS/Tensor/Graded.lean`.
- **Meaning:** the diagonal virtual parity operator
  $\mathcal{P}=\operatorname{diag}((-1)^{p_{\mathrm{virt}}(a)})$
  (`MPSTensor.parityMatrix`) conjugates every letter according to its physical
  parity: $\mathcal{P}A^i\mathcal{P}=(-1)^{p_{\mathrm{phys}}(i)}A^i$.
- **Source:** Bultinck--Williamson--Haegeman--Verstraete 2017,
  arXiv:1610.07849, `eq:parityproperty`,
  `References/1610.07849/source/FermionicMPS.tex:226-228`.
- **Sanctioned bridges:** `MPSTensor.IsGradedMPSTensor.evalWord_conj` lifts
  parity conjugation to words;
  `MPSTensor.IsGradedMPSTensor.physicalParityAction_gradedMPV` and
  `MPSTensor.IsGradedMPSTensor.physicalParityAction_twistedGradedMPV` establish
  global physical parity eigenvalues $+1$ and $-1$ for `MPSTensor.gradedMPV`
  and `MPSTensor.twistedGradedMPV`;
  `MPSTensor.IsGradedMPSTensor.gradedCoeff_fermionic_shift` and
  `MPSTensor.IsGradedMPSTensor.twistedGradedCoeff_fermionic_shift` give the
  Koszul-sign periodic translation rules;
  `MPSTensor.gradedTensorProd_isGradedMPSTensor` gives closure under the
  $\mathbb{Z}_2$-graded tensor product `MPSTensor.gradedTensorProd`.
- **Caveat:** this is the even-tensor parity intertwining condition for a
  chosen virtual parity basis in which $\mathcal{P}$ is diagonal; it does not
  assume irreducibility or injectivity.

### `MPSTensor.IsOddGradedMatrix`

- **Declaration:** `MPSTensor.IsOddGradedMatrix pVirt Y : Prop` for
  `pVirt : β → ZMod 2` and `Y : Matrix β β ℂ`.
- **Defined in:** `TNLean/MPS/Tensor/Graded.lean`.
- **Meaning:** `Y` anticommutes with the diagonal virtual parity operator:
  $\mathcal{P}Y\mathcal{P}=-Y$.
- **Source:** arXiv:1610.07849, Section II.B,
  `References/1610.07849/source/FermionicMPS.tex:236-260`.
- **Sanctioned bridges:** `MPSTensor.matrixCommutant_eq_sup_even_odd` splits
  `MPSTensor.matrixCommutant Y` as the graded direct sum
  $\mathcal{A}_0(Y)\oplus Y\mathcal{A}_0(Y)$ whenever $Y^2=c\mathbb{1}$ with
  $c\neq 0$; `MPSTensor.trace_parityMatrix_mul_eq_zero_of_mem_matrixCommutant`
  proves $\operatorname{tr}(\mathcal{P}M)=0$ on the commutant;
  `MPSTensor.kitaevTwist_isOddGradedMatrix` certifies `QuantumCircuit.quarterTwo`.
- **Caveat:** `IsOddGradedMatrix` does not by itself assume invertibility or
  $Y^2=c\mathbb{1}$; those hypotheses are stated explicitly where needed.

### `MPSTensor.HasGradedInvariantProj` and `MPSTensor.IsGradedIrreducible`

- **Declarations:** `MPSTensor.HasGradedInvariantProj pVirt A : Prop` and
  `MPSTensor.IsGradedIrreducible pVirt A : Prop` (defined as
  `¬ HasGradedInvariantProj pVirt A`).
- **Defined in:** `TNLean/MPS/Tensor/Graded.lean`.
- **Meaning:** `HasGradedInvariantProj` asserts the existence of a nontrivial
  orthogonal projection $P\neq 0,\mathbb{1}$ commuting with $\mathcal{P}$ and
  satisfying $A^iP=PA^iP$ for all $i$; `IsGradedIrreducible` rules out any such
  parity-commuting invariant orthogonal projection.
- **Source:** arXiv:1610.07849, Section II.C,
  `References/1610.07849/source/FermionicMPS.tex:288-305`.
- **Sanctioned bridges:** `MPSTensor.isGradedIrreducible_of_isIrreducibleFamily`
  derives graded irreducibility from bosonic `Kraus.IsIrreducibleFamily`;
  `MPSTensor.IsGradedInjective.isGradedIrreducible` derives it from graded
  injectivity; `MPSTensor.kitaevTensor_isGradedIrreducible` applies it to
  `MPSTensor.kitaevTensor` (which fails `Kraus.IsIrreducibleFamily` by
  `MPSTensor.kitaevTensor_not_isIrreducibleFamily`).
- **Caveat:** graded irreducibility is strictly weaker than bosonic
  irreducibility because the invariant projection is required to commute with
  $\mathcal{P}$.

### `MPSTensor.IsEvenGradedInjective`, `MPSTensor.IsOddGradedInjective`, and `MPSTensor.IsGradedInjective`

- **Declarations:** `MPSTensor.IsEvenGradedInjective pPhys pVirt A : Prop`,
  `MPSTensor.IsOddGradedInjective pPhys pVirt A : Prop`, and
  `MPSTensor.IsGradedInjective pPhys pVirt A : Prop` (their disjunction).
- **Defined in:** `TNLean/MPS/Tensor/Graded.lean`.
- **Meaning:** `IsEvenGradedInjective` requires `IsGradedMPSTensor` together
  with full matrix span `Kraus.IsInjective A` ($\operatorname{span}\{A^i\}=M_D(\mathbb{C})$);
  `IsOddGradedInjective` requires `IsGradedMPSTensor` together with an odd
  virtual matrix $Y$ (`IsOddGradedMatrix`) satisfying $Y^2=c\mathbb{1}$
  ($c\neq 0$) whose commutant equals the letter span
  $\operatorname{span}\{A^i\}=\mathcal{C}(Y)=\mathcal{A}_0(Y)\oplus Y\mathcal{A}_0(Y)$.
- **Source:** arXiv:1610.07849, Section II.C,
  `References/1610.07849/source/FermionicMPS.tex:339-352`;
  arXiv:2011.12127, Section II.B.4,
  `Papers/2011.12127/TN-Review-main.tex:475-478`.
- **Sanctioned bridges:** `MPSTensor.IsEvenGradedInjective.isGradedIrreducible`,
  `MPSTensor.IsOddGradedInjective.isGradedIrreducible`, and
  `MPSTensor.IsGradedInjective.isGradedIrreducible` connect graded injectivity
  to `MPSTensor.IsGradedIrreducible`;
  `MPSTensor.IsOddGradedInjective.gradedCoeff_eq_zero`,
  `MPSTensor.IsOddGradedInjective.not_isNormal`, and
  `MPSTensor.IsOddGradedInjective.wordSpan_eq` give the vanishing even
  contraction, bosonic non-normality, and length-$N$ word span $\mathcal{C}(Y)$;
  `MPSTensor.kitaevTensor_isOddGradedInjective` and
  `MPSTensor.kitaevDoubleReducedTensor_isEvenGradedInjective` instantiate the
  odd and even cases for one and two stacked Kitaev chains.
- **Caveat:** these are single-site (already blocked) graded-injectivity
  predicates analogous to `Kraus.IsInjective` rather than an existentially
  blocked graded-normality predicate.

## Low-density merge-tree refinement and Ritz output (ALVV)

Predicates packaging the explicit reference-bond bounds, single-operator raw Chebyshev root
refinement, soft-truncated printed-node merge tree, and high-probability Borel-event Ritz
extraction of the ALVV low-density merge tree (`arXiv:1602.08828v2`, Theorem 6.3, `t:alg2`,
lines 1869--1880), defined in
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/RawChebyshevRootRefinement.lean`,
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/SoftLDPrintedNodeTree.lean`, and
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/`.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `TNLean.MPS.AreaLaw.ALVV.HasRawChebyshevRefinedRitzOutput K count etaLD c₀ c₁ v Eoff δ h0 hq S0` | Whole-chain single-operator raw Chebyshev root refinement (`p(H)` of explicit degree `rawChebyshevRootDegree L c₀ c₁ delta'`, `N = 1`, zero clipping error) followed by collective trimming against a bandwidth-uniform open-MPS reference subspace: produces `R` with `dim R ≤ count` (`delta'`-close to `G(c₀)`) and `dim G(c₀)` pairwise orthonormal open-MPS Ritz vectors of sample-independent bond `≤ rawChebyshevRefinedOutputBond` and energy `≤ E₀ + Eoff + δ` | Theorems `thm:Cheby-AGSP` and 6.3 (`t:alg2`, lines 789--853, 1869--1878). Defined in `RawChebyshevRootRefinement.lean`; proved for all `q ≥ 1` by `exists_uniform_bandwidth_raw_chebyshev_root_refinement_orthonormal_ritz_output` and composed with the fourth-order soft-truncated `D s²`-bounded printed-node merge tree (`M₀ = D s²`, exact margin `0 < μ ≤ η_LD`) by `exists_soft_ld_printed_node_tree_raw_chebyshev_high_prob` and `exists_soft_ld_printed_node_tree_raw_chebyshev_source_buffer_high_prob` in `SoftLDPrintedNodeTreeOutput.lean`. The restrictions (final step and running time) are recorded in `docs/paper-gaps/alvv16_low_energy_family_scope.tex`. |
| `TNLean.MPS.AreaLaw.ALVV.IsSoftLDLongIntervalWordFamily hq w etaMax p0 r0 Φ h0 W` | Per-interval certificate for a fourth-order soft-truncated `Generate` MPO word family `W : Fin n → Matrix ...` on `[p0, r0)` (`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `D_single = Dc²`): asserts five-region cuts with attained regional minima `e_j` such that `W` (chosen before every admissible one-sided bulk estimate `e_j - 10 ≤ pc_j ≤ e_j` and every `0 ≤ η ≤ η_max`) yields a Hermitian soft approximant `Ghat` (`‖Gsoft - Ghat‖ ≤ ξ`, `‖Ghat‖ ≤ Msoft + ξ ≤ 31 ℓ`), `1 / 10000`-close spectral windows `Tlo ≤ Thi` bracketing `G(η)` and `G(η - 3 w)`, strict contraction `D_single⁶ Δ < 10⁻⁵`, and multi-round (`∀ pow : ℕ`) ordered-word viability improvement | Theorems `t:aisgaplessefficient` and 6.3 (`t:alg2`, lines 1424--1437, 1869--1878). Defined and constructed for every long interval (`4 ℓ < r0 - p0`) with `n ≤ D_single` and open-MPO bond `(bond + 2)^k` by `exists_long_interval_fourthOrder_soft_ld_word_family` in `SoftLDTreeFamily.lean`. Retains long intervals `4 ℓ < r0 - p0`, one-sided bulk centers `e_j - 10 ≤ pc_j ≤ e_j`, and no running-time bound; see `docs/paper-gaps/alvv16_efficient_low_density_agsp.tex` and `docs/paper-gaps/alvv16_low_energy_family_scope.tex`. |
| `TNLean.MPS.AreaLaw.ALVV.IsSoftLDIntervalWordFamily hq w etaMax p r Φ h0 W` | The operators `W : Fin n → Matrix ...` on an interval `[p, r)` of any length improve viability at every cutoff `0 ≤ η ≤ η_max`: there are `1 / 10000`-close windows `Tlo ≤ Thi` bracketing `G(η)` and `G(η - 3 w)` and a `Δ ≥ 0` with `D⁶ Δ < 10⁻⁵` (`D = Dc²`) such that the words of every length `c` turn `δ`-viability for `Thi` into `Δᶜ / (1 - δ)²`-viability for `Tlo` | Theorem `t:aisgapless`, lines 1027--1041, and Lemma `l:er`. Defined in `SoftLDIntervalFamily.lean`; implied by `IsSoftLDLongIntervalWordFamily` on long intervals and satisfied by matrix units on intervals of at most `4 ℓ` sites (`exists_matrixUnit_softLDIntervalWordFamily`). |
| `TNLean.MPS.AreaLaw.ALVV.HasSoftLDPrintedNodeTree K etaLD w Φ h0 hq P` | Canonical `D s²`-bounded low-density merge tree powered by literal fourth-order soft-truncated `Generate` MPO families (`m = 4`, `t = 3 ℓ`, `k = ℓ²`, `D = Dc²`), with single sites as leaves: every interval `[p, r)` of two or more sites carries `N J ≤ D` matrices `W J i` with explicit open-boundary MPO bond certificate `IsOpenMPS (r - p) (q * q) ((bond + 2)^k)` satisfying `IsSoftLDIntervalWordFamily`, and `IsSoftLDLongIntervalWordFamily` if `4 ℓ < r - p`, uniform tree reference bond `Dref = rG² ⌊exp Etree⌋`, and, for every trimming radius `0 ≤ ξ ≤ 1 / (1000 Dref √(L + 1))` (`ξ = 0` is no trimming), unconditional node dimension bound `count = D^c s ≤ M₀ = D s²`, Borel viability event `Good` (`μ(Goodᶜ) ≤ (L - 1) β`, `μ(Good) ≥ 1 - (L - 1) β`), and post-tree clause `P` receiving `M₀ = D s²` | Theorems `t:aisgaplessefficient` and 6.3 (`t:alg2`, lines 1424--1437, 1869--1878). Defined in `SoftLDPrintedNodeTree.lean`; proved with one universal `K > 0` before `etaLD > 0` by `exists_soft_ld_printed_node_tree_failure_le` and composed with single-operator raw Chebyshev root refinement (with sharp `e^{\tilde O((log³ L / μ²) log q)}` MPO bond certificates and `μ.real Good > 1 - 1 / L` at `β = 1 / L²`) by `exists_soft_ld_printed_node_tree_raw_chebyshev_output`, `exists_soft_ld_printed_node_tree_raw_chebyshev_high_prob`, and `exists_soft_ld_printed_node_tree_raw_chebyshev_source_buffer_high_prob` in `SoftLDPrintedNodeTreeOutput.lean`. Exact-margin state count `dim G(η_LD - μ)`, `q ≥ 2`, and no running-time bound; see `docs/paper-gaps/alvv16_low_energy_family_scope.tex` and `docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`. |
| `TNLean.MPS.AreaLaw.ALVV.IsIntervalOpenMPS hpr hrL b v` | An interval vector `v : EuclideanSpace ℂ (interval L p r → Fin q)` on `[p, r)` admits an open-boundary MPS representation on `r - p` sites of bond dimension at most `b` (via the canonical site reindexing `Fin (r - p) ≃ interval L p r`) | ALVV, Figure `fig:algo1` and Theorem 6.3 (`t:alg2`). Defined in `QueryProgram/IntervalMPSBounds.lean`; preserved under full leaves (`isIntervalOpenMPS_of_mem_top`), interval trimming (`isIntervalOpenMPS_of_isIntervalSpanWithRankBound`), adjacent merges (`isIntervalOpenMPS_adjacentIntervalMerge`), word-family images (`isIntervalOpenMPS_iSup_wordFamily`), and full-chain MPO filtering (`isIntervalOpenMPS_fullIntervalFilter`). |
| `TNLean.MPS.AreaLaw.ALVV.IsIntervalOpenMPO hpr hrL B M` | An interval operator `M : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ` admits an open-boundary MPO representation on `r - p` sites of bond dimension at most `B` (`IsOpenMPS (r - p) (q * q) B`) | ALVV, Theorem `t:aisgaplessefficient` and Figure `fig:algo1`. Defined in `QueryProgram/IntervalMPSBounds.lean`; closed under identity (`isIntervalOpenMPO_one`), operator multiplication (`TNLean.MPS.AreaLaw.ALVV.IsIntervalOpenMPO.mul`), and action on open-MPS vectors (`TNLean.MPS.AreaLaw.ALVV.IsIntervalOpenMPO.apply_openMPS`). |
| `TNLean.MPS.AreaLaw.ALVV.IsFFHalfScaleLongIntervalWordFamily γ p r Φ h0 W` | A finite interval-operator family `W` on `[p, r)` satisfies the half-scale frustration-free length-`k` viability improvement tradeoff `(ffHalfScaleCount q γ)⁶ * Δ ≤ 10⁻⁵` with `IsViable (Δ^k / (1 - δ)²) (image of wordFamily W k) (G₀)` in region-first coordinates | ALVV, Theorem `t:aisff` and Theorem 6.2 (`t:unique`, lines 1580--1609, 1829--1855); `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`. Defined in `QueryProgram/ALVVQuery.lean`; witnessed constructively by `honestGenerateFFMPOFamily` via `exists_ff_half_scale_improving_family_regionTensorCoordinates` and `isIntervalOpenMPO_of_ff_operatorSchmidtRank_le`. |
| `TNLean.MPS.AreaLaw.ALVV.ALVVQuery.IsBondBounded op` | Every input subspace passed to an `ALVVQuery L q` operation `op` satisfies its declared dimension bound and `IsIntervalOpenMPS` bond budget, and every operator family or full-chain filter passed to `applyWordFamily` or `applyAffineFilter` satisfies its declared cardinality and `IsIntervalOpenMPO` bond budget | ALVV, Figure `fig:algo1` and Theorems 6.1--6.3 (`t:alg1`, `t:unique`, `t:alg2`); `docs/paper-gaps/alvv16_cost_model.tex`. Defined in `QueryProgram/ALVVQuery.lean`; certified unconditionally across full executions under every valid oracle by `forallQueries_isBondBounded_ldAlgorithmProgram_of_valid` (`LDTreeProgram.lean`), `forallQueries_isBondBounded_dgAlgorithmProgram_of_valid` (`DGTreeProgram.lean`), and `forallQueries_isBondBounded_ffAlgorithmProgram_of_valid` (`FFTreeProgram.lean`). |
| `TNLean.MPS.AreaLaw.ALVV.ALVVQuery.IsValidOracle o` | An oracle for `ALVVQuery L q` that answers deterministic primitives (`leafSpace`, `mergeSubspaces`, `sampleSubspace`, `applyWordFamily`, `collectiveTrim`, `applyAffineFilter`) exactly, returns on every interval, when given an integer `e` within 10 of the least energy of that interval, a viability-improving `Generate` MPO family (`IsSoftLDIntervalWordFamily`) together with an operator from which the energy is read off, returns the least eigenvalue of the compression of such an operator to within 1/2 (`compressedEnergy`), returns half-scale frustration-free `Generate` MPO families (`IsFFHalfScaleLongIntervalWordFamily`) obeying their cardinality and `IsIntervalOpenMPO` budgets, and returns an orthonormal basis of the compressed Ritz subspace for `ritzExtract` | ALVV, Figure `fig:algo1`, Theorems `t:aisgaplessefficient`, `t:aisff`, and Theorems 6.1--6.3 (`t:alg1`, `t:unique`, `t:alg2`); `docs/paper-gaps/alvv16_cost_model.tex`. Defined in `QueryProgram/ALVVQuery.lean`; witnessed by `TNLean.MPS.AreaLaw.ALVV.ALVVQuery.isValidOracle_honestOracle`; drives `exists_ldAlgorithmProgram_success_quasipoly_cost` for the algorithm `ldAlgorithm` (`LDTreeCost.lean`), `exists_dgAlgorithmProgram_success_poly_cost` for the algorithm `dgAlgorithm` (`DGTreeCost.lean`), and `exists_ffAlgorithmProgram_success_poly_cost` (`FFTreeCost.lean`). |

## Rank-two matrix product unitary circuits

### `Matrix.HasTwoControlledSectors`

- **Declaration:** `Matrix.HasTwoControlledSectors U`, for a bipartite complex
  matrix `U : Matrix (m × n) (m × n) ℂ`.
- **Defined in:** `TNLean/MPS/MPU/Circuit/Gates/RankTwoSchmidtSectors.lean`.
- **Meaning:** there exist unitaries $A_0, A_1 \in U(m)$ in the first Schmidt
  space `operatorBlockSpan (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n))`
  and matrices $B_0, B_1$ on $n$ such that $U = A_0 \otimes B_0 + A_1 \otimes B_1$,
  $B_\pm = B_0 \pm B_1 \in U(n)$ belong to `operatorBlockSpan U`, and
  $R = B_+^\dagger B_-$ is a Hermitian involution ($R^\dagger = R$, $R^2 = I$).
- **Source:** `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Lemma
  `lem:two-sectors`; blueprint `lem:mpu_two_schmidt_sectors`.
- **Sanctioned bridge:**
  `Matrix.exists_two_controlled_sectors_of_operatorSchmidtRank_two` establishes
  `HasTwoControlledSectors U ∨ HasTwoControlledSectors (U.reindex (Equiv.prodComm m n) (Equiv.prodComm m n))`
  for every bipartite unitary `U` with `operatorSchmidtRank U = 2`.
- **Caveat:** the predicate fixes the controlling (involution) factor on the
  second subsystem; the rank-two bipartite unitary theorem holds up to possibly
  interchanging the two factors.

## Multi-species PVBS model (Bachmann--Nachtergaele)

Predicates defining the general $n$-species PVBS exchange phases and
duplicate-free particle configurations (`arXiv:1112.4097`, Section II,
eqs. (1)--(8)), defined in `TNLean/MPS/Examples/PVBS/PVBSMultiSpecies.lean`.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `MPSTensor.IsPVBSExchangePhase η` | Skew-Hermitian unit-modulus species exchange phases: `η i i = 1`, `‖η i j‖ = 1`, and `η j i = star (η i j)` for all species `i, j : Fin n` | `arXiv:1112.4097`, Section II, eq. (1). Used to construct `pvbsMultiLocalMatrix`, `pvbsMultiOpenInteraction`, and `pvbsMultiRingInteraction`. |
| `MPSTensor.NoDuplicateSpecies σ` | Every nonzero species `1, ..., n` occurs at most once in the chain configuration `σ : Fin N → Fin (n + 1)` | `arXiv:1112.4097`, Section II, eqs. (6)--(8). Supports the exact $2^n$-dimensional open-chain ground space `ker_pvbsMultiOpenInteraction_eq_span` for $N \ge n$. |

The matrices of the model are `MPSTensor.pvbsMultiMatrix` and the tensor `MPSTensor.pvbsMultiTensor`
of virtual dimension $2^n$ (`arXiv:1212.3718`, Section 3.2); its two-site parent interaction is
`pvbsMultiLocalMatrix`.

## Controlled-$Z$ split-index MPS phase classification

Predicates for isometric MPO-intertwining embeddings and pointwise-normal
exact-MPS phase equivalence under the combined $\mathbb{Z}_2 \times \mathbb{Z}_2$
controlled-$Z$ and on-site $Z$-parity symmetry (`arXiv:2404.15883`, §§3.2, 3.4;
`arXiv:2502.20257`, line 3970; `arXiv:2203.12563v3`, §5), defined in
`TNLean/MPS/Examples/ControlledZ/ControlledZExtendedFamily.lean` and
`TNLean/MPS/Examples/ControlledZ/ControlledZSimpsConversePath.lean`.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `ControlledZGauging.IsMPOIntertwiningEmbedding F₀ fd₀ F fd E` | Isometric physical embedding `E : Matrix (Fin d) (Fin d₀) ℂ` (`Eᴴ * E = 1`) intertwining two `GroupFamily` representations `(F₀, fd₀)` and `(F, fd)` letterwise on `im E` with shared virtual bond dimensions and identical left fusion reductions `fd.V` | `arXiv:2203.12563v3`, §5; not in `arXiv:2404.15883`. Transports `Kraus.IsNormal`, `FixesMPV`, `ActionData`, and exact `L`-symbols without closed-fusion premises (`ControlledZGauging.isMPOIntertwiningEmbedding_isNormal`, `ControlledZGauging.IsMPOIntertwiningEmbedding.exists_actionData_lSymbol_eq`). |
| `ControlledZGauging.IsSameCombinedSymmetryPointwiseMPSPhase A₁ A₂` | Equivalence relation between qubit MPS tensors `A₁, A₂`: for some blocking length `L > 0` and normal `ℤ₂ × ℤ₂` MPO representation `(F, fd)` on `Fin d`, two `IsMPOIntertwiningEmbedding`s `E₁, E₂` embed the `L`-blocked `combinedFamily` into `(F, fd)` and a continuous uniformly gapped `F`-symmetric nearest-neighbour interaction path admitting an `MPOPointwiseNormalMPSGroundPath` connects the unique ground lines (`N ≥ 2`) of `rotatePhysical E₁ (tensorBlockFin A₁ L)` and `rotatePhysical E₂ (tensorBlockFin A₂ L)` | `arXiv:2404.15883`, §3.4; `arXiv:2502.20257`, line 3970; `arXiv:2203.12563v3`, §5. Characterized two-way by `[ω₁] = [ω₂]` in `H²(ℤ₂ × ℤ₂, ℂˣ)` (`simps_isSameCombinedSymmetryPointwiseMPSPhase_iff`, `simps_binary_phase_classification`). Scope restriction (interior exact-MPS ground-path hypothesis) recorded in `docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`. |

## Channel roots with a transient input corner

The following predicate is used in the rank lower bound for the refinement
question in `arXiv:1708.00029`, Theorem 4.1. It is defined in
`TNLean/MPS/FundamentalTheorem/Refinement/TransientRigidity.lean`.
The [rank comparison and examples](new-results/peripheral-refinement.md)
distinguish a prescribed transfer map from its periodic matrix product vectors.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `MPSTensor.Transient.IsHyperplaneCorner S P N` | $P\ne0$ lies in the operator space $S$, $PX=X$ and $XP\in\mathbb C P$ for all $X\in S$. Also $NP=N$, $NR=I-P$ for some $R$ and $\operatorname{tr}(NX)=0$ on $S$. Every trace annihilator $Z$ of $S$ satisfies $(I-P)ZP\in\mathbb C N$. | The predicate implies $P^2=P$. It does not assume self-adjointness or require $I-P\ne0$. `MPSTensor.Transient.IsHyperplaneCorner.finrank_eq_of_pow` gives dimension equality for every positive-order root space. `MPSTensor.Transient.IsHyperplaneCorner.choiRank_eq_of_pow` transfers it to completely positive maps. The examples use an orthogonal projection and one omitted rectangular isometry. |

## Quartic all-singular classification and word expansion

Predicates and constructions classifying kernel-free all-singular subspaces of
$M_4(\mathbb{C})$ and rank-$\le 3$ subspaces of $M_{4 \times n}(\mathbb{C})$,
and lifting word-span rank inequalities across multi-block
channel roots (`arXiv:1708.00029`, Theorem 4.1, lines 715--818), defined in
`TNLean/MPS/FundamentalTheorem/Refinement/QuarticAllSingularSmallU.lean`,
`TNLean/MPS/FundamentalTheorem/Refinement/QuarticWordExpansion.lean`,
and
`TNLean/MPS/FundamentalTheorem/Refinement/RowBorderedSkewRect.lean`.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `Matrix.IsRowBorderedSkewThree S` | A subspace `S ≤ M_4(ℂ)` is left-right equivalent (`P * M * Q`) to row-bordered `3 × 3` skew-symmetric matrices (last column zero in the top three rows, top-left `3 × 3` block skew-symmetric and surjective onto `Skew_3(ℂ)`, and nonzero `(3, 3)` entry realized in `S`) | `arXiv:1708.00029`, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. One of the two non-compressed irreducible singular classes in `Matrix.allSingular_classification_fin_four`; every irreducible `S ≤ M_4(ℂ)` satisfies `HasWordExpansion` (`Matrix.hasWordExpansion_of_irreducible_le_four`), whose proof does not use the classification. |
| `Matrix.IsRowBorderedSkewThreeRect L` | A rectangular subspace `L ≤ M_{4 × n}(ℂ)` has `n ≥ 3` and is left-right equivalent (`N = P * M * Q`) to row-bordered `3 × 3` skew-symmetric matrices padded by zero columns (`N i j = 0` for `i ≥ 1, j ≥ 3`, `N 1 0 = N 3 2`, `N 2 0 = -N 3 1`, `N 1 1 = N 2 2`, `N 1 2 = N 2 1 = N 3 0 = 0`, and `(N 3 1, N 3 2, N 1 1) : L → ℂ³` surjective) | `arXiv:1708.00029`, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. Defined in `RowBorderedSkewRect.lean`. Non-compressed branch of `Matrix.rank_le_three_four_by_ge_five_classification` (`RectRankThreeFourByGeFive.lean`); left-right invariant (`Matrix.IsRowBorderedSkewThreeRect.of_mul_left_right`), and eliminated across paired `(S, Sᵀ)` actions via `Matrix.skew_three_colSpan_eq_top_of_finrank_ge_two` to yield `Matrix.five_le_finrank_pow_of_irreducible` and unconditional ququart (`d ≤ 4`) Theorem 4.1 across every bond dimension `D ∈ ℕ` (`QuquartRootRank.lean`). |
| `Matrix.IsKoszulSubspace S` | A subspace `S ≤ M_4(ℂ)` admits a linear isomorphism `φ : (Fin 4 → ℂ) ≃ₗ[ℂ] S` satisfying `(φ x).1 *ᵥ x = 0` for every `x : Fin 4 → ℂ` (equivalently `(φ x) y = -(φ y) x`) | `arXiv:1708.00029`, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. Second non-compressed irreducible singular class in `Matrix.allSingular_classification_fin_four`; every irreducible `S ≤ M_4(ℂ)` satisfies `HasWordExpansion` (`Matrix.hasWordExpansion_of_irreducible_le_four`), whose proof does not use the classification. |
| `Matrix.wordExpand S K p` | For `S, K ≤ R` in a `ℂ`-algebra `R` and `p : ℕ`, the length-`p` word-insertion subspace `⨆ a : Fin p, S ^ a.1 * K * S ^ (p - 1 - a.1)` (equal to `S ^ p` when `K = S` and `0 < p`) | `arXiv:1708.00029`, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. Inductive multi-block lifting operator (`Matrix.finrank_le_wordExpand_pi`). |
| `Matrix.HasWordExpansion S₀` | For a subspace `S₀ ≤ M_d(ℂ)`, every `p > 0` and every `K ≤ S₀` satisfy `finrank ℂ K ≤ finrank ℂ (wordExpand S₀ K p)` | `arXiv:1708.00029`, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. Established unconditionally for all irreducible `S₀ ≤ M_d(ℂ)` with `d ≤ 4` (`Matrix.hasWordExpansion_of_irreducible_le_four`), yielding unconditional `D ≤ 4` Theorem 4.1 equivalence, arbitrary-`D` multi-4-block lifting, and reducible faithful `D = 5` root bounds (`QuarticRootRank.lean`); for arbitrary matrix dimension `d` across irreducible matrix-rank-`≤ 2` subspaces (`Matrix.hasWordExpansion_of_irreducible_rank_le_two`, `QutritRootRank.lean`), irreducible subspaces of dimension `≤ 4` (`Matrix.hasWordExpansion_of_irreducible_finrank_le_four`, `LowDimWordExpansion.lean`), full left-right skew-symmetric subspaces `P⁻¹ * Skew_d(ℂ) * Q⁻¹` with `d ≥ 3` (`Matrix.hasWordExpansion_of_equiv_skew`, `LowDimWordExpansion.lean`), and irreducible subspaces sending a subspace `U` with `2 ≤ dim U < d ≤ dim U + 2` into a line (`Matrix.hasWordExpansion_of_compressed_line`, `LineCompression.lean`), yielding arbitrary-`D` low-rank root-channel bounds (`LowRankRootRank.lean`) and unconditional qubit/qutrit/ququart (`d ≤ 4`) Theorem 4.1 equivalence across all bond dimensions `D ∈ ℕ` (`QuquartRootRank.lean`); and at `d = 5` for all irreducible matrix-rank-`≤ 3`, `(3, 1)`-compressed, and `(4, 2)`-compressed subspaces (`QuinticCompressedExpansion.lean`, `QuinticRankThreeRootRank.lean`). |

## Projected samples and quantitative local approximation

[Projected tori](new-results/projected-torus.md) separates an estimate
against a specified finite sample from a comparison with the full
target family in Question 9 of arXiv:1903.09439.

- `TNLean.PEPS.Approximation.Projection.Ground` asks for a normalized
  vector spanning the ground line of the sum of translates of one
  fixed interaction, with the given gap.
  `TNLean.PEPS.Approximation.Projection.GappedFamily` imposes this
  at all sufficiently large sides with one gap parameter.
  `TNLean.PEPS.Approximation.Projection.Ground.homogeneous` gives
  equality of translated marginals. `TNLean.PEPS.Approximation.Projection.Ground.fold`
  transports an even sample to a square with four spins per site
  under the stated Hermiticity and norm bounds.
- `TNLean.PEPS.Approximation.Projection.LocalRead` requires that,
  after fixing the recorded outcome, the physical letter at each
  patch site depend only on the input letter assigned there.
  `TNLean.PEPS.Approximation.Projection.exists_mean_patch` uses it
  to retain prescribed data when passing to one pure patch.
- `TNLean.PEPS.Approximation.Projection.EvenRate` is a power-law
  estimate on the origin marginals of the even samples.
  `TNLean.PEPS.Approximation.Projection.PolynomialAt` bounds the
  bond by a polynomial in inverse accuracy at a fixed test.
  `TNLean.PEPS.Approximation.Projection.GappedFamily.even_comparison`
  gives a tensor for each sufficiently large even sample.
  `TNLean.PEPS.Approximation.Projection.GappedFamily.polynomial`
  additionally assumes full convergence at the origin and a power
  rate on even samples to the same limit. A rate on even samples
  alone leaves convergence on odd samples open.

## Settings of the two-dimensional area law and PEPS approximation

These structures and predicates name hypothesis lists and conclusions used by several statements.
None of them is asserted to hold unconditionally. The first five rows are in
`TNLean/PEPS/AreaLaw/`, the last four in `TNLean/PEPS/Approximation/FrameChanges/`. The files
`08-scanner.tex`, `07-comparators.tex` and `09-amplification.tex` belong to the area-law manuscript,
and `06-geometry.tex` to the polynomial-PEPS manuscript.

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.PrefixGeometry S hT L` | The scanner lies on the plane domain with the ambient target depth; `n > 0`, `r₀ ≤ D`, `1 ≤ D`, `4D ≤ m`, `8Km ≤ L`; each ambient target layer up to depth `L` has at most `n` sites | `08-scanner.tex`, lines 32–58. Hypothesis of the terminal entropy and rough comparison bounds. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.SamplingGeometry S hT L μ` | The graph, depth, layer and scale conditions above with `2 ≤ n` and `2r₀ ≤ D`, together with `3μ ≤ C₁`, anchor multiplicity at most `μ` and clearance `2L + 10r₀` from the cut | `08-scanner.tex`, lines 32–58, 212–219 and 331–337. Its fields imply those of `PrefixGeometry`; no bridge lemma is stated. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.HasSourceScales S hT ell kappa mu Cr C1 Ct b n` | The scales of the scanner are the rounded powers of the source at size `n`, the target has at most `Ct n²` sites, and the layer, clearance and multiplicity conditions hold | `08-scanner.tex`, lines 32–58, 212–219 and 309–329. The inequalities of `SamplingGeometry` follow only for large `n`. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallStatusMarginal S P` and `HasStatusMoments S Ωt K r` | A property of all marginal regions of the completed and pre-charge statuses; the quadratic bound with coefficient `K` for the surprisal moments on them, for `\|u\| ≤ r` | `08-scanner.tex`, lines 400–414; `07-comparators.tex`, lines 70–85. `TNLean.PEPS.AreaLaw.Scan.CollarScan.ForallStatusMarginal.terminalPartition` passes to the terminal partitions. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.HasRoughEndpointBudget S hm hM a Ωt E ell Bsh` | The normalized logarithmic loss between the initial and final fill is at most the rough budget with prefix entropy `Bsh`, up to a remainder vanishing in the replica count | `08-scanner.tex`, lines 457–490. Proved by `TNLean.PEPS.AreaLaw.Scan.CollarScan.eventually_actualScan_suppliedPrevector_endpoint_budget` under its mass and normalization hypotheses. |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.IsBandStatus S g r t σ` | The partition `σ` keeps the initial assignments of band `g` at offset `r`, its unassigned sites are not behind the fronts after `t` fills, and its assigned sites lead them by at most `D + r₀` | `08-scanner.tex`, lines 225–284. Proved for completed and pre-charge statuses by `TNLean.PEPS.AreaLaw.Scan.CollarScan.isBandStatus_state` and `TNLean.PEPS.AreaLaw.Scan.CollarScan.isBandStatus_oldChargeState`; not a characterization of them. |
| `TNLean.PEPS.Approximation.HasTwoOwnersNearSet g B s u V hole` | Among any three points of a footprint of radius `2u`, each within `s` of a point of `B` and outside the inner holes at `V`, two have the same label; the hypothesis of `exists_local_planeConditions` | `06-geometry.tex`, lines 447–505. |
| `TNLean.PEPS.Approximation.HasTwoOwnersNear g c₀ N u hole` | Among any three points of a footprint of radius `2u` in the ball of radius `N` about `c₀`, outside the inner holes, two have the same label | `06-geometry.tex`, lines 447–479. |
| `TNLean.PEPS.Approximation.ResizeSetting` | The labels, true vertices, holes and patches at the resize of the holes at one grid corner | `06-geometry.tex`, lines 529–541. |
| `TNLean.PEPS.Approximation.DirectRepaintingSetting` | The same data for the direct repainting of one block | `06-geometry.tex`, lines 507–527. |
| `TNLean.PEPS.Approximation.PointTreatmentSetting` | The same data for the treatment of one point, with the two-owner condition in a region about that point | `06-geometry.tex`, lines 328–339 and 481–505. |

## Tensor networks for thermal states

| Declaration | Mathematical meaning | Source and status |
|---|---|---|
| `TNLean.Network.HasOperatorNetwork ρ l bound` | `ρ` is the exact contraction, with identity bond matrices, of an operator network on the directed `l`-range graph, whose bond at an edge with tail `v` has dimension at most `bound v` | arXiv:cond-mat/0508554v3, Section IV, lines 1256–1320; the network goes beyond the printed product form. `TNLean.Network.HasOperatorNetwork.mono` enlarges the bound. |
| `TNLean.Network.IsOverlapNetworkState T ψ` | `ψ` is the exact contraction, with identity bond matrices, of a network with a bond from `j` to `i ≠ j` whenever one region `T k` contains both (`TNLean.Network.SharesRegion T i j`); this bond has dimension `(dim X j)^(2 c)`, with `c` the number of regions containing `j` | arXiv:2011.12127, lines 561 and 597. Obtained in `TNLean.Network.isOverlapNetworkState_prod_mulVec` for ordered products of local operators on a product vector; closed under multiples by `TNLean.Network.IsOverlapNetworkState.smul`. The bonds join all sites of a region, not only nearest neighbours. |
| `TNLean.Network.IsThermalApproximation Φ β ε σ` | `σ` is positive semidefinite with nonzero trace, its trace approximates `Z = Tr e^{-βH}` within `ε Z`, and its normalization approximates the Gibbs state in trace norm within `2ε` | arXiv:cond-mat/0508554v3, Section IV, lines 1256–1347. Obtained in `TNLean.Network.exists_thermalOperatorNetwork_traceNorm_le` when the cluster expansion converges and its error is less than one. |

## Local marginals at almost every translated field

[One local limit at almost every translated field, Sections 1–3](new-results/torus-typical-marginals.md)
treats a fixed interaction perturbed by one translated Hermitian field.

- `TNLean.PEPS.TorusEnergy.Supports` gives an affine upper
  support to an energy curve at a specified parameter.
  `TNLean.PEPS.TorusEnergy.SurfaceBound` compares two energy
  curves on a bounded field interval with error inversely proportional
  to the smaller side. Together with bounded supporting slopes,
  `TNLean.PEPS.TorusEnergy.ae_bounded_discrepancy` controls
  slope differences at almost every parameter. A supporting slope
  can exist without a derivative.
- `TNLean.PEPS.TorusEnergy.IsGroundMean` means the mean of
  all translates of a labelled marginal of some normalized ground
  vector on the specified square torus. `TNLean.PEPS.TorusEnergy.supports_meanState`
  connects such means to supporting slopes.
  `TNLean.PEPS.TorusEnergy.ae_groundMean_rate` gives a common
  limit and an inverse-square-root rate for every ground mean at
  almost every field. `TNLean.PEPS.TorusEnergy.ae_unique_patchState_rate`
  uses a unique ground line to pass to individual placements.
  The exceptional set can include a prescribed field. A gap or a
  conclusion at the unperturbed interaction does not follow.

## Growth estimates

### `TNLean.MPS.AreaLaw.ALVV.IsExpBigO`

- **Declaration:** `TNLean.MPS.AreaLaw.ALVV.IsExpBigO Q f`, for families
  `Q f : ι → ℝ` over any index type.
- **Defined in:**
  `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/ExpGrowth.lean`.
- **Meaning:** there is one constant $C\ge0$ with $|f_i|\le e^{CQ_i}$ for every
  index $i$; in short, $f=e^{O(Q)}$ uniformly in the index.
- **Source:** the notation $2^{O(\cdot)}$ in the running time of
  arXiv:1602.08828v2, Theorem `t:alg2`. The source does not name the predicate.
- **Sanctioned bridge:**
  `TNLean.MPS.AreaLaw.ALVV.IsExpBigO.exp` and
  `TNLean.MPS.AreaLaw.ALVV.IsExpBigO.of_isBigO` pass from Mathlib's
  `f =O[⊤] Q`, the uniform bound $|f_i|\le C|Q_i|$, to $e^{f}$ and to $f$;
  `TNLean.MPS.AreaLaw.ALVV.IsExpBigO.log` returns from a family $f\ge1$ to
  $\log f=O(Q)$. The tactic `exp_growth` applies the closure rules.
- **Caveat:** the bound holds at every index, not only eventually along a
  filter. Constants, sums, maxima and rounding up need $Q\ge1$; products,
  fixed powers and rounding down do not. The constant is not computed, so the
  predicate cannot prove a statement that displays the constant in the exponent,
  such as the cost bound for Theorem `t:alg1`; use
  `TNLean.IsPolyBigO` there.

### `TNLean.IsPolyBigO`

- **Declaration:** `TNLean.IsPolyBigO X a f`, for families
  `X f : ι → ℝ` over any index type and a natural number `a`.
- **Defined in:**
  `TNLean/Algebra/PolyGrowth.lean`.
- **Meaning:** Mathlib's `f =O[⊤] fun i ↦ X i ^ a`, that is, there is one
  constant $C$ with $|f_i|\le C|X_i^a|$ for every index $i$; in short,
  $f=O(X^a)$ uniformly in the index.
- **Source:** the polynomial running time of arXiv:1602.08828v2, Theorem
  `t:alg1`. The source does not name the predicate.
- **Sanctioned bridge:**
  `TNLean.IsPolyBigO.of_le` introduces the predicate from an
  explicit bound and `TNLean.IsPolyBigO.exists_le` returns a
  constant $C\ge1$. The tactic `poly_growth` computes a degree by the closure
  rules and compares it with `a`.
- **Caveat:** the bound holds at every index, not only eventually along a
  filter. Sums, maxima, rounding up and logarithms need $X\ge1$. The exponent is
  explicit, the constant is not computed.

## Matrix product operator symmetries of the PEPS transfer operator

### `TNLean.PEPS.IsPulledThrough`

- **Declaration:** `TNLean.PEPS.IsPulledThrough A M w`, for a square-lattice tensor `A`, a matrix
  product operator tensor `M` on its vertical bonds, and a matrix `w` on the physical space.
- **Mathematical meaning:** there is an invertible $Z$ from the horizontal bond of `A` and the bond
  of `M` to the same pair in the opposite order, with
  $\sum_c M^{uc}\otimes A^s_{cb}=Z\bigl(\sum_{s'}w_{ss'}\sum_c A^{s'}_{uc}\otimes M^{cb}\bigr)Z^{-1}$
  for all $u,b,s$. This is a condition on one site.
- **Source:** arXiv:2011.12127, Section III.B, lines 1556--1560 (blueprint
  `def:peps_pulled_through`).
- **Consequences:** `TNLean.PEPS.IsPulledThrough.mpo_mul_rowOperator` pulls the operator through a
  row of any circumference. For a unitary `w`,
  `TNLean.PEPS.rowTransferOperator_mpo_mul_mul_conjTranspose` gives the covariance of the transfer
  operator, and `TNLean.PEPS.IsRowTransferFixedPoint.mpo_mul_mul_conjTranspose` its action on
  fixed points.
- **Caveats:** no converse is stated. The relations for rows are traces and do not give the matrix
  `Z`, so do not replace the local condition by one of its consequences.

## Asymptotic spectrum and stacking

### `TNLean.Spectrum.Restricts`

- **Declaration:** `TNLean.Spectrum.Restricts ψ φ` (scoped notation `φ ≤ᵣ ψ`),
  for vectors `ψ : ManyBody.Config X → ℂ` and `φ : ManyBody.Config Y → ℂ` over a
  finite party set `V`.
- **Defined in:** `TNLean/Spectrum/Restriction/Basic.lean`.
- **Meaning:** there is a family of local linear maps `A : ∀ v, Matrix (Y v) (X v) ℂ`
  whose Kronecker product $\bigotimes_v A_v$ sends `ψ` to `φ`.
- **Source:** V. Strassen, *The asymptotic spectrum of tensors*, §2;
  arXiv:1709.07851, §1.1 (blueprint `def:as_restriction`).
- **Sanctioned bridge:** `TNLean.Spectrum.Restricts.refl`,
  `TNLean.Spectrum.Restricts.trans`, `TNLean.Spectrum.Restricts.tensor`,
  `TNLean.Spectrum.Restricts.directSum`, and `TNLean.Spectrum.Restricts.cutRank_le`.
- **Caveat:** the arguments are ordered `(source, target)`, whereas the scoped
  notation `φ ≤ᵣ ψ` puts the target on the left.

### `TNLean.Spectrum.IsSpectralPoint`

- **Declaration:** `TNLean.Spectrum.IsSpectralPoint F`, for a real-valued
  function `F` on vectors over a finite party set `V`.
- **Defined in:** `TNLean/Spectrum/Restriction/CutRank.lean`.
- **Meaning:** `F` is monotone under `TNLean.Spectrum.Restricts`,
  multiplicative under `TNLean.Spectrum.tensor`, additive under
  `TNLean.Spectrum.directSum`, equal to $1$ on the unit vector, and equal to $0$
  on every zero vector.
- **Source:** V. Strassen, *The asymptotic spectrum of tensors*, §2;
  arXiv:1709.07851, §1.1 (blueprint `def:as_spectral_point`).
- **Sanctioned bridge:** `TNLean.Spectrum.isSpectralPoint_cutRank` constructs a
  spectral point from any nontrivial bipartition `D`, and
  `TNLean.Spectrum.IsSpectralPoint.wire_le_mul` gives the multiplicative
  triangle inequality on `TNLean.Spectrum.wire`.

### `BinPacking.Packs`

- **Declaration:** `BinPacking.Packs a b`, for sector bond-dimension multisets
  `a b : Multiset ℕ+`.
- **Defined in:** `TNLean/Spectrum/BinPacking/Basic.lean`.
- **Meaning:** the items of `b` can be distributed into bins labelled by the
  elements of `a` so that the weights placed in each bin sum to at most its
  capacity.
- **Source:** `docs/new-results/asymptotic-spectrum/README.md`, §3 (blueprint
  `def:as_packs`).
- **Sanctioned bridge:** `BinPacking.packs_monotone_iff_exists_eq_zeta`
  classifies all `BinPacking.Packs`-monotone semiring homomorphisms
  `Multiset ℕ+ →+* ℝ` as the Dirichlet evaluations `BinPacking.zeta α` for
  $\alpha \ge 1$; `MPTensor.tiRestricts_sectors_iff_packs` identifies packing
  with translation-invariant restriction of sector superpositions of wire rings.

### `MPTensor.TIRestricts`

- **Declaration:** `MPTensor.TIRestricts A B`, for site tensors
  `A : MPTensor α γ` and `B : MPTensor β δ`.
- **Defined in:** `TNLean/MPS/Stacking/PhysicalMap.lean`.
- **Meaning:** there is a single on-site linear map `P : Matrix β α ℂ` such
  that `SameMPV₂Pos (MPTensor.physMap P A) B`, i.e., applying `P` uniformly at
  every site converts the periodic matrix product vector of `A` to that of `B`
  at every positive ring length $N \ge 1$.
- **Source:** `docs/new-results/asymptotic-spectrum/README.md`, §3 (blueprint
  `def:as_ti_restricts`).
- **Sanctioned bridge:** `MPTensor.tiRestricts_sectors_iff_packs` proves
  `MPTensor.TIRestricts (MPTensor.sectors D) (MPTensor.sectors E) ↔ BinPacking.Packs (Finset.univ.val.map D) (Finset.univ.val.map E)`
  and `MPTensor.tiRestricts_wire_iff_le` specializes this to single wire rings.
- **Caveat:** this is exact translation-invariant restriction without blocking
  or scalar factors, matching the formalized wire-ring sector theorem.

## Bridge contraction and exchange

### `TNLean.Network.Bridge.IsBasic`

- **Declaration:** `TNLean.Network.Bridge.IsBasic A`, for a slice family
  `A : TNLean.Network.Bridge.Slices R r m n` over a commutative ring `R`.
- **Defined in:** `TNLean/Network/Bridge/Pivot.lean`.
- **Meaning:** every entry of `A` lies in $\{0, 1, -1\}$, and some slice `l : Fin r`
  contains the `m × m` identity matrix as a column submatrix.
- **Source:** auxiliary integral-pivot invariant for castling in the bridge
  graph of arXiv:2212.09794v2 (blueprint `def:network_bridge`).
- **Sanctioned bridge:** used in `TNLean.Network.Bridge.HasSplitInjection` so
  that reflection (`TNLean.Network.Bridge.HasSplitInjection.reflect`) preserves
  ternary integral entries and an identity minor without divisions.
- **Caveat:** `IsBasic` is strictly stronger than full row rank over a field;
  do not treat an arbitrary full-rank slice family as `IsBasic`.

### `TNLean.Network.Bridge.IsInCone`

- **Declaration:** `TNLean.Network.Bridge.IsInCone r p q`, for natural numbers
  `r p q : ℕ`.
- **Defined in:** `TNLean/Network/Bridge/Bridge.lean`.
- **Meaning:** the quadratic inequality $p^2 + q^2 \le r p q$ holds; when
  $0 < q \le p$ and $r \ge 2$, this is the integral form of the symmetric region
  $p/q \le (r + \sqrt{r^2 - 4})/2$.
- **Source:** arXiv:2212.09794v2, Conjectures 1.4, 3.14, and 3.15 (blueprint
  `def:network_bridge`, `thm:bridge_rank`).
- **Sanctioned bridge:** `TNLean.Network.Bridge.symmetric` constructs
  `TNLean.Network.Bridge.HasSplitInjection` whenever both endpoint pairs satisfy
  `IsInCone` and $p s \le t q$; `TNLean.Network.Bridge.isGreatest_ranks_minCut`
  turns this into attainment of `TNLean.Network.Bridge.minCut` in
  `TNLean.Network.Bridge.ranks` over every field.

### `TNLean.Network.Bridge.HasSplitInjection`

- **Declaration:** `TNLean.Network.Bridge.HasSplitInjection R r p q s t`, for a
  commutative ring `R` and dimensions `r p q s t : ℕ`.
- **Defined in:** `TNLean/Network/Bridge/Castling.lean`.
- **Meaning:** there exist slice families `A : TNLean.Network.Bridge.Slices R r q p`
  and `B : TNLean.Network.Bridge.Slices R r s t` and a matrix `D` over `R` such
  that `TNLean.Network.Bridge.IsBasic A`, `TNLean.Network.Bridge.IsBasic B`, and
  `D * TNLean.Network.Bridge.channel A B = 1`.
- **Source:** integral induction invariant for the bridge-graph attainment of
  arXiv:2212.09794v2, Conjectures 1.4 and 3.14 (blueprint `def:network_bridge`,
  `lem:bridge_reflection`).
- **Sanctioned bridge:** `TNLean.Network.Bridge.symmetric` establishes
  `HasSplitInjection` across the symmetric cone by repeated castling
  (`TNLean.Network.Bridge.HasSplitInjection.reflect`), and over any field
  `TNLean.Network.Bridge.HasSplitInjection.attains` deduces
  `p * s ∈ TNLean.Network.Bridge.ranks K r p q s t`.
- **Caveat:** `HasSplitInjection` is strictly stronger than mere injectivity or
  rank attainment of `TNLean.Network.Bridge.channel A B`: it bundles ternary
  `TNLean.Network.Bridge.IsBasic` witnesses with identity minors and an explicit
  left inverse `D` over `R` so castling works over arbitrary commutative rings
  (and hence arbitrary characteristic).

### `TNLean.Network.Bridge.Exchange.IsWrap`, `IsOffset`, and `IsAdjacent`

- **Declarations:** `TNLean.Network.Bridge.Exchange.IsWrap i o`,
  `TNLean.Network.Bridge.Exchange.IsOffset i o`, and
  `TNLean.Network.Bridge.Exchange.IsAdjacent i o`, for input index `i` of size
  `(q + a) × s` and output index `o` of size `q × (s + b)`.
- **Defined in:** `TNLean/Network/Bridge/Diagonals.lean`.
- **Meaning:** `IsWrap` reduces the first coordinate modulo `q` and transfers
  the quotient into the second register ($o_1 = i_1 \bmod q$,
  $o_2 = i_2 + s \lfloor i_1 / q \rfloor$); `IsOffset` shifts both coordinates
  by $(a, b)$ while excluding the first $\gcd(a, q)$ residue outputs
  ($o_1 + a = i_1$, $\gcd(a, q) \le o_1$, $o_2 = i_2 + b$); and `IsAdjacent` is
  their disjoint union (`IsWrap i o ∨ IsOffset i o`), recording the nonzero
  support of the exchange map between rectangles.
- **Source:** division-free rectangular exchange construction for the bridge
  contraction (blueprint `lem:bridge_exchange`).
- **Sanctioned bridge:** `TNLean.Network.Bridge.Exchange.IsOffset.not_wrap`
  shows the two relations are disjoint, and
  `TNLean.Network.Bridge.Exchange.expose` proves that every nonempty subset of
  inputs has an output receiving a unique input, giving division-free
  triangular elimination over any commutative ring.
- **Caveat:** these predicates describe the specific combinatorial support of
  the exchange construction in `TNLean/Network/Bridge/Exchange.lean`, not
  arbitrary bipartite adjacency.

## Network routing and universality at powers

### `TNLean.Network.Routing.Graph.Admissible` and `PassesPartitions`

- **Declarations:** `TNLean.Network.Routing.Graph.Admissible G a z` and
  `TNLean.Network.Routing.Graph.PassesPartitions G a`, for a finite multigraph
  `G : TNLean.Network.Routing.Graph V E` with physical bit-exponents `a : V → ℕ`
  and source vertex `z : V`.
- **Defined in:** `TNLean/Network/Routing/Cuts.lean`.
- **Meaning:** `Admissible G a z` states that every vertex set `S` excluding `z`
  satisfies $\sum_{i \in S} a_i \le \operatorname{cut}(S)$; `PassesPartitions G a`
  states that every partition of the vertex set has a part `A` with
  $\sum_{i \notin A} a_i \le \operatorname{cut}(A)$.
- **Source:** combinatorial cut-and-partition conditions for single-vertex
  routing on a multigraph (blueprint `def:network_powers`, `lem:network_source`).
- **Sanctioned bridge:** `TNLean.Network.Routing.Graph.exists_source_iff` proves
  `(∃ z, G.Admissible a z) ↔ G.PassesPartitions a`, and
  `TNLean.Network.Routing.Graph.exists_flow_iff` equates `PassesPartitions` with
  existence of an integral flow `TNLean.Network.Routing.Graph.Supplies`.

### `TNLean.Network.Routing.Graph.Bounded` and `Supplies`

- **Declarations:** `TNLean.Network.Routing.Graph.Bounded G f` and
  `TNLean.Network.Routing.Graph.Supplies G a z f`, for a signed integer flow
  `f : E → ℤ` and source vertex `z : V`.
- **Defined in:** `TNLean/Network/Routing/Flow.lean`.
- **Meaning:** `Bounded G f` enforces $|f(e)| \le \operatorname{width}(e)$ on
  every edge; `Supplies G a z f` adds exact demand satisfaction
  `G.net f i = a i` at every vertex `i ≠ z`.
- **Source:** integral max-flow routing to a single variable vertex (blueprint
  `def:network_powers`, `lem:network_source`).
- **Sanctioned bridge:** `TNLean.Network.Routing.Graph.admissible_of_supplies`
  and `TNLean.Network.Routing.Graph.supplies_of_admissible` equate `Supplies`
  with `Admissible` at a fixed source `z`; `TNLean.Network.Routing.Graph.Supplies.oneTable`
  realizes any supplying flow as `TNLean.Network.Routing.Graph.OneTable` over
  every commutative semiring.

### `TNLean.Network.Routing.Graph.OneTable`

- **Declaration:** `TNLean.Network.Routing.Graph.OneTable G a R z f`, for a
  commutative semiring `R`, source vertex `z : V`, and signed wire widths
  `f : E → ℤ`.
- **Defined in:** `TNLean/Network/Routing/Powers.lean`.
- **Meaning:** `G.Bounded f` holds and every target array `A : Config a → R` is
  represented **exactly** as `contract (T A) = A` while every site tensor at
  `i ≠ z` is fixed independent of `A`.
- **Source:** single-table exact representation along fixed directed wires
  (blueprint `def:network_powers`, `lem:network_representation`,
  `thm:network_powers`).
- **Sanctioned bridge:** `TNLean.Network.Routing.Graph.OneTable.dense` deduces
  `TNLean.Network.Routing.Graph.DenseContractions`, and over `ℂ`
  `TNLean.Network.Routing.Graph.OneTable.isUniversalAt` pads the wire tensors to
  `TNLean.Network.Routing.Graph.IsUniversalAt`.
- **Caveat:** `OneTable` fixes a specific bounded wire allocation `f` and all
  tensors away from `z`, and demands exact equality rather than dense image.

### `TNLean.Network.Routing.Graph.DenseContractions`

- **Declaration:** `TNLean.Network.Routing.Graph.DenseContractions G a R`, for a
  topological commutative semiring `R`.
- **Defined in:** `TNLean/Network/Routing/Powers.lean`.
- **Meaning:** there exists a bounded signed wire allocation `f` whose
  contraction map has dense range in `Config a → R`, allowing **every** site
  tensor to vary with the target array.
- **Source:** density test for tensor-network expressivity (blueprint
  `def:network_powers`, `thm:network_powers`).
- **Sanctioned bridge:** over `ℂ`,
  `TNLean.Network.Routing.Graph.denseRange_fullContract_iff` equates
  `DenseContractions` with `DenseRange (G.fullContract a)`. At any power `n`
  with `Fintype.card V < 2 ^ n`,
  `TNLean.Network.Routing.Graph.dense_power_iff_flow` and
  `TNLean.Network.Routing.Graph.power_test` upgrade density at that single power
  to an integral flow and `OneTable` at **every** power `m : ℕ` (including `m = 1`).
- **Caveat:** density allows all site tensors to vary and asks only for
  approximate representation; the reverse implication back to `OneTable` or
  `IsUniversalAt` is conditional on the power bound `Fintype.card V < 2 ^ n` and
  does not hold unconditionally at `n = 1`.

### `TNLean.Network.Routing.Graph.IsUniversalAt`

- **Declaration:** `TNLean.Network.Routing.Graph.IsUniversalAt G a z`, for a
  source vertex `z : V`.
- **Defined in:** `TNLean/Network/Routing/FullBonds.lean`.
- **Meaning:** every complex array `x : Config a → ℂ` is represented **exactly**
  as `G.fullContract a (A x) = x` on the full prescribed bond alphabets while
  every tensor at `i ≠ z` stays fixed independent of `x`.
- **Source:** exact single-vertex universality on full bond dimensions
  (blueprint `def:network_powers`, `thm:network_powers`).
- **Sanctioned bridge:** `TNLean.Network.Routing.Graph.OneTable.isUniversalAt`
  lifts `OneTable` over `ℂ` to `IsUniversalAt`, and
  `TNLean.Network.Routing.Graph.full_power_test` proves that when
  `Fintype.card V < 2 ^ n`, density of `(G.power n).fullContract` is equivalent
  to the existence of a single vertex `z` where `(G.power m).IsUniversalAt`
  holds for every `m : ℕ`.
- **Caveat:** unlike `DenseContractions` / `DenseRange (G.fullContract a)`,
  `IsUniversalAt` requires exact surjectivity with all tensors away from `z`
  fixed; equivalence with density holds only via the power bound
  `Fintype.card V < 2 ^ n`.

## PEPS boundary angles, gluing, and box-weight gap criteria

### `TNLean.PEPS.Overlap.IsFactorization` and `HasFactorization`

- **Declarations:** `TNLean.PEPS.Overlap.IsFactorization M S T B ε` and
  `TNLean.PEPS.Overlap.HasFactorization M ε`, for a middle-region open map
  `M : (L → E → R → ℂ) →ₗ[ℂ] H`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Gap/BoundaryFactorization.lean`.
- **Meaning:** `IsFactorization M S T B ε` asserts that the Gram form
  `⟪M x, M y⟫_ℂ` is approximated within relative error `ε * ‖M x‖ * ‖M y‖` by
  the factored pairing `∑ l, ⟪T (onLeft S x l), B (y l)⟫_ℂ`, together with the
  support condition `B = T` or `T` vanishing on the kernel of the right
  marginal of `M`. `HasFactorization M ε` existentially quantifies `S, T, B`.
- **Source:** single-boundary factorization criterion (blueprint
  `def:peps_one_boundary`, `thm:peps_one_boundary`).
- **Sanctioned bridge:** `TNLean.PEPS.Overlap.IsFactorization.overlap` bounds
  the physical Friedrichs projection defect by `ε` for every pair of exterior
  tensors; `TNLean.PEPS.Overlap.HasFactorization.hasCorrection` and
  `TNLean.PEPS.Overlap.HasFactorization.splitsRows` imply the fixed-right
  correction and exact row-splitting predicates;
  `TNLean.PEPS.Overlap.Probe.exact_iff_factorization` equates `HasFactorization M 0`
  with `TNLean.PEPS.Overlap.Probe.Exact M`.
- **Caveat:** for singular `M`, the `support` disjunct is load-bearing;
  dropping it allows zero relative error on the factored form without
  controlling the physical projection angle.

### `TNLean.PEPS.Overlap.SplitsRows`, `Glues`, and `IsNest`

- **Declarations:** `TNLean.PEPS.Overlap.SplitsRows K Y` and
  `TNLean.PEPS.Overlap.Glues M C A` in
  `TNLean/PEPS/ParentHamiltonian/Gap/BoundaryKernel.lean`;
  `TNLean.PEPS.Overlap.IsNest K`, `TNLean.PEPS.Overlap.HasRankOne K`, and
  `TNLean.PEPS.Overlap.FullColumn K` in
  `TNLean/PEPS/ParentHamiltonian/Gap/BoundaryNest.lean`.
- **Meaning:** `SplitsRows K Y` asserts existence of an oblique projection `T`
  onto `Y` preserving row constraints `K` (`TNLean.PEPS.Overlap.PreservesRows`);
  `Glues M C A` asserts exact intersection of the left and right contracted
  spaces (`(both A C).map (contract M) = (left A).map (contract M) ⊓ (right C).map (contract M)`);
  `IsNest K` asserts that `K` is generated by product vectors whose right fibres
  form a chain.
- **Source:** exact gluing without angle bounds and closed-separator kernel
  classification (blueprint `thm:peps_kernel_test`, `thm:peps_nest`).
- **Sanctioned bridge:** `TNLean.PEPS.Overlap.Glues.of_splitsRows` and
  `TNLean.PEPS.Overlap.glues_all_iff_testLeft` characterize universal left
  gluing at fixed `C` via `SplitsRows`;
  `TNLean.PEPS.Overlap.glues_all_iff_isNest` equates universal gluing for a
  closed separator with `IsNest`.
- **Caveat:** `Glues` tests algebraic intersection (`δ < 1` for a single fixed
  pair `(A, C)`), which is strictly weaker than a uniform strict angle bound
  over varying exteriors (`TNLean.PEPS.Overlap.Robust.Uniform`).

### `TNLean.PEPS.Overlap.HasCorrection` and `Angle`

- **Declarations:** `TNLean.PEPS.Overlap.HasCorrection M C ε` and
  `TNLean.PEPS.Overlap.Angle M C A ε`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Gap/BoundaryOptimizer.lean`.
- **Meaning:** `Angle M C A ε` asserts
  `‖U.starProjection ∘L V.starProjection - W.starProjection‖ ≤ ε` for the
  contracted left, right, and joint spaces `U, V, W`; `HasCorrection M C ε`
  asserts existence of a single linear projection `T` onto `rightSpace C`
  satisfying `(1 - ε ^ 2) * ‖column M γ (x - T ∘ x)‖ ^ 2 ≤ ‖column M γ x‖ ^ 2`.
- **Source:** optimal uniform angle for fixed right exterior `C` (blueprint
  `thm:peps_optimal_angle`).
- **Sanctioned bridge:** `TNLean.PEPS.Overlap.hasCorrection_iff_all` proves
  that for `0 ≤ ε < 1`, `HasCorrection M C ε` holds iff `Angle M C A ε` holds
  for all finite left exteriors `A`; `TNLean.PEPS.Overlap.HasCorrection.splitsRows`
  recovers exact gluing at `ε < 1`.

### `TNLean.PEPS.Overlap.Probe.Exact`, `IsRecovery`, and `MarginalsLE`

- **Declarations:** `TNLean.PEPS.Overlap.Probe.Exact M`,
  `TNLean.PEPS.Overlap.Probe.IsRecovery M S`, and
  `TNLean.PEPS.Overlap.Probe.MarginalsLE M a b`.
- **Defined in:** `TNLean/PEPS/ParentHamiltonian/Gap/BoundaryProbe.lean`.
- **Meaning:** `TNLean.PEPS.Overlap.Probe.Exact M` asserts exact commutativity/gluing
  `(U M).starProjection ∘L (V M).starProjection = (W M).starProjection` on the
  identity exterior probe; `IsRecovery M S` states the normal equations
  `G_E S = G_LE`; `MarginalsLE M a b` bounds the left and right marginal Gram
  forms of `M`.
- **Source:** universal exact gluing and quantitative recovery via the
  identity probe (blueprint `thm:peps_identity_probe`,
  `thm:peps_identity_probe_stability`).
- **Sanctioned bridge:** `TNLean.PEPS.Overlap.Probe.exact_iff_factorization`
  and `TNLean.PEPS.Overlap.Probe.Exact.all_attachments` upgrade identity-probe
  exactness to zero-error gluing for all exterior pairs.

### `TNLean.PEPS.Overlap.Robust.Uniform`, `HasAverage`, `Sectors`, `BinaryGlues`, `GluesAll`, and `HasSection`

- **Declarations:** `TNLean.PEPS.Overlap.Robust.Uniform M ε`,
  `TNLean.PEPS.Overlap.Robust.Residual`, `TNLean.PEPS.Overlap.Robust.Distortion`,
  and `TNLean.PEPS.Overlap.Robust.Reduction.Test` in `BoundaryRobust.lean`;
  `TNLean.PEPS.Overlap.Robust.HasAverage C B`,
  `TNLean.PEPS.Overlap.Robust.HasEntries`, and
  `TNLean.PEPS.Overlap.Robust.TraceLift` in `BoundaryAveraging.lean`;
  `TNLean.PEPS.Overlap.Robust.Sectors C B S` in `BoundarySectors.lean`;
  `TNLean.PEPS.Overlap.Robust.GluesThrough` in `BoundaryMask.lean`;
  `TNLean.PEPS.Overlap.Robust.BinaryGlues M` in `BoundaryWitness.lean`;
  `TNLean.PEPS.Overlap.Robust.GluesAll M` in `BoundaryStack.lean`;
  `TNLean.PEPS.Overlap.Robust.HasSection M C f` in `BoundarySections.lean`.
- **Meaning:** `Uniform M ε` requires `Angle M C A ε` for every finite pair
  of exterior tensors `(A, C)`; `HasAverage C B` asks for a finite unital
  averaging map `X ↦ ∑ i, a i * X * b i` with factors in `C` landing in `B`;
  `Sectors C B S` records a simultaneous semisimple sector algebra `S ≤ C` with
  `commutant S ≤ B`; `BinaryGlues M` requires exact gluing after arbitrary
  `{0, 1}` spectator coordinate deletions (`GluesThrough` at degree `1`);
  `GluesAll M` requires exact gluing for every finite exterior pair;
  `HasSection M C f` requires a row-preserving section recovering selected
  columns `f`.
- **Source:** characterization of robust PEPS separators (blueprint
  `def:peps_robust_average`, `thm:peps_robust_gluing`, `thm:peps_robust_sectors`,
  `thm:peps_robust_mask`, `thm:peps_tensor_stable`, `thm:peps_sections`,
  `lem:peps_couple`, `thm:peps_square`).
- **Sanctioned bridge:** `TNLean.PEPS.Overlap.Robust.robust_iff`,
  `TNLean.PEPS.Overlap.Robust.robust_iff_sectors`,
  `TNLean.PEPS.Overlap.Robust.robust_iff_binary`,
  `TNLean.PEPS.Overlap.Robust.robust_iff_stable`,
  `TNLean.PEPS.Overlap.Robust.robust_iff_square`, and
  `TNLean.PEPS.Overlap.Robust.robust_iff_sections` establish full equivalence
  between `∃ ε < 1, Uniform M ε`, `HasAverage` on the effective pencil,
  semisimple `Sectors`, `BinaryGlues`, stacking stability of `GluesAll`,
  `GluesAll (stack M M)` in physical coordinates, and existence of sections
  on three nested sets of columns of one right tensor.
- **Caveat:** `GluesAll M` alone does **not** imply `∃ ε < 1, Uniform M ε`;
  on two copies the exteriors may couple the two layers arbitrarily.
  `TNLean.PEPS.Overlap.Robust.Reduction.square_tests` reduces the square
  criterion to three specified exterior pairs.

### `TNLean.PEPS.Overlap.Triplet.Separates`, `PairBound`, and `StripCover` gap predicates

- **Declarations:** `TNLean.PEPS.Overlap.Triplet.Separates g Γ` in
  `BoundaryContraction.lean`; `TNLean.PEPS.Overlap.Triplet.HasFactorization`,
  `TNLean.PEPS.Overlap.Triplet.HasCorrection`,
  `TNLean.PEPS.Overlap.Triplet.Splits`, and
  `TNLean.PEPS.Overlap.PairBound A D F ε` in `RegionOverlap.lean`;
  `TNLean.PEPS.Overlap.StripCover.HasFactorizations`, `HasBounds`, and
  `HasSplittings` in `StripGap.lean`;
  `TNLean.PEPS.Overlap.StripCover.HasBoxes` and `InjectiveSeams` in
  `FinitePatches.lean`; `TNLean.PEPS.Overlap.Triplet.LocalPerimeter` and
  `TNLean.PEPS.Overlap.StripCover.LocalPerimeters` in `BoundaryPerimeter.lean`.
- **Meaning:** `PairBound A D F ε` packages exact right-kernel splitting
  (`Splits`) together with the physical Friedrichs angle bound `≤ ε` between
  `ground A D` and `ground A F`. The `StripCover` predicates lift these
  pairwise tests along consecutive strips (`HasBounds`, `HasFactorizations`,
  `HasSplittings`), bounded-height rectangles (`HasBoxes`), short injective
  seams (`InjectiveSeams`), or per-site boundary Hamiltonian locality
  (`LocalPerimeters`).
- **Source:** regional, strip, and finite-patch bulk parent-Hamiltonian gaps
  (blueprint `cor:peps_one_boundary_gap`, `thm:peps_strip_comparison`,
  `thm:peps_perimeter_width`, `thm:peps_finite_boundary`).
- **Sanctioned bridge:** `TNLean.PEPS.Overlap.PairBound.of_correction`,
  `TNLean.PEPS.Overlap.PairBound.of_factorization`,
  `TNLean.PEPS.Overlap.StripCover.open_bulk_gap`,
  `TNLean.PEPS.Overlap.StripCover.finite_bulk_gap`, and
  `TNLean.PEPS.Overlap.StripCover.factorizations_of_perimeters`.
- **Caveat:** `finite_bulk_gap` certifies a gap above the possibly degenerate
  grid ground space; uniqueness of the ground state additionally uses
  `HasSplittings` or `InjectiveSeams` (`TNLean.PEPS.Overlap.StripCover.finite_unique_gap`).

### `TNLean.PEPS.BoxWeights.Weights.Budget`, `TNLean.PEPS.BoxWeights.Torus.Test`, and `TNLean.PEPS.Plaquette.Test`

- **Declarations:** `TNLean.PEPS.BoxWeights.Weights.Budget W B` in
  `TNLean/PEPS/ParentHamiltonian/Gap/BoxWeights.lean`;
  `TNLean.PEPS.BoxWeights.Torus.Test ℓ w a S q k ε` and
  `TNLean.PEPS.BoxWeights.Torus.Separate` in `BoxTorus.lean`;
  `TNLean.PEPS.Plaquette.Test w a S q k` and `TNLean.PEPS.Plaquette.Far` in
  `Plaquette.lean`.
- **Meaning:** `TNLean.PEPS.BoxWeights.Weights.Budget W B` bounds the consecutive-bond and common-head
  coefficient losses of a `d`-dimensional box weight array `W` by `B`;
  `TNLean.PEPS.BoxWeights.Torus.Test` and `TNLean.PEPS.Plaquette.Test` record the self, near/corner, and
  far/disjoint overlap inequalities for a weighted family of translated boxes or
  open-boundary 2D plaquettes whose commutation structure is governed by
  `TNLean.PEPS.BoxWeights.Torus.Separate` and `TNLean.PEPS.Plaquette.Far`.
- **Source:** higher-dimensional box-weight lower bounds and open-boundary
  plaquette gap criteria (blueprint `def:peps_box_coefficients`,
  `thm:peps_box_lower_bound`, `thm:peps_box_torus`, `thm:peps_plaquette_test`,
  `thm:peps_plaquette_gap`).
- **Sanctioned bridge:** `TNLean.PEPS.BoxWeights.Weights.threshold_lower_bound`
  and `TNLean.PEPS.BoxWeights.Torus.Test.gap` connect box-weight budgets to
  periodic torus spectral gaps; `TNLean.PEPS.Plaquette.gap` converts
  `TNLean.PEPS.Plaquette.Test` into an open-boundary bulk spectral gap above the kernel.

### `MPSTensor.IsRefinementIsometry` and `MPSTensor.LayerCycles.Schedule`

- **Declarations** in `MPS/FundamentalTheorem/Refinement/Prescribed.lean`
  and `LayerSchedule.lean`, extending `MPSTensor.IsPRefinable` and
  `MPSTensor.IsPDivisibleChannel` in `Defs.lean`.
- **Meaning** An isometry `W` realizes a refinement when a single fine
  tensor, of arbitrary bond dimension, gives the encoded vectors at all
  positive ring lengths. Its physical alphabet can differ from the coarse
  one. A schedule permutes equally labelled layers in cycles of length
  `p` with one marked layer per cycle.
- **Source** Blueprint `def:periodic_fine_site` and `def:periodic_layer_schedule`.
- **Sanctioned bridge** `MPSTensor.exists_refinementIsometry_iff_exists_cp_root`
  tests both alphabet bounds for a periodic tensor. The equal-alphabet
  construction is `MPSTensor.isPRefinable_layerProduct_of_dvd_fibers`.

### `MPSTensor.LayerCut.HasLeftMultiplier` and `MPSTensor.LayerCut.IsInvolutionMixture`

- **Declarations** in `KrausStabilizer.lean` and `InvolutionMixture.lean`.
- **Meaning** A nonscalar left multiplier preserves the Kraus span. An
  involution mixture is a convex combination of two commuting channels
  whose squares are the identity.
- **Source** Blueprint `def:periodic_kraus_multiplier`.
- **Sanctioned bridge** `MPSTensor.LayerCut.rank_two_divisible_iff` decides
  a cut into nonunitary channels. `MPSTensor.LayerCut.IsInvolutionMixture.odd_root`
  supplies identical steps for odd orders.

### `MPSTensor.LayerCut.HasProductGrid`, `MPSTensor.LayerCut.CoversGrid`, `MPSTensor.LayerCut.Splits` and `MPSTensor.LayerCut.FitsBond`

- **Declarations** in `ProbeGrid.lean`, `ProductTest.lean` and `BondCut.lean`.
- **Meaning** The diagonal entries between two invertible matrices are
  product probes on qubits. The list of probes contains a Cartesian grid
  with at least three values per coordinate. A split allocates whole
  qubits to the two factors. Fitting a bond asks for a common intermediate
  dimension in a simultaneous factorization of all two-register letters.
- **Source** Blueprint `def:periodic_probe_grid`.
- **Sanctioned bridge** `MPSTensor.LayerCut.gridTensor_factors_iff` gives
  every completely positive cut. `MPSTensor.LayerCut.HasProductGrid.rank_profile_iff`
  determines all channel rank lists.

### `MPSTensor.ReflectionShift.IsSelectedMode`

- **Declaration** in `MPS/Examples/LayerRefinement/Spectrum.lean`.
- **Meaning** A mode of the squared transfer satisfies
  `‖μ‖ + |μ.im| ≤ 1`. On the unit circle the representative is the
  identity, and in the upper half-plane it is the diagonal clock.
- **Source** Blueprint `lem:periodic_stack_clocks`.
- **Sanctioned bridge** `MPSTensor.ReflectionShift.span_isSelectedMode`
  and `MPSTensor.ReflectionShift.mem_clock_span` isolate the clock spaces.
