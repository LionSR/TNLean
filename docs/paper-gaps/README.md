# Paper-Gap Notes

This directory records places where the formal development needs more detail
than the cited source paper states locally. A note should identify the exact
source passage, state the mathematical input in paper notation, and then name
the current formal boundary.

- `wolf_thm6_12_abstract_schwarz_fixed_points.tex` records the former
  Kraus-only scope restriction in the source-labelled fixed-point algebra
  theorem, its resolution by an abstract positive unital Schwarz-map lemma,
  and the remaining reduction from a full-rank fixed point to an explicitly
  chosen positive-definite invariant weight.

For string order in arXiv:0802.0447:

- `pgwsvc08_string_order_scalar_phase.tex` (false source claim, resolved)
  gives a nondegenerate canonical counterexample to the literal existential
  Theorem 1, and states the explicit projective and phase-retaining corrections.
- `pgwsvc08_string_order_virtual_boundary.tex` records the physical versus
  virtual endpoint comparison, now including exact D²-site realization and
  Hermitian product endpoints for every individual middle length. The physical
  reduced-state symmetry assertion is tracked separately.

For the Fibonacci string-net example of arXiv:1511.08090:

- `bmwshv17_fibonacci_block_entries_provenance.tex` records that the source
  prints the Fibonacci F-symbols but no numeric entries of the two operator
  blocks, the placement of the F-symbols used for the blocks, that on edge
  label `τ` a diagonal bond similarity relates the source's G-symbol tensor to
  these blocks, that at edge label `1` the same similarity fixes the source's
  letters, which are diagonal matrix units, so the source's blocks satisfy the
  Fibonacci fusion rules on the full alphabet (the former scope restriction to
  edge label `τ` is resolved), and that the review's prefactor `1/√(d_A d_D)` gives the congruence
  `W^{-1/2} O W^{-1/2}`, which contradicts the review's own fusion statement in
  the orthonormal basis (a Local fix, together with the review's garbled
  F-symbol selection rule).
- `bmwshv17_joint_block_left_inverse.tex` records that the simultaneous left
  inverse of the labelled blocks used to extract the F-symbols does not follow
  from injectivity of each block, gives a two-block counterexample at physical
  dimension two, and names joint one-site independence as the missing
  hypothesis, and records its elimination after blocking for normal blocks
  that are pairwise inequivalent up to a nonzero scalar.

- `bmwshv17_fibonacci_projector_positive_length.tex` records that the source
  asks for the projector identity `P_L^2 = P_L` at every length `L`, that at
  `L = 0` the periodic operators are the bond dimensions `2` and `3` and
  `P_0 = (2 + 3φ)/(2 + φ)` is neither `0` nor `1`, that the fusion rule and
  unit laws derived from it fail there as well, and that the empty chain is
  excluded as a degenerate reading.

For the project Ising bond-object twist motivated by arXiv:1606.00608:

- `tnlean_ising_three_object_twist_scope.tex` records the four channels of the
  forty-dimensional local product and distinguishes this compression from
  the unformalized literal round-45B boundary tensors of dimensions
  forty-eight and sixty-four.

For the Kitaev chain of arXiv:2011.12127, Appendix A:

- `rmp_kitaev_chain_bosonic_scope.tex` (scope restriction, resolved) records
  the former bosonic-only restriction on the Kitaev-chain fixed point and its
  resolution via `TNLean/MPS/Examples/KitaevChain/GradedMPS.lean`: the
  $\mathbb{Z}_2$-graded MPS formalism of arXiv:1610.07849 (even graded tensors,
  even/odd periodic contractions, physical parity eigenvalues, fermionic
  translation sign rules, graded irreducibility, and even/odd graded
  injectivity), odd-type graded injectivity and vanishing even-parity
  contraction of `MPSTensor.kitaevTensor`, parity mixing of the bosonic
  summands `a_±`, and the parity-preserving unitary reduction of two stacked
  Kitaev chains to the bond-dimension-two even-type graded-injective tensor
  `{1, -iσz, -iσx, Y}`.

For the SPT fixed points of arXiv:2011.12127, Section III.A:

- `rmp_spt_fixed_point_tensor.tex` (false source claim) records that the
  printed zero-correlation-length tensor for a 2-cocycle and a 1-cocycle has
  letters commuting with the printed gauges, so for a nontrivial group
  (`|G| > 1`) it is not normal and its transfer map is not of rank one, and that
  the formalized fixed point is the dimer tensor `D^{-1/2}|a⟩⟨b|` with the
  physical action `φ(g) W_gᵀ ⊗ W_g⁻¹`, which for `D ≥ 1`
  realizes the prescribed class and gives the blocked cluster tensor for
  `Z₂ × Z₂`.
- `spc11_uniform_gap_injective_scope.tex` (scope restriction, resolved) records
  that the uniform parent-Hamiltonian gap of arXiv:1010.3732, Appendix A, was
  first formalized only for continuous compact families of one-site injective
  tensors with the canonical two-site interaction, and that compact multiblock
  families, continuous positive interactions, and the source's blocked
  isometric deformation now cover the source path, using finite-range Knabe
  windows in place of Nachtergaele's estimate.
- `spc11_spt_classification_continuous_realization.tex` (scope restriction,
  resolved) compares the exact MPS phase condition and the injective endpoint
  domain with the classification of arXiv:1010.3732, Section II.F. The former
  continuous-ambient-tensor hypothesis is removed via
  `MPSTensor.PointwiseExactMPSGroundPath` and
  `MPSTensor.IsSamePointwiseExactMPSGappedPhase` using variational ground-line
  closedness (`HermitianGroundLineLimit.lean`), completing the source-faithful
  SPT classification in `PointwiseExactMPSPhase.lean`.
- `spc11_isometric_symmetry_unitary_virtual.tex` (scope restriction, resolved)
  records that preservation of an on-site symmetry along the isometric
  deformation of arXiv:1010.3732 was first derived from exact symmetry of the
  matrix product vectors. Comparing summed word traces of lengths one, two and
  three shows that the phases of a symmetry up to a phase are powers `c^N` of
  one unimodular scalar, and rescaling by `c̄` reduces to the exact case, so
  the derivation now holds for one or several jointly injective blocks in the
  printed standard form under symmetry up to a phase.
- `rmp_spt_fixed_point_supplied_representation.tex` (scope restriction, resolved)
  records that the formal fixed point takes a projective representation as input,
  whereas the source starts from the 2-cocycle alone. For finite groups the twisted
  regular representation on `ℂ^G` supplies a unitary representation whose factor
  system lies in the class of the cocycle, and the fixed point built from it
  realizes that class.
- `rmp_spt_fixed_point_trivial_character.tex` (scope restriction, resolved)
  records the extension from exact vector invariance to symmetry up to an
  arbitrary character. The length-`N` vector has phase `φ(g)^N`, and the same
  character is retained in virtual-class uniqueness and finite-group realization.
- `rmp_spt_fixed_point_onsite_scope.tex` (scope restriction, resolved) records
  the mixed-symmetry extension of the corrected dimer fixed point. Time reversal
  and reflection act on tensor letters and finite chains, with phase twist
  `β = t` and virtual twist `α = t + r`. Every pair of twisted U(1) cocycles of a
  finite group has a fixed-point representative with the prescribed character
  and virtual factor system; its virtual U(1) cohomology class is independent
  of the unitary gauge. This does not establish mixed-symmetry gapped interpolation.

For the two-dimensional PEPS examples of arXiv:2011.12127, Appendix A:

- `rmp_peps_examples_small_torus.tex` (scope restriction, resolved) records
  the former `w, h >= 3` simple-graph restriction for the RMP Appendix A
  PEPS examples, now closed on `TorusLabelledBond width height` for all
  `w, h >= 1` (GHZ, cluster, CZX, classical Gibbs, AKLT, RVB with the
  2x3 orientation contrast, and dual quantum double) and on
  `HoneycombLabelledBond width height` for all `w >= 2` and even `h >= 2`
  (3 distinct incident bonds per site, commuting stabilizers, unique
  ground state) in `TNLean/PEPS/Examples/Multigraph/`.
- `rmp_honeycomb_cluster_peps.tex` (local correction, resolved) records that
  the printed honeycomb parent Hamiltonian, the sum of the terms `X Z Z Z`, has
  the common `-1` eigenvector as ground state, so the sign is reversed.
- `rmp_honeycomb_cluster_injectivity.tex` (false source claim, resolved) records
  that the honeycomb cluster PEPS, called injective by the source, has
  non-injective vertex tensors and a non-injective two-site blocked tensor,
  while blocking over hexagonal plaquettes gives injectivity and the
  Fundamental Theorem on the quotient triangular torus
  (`HoneycombPlaquettePartition.lean`, `HoneycombBlockedPEPS.lean`).
- `rmp_peps_czx_bond_orientation.tex` (false source claim, resolved) records
  that the printed CZX tensor, contracted with equal labels at the two ends
  of each bond (`czxLiteralPrintedPEPS`), chains qubits along diagonal loops
  rather than producing the plaquette state, and is formally refuted on
  every torus with `w, h >= 3` and concretely on the `3 x 3` torus (even up
  to a scalar multiple, via `czxZeroConfig`, `czxSinglePlaquetteConfig`, and
  `czxAntiDiagonalLoopConfig`) in
  `TNLean/PEPS/Examples/CZX/CZXLiteralOrientationCounterexample.lean`, while
  the plaquette state follows in `czxPEPS` when each bond identifies `(a, b)`
  at one end with `(b, a)` at the other.
- `rmp_peps_czx_boundary_chain.tex` (resolved) records the physical boundary
  identification for CZX regions on tori of width and height at least three
  across `CZXSimpleRegion*.lean`, `CZXArbitraryRegionDensity.lean`, and
  `CZXCylinderBoundary.lean`: exact arbitrary-region reduced density
  `ρ_R^norm = 2^(-|∂_plaq R|) P_R`, isometric boundary-to-bulk embedding
  `V_Rᴴ V_R = 1`, flat entanglement spectrum and exact Rényi/von Neumann
  entropies `|∂_plaq R| log 2`, arbitrary-region on-site symmetry intertwining,
  non-checkerboard open-region support equality (with explicit checkerboard
  corner separation `czxCheckerboardCorner`), disjoint-union factorization,
  full-width cylinder double-chain anomalous boundary symmetry
  `O_W(A) ⊗ O_W(A)`, and `2 × 2` plaquette parent-Hamiltonian uniqueness.
- `rmp_peps_quantum_double_g_isometry.tex` records that the formal notions of
  `G`-injectivity and `G`-isometry of arXiv:1001.3807 take the representation
  as a parameter and allow a positive factor in the isometry, because the
  printed quantum-double tensor is not normalized (factor `|G|`); that the
  quantum-double instance uses the right-regular representation, equivalent
  to the printed left-regular one; and that the review's statements about the
  contracted network are formalized on the torus: the primal tensor's
  symmetry under every irreducible representation as a pulling-through
  identity, and the coloring superposition as the equal-weight superposition
  of the Gauss-law configurations of trivial holonomy, the only sector the
  dual network reaches on a torus. It also records that stability of
  `G`-isometry under concatenation (Lemma 6.2) is formalized in one
  dimension and for the contraction of one link of two PEPS tensors, with
  the constants multiplying. Finally it records the scope of the physical
  entropy and local-equivalence results of Section 6: connected regular
  regions, contiguous simply connected torus regions with periods at least
  three, global twisted-sector checkerboard blocking plus depth-1 ambient
  physical parity-disentangler tiling and `w, h ≥ 2` parent ground-space /
  projector conjugation for the Kitaev toric-code PEPS
  (`KitaevGlobalPhysicalSupportTiling.lean`), full nonuniform labelled-bond
  parent classification directly on `ManyBody.Config Phys` for all `w, h ≥ 2`
  without zero-padding, unitarity, or `G`-isometry, and the exact odd-period
  Kitaev checkerboard bipartiteness no-go (`TorusLabelledNonuniformParent.lean`);
  period-1 self-loop incidence, approximate renormalization schemes, and the
  stated observable/region hypotheses remain open (while arbitrary regular-`G`,
  multiplicity-`r` regular, and unitary semi-regular `2 × 2` physical
  renormalization reductions are established in
  `scp10_two_by_two_regular_fixed_point.tex` and
  `scp10_twisted_two_by_two_regular_fixed_point.tex`).
- `scp10_g_isometric_commuting_parent_hamiltonian.tex` (scope restriction,
  resolved) records, for Lemma 6.11 and Theorem 6.12 of arXiv:1001.3807,
  that the operator `∑ tr[AⁱAʲ(AᵏAˡ)†] |ij⟩⟨kl|` of a `G`-isometric matrix
  product tensor is, up to the positive constant of the formal notion of
  `G`-isometry, the projector onto `𝒮₂`, so it is `1 - hᵢ` rather than the
  local term `hᵢ` the lemma names (local fix); and that the former
  simple-graph and `N ≥ 3` scope restrictions are now resolved in
  `TNLean/PEPS/ParentHamiltonian/Regular/RegularMultigraphParentCommutation.lean`
  for arbitrary finite directed multigraphs (including all positive-period
  square tori `w, h ≥ 1` and cycle multigraphs `N ≥ 1`, without
  surjectivity) and for nearest-neighbour MPS rings of every length `N : ℕ`
  (including the `N = 2` double-bond ring and `N = 1`).
- `rmp_peps_rvb_bond_vacuum.tex` (local correction) records that the
  printed `2 × 2` singlet matrix of the RVB tensor, extended by zero to the
  bond of dimension three, makes the tensor vanish, and that the formal
  tensor uses `Y ⊕ 1`, with bond state `|01) - |10) + |22)`.
- `rmp_chiral_gaussian_peps_bond_sign.tex` (local correction, resolved) records
  that the momentum-space bond covariance matrix `ω(k)` printed in
  arXiv:2011.12127, Appendix A (`TN-Review-main.tex`, lines 2548–2549), omits
  the off-diagonal minus sign in each `2 × 2` block, giving a Hermitian matrix
  squaring to `+1` rather than `-1`, and that the formalization uses the
  anti-Hermitian inverse bond covariance `ω(k) = -G_ω(k)` of arXiv:1405.0447
  (`resubmit_v05.tex`, lines 198–208).

For the MPU index of arXiv:1703.09188:

- `mpu_conjugation_example_r_side.tex` (local correction, resolved) puts the
  matrix `R` on the input of the shifted gate `v'` of the all-phases example
  under conjugation, as in Corollary `cor:sympl-to-orthogonal`.
- `mpu_czx_tensor_normalization.tex` records the checked failure of the literal
  normalized-Hadamard CZX tensor, and distinguishes the unnormalized blue
  tensors and physical Z gates of the 2025 diagram. The corrected
  Z-decorated tensor is formalized with its all-length unitarity, which
  resolves the note. The note also records that the
  bra-ket display of the CZX tensor in arXiv:2011.12127, Appendix A, repeats
  the normalized tensor, while the matrices printed there are its unnormalized
  rescaling, for which the claims of that passage hold, and that the printed
  matrices give the gate order opposite to the verbal description, a global
  sign `(-1)^N`, and that the review's main text calls the one-dimensional
  block of the square the identity where the appendix obtains `(-1)^N I`, a
  difference by the same sign that a rescaling of the tensor by `i` removes.

- `mpu_source_cut_orientation.tex` records the resolved correction of the first
  source cut from the transposed row-column convention to row $(i,\beta)$ and
  column $(\alpha,j)$. It fixes the product weight $I_d\otimes\rho$, the
  adjunction identities, the source gates $u$ and $v$, and the order-sensitive
  open, closed, tensor-product, and shift formulas. It also requires any
  source-gate work predating the correction to be revalidated from its current
  declaration, and it records that the printed weight $I_d\otimes\rho$ and the
  column-stacking transfer fixed pair differ by a transpose for non-diagonal
  $\rho$, which the source-$u$ Gram and complete source-$v$ network formulas
  carry on the inserted vector $|\rho^{\mathsf T})$ without changing the
  source gate's weight. In the source's diagonal canonical-form-II coordinates,
  $\rho^{\mathsf T}=\rho$ closes the retained source-$u$ contraction and proves
  $u^\dagger u=I$ for the supplied fixed pair.
- `mpu_standard_form_canonical_convention.tex` (local correction, resolved)
  records, from the source's standing canonical-form convention and its
  explicit "not necessarily in CF" qualifiers elsewhere, that a tensor in
  standard form is the two-site block of a simple canonical tensor, so the
  time-reversal and transposition criteria and the sign results apply to every
  such standard form without a further hypothesis.
- `mpu_standard_form_path_cross_section.tex` (clarification, resolved) records
  that the proof of the continuous standard form along a path cites the slice
  theorem of Montgomery and Yang, and that the formalization replaces it by a
  direct local cross-section of the local-unitary action on the gates, built
  from the nearest Kronecker product and the polar factor; the continuity of
  the second gate is read off the circuits on two and three blocks.
- `mpu_time_reversal_blocking_parity_route.tex` (local correction, resolved)
  records that the blocking parity of the time-reversal sign is proved, for
  arbitrary standard forms of the blocked tensors, through the intrinsic trace
  of the blocked periodic operators instead of the source's unwinding of its
  explicit blocked gates.
- `mpu_canonical_form_full_support.tex` (scope restriction, resolved)
  records that the reduced canonical-form-II representative must be
  constructed rather than inferred from bare canonical form, and resolves the
  full raw-tensor boundary at both the rank level and the source-factor/gate
  level. Entries whose source-labelled counterparts are proved under the
  canonical convention (the Index Theorem, source-rank constancy, the local
  time-reversal and transposition criteria, the time-reversal sign results,
  and `coruvSF`) are superseded and deleted. `RawBlockedSourceRanks.lean` and
  `RawBlockedTransient.lean` prove that raw blocked source ranks stabilize to
  the canonical-form-II ranks for every nonminimal MPU at all `k ≥ 3 D²`
  (including `k = D⁴` for every `D ≥ 1`) with sharp finite-`k` transient
  counterexamples (`D = 3, 4` and arbitrary nilpotent `D = m + 1`).
  `RawBlockedUnweightedObstruction.lean` shows sharply that one-sided
  `L`-unweighted source gates fail to be proportional to unitaries even when
  `R > 0` and raw ranks are stabilized (bond-2 bordered identity, all `k ≥ 1`),
  whereas `TwoSidedSourceFactors.lean`, `RawBlockedReducedCFII.lean`,
  `RawBlockedSourceFactorTransport.lean`, and
  `RawBlockedStandardFormTransport.lean` establish unconditional two-sided
  `(L, R)`-weighted raw blocked source-factor and gate transport across
  unequal bond dimensions onto any canonical-form-II representative, raw gate
  unitarity and literal two-site standard forms, cross-bond gate transport,
  and full factor/gate/standard-form transport for nonminimal compositions at
  all `k ≥ 3 D²` and at `k = D⁴`.
- `mpu_standard_form_parity_gap.tex` (false source claim, resolved) records a
  nondegenerate sign obstruction to the unblocked all-length converse printed
  in the Fundamental Theorem of MPU and clarifies the even standard-form length
  convention in `PropChiral`. The simple canonical-form-II tensors
  $\mathcal U^{ij}=\delta_{ij}$ and $\mathcal V^{ij}=-\delta_{ij}$ have
  identical two-site standard forms and satisfy both printed local equations
  `(SFuu)` and `(SFvv)` with explicit unitaries $x=y=-I_2$, $z=1$, yet
  $V^{(N)}=(-1)^N I$ disagrees with $U^{(N)}=I$ at every odd length (in
  particular $N=3$); the blocked-family equivalence and unaffected forward
  implication are formalized separately. In physical and bond dimension one,
  the simple canonical scalar tensor $\mathcal U=e^{i\pi/4}$ has two-site
  standard form $W=\mathcal U_2$ with gates $u=i$, $v=1$, satisfies the
  four-spin `PropChiral` equation with forced sign $\sigma=-1$, and is
  self-adjoint at every even standard-form length $2n$ while failing at every
  odd length $2n+1$ (in particular $W^{(1)}=i\ne W^{(1)\dagger}$).
- `mpu_index_classification_tensor_to_gates.tex` (clarification, resolved)
  records the step omitted in the "if" half of clause (iv) of the Index
  Theorem: a blocked tensor is joined through MPU tensors to the tensor built
  from its own standard-form gates, by a path of virtual gauges to canonical
  form II and an interpolation of half factors that keeps the gates fixed.
- `mpu_symmetry_path_criterion_blocking.tex` (false source, resolved)
  records that Lemma `lem:equivalent-symmetry` uses the same `U^(N)` in both
  directions, while its proof through Corollary `coruvSF` yields gates only
  after blocking `2k₀` sites. The reverse direction is formalized for every
  blocking length, including the standard-form chain; the forward direction
  is formalized after the extra blocking, and unblocked when one rank is odd
  (`ConjugationDeterminantInvariant.lean`). For general finite-chain symmetries
  the unblocked forward direction is refuted by a bond-eight range-three
  diagonal path (`RangeThreeDiagonalPath.lean`,
  `SymmetryPathCriterionCounterexample.lean`). For complex conjugation at even
  ranks, real commutator paths (`SameMPOSetReduction.lean`,
  `ConjugationEvenRankCaseISignFlip.lean`, `ConjugationEvenRankCaseIISignFlip.lean`,
  `ConjugationEvenRankUnrestricted.lean`) flip `(det u, det v) ↦ (-det u, -det v)`
  in both Case I (bond `ℓ²`, connecting `Id` to brickwork `CZ` at `ℓ = r = 2`)
  and Case II (bond 16 in the `σ_y` eigenbasis). Unrestricted strict conjugation
  equivalence at even ranks holds iff the Case I/II branch and `det(u v)` match,
  giving exactly four phases (two orthogonal, two symplectic) and refuting the
  printed unrestricted eight-phase count (`ex:all-phases-under-conjugation`),
  the separate-determinant necessity (`prop:conjsym-strict-equiv`), the
  unblocked complex-conjugation forward path criterion (`lem:equivalent-symmetry`),
  and the unrestricted `d = 4k + 2` separation of `(S, 1)` from `(1, S)`
  (`prop:eqiv-U1-U2-conjugate`), while the pointwise-standard-form locus still
  realizes all eight phases and separates `U₁` from `U₂` iff `d % 4 = 2`.
- `mpu_conjugation_symplectic_uniqueness_transpose.tex` (local correction,
  resolved) records that the Case II uniqueness clause of Proposition
  `corconj` prints `v'' = v' (S_rᵀ ⊗ S_ℓᵀ)`, while the Fundamental Theorem gives
  `v'' = v' (S_r† ⊗ S_ℓ†)`; a unitary symplectic `S` need not be real, and
  `S_ℓ = diag(i, -i)` separates the two. The Case I clause is unaffected.
- `mpu_shift_supplied_standard_forms.tex` (scope restriction, resolved) records
  the resolution of the Definition SF identification for all Section VII shift
  families in `ShiftSourceCutIdentification.lean`: unblocked `U₁` is literally
  the two-site block of the simple canonical-form-II bond-one identity tensor
  with gates agreeing entrywise with `identitySourceFactors`; `U₂`, `U₃`,
  $\widetilde U_1$, and $\widetilde U_2$ are simple canonical-form-II tensors
  with exact trace-one fixed matrices and explicit Definition SF blocked
  standard forms pulled back from trace-normalized source-cut factorizations;
  and for $d > 1$, unblocked $U_3$, $\widetilde U_1$, and $\widetilde U_2$
  admit no single-spin two-site-block presentation, forcing two-site blocking
  whose source gates coincide with the two-block gates of the displayed
  unblocked pairs.
- `mpu_shift_specified_tensor_index_scope.tex` records the resolved distinction
  between the specified-tensor formulas and the public blocking-independent
  MPU index. `ShiftPublicIndex.lean` constructs the right-shift canonical form
  and proves the public right/left shift indices and the three zero-index
  examples; representative invariance transports these values to other MPU
  presentations of the same periodic operators.
- `mpu_ancilla_three_swap_orientation.tex` records that the literal crossed
  swap labels in Figure `fig:TR-ancilla` agree with $\widetilde U_3$ and differ
  from the claimed $\widetilde U_2$ endpoint when $N\geq3$ and $d\geq2$, and
  that reversing those crossed swaps gives the intended local correction.
- `mpu_qca_complete_block_heisenberg_scope.tex` (scope restriction, resolved)
  records the supplied two-site standard-form scope of the finite MPU
  Heisenberg identity, the forward and inverse finite propagation built on it
  with radius measured in the block length, and the canonical and bare-MPU
  construction of the induced QCA with source radius $4D^4$.
- `mpu_qca_index_normalization.tex` (local correction, resolved) records
  that the Appendix relation
  $\operatorname{ind}_{\mathrm{MPU}}=-2\log_2(\ell/d)$ conflicts with the
  defining formula of the MPU index, corrects it to $-\log_2$ of the
  positive rational QCA index, records the reversed adjoint order in the
  printed transport of the left support factor, and is now fully resolved
  by arbitrary cell-regrouping invariance and multi-blocking uniqueness of
  the GNVW index in
  `TNLean/QCA/SupportAlgebra/GNVWRegroupingInvariance.lean`.
- `mpu_printed_blocking_square_scope.tex` (scope restriction, resolved) records
  the former square-gate (`ℓ = r = d`) and canonical-ambient scope restrictions
  on the printed arbitrary-blocking construction and unwinding argument of
  Proposition `prop:sigma1-and-sigma2-equal`. `RectangularPrintedBlocking.lean`
  generalizes the printed `k`-site blocked standard form, intrinsic trace
  identification, and odd/even trace parity directly to arbitrary rectangular
  standard forms and derives `ℓ = r = d` unconditionally under even-ring adjoint
  symmetry; `GeneralPrintedBlockingUnwinding.lean` lifts the bidirectional local
  time-reversal characterization, standalone four-spin dagger-trick unwinding,
  and all-length sequential unwinding to arbitrary rectangular standard forms
  without an ambient canonical-form-II hypothesis, and adds bare `IsMPUSimple`
  entry points via reduced canonical representatives.

For the MPU symmetry-defect gauging paper:

- `fbc25_czx_action_empty_word.tex` isolates the empty-interior failure of
  the printed CZX action pair: its empty contraction is one half, although
  the nonempty interior and buffered exterior identities hold. Dressing the
  left boundary by the supported acted matrix gives an all-word reduction
  without changing buffered exterior contractions. It is not a scalar gauge
  or a replacement in unbuffered defect formulas. This local correction is
  formally verified and resolved; the literal printed pair still fails at
  empty length.
- `fbc25_controlled_z_split_index_class_scope.tex` (scope restriction, open)
  records that for the controlled-`Z` combined `ℤ₂ × ℤ₂` MPO symmetry the
  formal development proves the general Stephen (`arXiv:2404.15883`, §6.3)
  split-index-MPS-to-MPO `L`-symbol bridge (`ControlledZSimpsLSymbol.lean`),
  the representation-independent non-onsite and closed-fusion obstructions at
  every positive blocking length (`ControlledZNotOnSiteObstruction.lean`),
  and the matching converse construction and full two-way and binary
  pointwise-normal exact-MPS phase classification via Toffoli disentangling
  and isometric MPO-intertwining embeddings (`ControlledZEdgeMPU.lean`,
  `ControlledZToffoliDisentangling.lean`, `ControlledZExtendedFamily.lean`,
  `ControlledZSimpsConversePath.lean`): normal realizations of split-index
  symmetric tensors lie in the same combined-symmetry pointwise-normal
  exact-MPS phase if and only if their projective cohomology classes in
  $H^2(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{C}^\times)$ agree.
  Removing the interior exact-MPS ground-state hypothesis altogether (and
  symmetric circuits beyond the locally symmetric bounded-range class)
  remains open.
- `fbc25_truncated_symmetry_endpoint_unitarity_scope.tex` (resolved) records
  the initial endpoint-space scope of the all-length truncated-symmetry
  theorem and its resolution in
  `TNLean/MPS/MPU/DomainWall/TruncatedSymmetryPhysical.lean`, which establishes
  the finite-order / zero-index rank identification \(d_l=d_r=d\),
  physical-space unitarity on \(N+2\) sites, interior local-operator
  conjugation agreement, and the shared-endpoint complementary finite-chain
  relation.
- `fbc25_complementary_truncation_shared_endpoints.tex` records that the
  complementary truncated symmetry in `eq:complementary` and `eq:UUU` shares
  both endpoint sites with `U^L`, so its total length is two more than the
  printed `∞-L`; the corrected relation is formally verified and resolved.
- `fbc25_gauss_law_commuting_projector_source_audit.tex` pins the oriented
  matter--link space and multiplication convention of the local Gauss-law
  representation, the cited three-defect associator calculation, the
  distinction between a trivial anomaly class and a pointwise trivial gauge,
  and the stable finite-periodic-chain support boundary. Proposition
  `prop:comm_proj` for `N ≥ 3` and the `U(1)` versus `ℂˣ` phase-gauge
  equivalence (under the explicit identity-axis normalizations of `F`)
  are formalized in `GaussProjectorCommutation.lean`, and the wrapped
  `N = 2` boundary is now resolved in `GaussProjectorCommutationTwo.lean`
  and `GaussProjectorCommutationTwoCounterexamples.lean` (forward
  sufficiency holds unconditionally for all `N ≥ 2`, while four
  counterexamples refute every `N ≥ 3` converse and the wrapped
  eight-associator converse at `N = 2` — including the normalized
  phase-regauging converse via a strictly minimal anomalous
  `ℤ₂ × ℤ₂`, `d = 2` Levin–Gu pullback family, matched by positive
  sharpness converses for all `d = 1` with `F(a,b,1) = 1` and for all
  `d > 0` when `G = ℤ₂` or `ℤ₃`);
  deriving `F = ω` from raw MPU fusion tensors (Appendix `app:associativity`)
  remains open and is left to the companion QCALean library per
  `docs/related_libraries.md`.
- `fbc25_state_level_gauging_covariance.tex` (resolved) records the initial
  abstract-hypothesis scope of the universal invariant-vector theorem and its
  resolution in `TNLean/MPS/MPDO/ConcreteDefectGaugingCovariance.lean`, which
  proves the modified-fusion lemma from locally orthogonal MPS blocks, derives
  local defect support and exact defect covariance for concrete gauged MPS
  states, and specializes the universal Gauss-law invariance theorem.
- `fbc25_czx_defect_domains.tex` derives the eight two-site defect vectors of
  the CZX example by finite contraction of the displayed tensors, hence the
  four defect domains and prescribed maps. The even and odd target supports
  are $\operatorname{span}\{\ket{0000},\ket{1111}\}$ and
  $\operatorname{span}\{\ket{1100},\ket{0011}\}$, orthogonal rather than
  equal, and the displayed circuits restrict to the prescribed maps in the
  source's own conventions. This clarification is resolved: the derived
  vectors, domains, and maps are carried by the formal prescribed defect maps
  of the CZX model, and both displayed circuit tuples are formally members of
  their completion class, which makes the lower bounds on the gauge-invariant
  dimension over that class unconditional. The minimum over the class, the
  exact value of the supremum, and which completion attains it are questions
  about that class rather than questions the source raises; they are tracked
  separately.
- `fbc25_alternating_network_nondegeneracy.tex` records the one-sided
  nonvanishing convention for the alternating-network proportionality lemma.
  Both applications in the source satisfy this convention because their
  displayed boundary networks are nonzero scalar multiples of adjoints of
  truncated unitaries. The local correction is resolved by the formal
  nondegenerate theorem.

For GNVW support algebras, the source corrections and the remaining scope
restriction are recorded separately.

- [gnvw12_support_algebra_star_closure.tex](https://sirui-lu.com/QICLean/paper-gaps/gnvw12_support_algebra_star_closure.pdf) records the necessary
  star-closed-input correction to the printed support-algebra lemma, the
  non-star-closed counterexample, and why the QCA and MPU applications supply
  the corrected hypothesis. This false-source gap is resolved.
- `gnvw12_support_algebra_outer_factor_basis.tex` records the resolved
  correction that the printed coefficient basis element $e'_\nu$ belongs to
  the third factor, as forced by both the typed expansion and the outer-factor
  basis argument.
- `gnvw12_support_algebra_full_matrix_scope.tex` (scope restriction, resolved)
  records the former restriction from arbitrary finite-dimensional
  $C^*$-algebra factors to full complex matrix factors, now eliminated in
  QICLean by basis-independent slice support star-subalgebras for arbitrary
  finite-dimensional complex star-algebras
  (`QICLean/Algebra/StarSubalgebra/TensorSupportAlgebra.lean`, with exact
  full-matrix recovery in `QICLean/Algebra/Kronecker/SupportAlgebra.lean`),
  together with QICLean's commuting direct-sum multiplicity decomposition
  (`QICLean/Algebra/StarSubalgebra/CommutingDirectSum.lean`) and abstract
  finite-dimensional $C^*$-algebra structure and isometric Gelfand--Naimark
  theorems (`QICLean/Algebra/StarSubalgebra/FiniteCStarStructure.lean`,
  `QICLean/Analysis/Isometry/FiniteCStarIsometry.lean`, resolving
  [sw04_csform_matrix_scope.tex](https://sirui-lu.com/QICLean/paper-gaps/sw04_csform_matrix_scope.pdf)).
- `gnvw12_shift_example_subscript.tex` records the resolved correction that
  the scalar support factor in the printed shift example carries the odd
  subscript, and checks both shift orientations against the index.
- `sw04_support_covariance_scope.tex` records the resolved scope restriction
  from star-automorphisms of a homogeneous one-dimensional nearest-neighbour
  chain to arbitrary unital star-algebra homomorphisms on the cubic lattice
  $\mathbb{Z}^s$ in every dimension $s$, eliminated in
  `TNLean/QCA/SupportAlgebra/CubicLatticeSupportCovariance.lean`.

For the present non-periodic MPS Fundamental Theorem work, the repeated-copy and
equal-modulus comparison has these current reference points.

- `blueprint/src/chapter/ch10_bnt.tex` records the SectorBNT canonical-form
  surface, the repeated-copy sector coefficients, and the Newton--Girard
  power-sum recovery.
- [cpsv16_global_vs_persector_unit_witness.tex](https://sirui-lu.com/QICLean/paper-gaps/cpsv16_global_vs_persector_unit_witness.pdf) records the earlier
  global-versus-per-sector unit-witness gap and its elimination by the exact
  linear-independence matcher, together with the unitary equal-case assembly
  of CPSV16 Source Corollary A.6 (`thm:Fundamental-CFII`). It is now a closure
  record, not a live restriction.
- `blueprint/src/chapter/ch11_fundamental_theorem_proof.tex` records how the
  Chapter 10 comparison is used in the equal-MPV and proportional-MPV
  Fundamental Theorem arguments.
- GitHub issue #2150 records the verification request. The outcome now
  recorded in the paper-gap note is that neither a strictly-decreasing-moduli
  hypothesis nor a per-sector unit-witness hypothesis survives in the SectorBNT
  declaration path. The remaining unit-modulus normalization is exactly the
  single global witness stated in CPSV16 line 246.

The global-versus-per-sector unit-witness restriction has one closed paper-gap
note.

- [cpsv16_global_vs_persector_unit_witness.tex](https://sirui-lu.com/QICLean/paper-gaps/cpsv16_global_vs_persector_unit_witness.pdf) records that earlier
  full-basis matching theorems assumed a unit-modulus copy in every sector,
  while CPSV16 line 246 gives only one global unit-weight witness. The current
  SectorBNT matching and global-gauge theorems use only that global witness.
- `cpsv16_cf_normalization_and_proportional_comparison.tex` (unfaithful,
  resolved) records the discarded convergence-to-nonzero-limit proportional
  comparison, its incompatibility with sub-unit weights under the CPSV16
  line-246 normalization, and its resolution by finite-range and shifted
  tail power-sum recovery (`QICLean/Algebra/Polynomial/ScalarPowerSumIdentity.lean`
  and `QICLean/Algebra/Polynomial/TailPowerSumUniqueness.lean`, consumed via
  `MPSTensor.matched_sector_weight_equiv` and
  `MPSTensor.SectorBNTCopyWeightMatching.of_coeff_identity`), the
  single-witness-length strict-weight ($r_j=1$) root-of-unity comparison,
  and two-sided line-246 normalized BNT comparisons after common blocking in
  `TNLean/MPS/FundamentalTheorem/SectorBNT/NormalizedPowerSumComparison.lean`
  (giving unitary sector matching under eventual proportionality,
  $m_A=|c|^p m_B$ and copy-weight matching under geometric proportionality
  $c^N$, and $m_A=m_B$ together with a global unitary gauge under
  `SameMPV₂Pos`).

The following proportional-FT notes are historical proof archaeology, not live
formalization gaps:

- `cpsv16_fixed_block_cancellation.tex` records the source's fixed-block
  sentence and the lower-bound obstruction in the abandoned discharge plan.
- `cpsv16_bnt_rate_quantification.tex` records the extra geometric-rate
  hypothesis that the retired non-dominant projection argument would have
  required.
- `cpsv16_nondominant_per_block_projection.tex` records why projection onto a
  non-dominant block can send both sides to zero. It is retained as a warning
  against reviving that proof route.
- `cpsv16_two_layer_sector_refinement.tex` records the mismatch between the
  retired strict-modulus specialization and the repeated-copy source
  decomposition, together with its resolution by the SectorBNT surface.

These notes are discoverable for proof archaeology, but none indexes a current
obligation. The unreferenced strict-modulus removal record was deleted because
its useful content is already preserved in the non-dominant projection and
two-layer refinement notes.

For the normal-PEPS Fundamental Theorem of arXiv:1804.04964:

- `peps_normal_ft_section3_route.tex` (scope restriction, resolved) records
  the Section 3 normal-PEPS blocking route and overlapping-window corollaries
  of arXiv:1804.04964: Lemma `injective_union` for positive bond dimensions,
  the periodic `n, m ≥ 7` square-lattice Theorem 3 with translation-covariant
  gauge absorption and `λ^(nm) = 1`, the varying-dimension site-dependent
  `n ≥ 2L + 1` Lemma 5 theorem, and the `n ≥ 2L + 1`, `m ≥ 2K + 1`
  two-dimensional overlapping-window corollary (`peps_normal_ft_2d_overlap.tex`,
  resolved), with the arbitrary-graph connectivity correction proved necessary
  in `peps_gaugeConsistency_connectivity_gap.tex` (resolved) and non-periodic
  open-rectangle boundary blockings recorded outside the periodic Theorem 3
  via the seven-site abstract countermodel.
- `peps_cyclic_mps_two_site_bond_uniformity.tex` is the resolved false-source
  record for the unqualified cyclic-shift corollary of arXiv:1804.04964. The
  standard row and column tensors with virtual dimensions (1) and (2) are
  locally injective and generate the cyclically invariant coefficient
  δᵢⱼ, but their bond dimensions are unequal. The corrected theorem retains
  the source section's standing assumption of at least three sites and is
  complete for positive bond dimensions.

For MPDO renormalization fixed points:

- `cpsv16_peps_boundary_rfp_specification.tex` (scope restriction, resolved)
  records the source-faithful double contraction defining the local PEPS
  boundary MPO tensor, the formalized algebraic horizontal-blocking
  specification (`TNLean.PEPS.IsPEPSBoundaryRFP`), CPTP coarse-graining and
  refinement channels, bulk-to-boundary `MPOTensor.IsRFPViaTS` implication,
  unit-Frobenius insert normalization necessity and rescaling, and conditional
  radial-blocking row-transfer fixed-point theorem in
  `TNLean/PEPS/Tensor/SquareLattice/SquareLatticeBoundaryRFP.lean`, together
  with the complete isotropic characterization in
  `TNLean/PEPS/Tensor/SquareLattice/SquareLatticeBoundaryRFPIsotropic.lean`.
  Horizontal blocking alone does not force an exact row-transfer fixed point
  (`exists_isPEPSBoundaryRFP_not_isRowTransferFixedPoint`, `A = B = diag(√3/2, 1/2)`).
  Under unitary-intertwined axis-swap isotropy (`IsUnitaryAxisSwapPEPS` /
  `IsAxisSwapInvariantPEPS`, a sufficient structural hypothesis for `Dₕ = Dᵥ`),
  horizontal blocking derives radial blocking unconditionally and gives the
  proportional row-transfer relation with scalar `‖tr(B^N)‖²`; given isotropy
  and nonvanishing boundary MPOs at `N = 2, 3`, exact `IsRowTransferFixedPoint`
  for all `N ≥ 1` holds iff `B` is a unit-phase multiple of a rank-one
  orthogonal projection (with `B² = B ∧ tr(B Bᴴ) = 1 → Bᴴ = B ∧ tr(B) = 1`).
  Both sides of the isotropic dichotomy are realized by the positive 2D scalar
  `ℤ₂` parity-vertex witness
  `exists_isotropic_isPEPSBoundaryRFP_isRowTransferFixedPoint` and the sharp
  isotropic double-line counterexample
  `exists_isotropic_isPEPSBoundaryRFP_not_isRowTransferFixedPoint` (`B = 2^{-1/2} I₂`).
- `cpsv16_mpdo_zcl_correlation_length_boundary.tex` records the mixed-state
  observable insertion $\mathbb E_O=\sum_{i,j}O_{ji}M^{ij}$ and the
  unnormalized periodic two-point formula. Literal physical-trace
  idempotence gives a scope-restricted completion of ring-length independence
  at fixed arbitrary middle gap when the two compared wrapping gaps are
  positive; this includes adjacent marked sites. It also gives fixed-ring
  distance independence for observables nonadjacent on both complementary
  arcs when all four compared gaps are positive and their sums agree. No
  theorem compares a zero varied gap with a positive one.
- `cpsv16_active_physical_support_compression.tex` (resolved) records that
  CPSV16 Lemma `propSN` and Propositions `3to4`/`prop3to4` use the full
  uncompressed physical-sector factor spaces, whereas an earlier formal route
  first restricted them to the joint column supports via factor-support
  isometries. Resolved in
  `TNLean/MPS/MPDO/BNTSectors/UncompressedSupportedBond.lean`: the
  support-projected commuting bond `(Q_k^L ⊗ Q_h^R) ⊗ η_{k,h}` is constructed
  directly inside the original uncompressed sector spaces with positivity,
  automatic inactive-sector vanishing, active two-sided absorption,
  identification with `physicalSupportProj K`, two-sided `P`-support,
  pairwise commutativity for all `N ≥ 2`, exact all-length MPO realization,
  and compression-free CPSV16 Proposition `prop3to4` / GSNNCH theorems
  (`exists_commutingForm_supported_uncompressed`,
  `nonempty_orthogonalCommutingSectorFamily_uncompressed`,
  `hasGSNNCHForm_of_bntLayerOrthogonal_uncompressed`), without transitively
  importing any active-physical-support compression module.
- `cpsv16_vertical_sector_invertibility.tex` records the fixed contraction
  families and product-generation theorem used in Appendix C.4. The later
  mixed one-site/two-site comparison and zero-sector completion close the
  density-weighted argument: Theorem 4.14(i)--(ii) is formalized under the
  source's literal canonical-form and MPDO hypotheses, and the corresponding
  (i)--(iii) equivalence is formalized for the documented active-support
  correction of the printed fusion clause. See
  `cpsv16_two_site_sector_unitary_gauge_gap.tex` and
  `TNLean/MPS/MPDO/AmbientSectorMaps/BNTAlgebraTensorClauseReflectedTarget.lean`. The unrestricted printed
  statement (iii), including inactive product sectors, is not claimed.
- [cpsv16_simple_tensor_nilpotency.tex](https://sirui-lu.com/QICLean/paper-gaps/cpsv16_simple_tensor_nilpotency.pdf) identifies the source's nilpotent BNT
  elements with nilpotent physical-trace transfer matrices. The formal
  predicate is `MPOTensor.IsSimple`: it existentially chooses a positive
  physical blocking and a BNT sector presentation whose representative
  physical-trace transfers are all nonnilpotent. Every representative has a
  positive number of copies and every copy has nonzero weight, the
  nonzero-coefficient convention recorded in
  [cpsv16_bnt_uniqueness_zero_coefficient.tex](https://sirui-lu.com/QICLean/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.pdf). Positive-length nontriviality is derived
  from this presentation, while isolated vanishing lengths remain possible.
- [cpsv16_unit_weight_rfp_scale_tension.tex](https://sirui-lu.com/QICLean/paper-gaps/cpsv16_unit_weight_rfp_scale_tension.pdf) records the tension between the
  source's line-246 unit-weight convention and the scale fixed by Definition
  4.1. The dimer tensor satisfies `MPOTensor.IsSimple`, witnessed by blocking
  length one, while its canonical-form weight $\sqrt{337/512}$ is not a unit
  weight; the line-246 witness is therefore not part of simplicity (see
  `docs/audits/2026-08-24_degenerate_readings_wave_2.md`). The same note also
  records the exact scalar repeated-copy counterexample to Theorem
  4.9(iv)$\Rightarrow$(v): weights $1$ and $1/2$ satisfy the global
  convention and every condition-(iv) clause, while the blocked tensor fails
  Definition 4.1.
- [cpgsv17_mpdo_mutual_information_bound.tex](https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_mpdo_mutual_information_bound.pdf) is the resolved false-source
  record for Proposition 4.5.  The monotonicity and finite-chain bounds remain
  proved separately.  The parity-sensitive tensor is an MPDO, but at every
  fixed nonempty cut its mutual information alternates between $0$ and
  $h_2(1/3)>0$, so the printed thermodynamic-limit clause is formally refuted.
  Aperiodicity or convergence is a genuine boundary condition absent from the
  proposition.
- `cpgsv17_mpdo_theorem_4_9_implication_label.tex` records the cyclic mismatch
  among the Appendix C proposition labels, the hidden use of the ZCL lemma
  `lemmus` in the printed proof of `prop3to4`, and the distinction between the
  literal (iv)$\Rightarrow$(v) statement and the source
  (ii)$\Rightarrow$(v) route. The latter is now refuted independently by the
  blocking-channel counterexample below.
- `cpsv16_prop_c15_blocking_channel_false.tex` is the resolved false-source
  record for Proposition C.15 (`prop2to5`). A Hermitian virtual-boundary
  closure of the four-letter obstruction has trace norm $337/250$ at length
  two and $27/20$ at lengths three and four. Trace-norm contractivity excludes
  both refinement maps. A sitewise physical recovery and one length-independent
  ambient boundary lift this obstruction to the five-letter simple-biCF MPDO
  satisfying SAL, literal ZCL, and the paper's global normalization. Hence its
  two-site blocking does not satisfy Definition 4.1.
- [cpgsv17_pf_rank_one.tex](https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf) records the completed normal Case-I rank-one
  theorem, the false absorbed-normality route in Case II, the exact
  repeated-copy counterexample to (iv)$\Rightarrow$(v), the nonminimality of
  the selected four-sector inverse-map factorization, and the resolved
  false-source verdict for (ii)$\Rightarrow$(iv). The five-letter ambient
  witness has a two-representative BNT presentation in biCF and satisfies the
  MPDO, SAL, literal-ZCL, simple-canonical, and line-246 normalization
  hypotheses. Its first absorbed representative has no normalized rank-one
  neighboring-trace factorization. The conditional channel construction is
  proved for supplied representative factorizations. The rank-one note's
  earlier open status for Proposition~C.15 is superseded by
  `cpsv16_prop_c15_blocking_channel_false.tex`, which refutes the bare channel
  conclusion itself.
- `cpsv16_gsnnch_sector_decomposition.tex` records that
  `MPOTensor.GSNNCHData` retains the source orthogonal sectors and natural
  multiplicities. Positive commuting products on supplied orthogonal sectors
  can be assembled into the outer direct sum, and the BNT SAL construction
  supplies one such family under its projector, closure, inverse, word-span,
  and sectorwise-SAL hypotheses. The active factor supports now give the
  canonical physical restriction without unused complementary directions,
  the compressed neighboring operators remain positive by explicit
  congruence, and the resulting positive commuting bonds are supported on the
  printed absorbing projections. Proposition `prop3to4` is complete under its
  five printed identities and the standing Case II assumptions: orthogonal
  compression makes every fixed-length sector coefficient nonnegative, and an
  \(N\)-th-root rescaling of the supported bond preserves the natural BNT
  multiplicity. This chainwise proof requires no copy independence. The note
  also records that the printed invocation of `lemmus` is invalid because its
  source-ZCL hypothesis is absent from the proposition.
- `cpgsv17_mpdo_sal_zcl_eta_local_structure.tex` records the missing
  coherent positive choice for the inverse-map neighboring operators in
  Appendix C.2. The comparison with the conjugated Hayashi decomposition,
  the tensors $l_k,r_k$, the resulting physical-sector factorization,
  and the exact finite-chain bond product are formalized. Deriving recurrence
  from injectivity and choosing positive representatives coherently across
  the sector graph remain open.
- `cpsv16_purification_rfp_definition.tex` records the adopted reading of
  Definition 4.3 through the surrounding one-site purification presentation.
  On this surface, PRFP is equivalent to literal physical-trace idempotence,
  and the positive-length global purification equation is a consequence. The
  nilpotent hidden-sector example separates the bare global-family equation
  from the one-site presentation but is not a source counterexample. Only the
  equivalence with Theorem 4.4's repeated-copy density form remains open.
- `cpsv16_pure_zcl_local_orthogonality_scope.tex` records that the current
  pure-MPS ZCL theorem is a single-block idempotence/CID equivalence. The
  source theorem also includes the BNT-level local-orthogonality equations
  between distinct blocks. The unrestricted source equivalence is false under
  its stated raw-weight BNT normalization, as recorded in
  `cpsv16_pure_zcl_raw_weight_counterexample.tex`.
- `cpsv16_pure_zcl_raw_weight_counterexample.tex` gives the canonical tensor
  $A^0=\operatorname{diag}(1,1/2)$. It satisfies physical CID and has a
  one-component, hence locally orthogonal, BNT, but its transfer map is not
  idempotent. It identifies the failed inference at source lines 1248--1251.
- `cpsv16_rfp_isometry_scope.tex` records the normalization and cross-block
  content of the source's equation `III_isometry`. The blockwise hypotheses are
  now derived from the single BNT canonical-form predicate for the
  multiplicity-one basis direct sum. The note also records why the fixed-letter
  virtual-block reading of the repeated-copy display `III_CFI_RFP` is out of
  scope: the source requires the copy index to contribute to the physical
  direct sum as well, which a one-letter tensor cannot do. The source relation
  `AA=A` and its unrestricted equivalence with transfer-map idempotence are
  formalized; the physical-space meaning of the repeated-copy index remains
  open.
- `cpsv16_renormalization_flow_index_typo.tex` records the local correction of
  the malformed summation and output indices in the displayed equation of
  CPSV16 Theorem 3.1. The preceding renormalization equation, the diagrams, and
  the Appendix proof all determine the corrected blocking-isometry identity;
  the correction changes no hypothesis or conclusion.
- `cpsv16_rfp_sal_data_processing.tex` is the closure record for the source
  RFP-to-ZCL-and-SAL implication. The exact boundary is a positive semidefinite
  density family with nonzero trace at every positive length, together with the
  Definition 4.1 local renormalization equations. Positivity alone admits the
  zero tensor. The horizontal-form theorems are stronger specializations that
  derive the required nonvanishing. This closes only implication
  $\mathrm{(i)}\Rightarrow\mathrm{(ii)}$. Theorem 4.9 is partial and partly
  refuted: its literal (iv)$\Rightarrow$(v) implication is false, while the
  stronger (ii)$\Rightarrow$(v) route remains a missing statement.
- `hjpw04_ssa_product_marginal_reference.tex` records the singular
  product-marginal evaluation in the relative-entropy form of strong
  subadditivity. The support-compressed tensor logarithm, the bipartite entropy
  identity, and the exact Hayden--Jozsa--Petz--Winter equality criterion are
  formalized. This note is now a closure record.
- `hjpw04_petz_factorization_maximally_mixed_scope.tex` records the support
  interpretation of HJPW equation (10) and the completed structural
  implication. The general product-reference raw map factors globally as
  first-factor support compression tensored with local raw recovery; the
  identity-tensored formula holds on supported inputs and globally for a
  positive-definite first factor. The invariant conditional family,
  joint-support block form, ambient equations (14)--(15), and final
  probability normalization now prove the Hayashi forward implication. Every
  supported right factor remains its sector output state, including at
  zero weight; only the left factor may then be a filler. Complementary sectors
  may use fillers on both sides. No factorization is claimed for TNLean's
  generic completed singular channel away from the supported input.
- `cpsv16_ssa_equality_hayashi_markov.tex` records the completed, axiom-free
  forward and reverse strong-subadditivity equality characterization and the
  exact normalization boundary between supported and complementary sectors.
- [cpsv16_zcl_canonical_form_normalization.tex](https://sirui-lu.com/QICLean/paper-gaps/cpsv16_zcl_canonical_form_normalization.pdf) records the corresponding
  normalization issue for mixed-state ZCL.
- `cpsv16_exact_arithmetic_scope.tex` records the scope boundary of the
  certified four-site arithmetic for Examples~4.10 and~4.11. The exact integer
  comparisons and logarithmic ratios are machine-checked. For the corrected
  fixed-$p=1/4$ Example~4.10 tensor and the literal four-site Example~4.11
  family, the reduced spectra, entropy comparisons, and non-SAL conclusions
  are complete. The finite-marginal calculation for Example~4.11 independently
  verifies the printed non-ZCL clause. The resolved scope restriction is that
  the arithmetic statements alone do not establish these tensor conclusions.

For the non-periodic MPS Fundamental Theorem background:

- `mgsc18_reduction_proportionality_scalar.tex` records that Proposition 20
  of arXiv:1706.07329 silently replaces proportional state families by equal
  state families.  Its unscaled conclusion is false for every unrestricted
  scalar $\lambda\ne1$; the equality specialization used for MPU fusion is
  unaffected, while a nonzero general scalar contributes
  $\lambda^{\lvert\mathbf a\rvert}$ to the reduced word.
- `mgsc18_residual_expansion_empty_word_error.tex` is the resolved false-source
  record for the first equality in Lemma `B_expand`.  The printed weak range
  inserts empty central words and omits the pure residual word; a
  three-dimensional reduction with residual $E_{23}$ is a counterexample.
  The corrected formula separates the pure residual term and sums only over
  nonempty central words.
- `mgsc18_nilpotency_length_one_terminology.tex` records the offset between
  the nilpotency length $N_0$ of Definition 8 in arXiv:1706.07329 and the
  sentence in arXiv:2502.20257 and arXiv:2405.00439 that blocking reduces
  the nilpotency length to one.  The exterior fusion identity needs only
  $N_0\leq|\mathbf p|+1$ and $N_0\leq|\mathbf q|+1$, so one common block
  with $N_0(g,h)\leq L+1$ makes one blocked exterior site suffice; a
  two-dimensional example shows that no blocking makes the residual letters
  vanish.  This clarification is resolved by the formal common-blocking
  theorem.
- [cpsv16_bnt_uniqueness_zero_coefficient.tex](https://sirui-lu.com/QICLean/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.pdf) records the nonzero-coefficient
  convention: every coefficient of a CPSV16 canonical form is nonzero, as the
  line-246 normalization presupposes. Under this convention Proposition 2.7,
  the line-1148 uniqueness sentence, Theorem 2.10, Corollaries 2.11, 3.12,
  and A.6, and Lemma A.5 are formalized as stated, and the note lists the
  blueprint node for each.
- `tnlean_bnt_ft_theorem_surface.tex` separates paper-level theorem
  statements from auxiliary formal declarations.
- `rmp_conditional_after_blocking_ft_statement.tex` (open gap, resolved)
  recorded the auxiliary comparison hypotheses previously needed by the
  after-blocking Fundamental Theorem without invoking the periodic Fundamental
  Theorem. Resolved in
  `TNLean/MPS/FundamentalTheorem/Sectors/AfterBlockingUnconditional.lean`, which
  proves the unconditional proportional and equal after-blocking Fundamental
  Theorems (`fundamentalTheorem_proportional_afterBlocking_unconditional`,
  `fundamentalTheorem_equal_afterBlocking_unconditional`, and their nonzero-MPV
  `IsLeftCanonicalBNTPresentation` specializations) directly for arbitrary
  tensors with simultaneous one-site block injectivity, pairwise trace
  separation, unitary block gauges, matched copy weights, and a global unitary
  gauge.
- `rmp_nonperiodic_bnt_comparison_inputs.tex` (open gap, resolved) compared the
  nonperiodic canonical-form/BNT/after-blocking proof boundary against
  arXiv:1606.00608, arXiv:2011.12127, and arXiv:quant-ph/0608197. All three
  named formal gaps (representative-level BNT cover with power-sum comparison,
  homogeneous pairwise trace separation from exact-length direct-sum span, and
  transport through period-removal blocking, injectivity blocking, and
  nested-to-flat word reindexing) are now discharged without the periodic
  Fundamental Theorem in
  `TNLean/MPS/FundamentalTheorem/Sectors/AfterBlockingUnconditional.lean`.
- `pgvwc07_direct_sum_input.tex` (local correction, resolved) explains the
  older MPS representation paper's direct-sum input behind block-injective
  canonical form, and records the convention that its pairwise different
  block states are pairwise nonproportional, equivalently gauge-phase
  inequivalent blocks.
- `pgvwc07_ti_canonical_form_positive_blocks.tex` records the convention
  that every listed block of the translation-invariant canonical form has
  positive bond dimension, used once when condition C1 forces a single block.
- [`pgvwc07_open_parent_domain.tex`](pgvwc07_open_parent_domain.tex)
  (local correction, resolved) records that the length bound `N ≥ 2` of the
  varying-bond open-parent uniqueness theorem is the source's setup of a
  chain with an adjacent interaction term; with it, the formal result is
  Theorem 9 for arbitrary physical and bond dimensions.
- `pgvwc07_ti_uniqueness_scope.tex` records that the block-separation lemmas
  do not formalize the uniqueness theorem for the translation-invariant
  canonical form, states the corrected root-of-unity conclusion, and records
  the formal route through the cut vectors of condition C1, which does not
  consume the printed hypothesis that the open-boundary canonical form is
  unique.
- `pgvwc07_quadratic_reconstruction_phase.tex` records the unit-modulus phase
  symmetry of the quadratic reconstruction system, the resulting failure of
  the printed unrestricted representation and exact-conjugacy claims, and the
  corrected conclusion for every solution up to a unit phase. It records that
  the nonzero state and the size condition `N > 2 L_0 + D^4` belong to the
  source's setup, that the existence clause and the same-state case are
  formalized, and the endpoint-invertibility argument that remains for an
  arbitrary solution.
- `ssvcw05_sequential_bond_upper_bound_scope.tex` (scope restriction, resolved)
  records the upper bounds `min(D, d^k)` and `min(D_k, d^k, d^{N-k})` on the
  bond dimensions of the successive decompositions, the formalized "minimal
  resources" (bond dimensions equal to the cut ranks, least ancilla dimension
  equal to the largest cut rank, and the bound `d^{⌊N/2⌋}` for every state),
  that the printed size is not minimal for product states, and that the
  canonical gauge conditions 1–3, cut-rank and `d^{⌊N/2⌋}` existence,
  reduced-density-operator spectrum identification, and uniqueness up to
  unitary Schmidt-degeneracy gauges of arXiv:quant-ph/0608197 Theorem 1 are now
  formalized.
- `pgvwc07_sequential_no_ancilla_two_sites.tex` records that the sequential
  scheme without an ancilla presupposes two sites, since its first operation
  acts on sites 1 and 2, that the literal one-site reading of the theorem is
  false, and that the formal statements are for chains of length at least two.
- `pgvwc07_sequential_with_ancilla_positive_length.tex` records that the
  theorem on sequential generation with an ancilla fails on the empty chain and,
  for the probabilistic scheme, for a zero-dimensional ancilla, and that the
  formal set equalities are for chains of at least one site and, in the
  probabilistic case, ancillas of dimension at least one.
- `spwc10_wielandt_one_step_subspace.tex` records the local proof boundary for the
  quantum Wielandt inequality.
- `cpsv16_zero_tail_length_zero_decomposition.tex` explains why stating the
  blocked canonical form as an all-length matrix-product-vector identity
  (carrying the empty-word "zero-tail" coefficient through the whole
  after-blocking chain) is the wrong formal shape, and records the
  positive-length comparison plus single bond-dimension identity that replaces
  it. It also names the one headline decomposition theorem that still keeps the
  explicit zero block to match CPSV16 Section 2.3.

Parent-Hamiltonian notes live here too, but they are not part of the current
non-periodic FT cleanup loop unless explicitly brought back into scope.

- `cpgsv21_normal_range_reduction.tex` records the normal parent-Hamiltonian
  range-reduction comparison and the remaining periodic-boundary identity,
  together with the provenance of the minimal-ring cyclic change of cut (a
  TNLean reconstruction, since the review prints no proof at the minimal
  ring and the PGVWC07 route needs a ring of length at least twice the
  injectivity length) and of the wrapped/mirror witness comparison (the
  printed comparison of two cut matrices, derived by a single-letter route
  that is an alternative proof on the printed range and a TNLean
  reconstruction on the short rings below twice the injectivity length).
- `cpgsv21_physical_deformation_general_graph.tex` (clarification, resolved)
  records that the ground-space correspondence of arXiv:2011.12127,
  Section IV.C, under invertible on-site maps is formalized on every finite
  simple graph, and that on a cycle with `N ≥ 3` and `0 < L < N` the common
  parent space of the arcs is the periodic matrix-product ground space, so the
  periodic-chain correspondence follows from the graph theorem. For `L = N`
  the closed graph region and the chain construction use different boundary
  prescriptions, and the one- and two-site rings are not simple cycles.
- `cpgsv21_block_diagonal_parent_ground_space.tex` (open gap, resolved) records
  the degenerate parent-Hamiltonian block-diagonal boundary-condition theorem
  behind the periodic block decomposition and the BNT ground-space span,
  resolved unconditionally by the global change-of-cut theorem under the source
  positive dual fixed-point normalization and by closure at the simultaneous
  injectivity length (including the minimal ring and bounded range `3D^5`).
- `pgvwc07_common_identity_coefficients.tex` distinguishes the right-canonical
  normalization used in the proof of PGVWC07 Theorem 12 from the local variant
  that assumes a common one-letter expansion of every block identity.
- `cpsv16_parent_hamiltonian_range_short_ring.tex` separates the
  nearest-neighbor parent Hamiltonian for the blocked tensor from the sharper
  original-lattice range claim and its quantification over all sufficiently
  long periodic chains.
- [nachtergaele96_theorem_2_1_lower_endpoint.tex](https://sirui-lu.com/QICLean/paper-gaps/nachtergaele96_theorem_2_1_lower_endpoint.pdf) (QICLean) records that Nachtergaele's
  Theorem 2.1(i) is false as printed. Its conditions C1, C2 and C3 carry lower
  endpoints while its proof estimates every martingale difference, and a
  one-site chain whose leftmost interaction is weakened satisfies all three
  with constants uniform in the volume and violates the printed bound. The
  note also shows that the vanishing of the martingale differences below the
  threshold is the minimal repair, and that repaired theorem is formalized.
- `nachtergaele96_infinite_volume_ground_projection.tex` (open gap, resolved)
  records both the finite-volume ground-space projection subtraction in
  Nachtergaele's infinite-volume gap argument and the passage from an arbitrary
  raw GVBS boundary-limit presentation to normalized minimal faithful
  stationary generating data (`GVBSBoundaryPresentation.lean`,
  `BoundaryLimitNormalization.lean`, `MinimalAuxiliaryAlgebra.lean`,
  `GVBSMinimalGenerators.lean`), discharging the supplied-generator hypotheses
  while preserving the non-faithful support-corner range distinction.
- `cpgsv21_block_parent_interaction_range.tex` records that the overlap
  argument for block-injective parent Hamiltonians first constructs a gapped
  range chosen by the argument, and the two-range comparison that transfers
  the gap to every range allowed by the printed interaction condition.
- `cpgsv21_martingale_overlap.tex` (false source claim, resolved) records the
  spectral-gap martingale comparison, including the lower-endpoint mismatch in
  the printed proof of Nachtergaele's Theorem 2.1(i), whose resolution is in
  the note above. The exact coefficient is formalized under full-range C1--C3
  hypotheses, while the source starts the C1 sum at the window length and
  assumes C2 and C3 only beyond their thresholds. The same note records the
  finite-row cyclic-window reduction, the injective primitive bond-dimension-four
  refutation of the printed $k^2$ projector estimate, and the refutation of the
  unrestricted range-free parent-Hamiltonian gap claim of CPGSV21 Section IV.C
  with exact sharpness of the simultaneous-spanning threshold $R\ge S+1$ at
  $S=2$ for both periodic and open chains in
  `TNLean/MPS/Preparation/BlockSum/ShortRangeGaplessCounterexample.lean`: the
  three-block canonical-form qubit tensor $|0\rangle\oplus|1\rangle\oplus|+\rangle$
  is vacuously gapped at $R=1$ ($h_1=0$), uniformly gapped at every $R\ge 3$ on
  both periodic and open chains, and gapless at $R=S=2$ ($h_2=(I-F)/2\neq 0$)
  via the periodic Fourier mode $1-\cos(2\pi/N)\to 0$ and the open-chain
  Neumann cosine mode $1-\cos(\pi/N)\to 0$.
- `cpgsv21_short_range_parent_gap.tex` (false source claim, resolved) records
  the refutation of the unrestricted range-free parent-Hamiltonian gap claim in
  arXiv:2011.12127, Section IV.C, by an explicit canonical-form qubit tensor
  `B = A^0 ⊕ A^1 ⊕ A^+` with three inequivalent normalized bond-one normal
  blocks, nonzero weights, simultaneous injectivity length `S = 2`, and exact
  nonzero range-two singlet parent interaction `h_2 = (I - F)/2` (isotropic
  ferromagnetic Heisenberg chain), whose periodic one-magnon Fourier mode has
  eigenvalue `1 - cos(2π/N) → 0` (`ShortRangeHeisenbergTensor.lean`,
  `ShortRangeHeisenbergGap.lean`), leaving intact the proved gap theorem at
  every range `R ≥ S + 1` (see `cpgsv21_block_parent_interaction_range.tex` and
  `cpgsv21_martingale_overlap.tex`).
- `cpsv16_nncph_ground_state_scope.tex` records the separation between the
  zero-energy ground-vector predicate and the source ground-space spanning
  predicates for CPSV16 Theorem 3.10(iii). The finite Beigi sector graph and
  its ordered-cycle ground-space dimension formula are formalized; each
  positive-loop product state is proved to belong to the finite parent ground
  space for lengths at least two. Identifying these states with the chosen
  normal-tensor basis and proving that they span remain open.
- `cpsv16_parent_commuting_hamiltonian_scope.tex` (scope restriction, resolved)
  records that CPSV16 Definition D.2 and Proposition D.3 are now connected
  directly to the three-site RFP and Appendix B layer in
  `TNLean/MPS/RFP/AppendixBTripartiteDecorrelation.lean`: the canonical
  self-adjoint two-site projectors lifted onto `AX` (`{0,1}`) and `XB`
  (`{1,2}`) of `Fin 3 → α` satisfy `ManyBody.HasCommutingParentHamiltonian`
  for `P_{G_3(A)}` and yield `ManyBody.IsDecorrelated` unconditionally from
  `AppendixBStructuralData` or normal RFP tensors.

For Wolf Chapter 3 positive maps:

- `wolf_ex3_1_choi_positivity_subcase_scope.tex` records that the current
  Choi-type positivity theorem is only the \(d=3,n=1\) positive-map subcase of
  Wolf Example 3.1.  The general cyclic reciprocal estimate, and hence
  positivity of \(T_C\) for the full range \(1\le n\le d-2\), remain open.

For Wolf Chapter 5 Schwarz maps:

- `wolf_ch5_abstract_multiplicative_domains.tex` distinguishes the
  source-faithful multiplicative-domain theorem for an arbitrary linear map
  satisfying the Schwarz inequality from the older unital-Kraus
  specialization. The abstract one-variable theorem is now proved; the
  two-variable inverse-on-range inequality and its equality criterion remain
  open.

For the periodic (irreducible-form) MPS Fundamental Theorem of
arXiv:1708.00029, the overlap-dichotomy development has one route-alignment
note.

- `dccsp17_periodic_overlap_route_alignment.tex` records where the Lean
  development of the periodic overlap dichotomy (`MPS/Periodic/Overlap/`)
  substitutes a mathematically equivalent proof route for the Appendix-A
  argument: the different-period decay via the peripheral spectrum (Case 1),
  the sector non-repetition via the blocked fixed-point structure of
  Lemma bdcf (SelfOverlap), and the sector-match propagation plus the
  load-bearing κ/θ/φ phase assembly (Case 3). It also records the scope
  restriction of `periodicBasis_eventuallyLinearlyIndependent` (independence
  half only, no spanning clause).
- `dccsp17_thm41_forward_trace_preservation.tex` records that the forward
  implication of Theorem 4.1 is false as printed: a positive rescaling of a
  $p$-refinable tensor in irreducible form II stays in irreducible form II and
  $p$-refinable while its transfer map is no longer trace preserving. The
  corrected statement adds trace preservation of the transfer map, which the
  source's definition of $p$-divisibility presupposes. The note also records
  why the former forward canonicalization hypothesis, stated over the
  generated-family reading of irreducible form, is refuted rather than
  dischargeable. The corrected block-form theorem is proved without an
  extra canonicalization premise, and the refuted premises and their
  conditional forward/bundled theorems are retired. This forward gap is
  resolved; the converse root-selection gap below remains open.
- `dccsp17_root_kraus_rank_thm41.tex` records the Kraus-rank step that the
  converse implication of Theorem 4.1 uses without proof. Its four concrete
  obstructions (anticommuting quadratic perturbation, multi-block
  trace-rigidity counterexample, nilpotent zero-eigenspace deletion breaking
  positivity, and the primitive `(1, 3, 3, 1, 1)` self-loop rank-18/16/≤14
  family) are formalized in
  `TNLean/MPS/FundamentalTheorem/Refinement/NilpotentDeletionObstruction.lean`,
  the `M_3(ℂ)` all-singular classification and `d ≤ 3` / matrix-rank-`≤ 2`
  word-expansion bounds are formalized in
  `TNLean/MPS/FundamentalTheorem/Refinement/QutritRootRank.lean`, faithful
  complete reducibility and `d ≤ 2` simultaneous block lifting are formalized
  in `TNLean/MPS/FundamentalTheorem/Refinement/FaithfulBlockDecomp.lean`, the
  sharp minimal supplied-root obstructions (non-faithful `D = 3` with
  rank `4 > 3`, and faithful multi-block irreducible-form-II `D = 6` with
  rank `9 > 8` and an alternative rank-`6` root) are formalized in
  `TNLean/MPS/FundamentalTheorem/Refinement/FaithfulBlockRootObstructions.lean`,
  the `(m - 1, 1)`-compressed irreducible single-block expansion for all
  `m ≥ 3` and block-invariance/rank-nullity helpers are formalized in
  `TNLean/MPS/FundamentalTheorem/Refinement/MultiThreeBlockRootRank.lean`,
  the complete `M_4(ℂ)` all-singular classification, linearized word expansion
  (`Matrix.wordExpand` / `Matrix.HasWordExpansion`), unconditional single- and
  multi-block `D ≤ 4` Theorem 4.1 equivalence (covering all `D = 3` and `D = 4`
  targets uniformly), unrestricted arbitrary-`D` multi-four-block lifting, and
  reducible faithful `D = 5` root-rank theorems are formalized across
  `TNLean/MPS/FundamentalTheorem/Refinement/Quartic*.lean` (culminating in
  `QuarticRootRank.lean`), the arbitrary-dimension rectangular
  matrix-rank-`≤ 2` `(n - 1, 1)`-compression, universal `dim S ≤ 4` and full
  left-right skew-symmetric (`S = P⁻¹ Skew_m(ℂ) Q⁻¹`, `m ≥ 3`) word expansion,
  and arbitrary-`D` faithful `choiRank ≤ 4` / irreducible matrix-rank-`≤ 2`
  operator-span root-rank bounds are formalized in
  `TNLean/MPS/FundamentalTheorem/Refinement/RectRankTwoCompression.lean`,
  `LowDimWordExpansion.lean`, and `LowRankRootRank.lean`, the unconditional
  single- and multi-block qubit/qutrit/ququart (`d ≤ 4`) Theorem 4.1 equivalence
  across all bond dimensions `D ∈ ℕ` is formalized in
  `TNLean/MPS/FundamentalTheorem/Refinement/QuquartRootRank.lean`, and the
  general-dimension rectangular/square matrix-rank-`≤ 3` compression (`m, n ≥ 5`),
  codimension-two `(d - 2, 1)`-compressed normal form, step-two expansion, and
  `dim â ∈ {1, d - 2, d - 1}` word expansion (`d ≥ 5`), plus full quintic (`D = 5`)
  `(3, 1)`-compressed, `(4, 2)`-compressed, and matrix-rank-`≤ 3` word expansion,
  Choi-rank bounds, multi-block lifts, and MPS Theorem 4.1 converses/equivalences
  are formalized across
  `TNLean/MPS/FundamentalTheorem/Refinement/RectRankThreeCompression.lean`,
  `CodimTwo*.lean`, `QuinticDimTwo*.lean`, `QuinticCompressedExpansion.lean`,
  and `QuinticRankThreeRootRank.lean`, while targets of physical dimension
  `d ≥ 4` with irreducible faithful root blocks of dimension `D = 5` (Choi rank
  `≥ 5`, singular containing a rank-`4` matrix outside `(4, 1)`-, `(3, 1)`-,
  `(4, 2)`-compressed, and skew-equivalent classes) or `D ≥ 6` outside the proved
  general-`D` classes remain open.
- `dccsp17_orbit_phase_wraparound.tex` (local correction) records that the
  telescoping product of local phases in the proof of Theorem 4.1 fails as
  printed at the wraparound representative `k_u = q - 1`, where
  `k_{u+p} = 0`, and gives the corrected product.

For the matrix product operator symmetries of arXiv:2203.12563:

- `glm23_multiplicity_l_indices.tex` (local correction, resolved) records the
  reversed fusion multiplicity pairs in the printed coupled pentagon, the
  missing summed primed fusion indices in the gauge display, and the
  analysis/synthesis convention; both the general coupled pentagon
  (`MixedPentagon.lean`) and the general multiplicity-gauge law
  (`BoundaryActionLMatrixGauge.lean`) are now formalized.
- `glm23_wha_parent_completion.tex` (scope restriction, resolved)
  distinguishes the weak-Hopf average of the canonical support projection
  from averaging its complement. It records the explicit adjoint-closure,
  positive-length unit-calibration, and finite-family normalization
  hypotheses under which the support is fixed, the weak-Hopf realization with
  its finite-set and Bell-pair instances, and its derivation for any
  compatible tensor injective after blocking (unit support comes from the
  ideal structure of the state boundary space, without the identity at the
  injectivity length). For the Bell-pair state tensor, compatible with its
  operator tensor and injective at one site, the average is
  `E_n(X) = r⁻² tr(Q_n X) Q_n` and the support projection is `P_n = Q_n`, so
  the uncompleted average `E_n(I − P_n)` vanishes at every positive length,
  while `I − P_n ≠ 0` for `r ≥ 2` and `n ≥ 2`.

- `glm23_mixed_weak_hopf_realization.tex` (scope restriction, open) records
  that an unital weak-Hopf realization cannot equal the zero-extended enlarged
  mixed operator whenever `d₀ + d₁ > 0`, constructs the active-space weak-Hopf
  realization from fusion data for arbitrary block counts `r ≥ 1` and arbitrary
  dependent action multiplicities `m : Fin r → ℕ` (`∀ a, 0 < m a`, `m unit = 1`,
  `JointActiveSingleBlockWeakHopf.lean`), lifts it via an isometry to a
  nonunital enlarged-space weak-Hopf representation (`NonunitalWeakHopfRepresentation.lean`,
  `NonunitalEnlargedWeakHopf.lean`) whose operator tensor equals
  `arbitraryPhysicalMixedMPO` verbatim and whose completed average recovers
  `arbitraryPhysicalMixedInteraction`, upgrades `MixedActiveMultiplicityFusionData`
  (including its multiplicity-one specialization `ofScalarGramMultOne`) to the full Böhm–Nill–Szlachányi
  `C*`-weak-Hopf algebra axioms and antipode (`JointActiveSingleBlockWeakHopf.lean`,
  `JointMixedWeakHopfAxioms.lean`,
  including unconditional weak-unit comultiplication, strict non-unitality
  `Δ(1) ≠ 1 ⊗ 1`, weak-counit multiplication under complete endpoint fusion or
  fusion-dimension equality, and the third antipode axiom from blocked-word
  column-isometry), proves the same axioms on the canonical pair-groupoid
  witness alongside sharp counterexamples, and extends all 15 BNS `C*`-weak-Hopf
  axioms to multi-block (`s ≥ 1`) arbitrary-alphabet `JointMixedFusionData`
  (`JointMixedWeakHopfAxioms.lean`), with inductive reduction from blocked
  `spanLength` to one-site (`L = 1`) sector isometry (`JointMixedWeakHopfOneSite.lean`),
  unconditional realization for bond-dimension-1 permutation actions
  (`JointMixedWeakHopfInvertible.lean`), and exact antipode-vs-word-isometry
  characterization plus trace obstructions refuting the unweighted antipode
  `S(X) = (σ X)†` when `∑_x M_{a,x,y} ≠ χ₀(a)` or `∑_y M_{a,x,y} ≠ χ₁(a)`
  (`JointMixedWeakHopfObstruction.lean`), and constructs the weighted BNS
  `C*`-weak-Hopf antipode `S_w(T^{(p,q)}) = (w(p)/w(q)) (T^{(q,p)})†` via
  diagonal physical-letter rescaling in unified `JointMixedFusionData`
  (`JointMixedWeakHopfRealization.lean`),
  deriving all 15 BNS axioms automatically from weighted unitary Frobenius
  reciprocity (`JointMixedWeakHopfWeightedAxioms.lean`), derives all weighted
  Frobenius reciprocity data, completeness, unitary bond gauges, unit fusion
  caps, unitary slice-adjoint intertwiners, and combinatorial Perron–Frobenius
  weights `w_t = ∑_{c,x} d_c M_{c,x,t}` automatically from block-scalar endpoint
  physical Gram matrices and periodic adjoint duality of unitary normal MPOs
  (`JointBlockActionGram.lean`, `JointWeightedSliceAdjoint.lean`,
  `JointMixedWeakHopfWeightedDerivation.lean`), removes both pre-isometric
  action maps and literal `L₀ = L₁` equality via Gram-square-root whitening and
  the multi-block Haar cointegral unitary gauge upgrade
  (`FusionWeightedWeakHopfRealization.lean`), and instantiates the general
  constructor on the concrete `Rep(S₃)` regular module while proving
  impossibility of unweighted `JointMixedFusionData` on the same representation
  (`JointMixedWeakHopfRepS3.lean`), constructs the physically rescaled weighted
  joint mixed path with verbatim endpoint parent equality and a uniform `[0, 1]`
  periodic spectral gap (`JointWeightedMixedPathGap.lean`), recovers the
  ambient-completed weighted weak-Hopf parent interaction with total and
  per-label periodic commutation, exact ground space, uniform `[0, 1]` gap, and
  complete `Rep(S₃)` regular-module instantiation
  (`JointWeightedWeakHopfParent.lean`), and lifts the weighted weak-Hopf
  realization to nonunital enlarged-space realizations along arbitrary physical
  isometries, zero-padded spectator inclusions, polar-to-original ambient
  inclusions, and enlarged `Rep(S₃)` regular-module spaces with
  strict-enlargement unital obstruction and uniform `[0, 1]` gap `0 < δ ≤ 1`
  (`JointNonunitalEnlargedWeakHopf.lean`,
  `JointPolarEnlargedWeakHopf.lean`, `JointRepS3WeakHopfParent.lean`). Non-scalar endpoint physical Gram matrices
  remain genuinely obstructed for the literal mixed MPO.

- `glm23_reps3_z3_table.tex` records that the printed action of `ψ` in the
  `ℤ₃` phase of `Rep(S₃)` fails the representation identity, and that the
  trivial action of `ψ` is forced by the source's identification of that phase
  with part of `𝓜_TY`.
- `glm23_reps3_su24_module_list.tex` (scope restriction, resolved) records
  that completeness of the listed `Rep(S₃)` and `su(2)₄` phases holds on any
  number of blocks once the duality `M_{a*} = M_aᵀ` of a module category is
  imposed, with a two-block representation of `Rep(S₃)` showing that the
  representation identity alone does not determine the list.
- `glm23_mpo_symmetric_mps_scope.tex` (scope restriction, open) records the
  formal scope of MPO-symmetric MPS phases: arbitrary-boundary reconstruction,
  multiplicity `F`/`L` matrices, joint gauge-equivalence upgrades of the
  injective phase theorem (`InjectivePhaseClassification.lean`), multi-block
  differentiable necessity (`ActionLMatrixGaugeEquiv.lean`), joint block
  slice-adjoint duality (`JointBlockSliceAdjoint.lean`), the scoped
  block-injective phase classification theorem
  (`BlockInjectivePhaseClassification.lean`), general fusion-category pointwise
  exact-MPS phase invariance (`FusionPointwise*.lean`), and explicit local
  Ocneanu rigidity of the single-block coupled pentagon locus for every
  `m ≤ 1` left-cancellative fusion action (including all finite-group,
  Fibonacci, Ising, and Tambara–Yamagami single-block actions) and for the
  multiplicity-2 regular `Rep(S₃)` action (`FusionFSymbols.lean`,
  `SingleBlockCoupledPentagon.lean`, `FusionLocalOcneanuRigidity.lean`,
  `RepS3LocalOcneanuRigidity.lean`), as well
  as general arbitrary-multiplicity ($m_a \ge 1$) local Ocneanu rigidity on the
  entire single-block coupled-pentagon locus for any fusion ring — proving
  `HasHaarCointegral` unconditionally without unitarity or unitarizability by
  specializing the multi-block weak-Hopf algebra and global-dimension
  positivity theorem (`FusionMultiBlockGlobalDimPos.lean`) at `s = 1` and
  applying the Larson–Radford trace collapse (`FusionHopfCointegral.lean`,
  alongside an explicit non-unitarizable `ℤ₂` witness) — and unconditional varying-bond phase
  classification (`FusionHaarCointegral.lean`,
  `FusionUnconditionalPhaseClassification.lean`), as well as multi-block
  ($s \ge 1$) coupled-pentagon realization, extended module-endomorphism
  coproduct, weight-parameterized and automatic-NIM-eigenvector Haar cointegral,
  coboundary-rescaled unitary gauge upgrade, local Ocneanu rigidity, relative
  orbit clopenness, and regauged-subsequence/continuous path gauge invariance on
  the multi-block Haar locus (`MultiBlockCoupledPentagon.lean`,
  `FusionMultiBlockCoproduct.lean`, `FusionMultiBlockWeightedHaar.lean`,
  `FusionMultiBlockHaarCointegral.lean`, `FusionMultiBlockOcneanuRigidity.lean`),
  unconditional varying-bond multi-block pointwise exact-MPS phase invariance,
  bidirectional fixed-`F` multi-block phase classification via isometric
  endpoint embeddings and three-stage canonical parent paths, and an explicit
  Yang–Lee Fibonacci witness showing strictness of the multi-block Haar boundary
  (`MultiBlockSameGroundSpaceInvariance.lean` through
  `MultiBlockNonHaarYangLeeCounterexample.lean`), and the off-Haar multi-block
  canonical matrix cointegral theory — automatic multi-block Frobenius
  reciprocity, continuous `GL`-covariant matrix cointegral, nonzero-global-dim
  local Ocneanu rigidity, full orbit clopenness, varying-bond phase invariance,
  and unconditional Yang–Lee Fibonacci off-Haar rigidity and phase invariance
  (`FusionMultiBlockFrobeniusReciprocity.lean`,
  `FusionMultiBlockFrobeniusCointegral.lean`,
  `FusionMultiBlockCanonicalRigidity.lean`,
  `MultiBlockOffHaarYangLeeRigidity.lean`), alongside the remaining vanishing
  canonical global-dimension (`λ_t(L) = 0`), non-scalar Gram sufficiency, and
  beyond-exact-MPS path frontier.
- `glm23_mixed_path_parent_commutation.tex` (scope restriction, open) records
  that Section 5 takes the canonical parent along the mixed path without
  showing that it commutes with the common operators, gives an explicit
  non-unitary involutive on-site symmetry with every action, fusion and
  equal-L-matrix hypothesis satisfied for which the canonical parent does not
  commute, and shows that for `Z₂` acting by unitary on-site representations
  the outcome depends on the virtual gauge of the endpoint tensors, which the
  source does not fix: in a canonical gauge the two-site boundary range of the
  common operator is closed under the adjoint and the canonical path commutes,
  while in a gauge whose action gauge is not proportional to a Hermitian
  matrix both fail (checked in exact rational arithmetic); it formalizes
  commutation along the closed interval under adjoint closure of the two-site
  boundary range.
- `glm23_mixed_operator_one_site_injectivity.tex` (false source claim,
  resolved) records that the one-site injectivity of the common operator of
  the Section 5 interpolation fails in the full aligned setting: for
  `Rep(A₄)`, two injective endpoint states with injective endpoint operators,
  common fusion tensors and equal F- and L-symbols, the crossed corners of the
  three-dimensional object are not spanned, for every gauge of the action
  tensors preserving the L-symbols (checked in exact rational arithmetic);
  the claim
  holds with multiplicity one (now formalized alongside the three-site
  normality substitute).
- `glm23_block_injective_mixed_path.tex` (scope restriction, open) records
  that the block-injective interpolation of Section 5 uses no commutation of
  the path Hamiltonians, so its exact action and fusion are formalized without
  adjoint closure, while any commutation statement inherits the one-block
  counterexample. For arbitrary (non-separated) local alphabets satisfying
  simultaneous one-site spanning, `JointMixedPathGroundSpace.lean` and
  `JointMixedPathGap.lean` identify the periodic ground space with
  `span{|ψ_{A_x(γ)}⟩}`, prove continuity of its ground projection, and establish
  a single uniform spectral gap over the entire closed interval `γ ∈ [0, 1]` and
  all `N ≥ 2` for both the extended interaction and the literal canonical parent
  Hamiltonian, alongside polar-compressed action, fusion algebra, and `L`-matrix
  multiplicity-gauge alignment (`PhaseClassification/ActionLMatrixGaugeEquiv.lean`),
  with multi-block parent commutation under union adjoint closure or dual-gauge
  data (`JointMixedParentCommutation.lean`), unblocked unital
  `WeakHopfRepresentation` realization on `JointMixedPhysical`, and exact `[0, 1]`
  completed parent recovery with total/per-label commutation, exact ground space,
  and uniform spectral gap (`JointMixedWeakHopfRealization.lean`), and full
  15-axiom BNS `C*`-weak-Hopf structure (`JointMixedWeakHopfAxioms.lean`,
  `JointMixedWeakHopfOneSite.lean`, `JointMixedWeakHopfInvertible.lean`,
  `JointMixedWeakHopfObstruction.lean`, including inductive one-site sector-isometry
  reduction, unconditional bond-dimension-1 permutation realization, and trace
  obstructions for the unweighted antipode `S(X) = (σ X)†`), weighted BNS
  `C*`-weak-Hopf antipode and automatic derivation of weighted Frobenius
  reciprocity and Perron–Frobenius weights from raw gauge-equivalent `L`-matrices
  under block-scalar physical Gram and unitary normal periodic-adjoint MPOs
  (`JointMixedWeakHopfRealization.lean`, `JointMixedWeakHopfWeightedAxioms.lean`,
  `JointMixedWeakHopfWeightedDerivation.lean`, `JointBlockActionGram.lean`,
  `JointWeightedSliceAdjoint.lean`, `JointMixedWeakHopfRepS3.lean`,
  `FusionWeightedWeakHopfRealization.lean`), and weighted parent paths, completed
  weighted weak-Hopf parent recovery, and nonunital enlarged-space weighted
  realizations along arbitrary physical isometries, zero-padded spectators,
  polar-to-original ambient inclusions, and enlarged `Rep(S₃)` regular-module
  spaces (`JointWeightedMixedPathGap.lean`, `JointWeightedWeakHopfParent.lean`,
  `JointNonunitalEnlargedWeakHopf.lean`,
  `JointPolarEnlargedWeakHopf.lean`, `JointRepS3WeakHopfParent.lean`). The unrestricted
  adjoint-closure-free commutation statement remains open.
- `glm23_fibonacci_module_rank_scope.tex` records that the source's claim that
  the Fibonacci algebra has only the two-block invariant subspace is
  formalized for at most two blocks, where the nonnegative integer
  representations with trivial unit action are classified directly, and
  sketches the Perron--Frobenius argument for any number of blocks.

For the matrix product operator algebras of arXiv:2204.05940:

- `mrgscp22_pre_bialgebra_counit_scope.tex` (scope restriction, resolved)
  records the counit criterion for arbitrary complete zipper families and
  the construction from a finite-dimensional cosemisimple pre-bialgebra
  with an injective unital physical representation. Wedderburn--Artin gives
  the dual block decomposition; boundary closedness gives exact fusion
  tensors and their biorthogonal left inverses; physical faithfulness gives
  the simultaneous one-letter inverse. The existing counit construction
  then applies to the identified letters. Cosemisimplicity is the explicit
  source hypothesis at line 1642, not a consequence of physical faithfulness.
  Arbitrary complete zipper families still need a counit witness.

For the strong and weak symmetries of matrix product density operators in
arXiv:2504.16985:

- `sun25_mpdo_symmetry_boundary_scope.tex` (resolved) records that the family
  predicates and the purification lemma now retain an arbitrary virtual
  boundary of the source's boundary-weighted density operators; only the
  local-purifying-tensor and normal-purification gauge characterizations
  remain identity-boundary results.

For the MPU action on injective MPS blocks in arXiv:2502.20257:

- `fbc25_boundary_dressed_l_symbols.tex` (local fix, resolved) records that
  the scalar gauges of fusion and action tensors and the L-symbols are
  defined by comparison against long words, since the reduction theorem gives
  no bare-scalar uniqueness; proves the gauge law of the L-symbols in that
  form; and shows that rescaled tensors realize every scalar gauge, so the
  single-block, stabilizer-form and block-independence arguments hold
  verbatim.
- `fbc25_mpu_action_stabilizer_source_audit.tex` (open gap, resolved)
  separates the positive-length MPS reduction route to action tensors from the
  stronger arbitrary-boundary MPO-algebra route, records the nilpotency and
  tailwise scalar-uniqueness hypotheses, corrects the empty-word summation in
  the printed residual expansion, fixes the left-action and scalar-gauge
  conventions (including the swapped-order prose typo preceding Equation (20)),
  explains the stabilizer/coset and $H^2(H,\mathbb C^\times)$-torsor meanings
  of $(H,\psi)$, and is resolved by the unifying simple-MPU theorem in
  `TNLean/MPS/MPU/Representation/ActionStabilizerClassification.lean`
  (simultaneous common blocking of fusion and action reductions with preserved
  anomaly and L-symbol action-gauge classes, basepoint-conjugacy transport, and
  end-to-end stabilizer classification and block-independence criterion
  directly on `MPOTensor.GroupFamily.IsRepresentation`, with the four local
  conventions tracked in their companion notes).

For the Ising string-net operators of arXiv:1511.08090, Appendix D.2:

- `bmwshv17_ising_boundary_tensor_normalization.tex` records that the formal
  tensors omit the factors `v_e v_f` of the `G`-symbols and store the `σ`
  tensor multiplied by `√2`, so that all entries lie in `ℤ[√2]`; states the
  fusion rule `O_σ² = O_1 + O_ψ` in both the scaled and the rescaled form; and
  shows that the source's G-symbol tensors are related to the formal tensors by
  the diagonal bond similarity `g(u, l) = (v_u / v_l)^{1/2}`, so omitting the
  factors `v` leaves the periodic operators and the fusion algebra unchanged.

For the domain walls of anomalous symmetries in arXiv:2405.00439:

- `gs24_czx_action_left_vectors.tex` records that the left action vectors
  printed for the two CZX product states do not give reductions, the
  corrected vectors $\langle1|$ and $-\langle0|$, and that the ratio
  $L_0/L_1=-1=\omega$ is unchanged.
- `gs24_domain_wall_nondegenerate.tex` records the conventions that domain
  walls and their phases are nonzero and that the local action of the
  symmetry on a domain wall holds against blocked regions of the two ground
  states.
- `gs24_domain_wall_half_string_gluing.tex` (scope restriction, resolved)
  records the former glued-only restriction on the domain-wall endpoint
  exchange `eq:z2int` and its resolution in `DomainWallHalfChain.lean` and
  `DomainWallHalfChainStatistics.lean`: buffered right-absorption (`eq:Wdef`)
  is derived directly from `BlockActionData` and residual nilpotency bounds
  with no extra hypotheses, yielding the open-leg half-chain exchange
  (`eq:z2int`), triple-exchange statistics (`DWstat`), Section IV.B–IV.C
  finite-group open-leg half-chain exchange, and gluing recovery of the
  periodic string identities.
- `gs24_unbroken_subgroup_stabilizer.tex` (false source claim) records that
  the unbroken subgroup `H` of the classification of the L-symbols by `H`
  and a point of an `H^2(H, C^×)`-torsor (a class `alpha` once a
  trivialization of `ω|_H` is chosen) is the stabilizer of one block, as in
  arXiv:2203.12563, not the kernel of the action on blocks printed in
  arXiv:2405.00439; the two agree exactly when the stabilizer is normal, in
  particular for abelian groups, and `S_3` acting on three blocks separates
  them.
- `gs24_truncation_detector_endpoint_dependence.tex` (false source claim,
  resolved) records that both the printed four-operator commutator (`detecZ2`)
  and the reversed-left-endpoint finite-group display (`detectG`, line 2109)
  are false as printed for arbitrary circuit or source-factor truncations
  (refuted by `Z_j X^{⊗[i,j]}` and the even-order cyclic clock–shift circuit in
  `FiniteGroupDetectorClock.lean`). Under the line-2108 prose ordering
  `i_0 < i_1 < ... < i_m < j_0 < j_m < ... < j_1`, all endpoint dependence
  cancels unconditionally, extracting `(cyclicInvariant ω g m)⁻¹` for arbitrary
  unitary one-site string endpoints (including a six-operator `m = 2` `ℤ₂`
  detector) and specializing automatically with zero added endpoint or
  unitarity hypotheses to canonical-form-II truncated symmetries of
  arXiv:2502.20257 (`DetectorCentralWindow.lean`, `TruncatedWallCreation.lean`,
  `DetectorGeometry.lean`, `FiniteGroupDetectorForward.lean`,
  `FiniteGroupDetectorCorrected.lean`, `FiniteGroupDetectorFBC25.lean`).

For the group matrix product operators of arXiv:2203.12563:

- `glm23_pbc_group_mpo_single_shift.tex` records that the periodic display
  $U_g=\bigotimes_i (L_g^i\otimes L_g^{i+1})W_g^{i,i+1}$, read literally,
  shifts every site twice, and that the printed tensor and the printed
  $\mathbb Z_2$ example fix one left shift per site.
- `glm23_arbitrary_boundary_coset_mps_bond_dim.tex` (local correction,
  resolved) records that the printed arbitrary-boundary coset MPS tensor
  assigns each block virtual bond dimension $|G/H|$, which fails
  $V_{g,x}W_{g,x}=\mathbf{1}$, Eq. `(MPOsymG)`, and
  $O_e\ket{\psi_x}=\ket{\psi_x}$ whenever $|H|>1$ (explicitly on
  $G=\mathbb{Z}_2$, $X=\{\ast\}$, $\omega=1$, $L=1$), whereas giving each
  block the group bond space $\mathbb{C}[G]$ with the same $L$-symbol weights
  repairs every identity for all $H\le G$, equals $O_e\ket{\psi_x^{\mathrm{pr}}}$
  for normalized $\omega$, and is gauge-equivalent to the printed tensor when
  $H=\{e\}$. It also records the exact diagonal-gauge characterization of
  physical and projective equality of coset blocks (`ArbitraryBoundaryCosetDistinctness.lean`)
  and the explicit action-tensor gauge in every compatible class $[L]$ on $G/H$
  making distinct cosets non-proportional at every $N\ge 1$ with exact
  (and projective) physical stabilizer $H$.
- `glm23_klein_printed_anomaly_scope.tex` records that the printed sentence
  on the one-qubit $\mathbb Z_2\times\mathbb Z_2$ symmetry, "the only
  non-trivial 3-cocycle element is $\omega(ab,ab,ab)=-1$", is read through the
  diagonal values $(+1,+1,-1)$, which are formalized for every choice of fusion
  tensors (class $(0,0,1)$), and that the printed $L$-symbol relations for $a$
  and $b$ are forced between the two blocks exchanged by the generator.
- `glm23_z2z2_anomaly_detector_scope.tex` records that the two-qubit
  $\mathbb Z_2\times\mathbb Z_2$ tensors, dressed by the on-site
  $Z$ on the second qubit, form an exact normal representation whose
  anomaly three-cocycle has the detector values $(+1,+1,-1)$ of the type-II
  row of the table. The separation of the eight classes by these values is now
  formalized, so the anomaly class is the type-II class; the comparison with
  the original odd-ring or two-site-blocked family remains open.

For the PVBS spectral formulas of Bachmann--Nachtergaele, arXiv:1112.4097:

- `bn12_pvbs_periodic_gap.tex` (scope restriction, resolved) records the PVBS
  spectral-gap formalization for arbitrary complex hopping parameters: in the
  one-species model ($q = \mu e^{i\theta}$), the exact finite-ring occupation
  decomposition and uniform lower bound $(\mu - 1)^2 / (1 + \mu^2)$ for all
  $N \ge 2$, the exact periodic one-particle Fourier dispersion and critical
  gaplessness, the complete open-chain one-particle Dirichlet spectrum and exact
  gap $1 - \frac{2\mu}{1+\mu^2}\cos(\pi/N)$, and the uniform open-chain
  multi-particle spectral gap (`PVBSOpenChainGap.lean`); and for the general
  $n$-species model (`PVBSMultiSpecies.lean`), the two-site projector and
  $n = 1$ recovery, individual species-number conservation, single-species
  periodic/open dispersions and critical gaplessness, the exact
  $2^n$-dimensional open-chain ground space ($N \ge n$), small-ring
  ($2 \le N \le n$) vacuum non-uniqueness, the bound-pair refutation of
  $H^{\mathrm{ring}} \ge c(\|c\|)\mathcal N$ for $n \ge 2, N \ge 3$, the
  uniform open-chain multi-particle spectral gap and complete open-chain
  phase-diagram dichotomy (`PVBSMultiSpeciesOpenGap.lean`), the exact periodic
  vacuum uniqueness for all $N > n$, uniform periodic multi-particle spectral
  gap across all $N \ge 2$, and complete periodic phase-diagram dichotomy
  (`PVBSMultiSpeciesPeriodicBounds.lean`, `PVBSMultiSpeciesPeriodicGap.lean`),
  the refutation of the conjectured open-chain exact thermodynamic gap
  $\min_i (1 - |q_i|)^2 / (1 + |q_i|^2)$ for all $n \ge 2$ via 3-term
  edge-triplet and general $n$-species Neumann spin-wave bound states
  (`PVBSMultiSpeciesEdgeGapBound.lean`, `PVBSMultiSpeciesEdgeSpinWave.lean`),
  and the proof that the conjectured exact thermodynamic gap holds on the
  periodic ring for all $n \ge 1$ above a threshold $N \ge N_0(\vec q)$ (with
  finite-ring resonance attainment), together with the sharp $N = n + 1$
  zero-vacuum periodic ring spin-wave obstruction for all $n \ge 3$
  (`PVBSMultiSpeciesPeriodicExactGap.lean`,
  `PVBSMultiSpeciesPeriodicObstruction.lean`).

For the one-species PVBS example of arXiv:2011.12127, Section IV.C.4:

- `cpgsv21_pvbs_threshold.tex` corrects the right-boundary threshold under
  `q = 1 + λ`, records the finite-ring condition `q^N ≠ 1` for periodic
  vacuum uniqueness, and gives the critical W-state counterexample. The
  open-chain ground space and both geometric localization regimes are
  formalized; no uniform spectral-gap theorem is claimed.

For the AKLT example of arXiv:2011.12127, Appendix A:

- `rmp_example_parent_hamiltonian_scope.tex` (scope restriction, resolved) records
  the source scope of the GHZ, cluster, and AKLT example parent Hamiltonians
  (arXiv:2011.12127, arXiv:quant-ph/0608197, arXiv:1210.6613). All three
  examples are now formalized as operator identities: the two-site GHZ Ising
  projector `(1/2)(I - Z ⊗ Z)`, periodic ferromagnetic Ising ground space and
  exact spectral gap `4` for `N ≥ 2` (`GHZIsingHamiltonian.lean`); the
  three-site cluster stabilizer projectors `(1/2)(I ∓ Z_0 X_1 Z_2)`, periodic
  cluster ground state and exact spectral gap `2` for `N ≥ 3` in both sign
  conventions (`ClusterStabilizerOperator.lean`); and the periodic and open
  AKLT polynomial and spin-`2` projector Hamiltonians.
- `rmp_aklt_pauli_basis_sign.tex` records that in the printed basis
  $\ket{+}=i(\ket{-1}+\ket{+1})/\sqrt2$, $\ket{-}$, $\ket{0}$ the AKLT tensor
  becomes $(\sigma_x,-\sigma_y,\sigma_z)/\sqrt2$, not the printed
  $(\sigma_x,\sigma_y,\sigma_z)/\sqrt2$. The two agree up to the virtual gauge
  $\sigma_y$ and the scalar $-1$, so the states differ only by the global sign
  $(-1)^N$; the printed Pauli form holds exactly with the phase of $\ket{+}$
  conjugated. These identities are formally verified.

For the log-depth preparation of matrix product states in arXiv:2307.01696:

- `mswc24_mixed_polar_injectivity_scope.tex` retains the false-source record
  for footnote 3's full-input pseudoinverse claim, with a nonzero two-site GHZ
  tensor witness. The local correction is proved: parametrize the actual polar
  support by an isometry, apply the inward sweeps to that input, and reconstruct
  the full polar partial isometry with the support embedding's adjoint.
  A formal normal, unital and trace-preserving witness also satisfies the
  physical-dimension capacity condition and refutes the full-input identity.
- `mswc24_sequential_factorization_positive_block_length.tex` records that the
  sequential factorization of the isometry of the blocked tensor, eqs. (13)--(15),
  is stated for block lengths `q ≥ 1`, that the empty block `q = 0` is injective
  only for `D ≤ 1`, holds trivially at `D = 1` and fails at `D = 0`; since the
  source blocks at least one site, `q ≥ 1` is adopted as the convention.
- `mswc24_ghz_form_local_orthogonality.tex` (scope restriction, resolved)
  records that the GHZ form of the fixed-point state of a basis of normal
  tensors, eq. (19), is stated for an arbitrary family of pairs, that the
  identity `|Ω'⟩ = W^{⊗M}|χ_M⟩` needs no hypothesis, that the isometry of `W`
  and the normalization of `|Ω'⟩` take the local orthogonality
  `⟨ω_j|ω_{j'}⟩ = δ_{jj'}` asserted after eq. (S7) as a hypothesis, and that
  disjoint supports give its off-diagonal half. Local orthogonality is proved
  for canonical fixed-point pairs placed on disjoint block supports, the
  finite-`q` block-diagonal positive part is refuted for overlapping blocks,
  and the corrected limiting identification is now formalized in
  `LimitingPositivePartGHZ.lean`: reading the limiting positive part
  `blockSumPosLimit` as a tensor on `M ≥ 1` sites reproduces the embedded
  canonical pair sum `∑_j ⊗_k |ω_j⟩_{R_k L_{k+1}}` and its normalized
  `b^{-1/2}` GHZ form `W^{⊗M}|χ_M⟩`.
- `mswc24_multiplicity_fixed_point.tex` records that when a block of the
  canonical form has multiplicity `m_j ≥ 2`, the block form of the positive part
  in eq. (S5) fails and the state `V^{⊗M} ∑ⱼ βⱼ |Ω_j⟩` of eq. (S7) does not
  approximate `|φ_N⟩`: for `A⁰ = diag(1, 1, 0)`, `A¹ = diag(0, 0, 1)` the overlap
  tends to `1/√5` for every blocking length. The failure lies in the coefficients:
  with the pairs of block `j` on one copy `k_j` and `β'ⱼ = βⱼ (cⱼ / μ_{j,k_j}^q)^M`
  in place of `βⱼ`, the state of eq. (S7) is the corrected state and satisfies
  part (ii) of the approximation-error lemma for all nonzero complex weights, also
  for blocks whose `q`-site states overlap, at the rate of
  `mswc24_block_form_mixed_overlap.tex`.
- `mswc24_block_form_mixed_overlap.tex` (false-source, resolved) records that
  the block form of the positive part in eq. (S5) also fails when every
  multiplicity is one, because `B†B` couples distinct blocks through the
  overlaps of their `q`-site states, and that part (ii) of the
  approximation-error lemma fails for the state of eq. (S7): for
  `A⁰ = diag(1, 3/5)`, `A¹ = diag(0, 4/5)` the error is at least `(9/25)^q/16`
  for `M ≥ 3`, which the printed rate `(N/q) e^{-γq/ξ_diag}` does not control
  since the one-dimensional blocks leave `ξ_diag` unconstrained. When the
  `q`-site states of distinct blocks are orthogonal, the block form holds for
  multiplicity one and every mixed transfer map is nilpotent, so that case is
  subsumed by the general overlapping-blocks bounds. For overlapping blocks
  with arbitrary multiplicities and arbitrary nonzero complex copy weights, the
  first- and second-order normalized-state bounds `ε ≤ C y e^{C y}` and
  `ε ≤ C' y` (with `ξ` incorporating the mixed transfer spectra) are formalized
  for all `M ≥ 1` in `RepeatedOverlappingBlockWeights.lean` and
  `RepeatedSecondOrderBlockError.lean` (combining the `M ≥ 2` relative-row
  argument with the `M = 1` quadratic projection bound).
- `mswc24_repeated_block_corrected_state.tex` records the corrected block form
  of the positive part for blocks with multiplicities, `P = ∑ⱼ cⱼ L_j P_j L_jᴴ`
  with `L_j = ∑ₖ (conj(μ_{j,k}^q)/cⱼ) K_{j,k}`, which is of rank one in the copy
  index, and the corrected approximating state `V^{⊗M} ∑ⱼ βⱼ L_j^{⊗M} |Ω_j⟩`
  with the source's weights. Part (ii) of the approximation-error lemma is
  proved for it in full generality for overlapping blocks (which subsumes
  orthogonal blocks as a special case) at the corrected rate for all nonzero
  complex weights, with constants independent of the weights, at first and
  second order (`RepeatedOverlappingBlockWeights.lean`,
  `RepeatedSecondOrderBlockError.lean`, and `OneCopyPairState.lean`); numerical
  checks on the counterexamples are recorded.
- `mswc24_repeated_overlap_small_weight_sum.tex` is a resolved scope restriction:
  for repeated blocks whose `q`-site states overlap, an earlier bound for the
  corrected state carried the factor `min(1, b)^{-1/2}` with `b = ∑ⱼ |βⱼ|²`. An
  estimate of the positive part relative to the block weights, from a Sylvester
  equation, removes it: `ε ≤ C y e^{C y}` and `ε ≤ C' y` hold for all nonzero
  complex weights, with constants independent of the weights.
- `mswc24_decaying_correlations_windowed_connected.tex` is the resolved
  false-source note for Lemma 2 of the Supplemental Material. It records that
  the lemma holds in modulus for the source's
  observables, whose one-point functions vanish exactly at every `N ≥ s`, but that
  its printed real inequality fails for nonreal and for negative `λ₂` and its Hermitian reading
  fails in general, since the limit correlator of Hermitian observables is a
  multiple of `|λ₂|^t cos(tθ + φ)`. The formal Hermitian statement asserts the
  bound in every window of `K ≤ 2` consecutive separations. The note also lists
  the remaining repairs to the proof of Theorem 1 (normal versus injective,
  Jordan blocks, a factor `1/2`, the light cone at `s = 2T + 1`) and the depth
  constant `ξ/4`, which is implicit in the source's final inequality.
- `mswc24_depth_lower_bound_constant.tex` is the resolved local-correction
  note for the constants of the closing inequality in the proof of Theorem 1:
  `(1 - δ)^{k/2} < 1/e` gives a trace distance above `1 - 1/e - o(1)`, not
  `√(3/4)`, and the factor `γ` of the final chain is undefined. Neither affects the rate
  `4/ξ`; the formal bound `(ξ/4) log N ≤ T + (ξ/4) log(T+1) + C` and the
  `Θ(log N)` depth at fixed error carry it.
- `mswc24_depth_lower_bound_gauge.tex` records that Theorem 1 (no preparation
  in depth `o(log N)`) was first formalized for a normal tensor in the gauge
  `∑ᵢ Aⁱ†Aⁱ = 1`, `E_A(ρ) = ρ`, `ρ > 0`, `Tr ρ = 1` of eq. (5), together with a
  quantitative form `N ≤ C(T+1)e^{b(T+1)}`; resolved: the reduction of a normal
  tensor to this gauge, with which both proofs begin, is now formalized, and
  the theorem holds for every normal tensor.
- `mswc24_depth_upper_bound_divisible_length.tex` records that the preparation
  of a normal translation-invariant state with error `ε` in depth
  `O(log(N/ε))`, eq. (1), was first proved for chain lengths divisible by a
  block length `q` with `a log(N/ε) + b ≤ q ≤ 2 (a log(N/ε) + b)`, as in the
  `N/q` equal blocks of eq. (10); resolved: a larger last block, as in the
  proof of the lower bound, covers the chains with `N ≥ q`, and chains shorter
  than the block length are prepared exactly in depth `O(N)`.
- `mswc24_depth_upper_bound_nonzero_state.tex` records that the normalized
  state of eq. (1) presupposes `|φ_N(A)⟩ ≠ 0`, gives a normal tensor with
  `|φ_2(A)⟩ = 0`, and records that the formal statement assumes nonvanishing,
  which holds for every `N ≥ N₀`.
- `mswc24_tree_measurement_scope.tex` records that the tree circuit with
  measurements (paragraph "Tree-RG circuit with measurements") is formalized
  as a sequence of measurement rounds, with teleportation along chains of hops
  in one round of depth `2` and layers of distant register gates in depth
  `4 s + K`; trees on leaves of unequal widths remove the former restriction to
  chain lengths divisible by `s 2^{k+1}` (whose one-site and equal-block
  precursors were retired in Wave T-13a), giving the bound
  `O(log log(N/ε))` for normal tensors and every chain length (resolved);
  two-site gates between distant sites are covered only at odd separation, on
  disjoint stretches, which the trees do not need.
- `mswc24_inhomogeneous_scope.tex` records that the preparation of
  inhomogeneous short-range correlated states (paragraph "Inhomogeneous
  short-range correlated MPS") is formalized for a ring with bond dimensions
  at most `D`, varying along the ring and handled by zero padding, and for
  blocked tensors that need not be injective, the block unitaries
  implementing isometric extensions `W_k` of the partial isometries `V_k`
  with error exactly `ε(Ω, φ_pos)`; the remaining restriction is blocks of at
  least `3D` sites, against the source's requirement `d^q ≥ D²`, which for
  such blocks implies the hypothesis `D² ≤ d^{3D}` of the exact error
  identity, with the finite-correlation assumption
  stated for one ring with error `δ`. For sequences with the explicit lower
  bound `c log N ≤ ℓ_k`, `c > 0`, finite exceptional rings are now prepared
  exactly and their depths absorbed into one constant: `T_N ≤ C L_N` for
  every positive ring length. If `L_N = O(log N)` and `δ_N → 0`, the prepared
  states have logarithmic depth and vanishing error. The skewed GHZ
  obstruction in `InhomogeneousRateObstruction.lean` resolves the
  qualitative-vs-uniform-rate question negatively: a bond-dimension-2
  inhomogeneous sequence achieves `δ_N = O(1/N²) → 0` on every positive-block
  partition yet requires linear depth at `ε = O(1/N⁴)`, so qualitative
  convergence alone cannot yield `O(log(N/ε))` depth and the uniform rate
  `K N^k exp(-r q)` in the conditional theorem is genuinely needed. Open:
  removing the `3D` block-length constant and the explicit positive
  lower-growth hypothesis on qualitative sequences.
- `mswc24_inhomogeneous_long_range.tex` (scope restriction, open) records the
  formalization of the concluding remark on inhomogeneous long-range correlated
  MPS (arXiv:2307.01696, after eq. (19)): conditional one-round `O(log(N/ε))`
  preparation (`InhomogeneousLongRange.lean`, `InhomogeneousLongRangeRate.lean`,
  with the coherent label count bounded uniformly by `D²` on nonempty
  partitions), exact site-dependent polar trees without injectivity or
  coordinate-support hypotheses (`IsometricPolarMerge.lean`,
  `NonCoordinateSupport.lean`, `InhomogeneousPolarTree.lean`), and the geometric
  tree compilation yielding double-logarithmic `O(log(log(N/ε) + 1))`
  measurement preparation under a uniform exponential coherent-pair
  approximation rate (`InhomogeneousLongRangeTree.lean`,
  `ExponentialBlockingThreshold.lean`), together with the intrinsic
  sector-mixing class `IsInhomogeneousLongRangeSectorMixing`, its proven
  uniform coherent-pair rate `C √K N exp(-(r/2) q)`, the finite-window local
  sufficient criterion `IsInhomogeneousLongRangeWindowClass`, and the
  `skewedGHZChainTensor` witness (`InhomogeneousLongRangeSectorSum.lean`,
  `InhomogeneousLongRangeOverlap.lean`, `InhomogeneousLongRangeClass.lean`,
  `InhomogeneousLongRangeWindow.lean`). The remaining scope restriction is
  textual because the source remark does not itself define the class.
- `mswc24_measurement_preparation_scope.tex` (scope restriction, resolved)
  records that the original-site and all-length obligations for arbitrary
  translation-invariant tensors are now resolved in `RingUnblock.lean` and
  `ArbitraryOriginalSitePreparation.lean`, yielding both `O(log(N/ε))`
  one-round and `O(log(log(N/ε) + 1))` multi-round preparation on the original
  physical ring `Geometry.ring N` for every arbitrary tensor and every `N ≥ 2`
  with nonzero periodic state (via the finite divisor family `g = gcd(N, D!)`),
  while keeping the three local corrections in force (unweighted direct-sum
  polar factors, common mixed-transfer rate, and explicit nonvanishing
  periodic state). The note also records the history of the canonical-form
  layers and the sparse-register constant-depth GHZ construction.
- `mswc24_tree_mera_scope.tex` (scope restriction, resolved) records that the
  reading of the tree circuit of eq. (16) as a finite-range MERA with
  `O(log log(N/ε))` layers (paragraph "Connection to MERA") is formalized at
  every positive chain length by unequal-block polar-merge trees with uniform
  physical leaf bound (`UnequalMERA`, `exists_unequalMERA_every_length`,
  `exists_unequalMERA_of_normal`), retiring the earlier equal-block
  `N = M 2^{k+1}` and `N = M s 2^{k+1}` precursors in Wave T-13a.
- `mswc24_same_phase_compatible_seed.tex` records the sufficient coherent
  seed condition for the non-normal chosen-vector conversion in #8469.
  It gives a mathematical (not Lean-checked) covariance obstruction to
  replacing that condition by equality of parent groundspaces. The informal
  paper remark is read as conversion of whole ground spaces, which is
  formalized; the chosen-vector condition is a further sufficient condition.
- `mswc24_same_phase_circuit_normal_case.tex` (scope restriction, resolved)
  records that the claim that states in the same phase are related by a
  log-depth circuit is formalized between two normal tensors, and for
  non-normal tensors as conversion of whole parent ground spaces.

For the phase relation of arXiv:2103.13367:

- `psc21_local_channel_phase_scope.tex` (scope restriction, resolved) records
  the enlarged-site local-channel model and blocked-conversion scope. Both the
  enlarged-site versus fixed-physical-port `QCcc` comparison (#8640) and the
  $< 2q^2$ original-ring reverse compilation of $q$-blocked ring gates and
  protocols (#11090) are now resolved in QICLean via fixed-block `QCcc` phase
  equivalence (`QICLean/Circuit/Model/QCcc.lean`), 1-block port-ring
  compilation of uniformly bounded protocols
  (`QICLean/Circuit/Compile/QCccPort.lean`,
  `QICLean/Circuit/Compile/PortCode.lean`), cut-Schmidt-rank separation of
  unbounded enlarged-site protocols from fixed-physical-port circuits
  (`QICLean/Circuit/Compile/PortEntanglementSeparation.lean`), and original-ring
  blocked-gate and blocked-protocol reverse compilation in enlarged-site depth
  $\le 2q-1 < 2q^2$ and gate count $\le 4q-3 < 2q^2$
  (`QICLean/Circuit/Compile/BlockedGateCompile.lean`) together with direct
  physical-port-ring unblocking in depth $\le q(q-1) < q^2$ (one-block),
  $\le q^2+q < 2q^2$ ($q \ge 2$ two-block; $1 < 2$ for $q=1$ unitaries), and
  $\le \max(q(q-1), (q^2+q)T) < 2q^2 T$ ($q \ge 2, T \ge 1$) for $B$-bounded
  protocols with $B \le d^q$, plus matching $\ge q^2$ / $\ge 2q^2$ sequential
  port-swap lower bounds on $\mathbb{Z}\times\{0,\dots,W-1\}$
  (`QICLean/Circuit/Compile/UnblockPort{Perm,Gate,,LowerBound}.lean`); the
  separate MPS classification is also resolved in
  `psc21_mps_classification_scope.tex`.

For the classification of translation-invariant MPS under circuits assisted by
measurements and classical communication (arXiv:2103.13367, Theorem
`MPS_classification`):

- `psc21_mps_classification_scope.tex` (scope restriction, resolved) records
  the former one-directional canonical-form restriction of arXiv:2103.13367,
  Theorem `MPS_classification`, now resolved in
  `TNLean/MPS/Preparation/Measurement/MPSQCccClassification.lean`: every
  arbitrary translation-invariant MPS tensor `A : MPSTensor d D` (`d ≥ 1`)
  whose periodic states are eventually nonzero is fixed-block `QCcc` phase
  equivalent (`QuantumCircuit.IsQCccPhaseEquivalent`) on `Geometry.ring N`
  with fixed non-environment dimension bound `d` and arbitrary environment
  set `E N` (including `E N = ∅`) to the trivial product state `|0⟩⟨0|^{⊗ N}`
  (`1` block of depth `0` and error `0` in the converse direction; `2` blocks
  of depth `O(log N)` in the forward direction), and any two such MPS are
  mutually `QCcc` phase equivalent; only the definitional nonvanishing
  precondition `∀ᶠ N in atTop, mpvState A N ≠ 0` is retained.

- `psc21_physical_port_simulation_scope.tex` (scope restriction, resolved)
  records the derived `2 * ceil(log_d B)` overhead per native layer on
  zero-initialized port/scratch codes (`QICLean/Circuit/Compile/PortCode.lean`),
  pure-output branch structure, environment non-reset rigidity, cut
  Schmidt-rank entanglement capacity
  (`QICLean/Circuit/Compile/PortEntanglementBound.lean`), compilation of
  uniformly bounded protocols into 1-block port-ring `QCcc`
  (`QICLean/Circuit/Compile/QCccPort.lean`), and quantitative separation of
  unbounded enlarged-site protocols from fixed-physical-port circuits
  (`QICLean/Circuit/Compile/PortEntanglementSeparation.lean`). The separate MPS
  classification remains in `psc21_mps_classification_scope.tex`.

For the correlation functions of arXiv:2011.12127, Section II.B.3:

- `cpgsv21_correlator_diagonalizable_expansion.tex` (false-source, resolved)
  records that the pure-exponential correlator expansion of CPGSV21 Section
  II.B.3 is false as printed for a primitive tensor with a defective subleading
  eigenvalue, together with the diagonalizability hypothesis and decay-rate
  correction. Both the explicit 3x3 Hermitian one-site-injective counterexample
  (`C(X,Y;n) = n/4^n`, refuting both the pure-exponential-sum claim and the
  bare subleading-spectral-radius bound) and the corrected all-separation
  binomial, polynomial-plus-transient, and exponential-decay theorems for the
  full unique-simple-dominant-eigenvalue class (including singular left/right
  fixed matrices) are now formalized in
  `SimpleDominantCorrelationExpansion.lean`.

For the finite-round extension of arXiv:2103.13367:

- `psc21_adaptive_channel_round_scope.tex` (scope restriction, resolved)
  records the former adaptive-tree versus fixed-block `QCcc` scope, now closed
  by QICLean's explicit fixed-block `QCcc` model
  (`QICLean/Circuit/Model/QCcc.lean`) with fixed-depth local unitary layers,
  sequential one-measurement-per-site LOCC subcircuits, one-round conversion
  embedding (`QICLean/Circuit/Model/QCccOneRound.lean`), 1-block port-ring
  compilation (`QICLean/Circuit/Compile/QCccPort.lean`), and unbounded
  port-ring separation
  (`QICLean/Circuit/Compile/PortEntanglementSeparation.lean`). The separate
  MPS classification remains in `psc21_mps_classification_scope.tex`.

For PGVWC07 (arXiv:quant-ph/0608197):

- `pgvwc07_intertwiner_chain_off_by_one.tex` (local correction, resolved)
  records the corrected intertwiner count in the quadratic reconstruction
  argument of PGVWC07 Theorem 7.

- `pgvwc07_site_independent_scope.tex` (scope restriction, resolved) records
  that PGVWC07 Theorem 3 (translation-invariant finite-ring MPS
  representation of cyclically invariant states) is formalized directly via
  the exact `PeriodicFiniteRepresentation.lean` construction for both raw
  vectors and normalized states (`exists_mpv_eq_of_cyclic_invariant`,
  `exists_mpvState_eq_of_cyclic_invariant`,
  `exists_mpvState_eq_iff_cyclic_invariant`) with standard axioms only.

- `pgvwc07_ti_canonical_form_scope.tex` (scope restriction, resolved) records
  the formal canonical-form reductions relative to PGVWC07 Theorem
  `Th:TIcanonical`.

- `pgvwc07_half_chain_spectrum_conventions.tex` (scope restriction, resolved)
  records the boundary-index convention in the half-chain calculation,
  normalization by the actual finite-ring norm, exact finite-size zero
  padding, and the non-sharp geometric transfer-error estimate used for
  ordered physical eigenvalue convergence. It also records that Condition C2
  counts the peripheral eigenvalue with algebraic multiplicity (with distinct
  values only, the two-block GHZ tensor violates Theorem 6), and that under
  this reading Theorem 6 is formalized for weighted canonical forms with any
  number of blocks.

For the periodic decomposition in PGVWC07 Theorem 5:

- `pgvwc07_periodic_decomposition_scope.tex` records the resolved normalization
  boundary: the one-block unital canonical hypotheses now yield the peripheral
  period and the original-tensor component decomposition. Non-divisible ring
  lengths vanish componentwise; the separate empty-word boundary convention
  remains explicit.

For SCP10, arXiv:1001.3807:

- `scp10_general_group_physical_blocking.tex` (scope restriction, resolved)
  records the proved physical support-isometry and normalized Bell separation
  of Observations 6.4--6.5 for arbitrary finite groups, arbitrary finite
  directed multigraphs (allowing parallel edges and self-loops),
  edge-dependent finite surplus sets, arbitrary edge-dependent simultaneous
  regular closures, and coherent superpositions
  (`RegularMultigraphPhysicalBlocking.lean`), distinguishing it from the
  separate geometric $2\times 2$ lattice fixed-point step of Observation 6.6
  tracked in `scp10_two_by_two_regular_fixed_point.tex` and
  `scp10_twisted_two_by_two_regular_fixed_point.tex`.

### SCP10: two-by-two regular fixed point

[scp10_two_by_two_regular_fixed_point.tex](scp10_two_by_two_regular_fixed_point.tex)
records the proved normalized original-tensor reblocking on untwisted coarse
tori for all positive periods $w,h\ge 1$ (`RegularTwoByTwoMultigraphFixedPoint.lean`),
its homogeneous ambient physical-space unitary renormalization equivalence
across all multiplicities $r\ge 1$ (`MultiplicityRegularTwoByTwoUnitary.lean`,
`MultiplicityRegularTwoByTwoGeometries.lean`, `TwoByTwoTilingGeometry.lean`),
the site-dependent / inhomogeneous
depth-1 ambient unitary renormalization across closed tori, open rectangles,
and horizontally twisted cylinders (`RegularTwoByTwoInhomogeneousUnitary.lean`),
the full excited-spectrum parent-Hamiltonian operator analysis — sharp
canonical plaquette-projector no-go theorems (`RegularTwoByTwoPlaquetteNoGo.lean`),
exact depth-0 disorder removal (`RegularTwoByTwoDisorderRemoval.lean`), local
commuting-projector ancilla Hamiltonian (`RegularTwoByTwoAncillaHamiltonian.lean`),
and reblocked local finite-range parent-Hamiltonian conjugation
(`RegularTwoByTwoExcitedSpectrum.lean`) — and the full nonregular-representation
resolution: character rigidity classifying exact virtual fixed points as
$\operatorname{Infl}_{G/N}^G(L_{G/N})^{\oplus r}$ with non-abelian minimal
semi-regular no-go (`NonRegularTwoByTwoRigidity.lean`), depth-1 ambient unitary
RG for all faithful fixed points $L_G^{\oplus r}$ across tori, parent ground
spaces, open rectangles, and twisted cylinders (`MultiplicityRegularTwoByTwoUnitary.lean`,
`MultiplicityRegularTwoByTwoGeometries.lean`), and exact three-layer
constant-depth local $2\times 2$ RG with exact scale $(\sqrt{|G|})^{3wh}$,
two-sided parent-projector conjugation, and non-abelian dichotomy for arbitrary
unitary semi-regular $\Theta$-weighted PEPS (`SemiRegularTwoByTwoRenormalization.lean`,
`SemiRegularTwoByTwoGroundSpace.lean`), leaving only approximate
renormalization schemes.

### SCP10: coherent twisted regular fixed point

[scp10_twisted_two_by_two_regular_fixed_point.tex](scp10_twisted_two_by_two_regular_fixed_point.tex)
records the single block-local map for every native closure and coherent
sum across all positive coarse periods $w,h\ge 1$ (`RegularTwoByTwoMultigraphFixedPoint.lean`),
its homogeneous ambient physical-space unitary renormalization equivalence and
exact parent ground-space and orthogonal-projector conjugation for $w,h\ge 2$
across all multiplicities $r\ge 1$ (`MultiplicityRegularTwoByTwoUnitary.lean`,
`MultiplicityRegularTwoByTwoGeometries.lean`, `TwoByTwoTilingGeometry.lean`),
the full site-dependent / inhomogeneous
depth-1 ambient unitary renormalization across closed twisted tori, open
rectangles, horizontally twisted cylinders, and disordered-to-fixed-point
ground-sector equivalence (`RegularTwoByTwoInhomogeneousUnitary.lean`), the
excited-spectrum parent-Hamiltonian resolution (`RegularTwoByTwoPlaquetteNoGo.lean`,
`RegularTwoByTwoDisorderRemoval.lean`, `RegularTwoByTwoAncillaHamiltonian.lean`,
`RegularTwoByTwoExcitedSpectrum.lean`), and the complete nonregular-representation
resolution — character rigidity and non-abelian no-go (`NonRegularTwoByTwoRigidity.lean`),
all-geometry multiplicity-$r$ regular depth-1 ambient unitary RG
(`MultiplicityRegularTwoByTwoUnitary.lean`, `MultiplicityRegularTwoByTwoGeometries.lean`),
and arbitrary unitary semi-regular three-layer constant-depth local $2\times 2$
RG with exact scale $(\sqrt{|G|})^{3wh}$ and two-sided parent-projector
conjugation (`SemiRegularTwoByTwoRenormalization.lean`,
`SemiRegularTwoByTwoGroundSpace.lean`), leaving only approximate schemes.

### SCP10: dual flux-string deformation and vacuum reduced density

[scp10_dual_flux_string_deformation.tex](scp10_dual_flux_string_deformation.tex)
(scope restriction, resolved) records the proved open-region dual flux-string
deformation, full-support homotopy classification by lifted displacement,
simply-connected walk/dual/physical/collar avoidance, vacuum reduced-density
equality for closed, central, noncentral, envelope, and zero-crossing flux-pair
states (`TorusDualHomotopyAvoidance.lean`, `RegularFluxTwistDensity.lean`,
`TorusFluxCollarAvoidance.lean`, `TorusFluxVacuumDensity.lean`),
restricted-support seam-word obstructions, finite-presentation and executable
deciders for arbitrary finite supports on positive-period tori, physical
Wilson-loop and annular reduced-density obstructions
(`TorusRestrictedHomotopyObstruction.lean`, `TorusDualPresentation.lean`,
`TorusDualHomotopyDecision.lean`, `TorusAnnularFluxObstruction.lean`),
endpoint immobility on periodic tori (`Labelled/TorusLabelledFluxDetection.lean`), and
genuine open-boundary square-lattice dual-string homotopy, deformation
invariance with arbitrary correlated boundary tensors, endpoint immobility,
explicit open `7 × 7` annular obstruction, planar avoiding-detour existence
with connected uncrossed complement, and unconditional vacuum reduced-density
equality and distant-boundary independence for arbitrary (central or
noncentral) fluxes and arbitrary nonvanishing perimeter boundary tensors
(`Π_G B ≠ 0 ↔ ψ₁(B) ≠ 0`) across `SquareDualHomotopy.lean`,
`SquareDualHomotopyAvoidance.lean`, `SquareOpenFluxDeformation.lean`,
`SquareOpenFluxDetection.lean`, and `SquareOpenBoundaryDensity.lean`. On closed
tori, labelled-bond plaquette parents, direct four-spin clockwise flux
detection, endpoint immobility, commuting-closure ground-state equivalence
(`H_tot Ψ_{g,h} = 0 ↔ g h = h g`), full kernel spanning, and ground-space
dimension (SCP10 Theorems 5.7 and 5.9, for every semi-regular representation
under `G`-injectivity alone without unitarity or `G`-isometry) are formalized
for all `w, h ≥ 2` (`TorusLabelledPlaquetteParent.lean`,
`TorusLabelledFluxDetection.lean`, `TorusLabelledParentSpanning.lean`,
`TorusLabelledParentGroundSpace.lean`), leaving only degenerate period-`1`
self-loop tori (`w = 1` or `h = 1`) outside four-corner plaquettes.

### Polynomial PEPS approximation: small-patch rewrites

[polypeps_small_rewrite_monomials.tex](polypeps_small_rewrite_monomials.tex)
(scope restriction, resolved) records that Lemma 6.3 of the September 24, 2026
polynomial PEPS manuscript is formalized for the canonical contraction and its
reference error, and that for the approximation the branch expansion, the wire
classification, the network of each branch, its truncation by Lemma 6.2, the
final rescaling and the reading of each product term as an allowed monomial on
the registers of the frames, one per site and per tag, are formalized. With the
manuscript's standing bound on the number of cylinder terms of each projector
(one fixed power of `L`) and boundedly many patches and affected holes, there is
a contraction within `L^{-a}` of the rewrite that is a sum of polynomially many
allowed monomials using only the specified parties.

### Polynomial PEPS approximation: changes of ownership

[polypeps_ownership_change_monomials.tex](polypeps_ownership_change_monomials.tex)
(scope restriction, resolved) records that Lemmas 6.5 and 6.6 of the September
24, 2026 polynomial PEPS manuscript are formalized with their source
hypotheses, including the canonical maps, both reference-error bounds and the
bounded-change clauses. The bounded-change clauses first held only with the raw
registers of each region grouped into one register; they are now proved on the
registers of the frames, one per site and per tag, each held by its owner and
identified with the canonical coordinates: the birth and the death as allowed
monomials on `P∘` and `Q∘` with one normalized pair source or pair effect, and
the exchange as the renaming, written as a word of exchanges of tensor factors,
followed by one private contraction at `P∘`.

### Polynomial PEPS approximation: elimination of pair effects

[polypeps_pair_effects_party_layout.tex](polypeps_pair_effects_party_layout.tex)
records that the formal Lemma 5.1 of the September 24, 2026 polynomial PEPS
manuscript first proved the error, count and coefficient-sum clauses in a model
without parties, and that the source-only and party-ownership clauses are now
proved on a party layout for the monomial chains. The combination of all sources
on one pair of parties, including sources separated by operations on other
registers, is now proved: the restriction is resolved.

### Polynomial PEPS approximation: dyadic routing

[polypeps_routing_network_bounds.tex](polypeps_routing_network_bounds.tex)
(scope restriction, resolved) records that Lemma 8.2 of the September 24, 2026 polynomial PEPS manuscript
concerns the party network of Proposition 7.1 and has no hypotheses, and that
it is formalized for an arbitrary party network on dyadic anchors under four
hypotheses: boundedly many parties per block, bounded degree, and link
separation bounded by a fixed multiple of the endpoint scales, which the source
derives from that proposition, and anchors on the padded grid, which comes from
attaching each party to the anchor of its dyadic block. The four hypotheses are
now verified for the compressed network of the constructed protocol in the
proof of Theorem 1.1: the restriction is resolved.

### Polynomial PEPS approximation: the product-reference column

[polypeps_product_reference_column.tex](polypeps_product_reference_column.tex)
(scope restriction, resolved) records that Section 8.1 and Lemma 8.1 of the
September 24, 2026 polynomial PEPS manuscript derive the product-reference
estimates and the compressed operator from the protocol of Proposition 7.1,
whereas the column extraction and grid routing were formalized taking those
estimates as hypotheses. The estimates are now verified for the constructed
protocol and its compressed operator in the proof of Theorem 1.1: the
restriction is resolved.

### Polynomial PEPS approximation: the distribution protocol

[polypeps_prop71_consequences_interface.tex](polypeps_prop71_consequences_interface.tex)
(scope restriction, resolved) records that Proposition 7.1 of the September 24,
2026 polynomial PEPS manuscript was first formalized only as the consequences
that the assembly of Section 8 uses. Every clause is now a field of the formal
predicate, proved for the constructed protocol: a party for every hierarchy
square, the additional parties at their repaintings, the private copies of `Ω`,
the frame factorization of the reference vectors with factors of norm at most
one, the pair-source and message counts, and the expansions of every fixed
accuracy. The existence of the protocol is proved without hypotheses.

### Two-dimensional area law: the scanner estimate

[arealaw2d_scanner_inputs.tex](arealaw2d_scanner_inputs.tex) (local correction,
resolved) records that Proposition 9.2 of the September 24, 2026
two-dimensional area-law manuscript is proved for the original physical
system, with the truncated ground vector, the typical set and the transport and
norm-comparison estimates derived for the same data. The only remaining
adjustment is the output-coefficient convention: the output constants are
chosen after the entropy input constant rather than equal to it.

### Two-dimensional area law: belt and replacement templates

[arealaw2d_belt_replacement_template_scope.tex](arealaw2d_belt_replacement_template_scope.tex)
records the two premises of the belt and replacement templates of Section 11
of the September 24, 2026 two-dimensional area-law manuscript (lines 731–740)
that are absent from the printed passage. The region must contain a lattice
point, because Definition 9.3 requires a nonempty template, and the stopping
scale must satisfy `S_* ≥ 1`. The source uses these templates only for regions
meeting the cut and chooses `S_*` large. The lattice-point premise is
discharged for every identifier whose current region meets the cut by
`repairStage_exists_integerPoint_mem_birth_of_oldInclusion`. The stopping-scale
premise is discharged by `exists_uniform_repairStage_birth_templates`, whose
threshold `T₀ ≥ 1` is chosen before `S_*`. The note is resolved.

### Two-dimensional area law: nondegenerate template pieces

[oai26_nondegenerate_templates](https://sirui-lu.com/QICLean/paper-gaps/oai26_nondegenerate_templates.pdf)
(QICLean, which owns the template definitions)
records that the closed convex rectangles and triangles of Definition 9.3 of
the September 24, 2026 two-dimensional area-law manuscript are read in the
ordinary nondegenerate sense, with noncollinear triangle vertices and nonzero
orthogonal rectangle sides, as a convention built into the permitted polygons.

### Two-dimensional area law: the frustration-free sweep

[oai26_frustrationfree_sweep_range_projections](https://sirui-lu.com/QICLean/paper-gaps/oai26_frustrationfree_sweep_range_projections.pdf)
(QICLean, which owns the sweep and the detectability lemma; scope restriction,
open) records that in the frustration-free specialization of Theorem 1.1 of the
September 24, 2026 two-dimensional area-law manuscript the amplification stage
of Section 10 is fed by one sweep of the range projections `Π_i` of the terms,
`D = (1 - Π_N) ⋯ (1 - Π_1)`, in place of the square-root filters
`(1 - h_i/J)^{1/2}` of `eq:sweep`. The range projections annihilate the ground
vector, act on the supports of the terms and dominate `h_i/J`, so the
contraction factor `θ = (1 + g/(d + 1)²)^{-1/2}` and the area law are
unchanged. The contraction for general positive contractions is not formalized
and not needed; the plan is in
[`docs/formalization/frustration-free-area-law-plan.md`](../formalization/frustration-free-area-law-plan.md).

### One-dimensional area law: connected domains

[tnlean_one_dimensional_connected_domain_scope.tex](tnlean_one_dimensional_connected_domain_scope.tex)
(scope restriction, resolved) records that Theorem A of the repository's
one-dimensional note, first formalized on the chain of `L` consecutive sites,
is now formalized for every finite subset of the integers. The reduction to the
chain uses the zero entropy of the prefixes ending at the gaps of the domain in
place of the factorization of the ground vector over components.

### One-dimensional matrix product state approximation: band interfaces and physical outputs

[tnlean_one_dimensional_band_sweep_corrections.tex](tnlean_one_dimensional_band_sweep_corrections.tex)
(local correction, resolved) records the half-open integer-band convention in
band dissolution and the distinguished physical outputs in the sweep protocol.
Auxiliary copies remain in their final registers; tracing them from the
reference vector recovers the original ground state. Both corrections are
incorporated in the physical preparation and compression proof of Theorem B,
without additional physical hypotheses.

### One-dimensional matrix product state approximation: threshold truncation

[tnlean_one_dimensional_threshold_truncation.tex](tnlean_one_dimensional_threshold_truncation.tex)
(scope restriction, resolved) records the former threshold-only treatment of
Proposition 7.1 of the repository's one-dimensional note. The actual sequential
product now has an open-boundary MPS representation of internal bond dimension
at most any prescribed natural `D`, for every vector and every ordered
orthonormal basis at each internal cut, by
`TNLean.MPS.AreaLaw.isOpenMPS_sequentialTruncation_prefixBasisProjection`.
Choosing marginal eigenbases in nonincreasing eigenvalue order gives the
printed proposition, including every choice within a repeated eigenspace.
The error is bounded by the sum of the square roots of the original discarded
expectations. The separate threshold projection still gives the surprisal-tail
estimate used for Theorem B; its projectors need not equal those chosen at a
prescribed dimension. Both estimates concern the projected vector before
normalization, which is a separate step in the approximation theorem.

### One-dimensional area law: the constants of the buffered discount

[tnlean_one_dimensional_discount_constants.tex](tnlean_one_dimensional_discount_constants.tex)
(local correction, resolved) records that the buffered discount of Lemma 4.2 of the
repository's one-dimensional note is formalized with the energy threshold
`Δ/2` in place of the printed `Δ/4` (the formal energy estimate is twice the
printed one at the same shell threshold), with the overlap losses `m log 2`
in place of the printed `2 C_E/Δ`, and with the tail term `4096 e ϑ B_R / m`
kept explicit in the discount constant instead of absorbed through the printed
fourth entry of the shell count, which is omitted; the interval constant and
the area-law constant of Theorem A change accordingly, all at the level of
absolute constants.

### One-dimensional area law after Hastings: the exponent of the Gaussian time average

[hastings07_gaussian_average_exponent.tex](hastings07_gaussian_average_exponent.tex)
(false as printed, resolved) records that the Gaussian time average `P_q` in the
appendix of Hastings (arXiv:0705.2024v4, line 848) satisfies
`‖P_q - P_0‖ ≤ e^{-q/2}`, which with the source's choice of `q` is
`O(e^{-l/6ξ})` rather than the printed `O(e^{-l/3ξ})`. The same factor enters
eqs. `tighter`/`tighter2` and the margin of eq. `obd`. With `q = (l/3)ΔE/v` the
printed rate `e^{-l/3ξ}` is recovered, but the final bound keeps the prefactor
`√(l/ξ)`, so the product `O_B O_L O_R` as constructed, with `O_B` not necessarily
positive, satisfies the bound of Lemma 1 for every `ξ' > 6ξ`, not at the printed
`ξ' = 6ξ`. The positivity repair of the note added replaces the error `ε` by
`O(√ε)`, so the positive version of Lemma 1 holds for every `ξ' > 12ξ`.

### One-dimensional area law after Hastings: the Schmidt tail constant

[hastings07_schmidt_tail_constant.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings07_schmidt_tail_constant.pdf)
(local correction, resolved) records that the polynomial decay of the Schmidt
tail in Hastings' section on matrix product states (arXiv:0705.2024v4,
eq. `est`) holds with the constant `e^{2/ξ'}` rather than the printed `e^{1/ξ'}`,
because the geometric bound of eq. `constraint` is available only at even
exponents `2m`, and that the printed exponent lacks its minus sign.

### One-dimensional area law after Hastings: the error of the localized filtered parts

[hastings07_filtered_part_localization.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings07_filtered_part_localization.pdf)
(local correction, resolved) records that the bound on the localized filtered parts in
the appendix of Hastings (arXiv:0705.2024v4, lines 816–828) is printed as
`‖M_L − H_L‖ ≤ O(ΔE⁻¹J²e^{−l/3ξ})`, while the argument needs and proves
the distance from `M_L` to the filtered `H_L`, with `M_L − H_L` supported near the cut.

### One-dimensional area law after Hastings: the constant of the boundary commutator

[hastings07_commutator_constant.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings07_commutator_constant.pdf)
(false as printed, resolved) records that the printed bound `‖[H, H_L]‖ ≤ J²` in the
appendix of Hastings (arXiv:0705.2024v4, line 794) fails already for nearest-neighbour
terms (`‖[Z, X]‖ = 2` with `J = 1`), and that the bound proved for terms of range `R` is an
explicit constant depending only on `R`, times `J²`.

### One-dimensional area law after Hastings: the rate of the positive version of Lemma 1

[hastings07_lemma1_positivity_rate.tex](hastings07_lemma1_positivity_rate.tex)
(local correction, resolved) records that Lemma 1 of Hastings (arXiv:0705.2024v4,
lines 246–267) states positive operators at the rate `e^{-l/ξ'}`, while the note added
(lines 912–943) obtains a positive `O_B⁺ = O_Bᴴ O_B` only at error `O(√ε)`. The bound
proved is `(√2 + 4) √C₁ e^{-l/(2ξ')}`.

### Local solution of gapped Hamiltonians after Hastings: the finite-range approximation

[hastings05_filtered_term_approximation.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_filtered_term_approximation.pdf)
(local correction, resolved) records the normalized-partial-trace approximation to a
Gaussian-filtered term in Hastings, *Solving Gapped Hamiltonians Locally*
(arXiv:cond-mat/0508554v3, lines 285–320). The printed Gaussian weight
`e^{-(tΔE)²/2}` of eq. `mid` stands for `e^{-(tΔE)²/(2q)}`. In this auxiliary construction,
the filtered term is traced onto a neighbourhood of the support of `H_i`.
Its support lies within radius `l + R`
of the anchor when the neighbourhood radius is `l`. The source radius therefore requires
`l = l_proj - R` and `R ≤ l_proj`; the norm bound is unchanged, and the localization
estimate is analogous to the source's, with different constants.
The same partial trace bounds the commutator with a separated operator in
the degenerate case. Its closed neighbourhood must be strictly smaller than
the support separation; the decay estimate also requires a positive time-window
slope `c₁` with `v c₁ < 1/2`.

[hastings05_truncated_dynamics.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_truncated_dynamics.pdf)
(local correction, resolved) records the separate construction using the source's
truncated Hamiltonian. `GaussianFilteredTruncation.lean` proves the comparison of the two
evolutions and the actual truncated Gaussian integral, including support, Hermiticity,
norm contraction, and the explicit shell-dependent error. The exponential decay theorem
in `GaussianFilteredTruncationDecay.lean` assumes a polynomial bound on the omitted shell.
This growth hypothesis is absent from the source's general metric setting. The separate
`GaussianFilteredMetricTruncation.lean` proves the actual physical metric cutoff without
it, by summing weighted omitted-term errors on the bounded-degree interaction graph.
The constants and corrected factorization length are explicit; the Gaussian parameter
and the truncation families are not replaced by the partial-trace construction.

### Local solution of gapped Hamiltonians: a basis of a degenerate ground space

[hastings05_two_dim_ground_basis.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_two_dim_ground_basis.pdf)
(local correction, resolved) records the corrected basis choice in Hastings,
*Solving gapped Hamiltonians locally* (arXiv:cond-mat/0508554v3, lines 1678–1708).
An orthonormal basis is constructed in every finite ground-space dimension. The
physical summed bounds require a polynomial sphere bound with constants independent
of system size, which the source does not assume.
The recursive spectral splits select at most `n - 1` original indices, retain both
compression cross terms, and stop on scalar subspaces even when their dimension exceeds one.
No basis, spectral separation or finite-dimensional conditioning is supplied as a hypothesis.
The resulting uniform estimate applies to the source's actual truncated terms `M_i`,
using a second filter under the original Hamiltonian. The generator range and norm budget
remain in the velocity; observable support cardinality and diameter enter separate factors.
The printed quantitative dependence is replaced by an explicit dimension-dependent constant
and graph shell sum at rate `γ / 2^n`. In dimension two the separate original-term estimate
retains rate `γ / 2`. Uniformity of the direct truncated-term estimate requires fixed
localization support parameters. For a radius that grows with the number of sites, the
perturbation comparison instead adds `(n - 1)` times the total truncation error to the
original-term bound; that error must also be controlled uniformly.

[hastings05_geometric_growth_scope.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_geometric_growth_scope.pdf)
(scope restriction, resolved) distinguishes the source's metric and finite-range assumptions
from polynomial shell and sphere bounds. The actual physical metric truncation estimate
is now proved without such a growth hypothesis.
Finite binary trees have uniformly bounded degree and exponentially growing spheres;
they refute the missing implication about geometry, not the source conclusions.
The general metric exponential truncated-term estimate follows from a weighted
Lieb–Robinson tail, with constants uniform in the site set and Hamiltonian. The unrestricted
summed basis assertion is false, as shown by the tree counterexample of
<https://sirui-lu.com/QICLean/paper-gaps/hastings05_tree_basis_counterexample.pdf>; the
polynomial-growth theorem is a corrected statement.

### One-dimensional area law after Hastings: the entropy gain constants

[hastings07_relent_constants.tex](hastings07_relent_constants.tex)
(clarification, resolved) records the explicit constant `C₂ = 7` in the
entropy gain across a cut, and how route 1 of Hastings' note added (the
effect `O_B† O_B`) supplies the Lindblad–Uhlmann data with `C₁` replaced by
`2 C₁`, keeping the rate `e^{-l/ξ'}`.

### One-dimensional area law after Hastings: the error of the matrix product state

[hastings07_mps_error_measure.tex](hastings07_mps_error_measure.tex)
(clarification, resolved) records that Hastings' error
`N (k'/k₀)^{-1/(ξ' ln D)}` for the matrix product state (arXiv:0705.2024v4,
lines 553–557), stated without an error measure, holds for the squared
Hilbert-space norm of the unnormalized truncation, through the squared error `‖Φ − ψ‖² ≤ ∑_j τ_j(k')` of sequential truncation.

### One-dimensional area law after Hastings: the entropy hypothesis of the matrix product state

[hastings07_mps_entropy_stage.tex](hastings07_mps_entropy_stage.tex)
(scope restriction, resolved) distinguishes the conditional approximation
construction (arXiv:0705.2024v4, lines 505–557), which explicitly assumes an
entropy bound at lines 516–518, from its application under only the Hamiltonian
assumptions. That application requires deriving uniform factorization and
entropy bounds and applying them to the approximation theorem. For chains
with at least two sites, the entropy bound gives a common positive integer
`k₀ ≥ exp(2 S_j)/2`; shorter chains need no truncation.
Both bounds are derived at the common source length `s = max(80c_R J/ΔE,80)`,
using the admissible pair `(40c_R J,80)`. The threshold is
`k₀ = ceil(exp(2 Smax)/2)` with the printed entropy maximum
`Smax = c₀(6s) log(6s) log q 2^((6s) log q)`. Thus the factorization, entropy
threshold and approximation use one interaction-proportional velocity, with
constants independent of chain length. The earlier gap-rescaled estimates remain
valid auxiliary statements.

### One-dimensional area law after Hastings: the threshold of the spectral cut-offs

[hastings07_spectral_cutoff_threshold.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings07_spectral_cutoff_threshold.pdf)
(local correction, resolved) records that the spectral cut-offs `O_L`, `O_R` in
the appendix of Hastings (arXiv:0705.2024v4, lines 829–841) are taken onto the
eigenvalues of absolute value at most the threshold, rather than the printed
eigenvalues at most the threshold, because the centered terms need not be
positive and the later estimate uses `‖M_L O_L‖` at most the threshold.

### Local solution of gapped Hamiltonians after Hastings: the hierarchical projection

[hastings05_hierarchical_projection.tex](hastings05_hierarchical_projection.tex)
(local correction, resolved) records the stronger norm estimate
`‖Ψ − P Ψ‖ ≤ ε/x` needed for the normalization step in Hastings,
*Solving Gapped Hamiltonians Locally* (arXiv:cond-mat/0508554v3, lines 640–704).
The printed expectation bound alone gives only `√(ε/x)`. The scalar recurrence
`b_m = (ε + 2 b_{m−1})^{1−1/h}` and its bound with coefficient `2ʰ − 1`
are proved as scalar statements; the complete hierarchy uses the corrected
norm-deficiency recurrence below.
Comparing successive normalized vectors by the triangle inequality gives an
accumulated majorant involving `∑_{j<m} b_j`, with coefficient `3^{m−1}`.
That estimate neither proves nor refutes the source's smaller recurrence.
The complete hierarchy is controlled instead by measuring every deficiency
against the ground state: `D_{m+1}² ≤ 2 D_m² + ((ε + 2 K D_m)/x_m)²`, which with
the source's window radii gives `D_m ≤ (3^m − 1) e^{s^m}`, still polynomial in `N`.
The explicit adaptive radii satisfy `x_m ≤ 9K exp(−r/(4h))` for `m≤h`.
One closing-link window has deficiency at most `(3^(h+1)−1) exp(−r/8)`.
The length `r ≥ 512h²(1+max(0,log(J_eff/Δ)))` makes this deficiency less than
one, the tree-plus-closing radius sum at most `Δ/4`, and the total scalar
truncation error `2^h J_eff r exp(−r)` at most `Δ/8`. The actual one-dimensional
periodic grouping derives `K=8ℓJ=J_eff r`, with `r=ηℓ` and `J_eff=8J/η`,
independently of physical chain length. An explicit integer radius quadratic in
`log M` satisfies the length inequality for the block count it produces, including
arbitrary physical lengths and the one-block case. These bounds are derived
rather than supplied as final energy budgets.

### Local solution of gapped Hamiltonians: coordinate slices in arbitrary dimension

[hastings05_coordinate_slices.tex](hastings05_coordinate_slices.tex)
(scope restriction, resolved for full coordinate boxes) gives the coordinate-slice option
of Hastings, *Solving gapped Hamiltonians locally* (arXiv:cond-mat/0508554v3,
lines 745–756). The physical local terms are explicitly assigned to coarse edges of slices
of width `2ℓ`. Their sum is unchanged, their internal and boundary supports are derived,
and their residual and centred norms are bounded by `N_phys ε` and `2N_phys J`.
The resulting projection retains a nearby unit vector at every node, and the physical
Hamiltonian's gap gives the `2n` retained-state count. Full rectangular boxes in every
dimension satisfy the coverage and coarse-count bounds, giving the explicit sufficient
length `512(clog₂ N_phys+2)^3(1+max(0,log(2J/Δ)))`. The statement concerns this coordinate
geometry; no polynomial bound on the coordinate extent of arbitrary sparse embeddings
or unspecified bond-dimension formula is asserted.

### Local solution of gapped Hamiltonians: the supercell of the translation-invariant case

[hastings05_translation_supercell.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_translation_supercell.pdf)
(clarification, resolved) treats the translation-invariant case of Hastings,
*Solving gapped Hamiltonians locally* (arXiv:cond-mat/0508554v3, lines 1603–1654).
The bounded-denominator argument constructs the supercell from the momentum sectors and
uses a distant translate. The general argument instead applies Cayley–Hamilton to
conjugation on the actual ground-space operator algebra, of dimension `n²`. Its recurrence
has coefficient sum at most `2^(n²)-1`. Finitely many translates at separation proportional
to the linear size give exponential smallness even when momentum denominators grow.
The explicit rate is `γ/[4(m+1)]`, with `m≥max(1,n²)`, and one prefactor covers small sizes.
Only the Hamiltonian must be invariant: the second observable is translated directly,
so a chosen local decomposition need not be covariant. The source's actual truncated
terms are covered through their proved locality and norm bounds. The note also records
the coordinate slip at line 1638.

## Polynomial PEPS: zero-floor maximizing filters

- [`polypeps_square_zero_floor_optimizer_scope.tex`](polypeps_square_zero_floor_optimizer_scope.tex)
  (resolved) records the attributed positive-filter adaptation on the original
  square, its all-competitor matrix comparison and exact ascending output, and
  the same family's original-energy and full-system fidelity estimates. The
  canonical physical theorem permits every real interaction bound directly,
  including the vacuous negative-bound case. The result is a
  standalone adaptation of a lemma of the companion Lean code; the proofs of
  the area law and of the polynomial PEPS approximation theorem do not use it,
  and the further comparison with the companion code's own types is not
  pursued.

## Hastings' one-dimensional area law, arXiv:0705.2024

- [`hastings07_doubling_constants.tex`](hastings07_doubling_constants.tex)
  (resolved) records that the doubling iteration lowers the entropy per site by
  `1/(2ξ')` at each step rather than `1/ξ'`, so the exponent in the bound on
  the window length doubles, that the prefactor of that bound is the starting
  length `ξ₀` rather than `ξ₀/2`, and the implicit hypotheses `2 C₁ > 1` and
  `ln C₁ + C₂ ≥ 0`.

### Local solution of gapped Hamiltonians: Gaussian commutator coefficients

[QICLean paper-gap note](https://sirui-lu.com/QICLean/paper-gaps/hastings05_gaussian_series_coefficients.pdf) records the variance-power correction in
Hastings, *Solving gapped Hamiltonians locally*
(arXiv:cond-mat/0508554v3, source lines 1005–1009). At commutator order
`2r`, the variance appears to power `r`. QICLean proves the resulting
norm-convergent Gaussian expansion independently of TNLean's finite-polynomial
variational bound.

### Local solution of gapped Hamiltonians: the final state in the energy estimate

[hastings05_hierarchical_energy.tex](hastings05_hierarchical_energy.tex)
(local correction, resolved) records eq. `hchy` of Hastings, *Solving gapped Hamiltonians
locally* (arXiv:cond-mat/0508554v3, source lines 705–720), which the source asserts with
"one may show". From a norm deficiency `b` of the last projection, the normalized image of
the ground state has energy within `4 ‖M‖ b`, so `4 N J b_h` for `N` terms of norm at most
`J`. That state lies in the span of the final states `α^h`. The spectral windows give
the bound for every final state, with error `∑_m 2^{h-1-m} x_m`, for the links of the open
chain. The link `(N, 1)` closing the periodic chain is the joining operator of no level; one
further window for it inside the final space, whose deficiency is the next step of the same
recursion, gives eq. `hchy` for the periodic sum with one more radius `x_h`.
The projections and their windows are now constructed from the actual edge operators.
For every physical chain length `M≥1`, the actual periodic grouping uses
`N=max(1,⌊M/(2ℓ)⌋)` blocks and puts the remainder in the last block. At most `4ℓ`
local terms contribute to an edge, giving centred norm `8ℓJ` independently of `M`.
The integer radius is the maximum of `⌈R⌉` and the ceiling of
`(512/η)(⌈log₂M⌉+2)²(1+max(0,log((8J_b/η)/Δ)))`, with `J_b=max(J,JC)`;
it derives the quantitative
length condition without divisibility or an implicit choice of block count.
The full Gaussian-filtered terms sum to the original Hamiltonian. Their local
differences from the truncated terms give the total norm error `δ≤Δ/8`;
no small unfiltered-interaction difference is assumed. The final energy increases
by `2δ`, so the count uses the original Hamiltonian's gap. The complete statements
are in `RoundedPeriodicApproximation.lean`. The source-facing theorem
`exists_periodicPhysicalHierarchy` in `PeriodicPhysicalHierarchy.lean` constructs
these actual truncated Gaussian terms from the original interactions. It derives
their localization from the cyclic metric and the uniform ball bound
`2⌈R⌉+1`, including exact filtering at zero range. The source's condition (low)
remains its only local ground-vector premise; no localization or pair-operator
estimate is a further hypothesis. Every state kept by the closing window is also kept by every node below the
root, so it preserves the hierarchical, tree-shaped representation called a
generalized matrix product state in the source. The source bounds no intermediate
retained-space dimension and no conventional matrix product bond dimension.

### Local solution of gapped Hamiltonians: the number of final states

[hastings05_final_state_count.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_final_state_count.pdf)
(clarification, resolved) supplies the argument for the count asserted at the end of
the hierarchical construction in Hastings, *Solving gapped Hamiltonians locally*
(arXiv:cond-mat/0508554v3, source lines 722–730). If `H − E₀ ≥ ΔE (1 − P)` for the ground
projection `P` of trace `n`, then orthonormal states of energy at most `E₀ + θ ΔE` number at
most `n / (1 − θ)`, by Bessel's inequality; `θ = 1/2` gives `2n`. The general counting
theorem takes the energy under `H` as a hypothesis. The constructed periodic hierarchy
derives it from the local windows, the truncation bound, and the explicit projection length.

[hastings05_mplt_positivity.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_mplt_positivity.pdf)
(local-correction, resolved) records that Hastings' matrix product form at every temperature,
`ρ(β, l_proj) = ρ(β/n, l_proj)^n` with `n` even (arXiv:cond-mat/0508554v3, source lines
1303–1314, eq. `mplt`), is positive semidefinite, and positive definite only when the truncated
high-temperature form is invertible, which the source does not establish. The formalization
proves positive semidefiniteness, which is what the even power is used for.

### Local solution of gapped Hamiltonians: the right side of the single-cluster bound

[hastings05_cluster_part_trace_pairing.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_cluster_part_trace_pairing.pdf)
(local correction, resolved) records the bound stated before equation `percb2` in
Hastings, *Solving gapped Hamiltonians locally* (arXiv:cond-mat/0508554v3, source
lines 1174–1184). It is printed with `Tr(O e^{−βH})` on the right; applied to `±O`
this would make `ρ(β, C)` a multiple of `e^{−βH}`, which fails already for one term.
The intended form, used by `percb2`, has `‖O‖ Tr e^{−βH}` on the right, and that is
what is formalized.

### Local solution of gapped Hamiltonians: the boundary of a cluster

[hastings05_cluster_boundary.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_cluster_boundary.pdf)
(local correction, resolved) records that the boundary `B(C)` of Hastings, *Solving gapped
Hamiltonians locally* (arXiv:cond-mat/0508554v3, source lines 1131–1134), the terms acting on a
site of `C`, is too small for the claim at lines 1134–1138 that a term containing `H_C` and
avoiding `H_{B(C)}` has the sites of `H_C` as a cluster. On a chain with `H_i` acting on
`{i − 1, i, i + 1}`, the term `H_1 H_3` avoids `B({1}) = {0, 2}` but overlaps `H_1`. The
formalization uses the terms whose support meets the support of `H_C`; then `S` in equation
`percb2` counts the sites within `2R` of a site.

### Local solution of gapped Hamiltonians: the number of factors in the error bound

[hastings05_temperature_factor_count.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_temperature_factor_count.pdf)
(local correction, resolved) records that Hastings' error bound at every temperature
(arXiv:cond-mat/0508554v3, source lines 1342–1347) prints `β/β₀` in the exponent where the
source's bound on `ρ_m` (lines 1334–1341) gives the number `n` of factors, the smallest even
integer with `β/n ≤ β₀`. Since `β/β₀ ≤ n < β/β₀ + 2`, the printed bound does not follow. The
formalization proves the bound with `n`, for every `n ≥ 1`. It now constructs the
minimal positive even count `2*ceil((β/β₀)/2)` at positive temperature, proves its
exact interval and minimality, and derives the trace-error corollary with
`β/β₀+2` in the exponent.

### Local solution of gapped Hamiltonians: cluster size in the percolation bound

[hastings05_percolation_cluster_size.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_percolation_cluster_size.pdf)
(local correction, resolved) records the start of the sum over cluster sizes in
Hastings, *Solving gapped Hamiltonians locally* (arXiv:cond-mat/0508554v3,
source lines 1227–1254). A cluster of diameter larger than `l_proj` has at least
`⌊l_proj/(2R)⌋ + 1` sites, not `l_proj + 1` as printed at line 1240, unless the
bonds are nearest-neighbour. The decay length `ξ_perc = 2R / ln(1/(xy))` of order
`R` absorbs the difference. The formalized sum takes the size threshold as a
hypothesis.

### Local solution of gapped Hamiltonians: the example of non-commuting low-energy terms

[hastings05_low_energy_example.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_low_energy_example.pdf)
(scope restriction, open) records two slips in the example of Hastings,
*Solving gapped Hamiltonians locally* (arXiv:cond-mat/0508554v3, source lines
1655–1676). The printed terms sum to `H = −S^z_1 + ∑_{i ≥ 2} S^z_i`, not
`∑_{i ≠ 0} S^z_i`, and `H_0` commutes on the ground space with `H_i` for `i ≥ 3`, not
`i ≥ 2`. The ground space stays two-dimensional and the non-commutation claims are
unchanged. The formalized statement concerns the terms `H_i`, not the filtered `M_i` of
the source's claim; the unargued passage between them is not formalized.

### One-dimensional area law after Hastings: the orders of the Rényi bootstrap lemma

[hastings07_renyi_bootstrap_orders.tex](hastings07_renyi_bootstrap_orders.tex)
(scope restriction, resolved) records that the Rényi form of Lemma 2 in Hastings,
*An area law for one-dimensional quantum systems* (arXiv:0705.2024v4, source lines 392–410),
is formalized for orders `0 < α < 1` under the convergence condition
`e^{−2α/ξ'} (D²)^{1−α} < 1`; order `1` is the von Neumann Lemma 2. Orders `α > 1` follow
from the von Neumann Lemma 2 by `S_α ≤ S`, the concavity of the logarithm.

### Local solution of gapped Hamiltonians: the truncated dynamics of `M_i`

[hastings05_truncated_dynamics.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_truncated_dynamics.pdf)
(local correction, resolved) records how the approximation `M_i` of Hastings,
*Solving gapped Hamiltonians locally* (arXiv:cond-mat/0508554v3, eqs. `mid` and
`apb`, source lines 285–320, proved at lines 1458–1533), is formalized. The
truncation keeps any family of terms acting inside a set `K` that contains the
support of `H_i`; the shell is the set of omitted terms meeting `K`, whose number is
at most `N(l_proj)` for the source's choice. The time integral of the
Lieb–Robinson bound, which the source absorbs into `g(t, l_proj)`, is bounded by `T`
times its value at `T`, and the constants are explicit. The weight of eq. `mid` is
read as that of eq. `thd`. The exponential form `J O(e^{-l_proj/l_fac})` of eq. `facld`
(lines 322–349) is proved for the source's general finite metric spaces, with constants
chosen before the site set and Hamiltonian. A separate polynomial-shell specialization
remains valid. The printed minimum of decay lengths is corrected to a minimum of rates;
see
[hastings05_geometric_growth_scope.tex](https://sirui-lu.com/QICLean/paper-gaps/hastings05_geometric_growth_scope.pdf).

### One-dimensional area law after Hastings: the decay length of Lemma 1

[hastings07_lemma1_decay_length.tex](hastings07_lemma1_decay_length.tex)
(local correction, resolved) identifies the Lieb–Robinson pairs used in
Hastings's factorization (arXiv:0705.2024v4, lines 96–112 and 139–142). The
commutator estimate now has numerical prefactor `4`, a linear first-support
factor, and an arbitrary finite second support. With `c_R = 2(R+1)2^(2R+1)e^(2R)`,
every positive velocity `v ≥ 8c_R J` and length scale `ξ_C ≥ 8` satisfy the
time-cone bound. Rescaling `H` by `1/ΔE` multiplies physical time by `ΔE`;
the velocities `8ΔE(1+c_R J/ΔE)` and `10ΔE(1+c_R J/ΔE)` give exactly the
factorization lengths `ξ̂ = 16(1+c_R J/ΔE)` and `ζ = (5/4)ξ̂`. The endpoint
factorization has error `K ζ³ exp(-l/(6ζ))`, uniformly in chain length and
local dimension, with `K` depending only on `R`. For `J > 0` the pair
`(40c_R J,80)` has velocity proportional to `J` and source length at least
`2ζ`. All five source-parameter bootstrap, Rényi, entropy-gain and matrix product
state conclusions now use that same length and pair. The auxiliary velocities
containing `ΔE` are kept as valid auxiliary estimates; the new pair gives
the source's order-`J` dependence directly. The fixed-length Gaussian and positivity corrections remain documented
separately. The reciprocal-length reading of the printed time-cone formula is
an explicit local correction.

## ALVV: regional energy centers and scalar shifts

[`alvv16_soft_regional_energy_centering.tex`](alvv16_soft_regional_energy_centering.tex)
records the difference between the source's absolute-error input and its
one-sided soft center, and the scalar shift required for a bounded regional
norm. It states the actual central replacement, its positive regional matrix,
attained minimum and energy bound on the original ground space. Transfer to
the generated soft target and the recursive energy invariant remain separate.

## ALVV: regional soft-truncation residuals and parameter bounds

[`alvv16_soft_regional_residuals.tex`](alvv16_soft_regional_residuals.tex)
(scope restriction, open) records the corrected regional soft-truncation
residuals for single-region and simultaneous five-region estimated-center
replacements, the fixed-buffer and shrinking-buffer improving families, and the
decoupled fourth-order calibration (`m = 4`, `t = 3ℓ`, `k = ℓ²`) recovering the
sharp asymptotic bounds of Theorems 5.8 and 5.9 and the unrestricted regional
energy bound `|ê_soft - e_P| < 1/2`. The literal restricted-to-`T̃_-` energy
clause is refuted on a four-qubit gapped frustrated chain, and computational
running time remains out of scope.

## ALVV: the efficient projector under low density

[`alvv16_efficient_low_density_agsp.tex`](alvv16_efficient_low_density_agsp.tex)
(scope restriction, open) quotes Theorem 5.9 (`t:aisgaplessefficient`) of Arad,
Landau, Vazirani and Vidick, arXiv:1602.08828v2 (source lines 1424–1437, proof
1439–1457). Decoupling MPO precision from the family count now recovers the
source's fourth-order soft truncation (`t' = 4`), the sharp asymptotic bounds
`D ≤ exp(Õ((log n / μ) log³ q))`, `(D₀ + 2)^k ≤ exp(Õ(log³ n))`, and
`‖Ĝ‖ = Õ(log n / μ)`, the removal of the lower band bound `3w ≤ η`, strict
contraction `D¹²Δ < 10⁻⁵`, and the unrestricted regional energy bound
`|ê_soft - e_P| < 1/2`. `SoftLDTreeCalibration.lean`, `SoftLDTreeAsymptotics.lean`, `SoftLDTreeFamily.lean`,
`SoftLDPrintedNodeTree.lean`, and `SoftLDPrintedNodeTreeOutput.lean` further
tighten the fourth-order window closeness to `1/10000`, lift the family to
prescribed long intervals with multi-round word-power improvement and the same
open-boundary MPO bond `(D₀ + 2)^k ≤ exp(Õ((log³ L / μ²) log q))`, and supply
the node families of the `D s²`-bounded low-density merge tree with raw
Chebyshev root refinement. The literal
restricted-to-`T̃_-` energy clause `|ε_M - ε̃_M| < 1/2` is refuted on a four-qubit
gapped frustrated chain and replaced by the sharp ground-space bound
`ε_M - ρ ≤ Re ⟨g, H̃_M g⟩ ≤ ε_M + 2 + ρ`. The computational running time remains
out of scope.

## ALVV: low-energy family scope and low-density merge tree

[`alvv16_low_energy_family_scope.tex`](alvv16_low_energy_family_scope.tex)
(scope restriction, open) records the low-density improving-family, area-law,
approximation, and sampled merge-tree scope against
Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2.
`UniformBandwidthLowDensity*.lean` and `UniformBandwidthLDTreeParameters.lean`
lift the bandwidth-uniform universal constants (quantified before
`η_LD > 0`) across the improving family, dimension bound, entropy area law,
sharp MPS approximations, and uniform tree reference bond; `DGMixedEntropy.lean`
adds bandwidth-uniform mixed-state regional entropy and maximally-mixed
inner-band mutual-information area laws. The extra buffer level has been
eliminated across the full family, tree, and output construction (`3w ≤ η`,
tree depth `3w⌈log₂ L⌉ ≤ η_LD`, exact margin `0 < μ ≤ η_LD`),
`RawChebyshevRootRefinement.lean` provides single-operator whole-chain raw
Chebyshev root refinement with zero clipping error and no generator blowup
(`M = M₀ = D s²`), and `SoftLDTreeCalibration.lean`,
`SoftLDTreeAsymptotics.lean`, `SoftLDTreeFamily.lean`,
`SoftLDPrintedNodeTree.lean`, and `SoftLDPrintedNodeTreeOutput.lean` supply
literal fourth-order soft-truncated open-MPO families (`m = 4, t = 3ℓ, k = ℓ²`)
with explicit `e^{\tilde O((log³ L / μ²) log q)}` bond certificates chosen
before admissible bulk estimates, achieving the printed node bound
`dim ≤ D^c s ≤ D s²` and deterministic refinement bond envelope `M₀ = D s²` on
the `> 1 - 1/L` Borel success event. The companion query-program development recorded in
[`alvv16_cost_model.tex`](alvv16_cost_model.tex) proves simultaneous
`> 1 - 1/L` orthonormal open-MPS Ritz accuracy, MPS/MPO bond certification at
every query, and quasipolynomial `exp(C * (log(L + 2))³ * (log(log(L + 2) + 2))⁵)`
declared query cost for every valid oracle using the exact two-local affine
Step 3 filter-and-trim loop `K = I - H / A`. Bit-level running time and the
remaining modified-tree structural differences remain open.

## ALVV: declared query-cost model for the low-density algorithm

[`alvv16_cost_model.tex`](alvv16_cost_model.tex) (scope restriction, open)
documents the CSLib `FreeM` query-program, valid-oracle, and declared
polynomial query-cost model formalizing the $2^{\mathrm{polylog}(L)}$
running-time statement of Theorem 6.3 (`t:alg2`) of Arad, Landau, Vazirani and
Vidick, arXiv:1602.08828v2 (lines 1869–1878, Figure `fig:algo1`), lifting the
LVV13 `QueryProgram/` architecture into `LowEnergyAlgorithm/QueryProgram/`.
Each of the eight tensor-network primitives (`leafSpace`, `generateMPOFamily`,
`mergeSubspaces`, `sampleSubspace`, `applyWordFamily`, `collectiveTrim`,
`applyAffineFilter`, `ritzExtract`) carries an explicit textbook polynomial
cost in its dimension and MPS/MPO bond budgets, `ForallQueries o IsBondBounded`
certifies both MPS vector bonds and fourth-order soft `Generate` / affine
filter MPO operator bonds at every query, and Step 3 uses the constant-bond
(`≤ q² + 2`) exact two-local affine filter `K = I - H / A` interleaved with
collective trimming. Declared polynomial costs, valid-oracle abstraction, Haar
sampling as an input measure, exact arithmetic, and the inherited modified-tree
scope restrictions remain open.

## ALVV: the middle bond of the efficient Chebyshev projector

[`alvv16_chebyshev_middle_bond.tex`](alvv16_chebyshev_middle_bond.tex)
(false source, resolved) quotes Proposition 5.7 (`prop:Cheby-AGSP-eff`) of Arad,
Landau, Vazirani and Vidick, arXiv:1602.08828v2 (source lines 1311–1320, proof
1322–1333). Read with submultiplicativity of operator Schmidt rank, the printed
proof gives the member bond `(B̃ + 2)^k` at a cut inside `J_M`, because the window
terms enter the weighted ordinary sums. The printed `B̃^k` bound obeys a sharp
dichotomy: for `B̃ = 1`, `H_M` factors as a single-site product operator and
every degree-`k` polynomial admits a common middle family of bond `1 = 1^k` and
size at most `(k + 1) q^{4ℓ+4} ≤ D^2`; for every `B̃ ≥ 2` and `q ≥ 2`, an
explicit PSD Ping-Pong MPO of exact open-boundary bond `B̃` paired with two-local
window projections forces midpoint operator Schmidt rank at least `4^m B̃^k`
(`(7/4)^m 2^{12m}` for `B̃ = 2`, `k = 12m`), refuting any `D^2`-size common
middle decomposition of bond `≤ B̃^k` for every polynomial exponent `C`. The
formalized common middle family and downstream Chebyshev/efficient-soft chain
continue to attain the corrected bond `(B̃ + 2)^k` directly (without the spurious
`k + 1` factor).

## ALVV: the operator-norm cluster approximation

[`alvv16_cluster_approximation.tex`](alvv16_cluster_approximation.tex)
(false source, resolved) records two nondegenerate counterexamples to Theorem
`thm:cluster-approx` of Arad, Landau, Vazirani and Vidick,
arXiv:1602.08828v2 (source lines 1270–1291 and 1924–1968). On two qubits a
positive rank-one local projection disproves the printed physical-site cutoff
bound. On forty qubits negative two-site projections disprove the bound even
when the cutoff counts interaction labels. The complementary exponential need
not have norm at most one under the source's explicit allowance of negative
local terms. A corrected theorem must specify both the cutoff and the energy
dependence. The printed theorem is not formalized; the existing normalized
Hastings estimates are unaffected. The note proves a corrected estimate with
the cutoff on interaction labels and a normalization by a lower energy bound;
the soft-truncation matrix product operator of `lem:exp-approx-eff` is
formalized through it, and the negative-swap chain refutes any
chain-length-independent bond bound for the minimal physical-support selector
at every `r ≥ 2`, `q ≥ 2`, `β > 0`. Tracked in [#9854](https://github.com/LionSR/TNLean/issues/9854)
and [#9847](https://github.com/LionSR/TNLean/issues/9847).

## ALVV: the first energy estimate of soft truncation

[`alvv16_soft_truncation_energy_estimate.tex`](alvv16_soft_truncation_energy_estimate.tex)
(false source, resolved) records a nondegenerate three-qubit family on which
the first estimate of Lemma `lem:exp-approx` of Arad, Landau, Vazirani and
Vidick, arXiv:1602.08828v2 (source lines 1193–1255), fails at every fixed
truncation scale. The proof replaces a moment of the regional operator by a
power of the shifted Hamiltonian, which operator order does not justify. The
note proves a corrected comparison for one interval from an exponential moment
of the regional operator, with scale at most four times the order. The gap
prescription and the simultaneous replacement on several regions remain open.
Tracked in [#9847](https://github.com/LionSR/TNLean/issues/9847).

## Hastings' high-temperature matrix product form, arXiv:cond-mat/0508554

- [`hastings05_planar_domain_scope.tex`](https://sirui-lu.com/QICLean/paper-gaps/hastings05_planar_domain_scope.pdf)
  (local correction, resolved) records the local index counts in
  Section IV of Hastings (arXiv:cond-mat/0508554v3). The product form of
  Trotter products, truncated cluster expansions, and their even powers is
  proved on arbitrary finite metric spaces. The coefficient functions depend
  only on indices in the prescribed metric neighborhoods; centres may lie
  outside interaction supports. The Trotter form now carries one `q²`-valued
  component for each factor that touches the site, and none for other factors.
  Thus `n` steps have at most `nS` components, with per-site index cardinality
  at most `(q²)^(nS)`, as proved in QICLean's `ManyBody/Hamiltonian/ClusterExpansion/IndexCount.lean`.
  The truncated operator of the high-temperature expansion (lines 1256–1279) has
  the product form on every nonempty finite set of sites; on the empty set only the
  identity has a product form. Its index cardinality at site `i` is at most
  `q² (1 + 2^M_i)`, where `M_i` counts interaction centres in the ball of
  radius `l + R` about `i`; an `m`-th power raises this bound to the `m`-th
  power. Empty-support terms contribute scalar factors and require no labels.
  On an integer lattice of dimension `D`, the local ball count is polynomial
  in its radius, giving the source's exponential index range in `l^D`.
  For arbitrary metric spaces the bound remains in terms of local ball volume;
  polynomial volume growth is stated explicitly when it is used.

## Viable sets of Landau, Vazirani and Vidick, arXiv:1307.5143

- [`lvv13_bond_dimension_zero.tex`](lvv13_bond_dimension_zero.tex)
  (local correction, resolved) records that the remark in the proof of Claim
  `c:ext` (source line 399), that appending a site does not raise the bond
  dimension, fails at bond dimension `0`: a vector on one site has bond dimension
  `0`, but a nonzero product vector on two sites does not. The source allows
  `b = 0` only at the initialization (line 372), and the formalization reads bond
  dimension at most `b` as at most `max 1 b` in `IsLeftOpenMPS`.

## Rényi entropy and matrix product state approximation

- [`swvc08_von_neumann_error_range.tex`](swvc08_von_neumann_error_range.tex)
  (false source, resolved) records the normalization gap and the failure of
  the stated large-error range in the von Neumann bond-dimension bound.
  A nonzero bond-one approximation to a maximally entangled prefix disproves
  the printed bound at error greater than one. For error below one, a
  pure-state overlap and spectral-mass argument recovers the coefficient
  one-half. The qualitative obstruction survives; its Lean proof remains open.

- [`swvc08_renyi_bond_dimension_sign.tex`](swvc08_renyi_bond_dimension_sign.tex)
  (false source, resolved) corrects the sign of the error term in the
  bond-dimension lower bound of Schuch, Wolf, Verstraete and Cirac
  (arXiv:0705.0292v2). A flat Schmidt spectrum disproves the printed plus
  sign; the corrected minus sign preserves the obstruction from
  super-logarithmic entropy growth. The Lean development remains open in #9857.

- [`swvc08_interior_block_bond_rank.tex`](swvc08_interior_block_bond_rank.tex)
  (false source, resolved) distinguishes a boundary block, of rank at most
  `D`, from an interior contiguous block, of rank at most `D²`. Two Bell
  pairs on four sites attain the latter bound and disprove the printed
  `log D` entropy bound even at zero approximation error. Replacing it by
  `2 log D` preserves the asymptotic obstruction; the full Lean result
  remains open in #9857.

- [`swvc08_truncation_squared_norm.tex`](swvc08_truncation_squared_norm.tex)
  (false source, resolved) records the missing square in the displayed truncation
  bound of Schuch–Wolf–Verstraete–Cirac, arXiv:0705.0292v2, lines 239–245. A two-qubit
  state disproves the printed norm estimate. The note compares the corrected
  squared-norm bound with the stronger proved sequential-truncation estimate;
  the Rényi family theorem is now formalized in
  `TNLean/MPS/AreaLaw/EntropyScaling/RenyiApproximation.lean` (closing #9855).

- [`swvc08_qutrit_copy_constant.tex`](swvc08_qutrit_copy_constant.tex)
  (local correction, resolved) compares the printed bond-dimension bound
  `D ≥ 2^N(1 - 8T) + 1` for repeated qutrit states (arXiv:0705.0292v2, lines
  471–479) with the constant `2√2` its printed ingredients give and the
  constant two proved formally. The formal amplification estimate needs only
  product error below one, not the printed single-copy smallness hypothesis;
  the full trace-norm form follows for unnormalized approximants.

## Landau, Vazirani and Vidick's one-dimensional algorithm, arXiv:1307.5143

- [`lvv13_cost_model.tex`](lvv13_cost_model.tex)
  (scope restriction, open) records the cost model of the running time of
  Theorem 1 (arXiv:1307.5143v1, lines 213–219): the algorithm is a program
  over a type of linear-algebra queries, each charged a declared polynomial
  cost in the dimensions of its arguments; correctness, query-level bond
  certification (including the span bond growth `|S₁| max(1, b)` for Schmidt
  trimming on every valid-oracle Gaussian run and on good-word valid-oracle
  sampled runs with `b ≥ q^{2κ} max(1, m_L)`), and the polynomial bound hold
  for every valid oracle (any solver returning optimal solutions of the convex
  programs, nets of the required radius and cut decompositions of the filters);
  costs and exact arithmetic are declared, not derived, as in the source.
- [`lvv13_leading_net_point.tex`](lvv13_leading_net_point.tex)
  (open gap, resolved) records that the leading-vector step of Lemma
  `l:leading` (arXiv:1307.5143v1, lines 493–495) is formalized for any
  boundary point within the convex program's tolerance, which includes the
  closest net element; the size-trimming selection in
  `TNLean/MPS/AreaLaw/GroundStateAlgorithm/ViableVector/Selection.lean`
  closes Claim `c:2` with polynomial cardinality bound.
- [`lvv13_nontrivial_chain.tex`](lvv13_nontrivial_chain.tex)
  (scope restriction, resolved) records that the viable-witness and
  leading-vector statements for the size-trimming step (arXiv:1307.5143v1,
  lines 472–476 and 493–505) assume at least one site and local dimension at
  least two, which give the gap bound `Δ ≤ 4`; separate formal statements now
  cover both degenerate cases (`q = 1` and `L = 0`).
- [`lvv13_constant_bond.tex`](lvv13_constant_bond.tex)
  (scope restriction, open) records that the constant bond dimension of Lemma
  `constantbondapprox` (arXiv:1307.5143v1, lines 342–345) is formalized with
  `B_δ = ⌊exp(C + 32 s log(2e^{e/2}/δ))⌋`, taken from the area law of the
  library, in place of the stated `exp(O(ε⁻¹ log³ d log 1/δ))`. Both are
  independent of the chain length and the cut, which is all the later steps of
  the source use, and the theorems hold under the source's hypotheses. The
  source's constant would follow from the bound of Arad, Kitaev, Landau and
  Vazirani, arXiv:1301.1162. The lemma is formalized for every `δ > 0`.
  Corollary `c:1` holds for every `δ > 0`, with the source's energy bound
  `E₀ + 6√δ` and bond dimension `B_{min(δ, 1/12)}`. The energy bound after
  trimming a general low-energy vector is corrected in the QICLean note
  `lvv13_trimming_energy`.
- [`lvv13_mpsapprox_log_factor.tex`](lvv13_mpsapprox_log_factor.tex)
  (local correction, resolved) records that Lemma `l:mpsapprox`
  (arXiv:1307.5143v1, lines 325–328) quotes the bond dimension
  `exp(C (ln n)^{3/4} ε^{-1/4})` of Arad, Kitaev, Landau and Vazirani without
  the tilde of their `e^{Õ(log^{3/4} n/ε^{1/4})}` (arXiv:1301.1162v1, lines 176
  and 1503–1517). The formalized bound is that of the cited work, with the
  hidden factor written out as `log log n`; the algorithm uses only a
  polynomial bound.
- [`lvv13_power_expansion_padding.tex`](lvv13_power_expansion_padding.tex)
  (local correction, resolved) records that the expansion `eq:a-exp`
  (arXiv:1307.5143v1, lines 606–609) of the power projector sums over words in
  `n` letters while the Hamiltonian has `n - 1` terms; it is read with
  `H_n = 0`, so that the last letter is the identity and the identity is exact.
- [`lvv13_runtime_ground_energy.tex`](lvv13_runtime_ground_energy.tex)
  (false source, open) records that the proof of Corollary `c:agsp`
  (arXiv:1307.5143v1, line 644) uses `C^{2m} = n^{O(1/ε)}` with
  `C = (1 - ε₀/n)⁻¹`, which fails when the ground energy `ε₀` is of order `n`;
  a chain of qubits with `ε₀ = (n - 1)/2` and gap `1/4` is an example. The
  corollary is formalized with the number of sampled words explicit in `C^m`,
  and `C^m ≤ n (1/η)^{ε₀/ε}` at the logarithmic power, which is polynomial
  when `ε₀/ε` is bounded. The viable-set induction holds under that bound with
  the sampled projector, and without it with Huang's Gaussian filter
  (arXiv:1406.6355v6, §5.4) as the error-reduction operator.
- [`lvv13_error_reduction_witness_norm.tex`](lvv13_error_reduction_witness_norm.tex)
  (local correction, resolved) records that the step from `A v` to `K v` in the
  proof of Claim `c:errorreduction` (arXiv:1307.5143v1, line 589) needs a lower
  bound on `‖A v‖`; a two-dimensional example disproves it without one. The
  source's `A` is Hermitian and fixes `Γ`, so `‖A v‖ ≥ 1/2`, and the new error is
  `δ + 4 ‖K - A‖` in place of `2 δ`, a constant absorbed by the choice of `q(n)`.

For ALVV, arXiv:1602.08828v2, Section 5.4:

- `alvv16_ff_rank.tex` (false source, resolved) gives an exact eight-qubit
  counterexample to the operator Schmidt rank bound in Theorem 5.14(2) for an
  interior region: the replacement has rank seven while the printed bound is
  six. The example has orthogonal local projections and a unique
  frustration-free ground state. It also records the squared-norm correction in
  the independent gap comparison; the corrected chain theorem is formalized in
  `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFreeChain.lean`
  and `FrustrationFreeRank.lean` (closing #9849; the false unrestricted printed
  bound is not formalized).

- [`alvv16_ff_truncated_norm.tex`](alvv16_ff_truncated_norm.tex)
  (local correction, resolved) shows that the three-region replacement in the
  proof of Theorem 5.15 (`t:aisff`, line 1599) has norm up to `4ℓ + 6`, not
  `O(1)`: the windows are not truncated, and a commuting qubit chain with a
  unique ground state and gap one attains `4ℓ + 6`. The printed choice
  `ℓ = Θ̃(γ⁻¹ log² d)` is the one that works with this norm, so the theorem is
  unaffected. The note also records that the argument gives bond dimension
  `(d² + O(1))^{k+O(1)}` rather than `O(d^k)`, still of the stated form
  `2^{Õ(γ⁻² log⁵ d)}`. The existence part of Theorem 5.15 is proved in
  `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFreeImprovingFamily.lean`.

The corrected interval rank bound `d²+3` and the prefix/suffix bound `d²+2`
are proved in `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFreeRank.lean`
for actual supported chain matrices.
The note records the distinction between the source's site endpoints and its
selected bond indices.

For Arad, Kitaev, Landau and Vazirani, arXiv:1301.1162v1, Section 5:

- [`aklv13_frustration_free_mps_rate.tex`](aklv13_frustration_free_mps_rate.tex)
  (local correction, resolved) records that the exponent of the gap at line 867
  is `+1/2`, as at line 835, and that the printed frustration-free bond
  dimension `exp(O(ε^{-1/3} log^{2/3} n))` (lines 851–870) drops the factor
  `log ℓ` of Lemma 4.2 (line 590) together with the starting rank
  `exp(O(log³ d/ε))`. The formalized bound is
  `log D ≤ C[u³/g + (z²/g)^{1/3}(u + log(z + 1))]` with
  `u = 1 + log q + log(1/g)` and `z = log(2048(L+1)/ε²)`, under the source's
  hypotheses; for accuracy `n^{-c}` it is of order `log^{2/3} n · log log n`.
- [`aklv13_entropy_inverse_gap_logarithm.tex`](aklv13_entropy_inverse_gap_logarithm.tex)
  (local correction, resolved) records that the printed entropy rate
  `O(log³ d/ε)` of Theorem 4.3 (lines 820–846), of the general theorem
  (lines 995–1000) and of Lemma 6.3 (lines 1003–1052) drops the factor
  `log(s² + s)` at lines 840–843, and proves that no parameter choice avoids
  it: any favorable pair of the Chebyshev shrinking and polynomial rank
  certificates has `log D > c³(log q + 2 log(1/g))³/(16g)`. The proved rate
  `C(1 + log q + log(1/g))³/g` is optimal for the route up to the constant.

## Independent scales and the ground-space recursive witness

[`alvv16_approximation_parameters.tex`](alvv16_approximation_parameters.tex)
records the nonuniform parameter prescription in the proof of ALVV Theorem 4.9
and the correction using independent clipping and polynomial scales. The explicit
rank bound uses the capped gap, preserves one factor of the original ground-space
dimension and supplies a common reference space for interval trimming. The note separates the actual recursive witness and its native root MPS bound
from adaptive probability, the final filter-and-trim iteration, Ritz extraction
and running time; `DGMixedEntropy.lean` and `DGOrthonormalMPSBasis.lean` add
mixed-state regional entropy and maximally-mixed ground-space mutual-information
area laws (capped and frustration-free uncapped) plus a single input-independent
orthonormal MPS basis approximating the degenerate ground space.
The source algorithm remains open while those further steps are unproved.

### Final error reduction for ALVV

[`alvv16_final_filter_gain.tex`](alvv16_final_filter_gain.tex) (false
source, open) records the sharp algebraic validity threshold
$f\le(B+\gamma)/(2B+\gamma)\le 2/3$ (universal strict failure throughout
$\alpha\ge 9/10$ for every $0<\gamma\le B$), the exact nondegenerate
frustration-free two-qubit witness ($H=\operatorname{diag}(0,1,1,1)$,
$v=\sqrt{99/100}\lvert00\rangle+\tfrac1{10}\lvert01\rangle$,
$1<297/200$), and the exact odds-ratio contraction law
$\delta'/(1-\delta')=\Delta\,\delta/(1-\delta)$ (now formalized in
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTrimming/PrintedFilterGainCounterexample.lean`).
Normalized error contraction, a quantitative reference-space trimming budget
and the projected trial-space energy estimate give a corrected route; for a
supplied viable root, the literal filter-and-trim iterate, its Ritz space
and a polynomial bond bound are constructed
(`docs/audits/2026-11-03_same_root_polynomial_refinement.md`), while the
printed round count, identification with literal soft Generate, and
running-time claims remain open.

### Physical periodic pair operators after Hastings

[`hastings05_physical_periodic_pairs.tex`](hastings05_physical_periodic_pairs.tex)
(scope restriction, resolved) records that the neighbouring-supersite operators
of Hastings, *Solving Gapped Hamiltonians Locally* (arXiv:cond-mat/0508554v3,
lines 285–320 and 609–639), and the periodic hierarchy of supersite projections
and low-energy basis are formalized on the regular periodic chain, resolving
the periodic pair auxiliary scope restriction (while the four separate
discrepancies in Gaussian normalization, general-lattice recursive cross terms,
norm-deficiency recurrence, and closing-link spectral window are recorded in
their companion notes).

### Operator Schmidt rank of the ALVV frustration-free truncation

[`alvv16_frustration_free_truncation_rank.tex`](alvv16_frustration_free_truncation_rank.tex)
(false source claim, resolved) gives an eight-qubit chain on which the
frustration-free truncated Hamiltonian of arXiv:1602.08828v2, Theorem
`thm:FF-tH`, item 2, has operator Schmidt rank seven across a cut, above the
printed `d² + 2`, and records the corrected bound `d² + 3`. Both the corrected
all-cut bound (`PhysicalParityProductRank.lean`) and the nondegenerate
rank-seven counterexample (`TruncationRankCounterexample.lean`, with unique
ground state and exact spectral gap one before and after truncation) are
formalized.

### Ground-energy dependence of the LVV sampled projection

[`lvv13_sampling_ground_energy.tex`](lvv13_sampling_ground_energy.tex)
(false source claim, resolved) records that the sampling count of
arXiv:1307.5143v1, Corollary 2.14, depends on the ground energy through the
normalizing power, as the published Methods retain. The commuting
`(2 r + 1)`-qubit counterexample (zero local minima, ground energy `r / 2`,
exact gap `1 / 8`, fractional-moment decay `α_p² ≤ 95 / 96`, and vanishing
success probability for polynomial sample count and linear power), together
with the explicit `n² Q^{2 ε₀ / Δ}` single-family simultaneous approximation,
all-cut operator Schmidt rank `ℓ q^{2 u}` under strict multiplicity `< u`, and
ground-line cut-factor selection quantified before every normalized ground
vector, are formalized in
`TNLean/MPS/AreaLaw/GroundStateAlgorithm/ApproximateProjector/SampledGroundEnergyCounterexample.lean`.

### The ALVV merge tree for a unique frustration-free ground state

[`alvv16_unique_ground_state_tree.tex`](alvv16_unique_ground_state_tree.tex)
(scope restriction, open) records that the frustration-free unique-ground-state
merge tree of arXiv:1602.08828v2, Theorem t:unique, lines 1829–1855, is
formalized with the source's hypotheses and now achieves the printed per-node
viable-space bound `D s²` for every round count (even and odd, including
`c = 1`) via the half-scale frustration-free improving family in
`FFHalfScaleParameters.lean` and `QueryProgram/FFTreeProgramSpec.lean`; running time,
block-leaf / single-collective-trim presentation, and `L`-independence of the
output MPS bond dimension remain open.
