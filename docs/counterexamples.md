# Counterexample Registry

This file records checked or audited counterexamples that block tempting
shortcut lemmas. Add new entries here when an issue or PR discovers a
mathematical obstruction.

## MPDO and RFP

### Primitive constant trace powers need not be rank one

- Location: `TNLean/Archive/PerronFrobeniusRankOneCounterexample.lean`
- Main declaration:
  `TNLean.Archive.PerronFrobeniusRankOneCounterexample.counterexample_with_rectangular_pairing`
- Statement refuted: a primitive nonnegative matrix whose positive powers have
  constant trace must have rank one.
- Relevance: explicit rectangular factors satisfy $T=RL$ with $LR$
  idempotent, so even the full pairing identity of Appendix C.2 yields the
  constant traces but not rank one. An additional condition excluding the
  generalized zero-eigenspace is required.

### Virtual spanning does not eliminate the nilpotent sector pairing

- Location:
  `TNLean/Archive/PerronFrobeniusVirtualSpanningCounterexample.lean`
- Main declaration:
  `TNLean.Archive.PerronFrobeniusVirtualSpanningCounterexample.injective_sourceZCL_tensor_with_nilpotent_sector_pairing`
- Statement refuted: idempotence of the rectangular product $LQ$, primitivity
  and trace normalization of $T=QL$, and spanning of the full virtual matrix
  algebra by the matrices $l_k r_k$ imply that $T$ is idempotent.
- Witness: four rational pairs $l_k,r_k$ with $LQ$ idempotent and $T=QL$
  primitive, but $Q(1-LQ)L=T-T^2\ne0$. The matrices $l_k r_k$ span
  $M_2(\mathbb R)$ and occur as the diagonal slices of an injective
  source-ZCL MPO tensor.
- Scope: this concerns one step of the printed proof of Lemma C.5. The lemma
  holds in its Case I, where the tensor is injective and normal, by
  `MPOTensor.exists_physicalSectorFactorization_rank_one_coefficients_of_isSAL_of_literal_ZCL`.
  The assertion for absorbed representatives is false; see below.

### Coefficient absorption need not preserve normality

- Location: `TNLean/MPS/Examples/MPDOCounterexamples/CaseIIAbsorptionCounterexample.lean`
- Main declaration:
  `MPOTensor.CaseIIAbsorptionCounterexample.ambient_isSAL_isSimpleCanonicalForm_and_firstAbsorbed_not_isNormalTensor`
- Statement refuted: the Case-II step at CPSV16 lines 1646--1665 treats the
  tensor obtained by absorbing a common copy weight into a normal BNT
  representative as normal.
- Witness: the diagonal two-sector MPO has globally normalized weights
  $(1/\sqrt2,1)$, positive periodic operators of trace two, SAL, literal
  physical-trace ZCL, normalized fixed-representative simple canonical form,
  and biCF. The first absorbed representative nevertheless has transfer
  spectral radius $1/2$ and is not normal.
- Scope: this is proof-path drift in the printed argument. The four-letter
  neighboring-trace obstruction below is embedded in a five-letter ambient
  tensor whose two normal representatives form a BNT presentation in biCF and
  whose terminal coefficient is one. This refutes the source-context
  factorization assertion. The source first
  projects into each local physical subspace labelled by $j$ and then applies
  the representative channels supplied by that factorization. The
  projector-controlled assembly
  is formalized in #6632. The
  direct sector-mixing alternative formerly tracked in #6793 is not a separate
  source obligation.

### The absorbed-representative structure assertion is false

- Locations: `TNLean/MPS/Examples/NonCartesianSectors/NonCartesianActiveSectorCounterexample.lean`
  `TNLean/MPS/Examples/NonCartesianSectors/NeighboringTraceObstructionAmbientBlocks.lean`, and
  `TNLean/MPS/Examples/NonCartesianSectors/NeighboringTraceObstructionAmbientCounterexample.lean`
- Main declarations:
  `MPOTensor.NonCartesianActiveSectorCandidate.full_lowLevel_counterexample`
  and
  `MPOTensor.NeighboringTraceObstructionAmbientCounterexample.printed_theorem49_ii_to_iv_is_false`
- Statement refuted: under the standing simple canonical-form, biCF, MPDO,
  SAL, literal-ZCL, and global normalization hypotheses, every
  common-weight-absorbed BNT representative has a physical-sector
  factorization with normalized rank-one neighboring traces.
- Witness: the four diagonal physical slices are the outer products determined
  by
  \[
  L=\begin{pmatrix}1&1&1&1\\1&2&-7&4\end{pmatrix},\qquad
  R=\begin{pmatrix}
  1/4&-3/100\\1/4&-1/100\\1/4&1/100\\1/4&3/100
  \end{pmatrix}.
  \]
  Here $LR=\operatorname{diag}(1,0)$, while $RL$ has rank two. The four
  slices span $M_2(\mathbb C)$ and admit positive scalar neighboring
  operators, which give injectivity and SAL. An exact positive test-matrix
  estimate puts the Perron normalization coefficient strictly between zero
  and one and supplies the required normal representative.
- Universal obstruction: a factorization with normalized rank-one neighboring
  traces makes the two-site blocking a renormalization fixed point, hence gives
  a channel from the two-site to the four-site closures. For one virtual
  boundary the trace norms of these closures are $337/250$ and $27/20$, so no
  such channel exists.
- Prepared pair: a project-derived five-dimensional extension adjoins a
  bond-one terminal block. The two blocks form a normalized BNT decomposition
  with one copy per block, raw weights $(\mu,1)$, and disjoint physical
  supports which resolve the ambient physical space.
- Ambient closure: both BNT representatives are normal, and their family is in
  biCF. The weighted direct sum is an MPDO with positive normalization at every
  positive length, SAL, literal physical-trace ZCL, and simple canonical form.
  The terminal coefficient is one and all coefficient norms are at most one.
  By virtual-gauge invariance a factorization of the absorbed obstruction is one
  of the embedded tensor, and the resulting channel descends through the sitewise
  embedding to the four-letter tensor, where it does not exist. Thus the
  source-context representativewise assertion is false.

### SAL and ZCL do not imply the Proposition C.15 blocking channels

- Locations: `TNLean/MPS/Examples/NonCartesianSectors/CPSVBlockingChannelObstruction.lean`,
  `TNLean/MPS/Examples/NonCartesianSectors/CPSVBlockingChannelEmbeddedCounterexample.lean`, and
  `TNLean/MPS/Examples/NonCartesianSectors/CPSVBlockingChannelAmbientCounterexample.lean`
- Main declaration:
  `MPOTensor.CPSVBlockingChannelCounterexample.printed_propositionC15_and_theorem49_ii_to_v_are_false`
- Statement refuted: under the standing simple, biCF, MPDO, saturation-of-the-
  area-law, literal-zero-correlation-length, and global-normalization
  hypotheses of CPSV16 Appendix C.2, Proposition `prop2to5` asserts a
  trace-preserving completely positive map from the two-site closures to the
  corresponding three-site closures for every virtual boundary. Applying
  that map twice is the refinement direction used for the two-site-blocked
  RFP conclusion in Theorem 4.9.
- Obstruction: for the four-letter rank-one tensor used in the preceding
  ambient construction, one Hermitian virtual-boundary closure has trace
  norms
  \[
  \lVert\mathcal K_2(X)\rVert_1=\frac{337}{250},\qquad
  \lVert\mathcal K_3(X)\rVert_1
   =\lVert\mathcal K_4(X)\rVert_1=\frac{27}{20}.
  \]
  Positivity and trace preservation contract the trace norm on Hermitian
  matrices, whereas the target norm exceeds the source norm by $1/500$.
  Hence neither the two-to-three nor the two-to-four map exists.
- Ambient closure: the physical isometry has a trace-preserving completely
  positive recovery, and a single virtual boundary supported on the first
  ambient block isolates the embedded obstruction at every chain length.
  Therefore the same five-letter tensor that satisfies all standing source
  hypotheses refutes the bare channel conclusion itself, not merely the
  representativewise proof route. Its two-site blocking is not an RFP in the
  sense of Definition 4.1.
- What remains true: for chains of at least three sites the channels exist, and
  the block of `n ≥ 3` sites is an RFP
  (`MPOTensor.blockOp_isRFPViaTS_of_isSAL_of_physTraceTransfer_sq`).
- Source note:
  `docs/paper-gaps/cpsv16_prop_c15_blocking_channel_false.tex`.

### Unequal raw copies refute Theorem 4.9(iv)$\Rightarrow$(v)

- Location: `TNLean/MPS/Examples/MPDOCounterexamples/Theorem49RepeatedCopyCounterexample.lean`
- Main declaration:
  `MPOTensor.CaseIIAbsorptionCounterexample.printed_theorem49_iv_to_v_is_false`
- Statement refuted: under the printed standing simple-biCF-BNT and MPDO
  hypotheses, condition (iv) implies that the two-site-blocked tensor satisfies
  Definition 4.1.
- Witness: one scalar normal representative $A=1$, repeated with raw canonical
  weights $1$ and $1/2$. The conjunction theorem checks the exact canonical
  assembly and global unit weight, MPDO positivity, nonnilpotence of the sole
  representative, simultaneous one-letter span, representative MPDO
  positivity, the distinct-layer equation, and the full physical-sector and
  neighboring-trace factorization of condition (iv), together with MPDO
  positivity of the two-site block.
- Obstruction: the sole local matrix is $K^{00}=\operatorname{diag}(1,1/2)$.
  Definition 4.1 for $K^{[2]}$ would make its physical-trace transfer
  idempotent, hence would give $1+2^{-4}=1+2^{-2}$ after taking traces.
- Scope: this repeated-copy witness does not refute Proposition C.15
  (`prop2to5`), whose hypothesis is condition (ii). The separate ambient
  trace-norm obstruction above does refute its bare blocking-channel
  conclusion under the complete condition-(ii) standing hypotheses. The
  projector-controlled channel assembly remains valid conditionally for
  supplied representative factorizations.

### Weighted MPV cancellation does not imply per-block SameMPV

- Location: `TNLean/Archive/BlockSepCounterexample.lean`
- Main declaration: `MPSTensor.counterexample_block_powsum_separation`
- Statement refuted: weighted all-length MPV cancellation with distinct nonzero
  weights and injective blocks implies per-block `SameMPV`.
- Relevance: block separation needs canonical-form normalization or a stronger
  selector theorem.

## Fundamental theorem for arbitrary tensors

### Proportional states need not have matching composition factors

- Location: `TNLean/MPS/Examples/MultiBlock/ArbitraryCounterexamples.lean`
- Main declaration: `MPSTensor.not_exists_pow_of_nonzeroProportionalMPV₂_example`
- Statement refuted: if $V_N(A)=c_N V_N(B)$ with $c_N\ne0$ at every positive
  length, then $c_N=\mu^N$ for some $\mu$.
- Witness: $A=C\oplus2C$ and $B=C\oplus3C$ with $C$ normal of bond dimension
  two; here $c_N=(1+2^N)/(1+3^N)$.
- Relevance: `MPSTensor.exists_pow_of_card_classWeights_eq_one` needs one
  weight per class. The factor-by-factor comparison needs $c_N=\lambda^N$.

### Weights of dependent states need not have a common factor

- Location: `TNLean/MPS/Examples/MultiBlock/WeightedCounterexamples.lean`
- Main declarations: `MPSTensor.ArbitraryExamples.commonA_commonB_proportional`,
  `MPSTensor.ArbitraryExamples.not_exists_common_factor`
- Statement refuted: if the states of $A$ and $B$ are dependent at every length,
  then the weights factor as $a_j=U G_j$, $b_j=U'G_j$ with multisets $U$, $U'$
  that do not depend on the class $j$.
- Witness: $A=C\oplus2C\oplus D\oplus8D$ and
  $B=C\oplus2C\oplus4C\oplus D\oplus4D\oplus16D$, with $C$, $D$ irreducible and
  in different classes.
- Relevance: the cross products of weights in
  `MPSTensor.eventually_statesDependentAt_iff_classWeights` cannot be replaced
  by a common factor.

### A block must be last in both reductions

- Location: `TNLean/MPS/Examples/MultiBlock/ArbitraryCounterexamples.lean`
- Main declaration:
  `MultiBlockExamples.Worked.not_exists_left_mul_evalWord_eq_smul_of_last_in_one_reduction`
- Statement refuted: if a block occurs once up to gauge and is the last block of
  one of two reductions, then $\widetilde W_sB^w=\lambda W_sB^w$ for some
  $\lambda\ne0$ and all long words $w$.
- Witness: the two-letter tensor on $\mathbb C^4$ of Example 6.16 of *The
  asymmetric fundamental theorem of matrix product states*, with a second
  reduction in which $C_2$ is followed by $C_1$.
- Relevance: the hypothesis on the second reduction in
  `MPSTensor.MultiBlockCompression.exists_left_mul_evalWord_eq_smul_of_last`,
  and hence in `MPSTensor.MultiBlockCompression.exists_left_eq_smul_of_last`,
  cannot be dropped.

## Multiplicative Domain

### Corner support does not imply multiplicative-domain membership

- Location: `docs/audits/2026-04-21_issue599_corner_multiplicativeDomain_counterexample.md`
- Statement refuted: `P * X = X`, `X * P = X`, `T(P) = P`, and
  `P` in the multiplicative domain force `X` into the multiplicative domain.
- Witness: the dephasing channel on `M_2(C)` with `P = 1` and `X = E01`.
- Relevance: the fixed-point-algebra route is needed; corner support alone is
  insufficient.

## Wielandt and PEPS

### Cumulative spanning does not imply normality without aperiodicity

- Locations: `TNLean/MPS/Tensor/Words/WordSpan.lean`,
  `QICLean/Kraus/Wielandt/SpanGrowth/AlgebraSpan.lean`,
  `blueprint/src/chapter/ch08_wielandt.tex`
- Statement refuted: cumulative spanning, or algebra generation, implies that a
  single word length spans the full matrix algebra.
- Witness: the tensor generated by `e12` and `e21`, whose word spans alternate
  between diagonal and off-diagonal subspaces.

### Irreducible channels need not be primitive

- Statement refuted: irreducibility of a channel implies primitivity.
- Witness: an irreducible channel can have period greater than `1`; primitivity
  is a stronger peripheral-spectrum condition.

### The peripheral eigenvalue set alone does not imply irreducibility

- Location: `QICLean/Channel/Semigroup/Primitivity/MainTheorem.lean`
- Statement refuted: `peripheralEigenvalues E = {1}` implies irreducibility.
- Witness: the identity map on `M_2(C)` has peripheral eigenvalue set `{1}` in
  the current definition but is not irreducible.

### PEPS gauge uniqueness is not global-scalar uniqueness

- Locations: `TNLean/PEPS/FundamentalTheorem/Injective/Uniqueness.lean`,
  `blueprint/src/chapter/ch23_algebraic_ft.tex`
- Statement refuted: two PEPS gauge families differ by one global scalar.
- Witness: the connected triangle, bond-dimension-`1` counterexample from
  issue #762.
- Replacement target: uniqueness modulo balanced edge scalars,
  `TNLean.PEPS.GaugeEquivModEdgeScalars`.

## Parent Hamiltonian

### Positivity is necessary in the martingale spectral step

- Location: `QICLean/ManyBody/Hamiltonian/Martingale/AbstractCriterion.lean` (QICLean dependency)
- Statement refuted: the quadratic-form inequality `H^2 >= gamma H` alone gives
  the norm lower bound on the orthogonal complement of `ker H`.
- Witness: `H = -Id` satisfies the inequality vacuously for positive `gamma`
  but fails the desired lower-bound conclusion.

### The dimension-only FNW prefactor fails at a prescribed rate

- Location: `TNLean/MPS/ParentHamiltonian/ProjectorDefect/DimensionConstant/Counterexample.lean`
- Main declaration:
  `MPSTensor.FNWDimensionConstant.exists_dimensionFour_counterexample`
- Statement refuted: Nachtergaele's dimension-only prefactor $c=k^2$ bounds
  the projector defect at every admissible rate from the fixed intersection
  threshold.
- Witness: an injective bond-dimension-$4$, physical-dimension-$16$ tensor
  with a faithful primitive trace-one stationary state. At rate $1/1000$,
  overlap two, and the coefficient $c=16$, the four-site projector defect is
  at least $1/16$, which exceeds the proposed geometric bound.
- Caveat: this does not refute an eventual estimate whose prefactor may
  depend on the tensor, nor a bound that chooses the rate after fixing the
  dimension-only prefactor.
