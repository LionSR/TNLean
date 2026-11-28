/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.Words.CyclicTrace
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.ParentHamiltonian.Commuting.LocalSupport
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.StructuralFull
import TNLean.MPS.Transfer.Irreducible.PhysicalReindexTransport

/-!
# Appendix B structural data

This file records the structural data and coefficient-space consequences used for
the forward direction \(\mathrm{RFP}\Rightarrow\mathrm{NNCPH}\) in
arXiv:1606.00608, Theorem 3.10. The structural characterization writes a
canonical-form RFP tensor as
\[
  A^i = X\Lambda U^iX^{-1},
\]
with the source pair-index isometry condition on \(U\). The declarations construct
the physical isometry and compare the core tensor \(\Lambda U\) with \(A\).

The two-site bond insertion and contraction maps are constructed in
`TNLean.MPS.RFP.AppendixBVirtualBondSupport`; the tensor powers of \(U\), the
equality of its physical image with \(G_2(\Lambda U)\), and the orthogonal support
projector are constructed in `TNLean.MPS.RFP.AppendixBTwoSiteBasicSupport`.
-/

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Appendix B structural form used below -/

/-- Structure recording the Appendix B normal-tensor decomposition
\(A^i=X\Lambda U^iX^{-1}\) in the source unit pair-index convention.

The theorem `rfp_nt_structural_full_unit_pair` proves existence of this
structural form from the RFP, normality, and left-canonical hypotheses. The
coefficient formulas and parent-term identities use the same
\(X,\Lambda,U\). -/
structure AppendixBStructuralData (A : MPTensor α (Fin D)) where
  /-- The virtual-bond change of basis. -/
  X : Matrix (Fin D) (Fin D) ℂ
  /-- Positive diagonal weights. -/
  Λ : Fin D → ℝ
  /-- The residual tensor family satisfying the source pair-index isometry. -/
  U : MPTensor α (Fin D)
  /-- The change-of-basis matrix is invertible. -/
  hX_det : X.det ≠ 0
  /-- The diagonal weights are strictly positive. -/
  hΛ_pos : ∀ k, 0 < Λ k
  /-- The residual tensor satisfies the source unit pair-index orthonormality
  condition from arXiv:1606.00608, lines 550--554, restricted to one block. -/
  hU_pair : ∀ p q : Fin D × Fin D,
    ∑ i : α, star (U i p.1 p.2) * U i q.1 q.2 =
      if p = q then 1 else 0
  /-- The original tensor has the Appendix B structural form. -/
  hA_eq : ∀ i, A i = X * Matrix.diagonal (fun k => (Λ k : ℂ)) * U i * X⁻¹

/-! ### The physical isometry in the basic-vector expression -/

/-- The physical isometry \(U:\mathcal H_a\otimes\mathcal H_b\to
\mathcal H_{\mathrm{phys}}\) in the Appendix B basic-vector expression.

The virtual tensor product is written in the basis indexed by pairs
\((\alpha,\beta)\). Thus a vector is a function on
`Fin D × Fin D`, and its image has coefficient

\[
  (Uv)_i=\sum_{\alpha,\beta}U^i_{\alpha,\beta}v_{\alpha,\beta}.
\]

Source: arXiv:1606.00608, Theorem 3.11 and lines 543--578. -/
noncomputable def AppendixBStructuralData.physicalIsometry
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    ((Fin D × Fin D → ℂ) →ₗ[ℂ] (α → ℂ)) where
  toFun v i := ∑ p : Fin D × Fin D, hStruct.U i p.1 p.2 * v p
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    change (∑ p : Fin D × Fin D, hStruct.U i p.1 p.2 * (c * v p)) =
      c * ∑ p : Fin D × Fin D, hStruct.U i p.1 p.2 * v p
    calc
      _ = ∑ p : Fin D × Fin D, c * (hStruct.U i p.1 p.2 * v p) := by
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = _ := by rw [Finset.mul_sum]

/-- The coefficient map \(U^*:\mathcal H_{\mathrm{phys}}\to
\mathcal H_a\otimes\mathcal H_b\) associated with the Appendix B physical
isometry.

Source: arXiv:1606.00608, isometry equation (3.16), lines 549--554. -/
noncomputable def AppendixBStructuralData.physicalIsometryLeftInverse
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    ((α → ℂ) →ₗ[ℂ] (Fin D × Fin D → ℂ)) where
  toFun ψ p := ∑ i : α, star (hStruct.U i p.1 p.2) * ψ i
  map_add' ψ φ := by
    funext p
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext p
    change (∑ i : α, star (hStruct.U i p.1 p.2) * (c * ψ i)) =
      c * ∑ i : α, star (hStruct.U i p.1 p.2) * ψ i
    calc
      _ = ∑ i : α, c * (star (hStruct.U i p.1 p.2) * ψ i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.mul_sum]

omit [DecidableEq α] in
/-- The source pair-index isometry equation says that \(U^*U=1\).

Source: arXiv:1606.00608, isometry equation (3.16), lines 549--554. -/
@[simp] theorem AppendixBStructuralData.physicalIsometryLeftInverse_comp
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    hStruct.physicalIsometryLeftInverse.comp hStruct.physicalIsometry = 1 := by
  classical
  apply LinearMap.ext
  intro v
  funext p
  change (∑ i : α, star (hStruct.U i p.1 p.2) *
      ∑ q : Fin D × Fin D, hStruct.U i q.1 q.2 * v q) = v p
  calc
    _ = ∑ i : α, ∑ q : Fin D × Fin D,
        (star (hStruct.U i p.1 p.2) * hStruct.U i q.1 q.2) * v q := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [mul_assoc]
    _ = ∑ q : Fin D × Fin D, ∑ i : α,
        (star (hStruct.U i p.1 p.2) * hStruct.U i q.1 q.2) * v q :=
      Finset.sum_comm
    _ = ∑ q : Fin D × Fin D, (∑ i : α,
        star (hStruct.U i p.1 p.2) * hStruct.U i q.1 q.2) * v q := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_mul]
    _ = v p := by
      simp_rw [hStruct.hU_pair p]
      simp

omit [DecidableEq α] in
/-- The physical map in the Appendix B basic-vector expression is injective.

Source: arXiv:1606.00608, Theorem 3.11 and isometry equation (3.16), lines
543--578. -/
theorem AppendixBStructuralData.physicalIsometry_injective
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    Function.Injective hStruct.physicalIsometry := by
  classical
  exact LinearMap.injective_of_comp_eq_id _ _ hStruct.physicalIsometryLeftInverse_comp

omit [DecidableEq α] in
/-- The proved structural form gives a nonempty bundled Appendix B form. -/
theorem AppendixBStructuralData.exists_ofRFP (A : MPTensor α (Fin D)) [NeZero D]
    (hNT : Kraus.IsNormal A) (hRFP : IsTransferIdempotent A)
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1) :
    Nonempty (AppendixBStructuralData A) := by
  classical
  -- The structural theorem is stated on a numbered alphabet.
  let e := (Fintype.equivFin α).symm
  have hNT' := (isNormal_reindexPhysical_equiv e A).2 hNT
  have hRFP' : IsTransferIdempotent (Kraus.reindexPhysical e A) := by
    simpa only [IsTransferIdempotent, Kraus.transferMap_reindexPhysical_equiv] using hRFP
  have hLeft' : ∑ i, (Kraus.reindexPhysical e A i)ᴴ * Kraus.reindexPhysical e A i = 1 := by
    simpa only [Kraus.reindexPhysical] using
      (e.sum_comp fun i => (A i)ᴴ * A i).trans hLeft
  obtain ⟨X, Λ, U', hX_det, hΛ_pos, hU_pair', hA_eq'⟩ :=
    rfp_nt_structural_full_unit_pair _ hNT' hRFP' hLeft'
  let U : MPTensor α (Fin D) := Kraus.reindexPhysical e.symm U'
  have hU_pair : ∀ p q : Fin D × Fin D,
      ∑ i : α, star (U i p.1 p.2) * U i q.1 q.2 = if p = q then 1 else 0 := by
    intro p q
    rw [← hU_pair' p q, ← e.sum_comp]
    simp [U, Kraus.reindexPhysical]
  have hA_eq : ∀ i, A i = X * Matrix.diagonal (fun k => (Λ k : ℂ)) * U i * X⁻¹ := by
    intro i
    simpa [U, Kraus.reindexPhysical] using hA_eq' (e.symm i)
  exact ⟨
    { X := X
      Λ := Λ
      U := U
      hX_det := hX_det
      hΛ_pos := hΛ_pos
      hU_pair := hU_pair
      hA_eq := hA_eq }⟩

/-- Extract the Appendix B structural form from the proved structural theorem.

This is a noncomputable definition only because it chooses an element of the
nonempty type produced by `AppendixBStructuralData.exists_ofRFP`; it introduces
no new assumptions or trusted constants. -/
noncomputable def AppendixBStructuralData.ofRFP (A : MPTensor α (Fin D)) [NeZero D]
    (hNT : Kraus.IsNormal A) (hRFP : IsTransferIdempotent A)
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1) :
    AppendixBStructuralData A :=
  Classical.choice (AppendixBStructuralData.exists_ofRFP A hNT hRFP hLeft)

/-- The two-site amplitude read from a chosen Appendix B structural
form.

This amplitude is the two-site periodic coefficient of the chosen
decomposition \(X,\Lambda,U\). -/
noncomputable def AppendixBStructuralData.twoSiteAmplitude {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) : NSiteSpace α 2 :=
  let L : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.diagonal fun k => (hStruct.Λ k : ℂ)
  fun σ =>
    Matrix.trace
      ((hStruct.X * L * hStruct.U (σ 0) * hStruct.X⁻¹) *
        (hStruct.X * L * hStruct.U (σ 1) * hStruct.X⁻¹))

/-- The tensor \(\Lambda U^i\) associated to a chosen Appendix B structural form.

The structural equality says that `A` is a similarity transform of this tensor.
Separating it out makes the equality of periodic coefficients a consequence of
trace cyclicity applied to the basis-change matrices \(X\) and \(X^{-1}\). -/
noncomputable def AppendixBStructuralData.coreTensor {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) : MPTensor α (Fin D) :=
  fun i => Matrix.diagonal (fun k => (hStruct.Λ k : ℂ)) * hStruct.U i

omit [DecidableEq α] in
/-- The Appendix B core tensor is the residual tensor weighted by the diagonal factor. -/
@[simp] theorem AppendixBStructuralData.coreTensor_apply {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) (i : α) :
    hStruct.coreTensor i = Matrix.diagonal (fun k => (hStruct.Λ k : ℂ)) * hStruct.U i :=
  rfl

omit [DecidableEq α] in
/-- The Appendix B pair-index orthogonality for the core tensor \(\Lambda U^i\).

Source: arXiv:1606.00608, lines 543--555, especially the source unit
pair-index isometry equation.  Multiplication by \(\Lambda\) on the left
weights the two virtual left indices. -/
theorem AppendixBStructuralData.coreTensor_pair_orthogonality
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    (p q : Fin D × Fin D) :
    ∑ i : α, star (hStruct.coreTensor i p.1 p.2) *
        hStruct.coreTensor i q.1 q.2 =
      (hStruct.Λ p.1 : ℂ) * (hStruct.Λ q.1 : ℂ) *
        (if p = q then 1 else 0) := by
  classical
  calc
    ∑ i : α, star (hStruct.coreTensor i p.1 p.2) *
        hStruct.coreTensor i q.1 q.2 =
      (hStruct.Λ p.1 : ℂ) * (hStruct.Λ q.1 : ℂ) *
        (∑ i : α, star (hStruct.U i p.1 p.2) *
          hStruct.U i q.1 q.2) := by
        simp [AppendixBStructuralData.coreTensor, Matrix.diagonal_mul,
          Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ = (hStruct.Λ p.1 : ℂ) * (hStruct.Λ q.1 : ℂ) *
        (if p = q then 1 else 0) := by
        rw [hStruct.hU_pair p q]

/-! ### Coefficients of the source basic-vector expression -/

/-- The next virtual bond in the cyclic chain of length \(L\). -/
def cyclicVirtualSucc {L : ℕ} (hL : 0 < L) (t : Fin L) : Fin L :=
  letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
  t + 1

/-- The coefficient expression obtained from the source basic-vector formula.

For a chain of length \(L\), choose a virtual index \(\alpha_t\) at each site.
The factor at site \(t\) is
\[
  \Lambda_{\alpha_t}\,
  (U^{\sigma_t})_{\alpha_t,\alpha_{t+1}},
\]
where the successor is cyclic. This is the coefficient form of the source
description
\[
  |V^{(N)}(A_j)\rangle=U^{\otimes N}|\varphi_j\rangle^{\otimes N},
  \qquad
  |\varphi_j\rangle=\sum_m \lambda_m |m,m\rangle,
\]
with \(\varphi_j\) shared between \(b_n\) and \(a_{n+1}\). -/
noncomputable def AppendixBStructuralData.cyclicVirtualPairState
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    {L : ℕ} (hL : 0 < L) : NSiteSpace α L :=
  fun σ =>
    ∑ ω : Fin L → Fin D, ∏ t : Fin L,
      (hStruct.Λ (ω t) : ℂ) *
        hStruct.U (σ t) (ω t) (ω (cyclicVirtualSucc hL t))

omit [DecidableEq α] in
/-- The coefficient of the Appendix B core tensor is the coefficient form of
the source basic-vector expression.

This is the coefficient form of
\[
  |V^{(L)}(A_j)\rangle=U^{\otimes L}|\varphi_j\rangle^{\otimes L},
  \qquad
  |\varphi_j\rangle=\sum_m\lambda_m|m,m\rangle,
\]
with \(\varphi_j\) shared between \(b_t\) and \(a_{t+1}\). It does not assert
factorization over disjoint physical pairs. -/
theorem AppendixBStructuralData.mpv_coreTensor_eq_cyclicVirtualPairState
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    {L : ℕ} (hL : 0 < L) (σ : (Fin L → α)) :
    mpv hStruct.coreTensor σ = hStruct.cyclicVirtualPairState hL σ := by
  classical
  have : NeZero L := ⟨Nat.ne_of_gt hL⟩
  rw [mpv, coeff, trace_evalWord_eq_sum_cyclic]
  simp [AppendixBStructuralData.cyclicVirtualPairState,
    AppendixBStructuralData.coreTensor, cyclicVirtualSucc, Matrix.diagonal_mul]

omit [DecidableEq α] in
/-- The original tensor is gauge equivalent to its Appendix B core tensor. -/
theorem AppendixBStructuralData.gaugeEquiv_coreTensor {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) :
    GaugeEquiv hStruct.coreTensor A := by
  let Xg : GL (Fin D) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero hStruct.X hStruct.hX_det
  refine ⟨Xg, ?_⟩
  intro i
  simp [Xg, AppendixBStructuralData.coreTensor, hStruct.hA_eq i, Matrix.mul_assoc]

omit [DecidableEq α] in
/-- The Appendix B basis change leaves every local ground space unchanged. -/
theorem AppendixBStructuralData.groundSpace_eq_coreTensor {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) (L : ℕ) :
    groundSpace A L = groundSpace hStruct.coreTensor L := by
  classical
  exact (hStruct.gaugeEquiv_coreTensor.groundSpace_eq L).symm

omit [DecidableEq α] in
/-- The Appendix B basis change leaves the canonical parent interaction unchanged.

Source: arXiv:1606.00608, lines 543--555. -/
theorem AppendixBStructuralData.parentInteraction_eq_coreTensor {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) (L : ℕ) :
    parentInteraction A L = parentInteraction hStruct.coreTensor L := by
  classical
  simp [parentInteraction, hStruct.groundSpace_eq_coreTensor L]

/-- The two-site Appendix B basic-vector support for the core tensor.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
noncomputable def AppendixBStructuralData.twoSiteBasicSpace {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) : Submodule ℂ (NSiteSpace α 2) :=
  groundSpace hStruct.coreTensor 2

/-- The \(AX\) two-site coefficient-space representative associated with the
Appendix B core tensor.

This is the common two-site coefficient representative \(q_2(\Lambda U)\)
before it is placed on the \(AX\) face. It is not, by itself, a construction of
the source projector \(Q_{AX}\) as an operator on
\(\mathcal H_A\otimes\mathcal H_X\).

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
noncomputable def AppendixBStructuralData.appendixBQAXOnCoeffSpace {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2 :=
  parentInteraction hStruct.coreTensor 2

omit [DecidableEq α] in
/-- The Appendix B \(AX\) coefficient representative is the canonical two-site
parent interaction of the original tensor.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem AppendixBStructuralData.appendixBQAXOnCoeffSpace_eq_parentInteraction
    {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) :
    hStruct.appendixBQAXOnCoeffSpace = parentInteraction A 2 := by
  classical
  rw [AppendixBStructuralData.appendixBQAXOnCoeffSpace]
  exact (hStruct.parentInteraction_eq_coreTensor 2).symm

omit [DecidableEq α] in
/-- The Appendix B \(AX\) two-site coefficient representative is idempotent.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem AppendixBStructuralData.appendixBQAXOnCoeffSpace_idempotent {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) :
    hStruct.appendixBQAXOnCoeffSpace * hStruct.appendixBQAXOnCoeffSpace =
      hStruct.appendixBQAXOnCoeffSpace := by
  classical
  rw [hStruct.appendixBQAXOnCoeffSpace_eq_parentInteraction]
  exact parentInteraction_idempotent A 2

omit [DecidableEq α] in
/-- The Appendix B two-site coefficient representatives satisfy the algebraic
part of Definition D.2 once their \(AX\) and \(XB\) lifts commute.

The idempotency of the two representatives follows from their identification
with the canonical two-site parent interaction; the sole hypothesis is the
commutation of their lifted operators.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem AppendixBStructuralData.hasOverlappingTwoSiteCommutation_of_commute_lifts
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    (hcomm :
      leftPairLift hStruct.appendixBQAXOnCoeffSpace *
          rightPairLift hStruct.appendixBQAXOnCoeffSpace =
        rightPairLift hStruct.appendixBQAXOnCoeffSpace *
          leftPairLift hStruct.appendixBQAXOnCoeffSpace) :
    HasOverlappingTwoSiteCommutation hStruct.appendixBQAXOnCoeffSpace
      hStruct.appendixBQAXOnCoeffSpace := by
  classical
  exact ⟨hStruct.appendixBQAXOnCoeffSpace_idempotent,
    hStruct.appendixBQAXOnCoeffSpace_idempotent, hcomm⟩

omit [DecidableEq α] in
/-- A Definition D.2 projector pair gives the Appendix B overlapping condition
once the source projectors are transported to coefficient space and identified
with the coefficient-space representatives.

This statement is only a conditional change of representatives. The
unconditional Appendix B algebraic datum, including the kernel-intersection
equation, is proved separately in `TNLean.MPS.RFP.AppendixBChainCommutation`.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem
    AppendixBStructuralData.hasOverlappingTwoSiteCommutation_of_appendixD2_identified_projectors
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    {KAXB : Submodule ℂ (NSiteSpace α 3)}
    {QAX QXB : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2}
    (hD2 : HasAppendixD2ParentCommutingHamiltonian KAXB QAX QXB)
    (hAX : QAX = hStruct.appendixBQAXOnCoeffSpace)
    (hXB : QXB = hStruct.appendixBQAXOnCoeffSpace) :
    HasOverlappingTwoSiteCommutation hStruct.appendixBQAXOnCoeffSpace
      hStruct.appendixBQAXOnCoeffSpace := by
  classical
  simpa [hAX, hXB] using hD2.toHasOverlappingTwoSiteCommutation

/-- On a three-site window, the first translated length-two parent term is the
\(AX\) lift of the Appendix B \(AX\) coefficient representative.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem AppendixBStructuralData.term_two_three_zero_eq_appendixBQAXOnCoeffSpace_lift
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) =
      leftPairLift hStruct.appendixBQAXOnCoeffSpace := by
  rw [term_two_three_zero_eq_leftPairLift_parentInteraction,
    hStruct.appendixBQAXOnCoeffSpace_eq_parentInteraction]

/-- On a three-site window, the second translated length-two parent term is the
\(XB\) lift of the common Appendix B coefficient representative
\(\widehat Q_{AX}=\widehat Q_{XB}\).

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem AppendixBStructuralData.term_two_three_one_eq_appendixBQAXOnCoeffSpace_rightLift
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
      rightPairLift hStruct.appendixBQAXOnCoeffSpace := by
  rw [term_two_three_one_eq_rightPairLift_parentInteraction,
    hStruct.appendixBQAXOnCoeffSpace_eq_parentInteraction]

/-- The algebraic overlapping condition for the Appendix B two-site coefficient
representatives transports to commutation of the first two three-site parent
terms.

This identifies the first two translated parent interactions with the lifted
\(AX\) and \(XB\) actions of the coefficient representatives.  It does not
construct the source projectors or prove their lifted commutator from the
Appendix B basic-vector form.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem AppendixBStructuralData.term_two_three_zero_one_commute_of_overlapping
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    (h : HasOverlappingTwoSiteCommutation hStruct.appendixBQAXOnCoeffSpace
      hStruct.appendixBQAXOnCoeffSpace) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) *
        Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
      Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) *
          Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) := by
  rw [hStruct.term_two_three_zero_eq_appendixBQAXOnCoeffSpace_lift,
    hStruct.term_two_three_one_eq_appendixBQAXOnCoeffSpace_rightLift]
  exact h.commute_lifts

/-- If the lifted Appendix B \(AX\) and \(XB\) coefficient representatives
commute, then the first two translated length-two parent terms commute on the
three-site window.

This is the composed local consequence of the already isolated idempotency
statements and the supplied Definition D.2 lifted commutator.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem AppendixBStructuralData.term_two_three_zero_one_commute_of_commute_lifts
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    (hcomm :
      leftPairLift hStruct.appendixBQAXOnCoeffSpace *
          rightPairLift hStruct.appendixBQAXOnCoeffSpace =
        rightPairLift hStruct.appendixBQAXOnCoeffSpace *
          leftPairLift hStruct.appendixBQAXOnCoeffSpace) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) *
        Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
      Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) *
          Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) :=
  hStruct.term_two_three_zero_one_commute_of_overlapping
    (hStruct.hasOverlappingTwoSiteCommutation_of_commute_lifts hcomm)

/-- A supplied Definition D.2-shaped condition on the Appendix B \(AX\) and
\(XB\) coefficient representatives gives commutation of the first two translated
length-two parent terms on the three-site window.

This theorem only transports the supplied idempotency and lifted-commutator
clauses to the canonical parent interactions identified above; the
kernel-intersection clause is not used here. The unconditional local algebraic
and kernel-intersection coefficient-space analogues are proved separately in
`TNLean.MPS.RFP.AppendixBChainCommutation`; identification with the source
projectors remains a separate hypothesis.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem AppendixBStructuralData.term_two_three_zero_one_commute_of_appendixD2
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    {KAXB : Submodule ℂ (NSiteSpace α 3)}
    (hD2 : HasAppendixD2ParentCommutingHamiltonian
      KAXB hStruct.appendixBQAXOnCoeffSpace hStruct.appendixBQAXOnCoeffSpace) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) *
        Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
      Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) *
          Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) :=
  hStruct.term_two_three_zero_one_commute_of_overlapping hD2.toHasOverlappingTwoSiteCommutation

/-- A Definition D.2 projector pair gives commutation of the first two
translated length-two parent terms, once the source projectors are transported
to coefficient space and identified with the Appendix B representatives.

This is still conditional on the source-projector identification.  It does not
construct \(Q_{AX}\) and \(Q_{XB}\) from the Appendix B basic-vector form.

Source: arXiv:1606.00608, lines 543--578 and Definition D.2, lines
2205--2218. -/
theorem
    AppendixBStructuralData.term_two_three_zero_one_commute_of_appendixD2_identified_projectors
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    {KAXB : Submodule ℂ (NSiteSpace α 3)}
    {QAX QXB : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2}
    (hD2 : HasAppendixD2ParentCommutingHamiltonian KAXB QAX QXB)
    (hAX : QAX = hStruct.appendixBQAXOnCoeffSpace)
    (hXB : QXB = hStruct.appendixBQAXOnCoeffSpace) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) *
        Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
      Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) *
          Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) :=
  hStruct.term_two_three_zero_one_commute_of_overlapping
    (hStruct.hasOverlappingTwoSiteCommutation_of_appendixD2_identified_projectors
      hD2 hAX hXB)

omit [DecidableEq α] in
/-- The Appendix B basis change does not change any MPV coefficient. -/
theorem AppendixBStructuralData.mpv_eq_coreTensor {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) {N : ℕ} (σ : (Fin N → α)) :
    mpv A σ = mpv hStruct.coreTensor σ := by
  classical
  exact (GaugeEquiv.sameMPV hStruct.gaugeEquiv_coreTensor N σ).symm

omit [DecidableEq α] in
/-- The original tensor has the Appendix B cyclic basic-vector coefficient.

Source: arXiv:1606.00608, lines 543--555.

This combines the gauge-invariance of MPV coefficients with the coefficient
formula for the core tensor \(\Lambda U^i\).  The conclusion is the source
cyclic virtual-pair expression, not a factorization over disjoint physical pairs. -/
theorem AppendixBStructuralData.mpv_eq_cyclicVirtualPairState {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) {L : ℕ} (hL : 0 < L) (σ : (Fin L → α)) :
    mpv A σ = hStruct.cyclicVirtualPairState hL σ := by
  classical
  rw [hStruct.mpv_eq_coreTensor σ, hStruct.mpv_coreTensor_eq_cyclicVirtualPairState hL σ]

omit [DecidableEq α] in
/-- The structural two-site amplitude is exactly the two-site MPV coefficient. -/
theorem AppendixBStructuralData.twoSiteAmplitude_eq_mpv {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) (σ : (Fin 2 → α)) :
    hStruct.twoSiteAmplitude σ = mpv A σ := by
  simp [mpv, coeff, AppendixBStructuralData.twoSiteAmplitude, hStruct.hA_eq,
    Kraus.evalWord, List.ofFn_succ, List.ofFn_zero]

omit [DecidableEq α] in
/-- Equivalently, the structural two-site amplitude is the two-site coefficient of
\(\Lambda U^i\). -/
theorem AppendixBStructuralData.twoSiteAmplitude_eq_coreTensor_mpv {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) (σ : (Fin 2 → α)) :
    hStruct.twoSiteAmplitude σ = mpv hStruct.coreTensor σ := by
  classical
  rw [hStruct.twoSiteAmplitude_eq_mpv σ, hStruct.mpv_eq_coreTensor σ]

omit [DecidableEq α] in
/-- On two sites, the Appendix B cyclic basic-vector coefficient is the
structural two-site amplitude. -/
theorem AppendixBStructuralData.cyclicVirtualPairState_two_eq_twoSiteAmplitude
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) (σ : (Fin 2 → α)) :
    hStruct.cyclicVirtualPairState (by decide : 0 < 2) σ =
      hStruct.twoSiteAmplitude σ := by
  classical
  rw [← hStruct.mpv_coreTensor_eq_cyclicVirtualPairState (by decide : 0 < 2) σ,
    hStruct.twoSiteAmplitude_eq_coreTensor_mpv]

end MPSTensor
