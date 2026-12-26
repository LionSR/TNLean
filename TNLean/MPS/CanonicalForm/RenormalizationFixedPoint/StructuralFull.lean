/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.RenormalizationFixedPoint.Defs
public import Mathlib.Analysis.Real.Sqrt
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.StructuralForm
import QICLean.Channel.KrausMap.KrausFreedom
import QICLean.Kraus.MixedMap.GaugeConstruction
import QICLean.Kraus.Transfer
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Algebra.Unitary.MatrixIsometryEntries

/-!
# Full structural form for RFP tensors (Lemma B.1)

This file proves the full Appendix B structural decomposition for
renormalization fixed-point tensors (arXiv:1606.00608, Lemma B.1). The main
result is `rfp_nt_structural_full`, which shows that a normal tensor in
canonical form II and at a renormalization fixed point admits a decomposition
`A i = X * diagonal Λ * U i * X⁻¹`, where `Λ` has positive diagonal entries
and the family `U` is left-canonical with a scaled pair-index orthonormality.

The proof is self-contained and contains the full appendix argument in the main
`MPS/RFP` development.

## Proof strategy

The proof assembles the following ingredients:
* `rfp_nt_structural` — normal RFP ⟹ injective
* `rfp_nt_cfii_diagonal_fixedPoint` — after unitary conjugation, a diagonal
  positive-definite fixed point for the transfer map exists
* `transferMap_eq_fixedPointProj_of_isTransferIdempotent_injective` — for an injective
  left-canonical RFP tensor, the transfer map equals `fixedPointProj ρ`, i.e.
  `X ↦ (tr X / tr ρ) • ρ`
* an explicit Kraus family of weighted matrix units for `fixedPointProj ρ`,
  followed by `kraus_rectangular_freedom'` to extract the physical-index
  isometry family

**Local fix (square-root diagonal):** The source displayed equation `III_NT_RFP`
(arXiv:1606.00608, line 1278) writes $A^i = X\Lambda U^i X^{-1}$ without a square root
alongside the unit isometry condition on $U$ (lines 1281--1283). Against the reference
tensor $\widehat{A} = \sqrt{\Lambda}\cdot(\text{matrix unit})$ (line 1300), a unit $U$
forces the square-root dressing $\sqrt{\Lambda}$ in the decomposition; see
`docs/paper-gaps/cpsv16_rfp_isometry_scope.tex`. Applies to `IsIsometryCanonicalForm`,
`isIsometryCanonicalForm_of_rfp_nt`.
-/

@[expose] public section

open MPTensor

open scoped Matrix ComplexOrder BigOperators
open Matrix Finset

namespace MPSTensor

variable {d D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private lemma matrixUnits_map (X : Mat) :
    ∑ p : Fin D × Fin D,
      Matrix.single p.1 p.2 (1 : ℂ) * X * (Matrix.single p.1 p.2 (1 : ℂ))ᴴ =
      Matrix.trace X • (1 : Mat) := by
  simp only [Matrix.conjTranspose_single, star_one, Matrix.single_mul_mul_single, one_mul, mul_one,
    Fintype.sum_prod_type]
  rw [Matrix.smul_one_eq_diagonal, ← Matrix.sum_single_eq_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ (map_sum (Matrix.singleAddMonoidHom (α := ℂ) j j) _ _).symm

/-- An injective tensor has at least `D²` physical indices. -/
private lemma card_prod_le_card_of_isInjective {B : MPSTensor d D} (hB_inj : Kraus.IsInjective B) :
    Fintype.card (Fin D × Fin D) ≤ Fintype.card (Fin d) := by
  have h := finrank_range_le_card (R := ℂ) B
  rwa [Set.finrank, hB_inj, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one,
    ← Fintype.card_prod] at h

/-- **Isometry canonical form for a single normal-tensor block**
(arXiv:1606.00608, Lemma charact-NT-pure-RFP, lines 1271--1301, and the
single-block case j = j' of the structural characterization Theorem
charact-MPS, eqs. III_CFI_RFP and III_isometry).

A normal tensor \(A\) is in *isometry canonical form* when there are an
invertible \(X\), a positive diagonal weight \(\Lambda\) with
\(\sum_k \Lambda_k = 1\) (the source trace-normalization
\(\operatorname{tr}\Lambda = 1\)), and a residual tensor \(U\) satisfying the
unit pair-index isometry
\[
  \sum_i \overline{(U^i)_{\alpha,\beta}}\,(U^i)_{\alpha',\beta'}
  = \delta_{\alpha,\alpha'}\delta_{\beta,\beta'},
\]
such that
\[
  A^i = X \, \sqrt{\Lambda} \, U^i \, X^{-1}.
\]
The square root appears because the source reference tensor is
\(\widehat A^{(\alpha',\beta')}_{\alpha,\beta}
  = \delta_{\alpha,\alpha'}\delta_{\beta,\beta'}\sqrt{\Lambda_\alpha}\)
(arXiv:1606.00608, line 1300): the diagonal that dresses the unit isometry is
\(\sqrt\Lambda\), while the trace normalization \(\operatorname{tr}\Lambda = 1\)
is imposed on \(\Lambda\) itself, equivalently on the diagonal fixed point
\(\rho = \operatorname{diag}\Lambda\) of the transfer map.

This records the diagonal j = j' case of the source isometry condition. The
cross-block \(\delta_{j,j'}\) orthogonality between distinct normal-tensor blocks
is a separate condition, recorded in
`docs/paper-gaps/cpsv16_rfp_isometry_scope.tex`. -/
def IsIsometryCanonicalForm (A : MPSTensor d D) : Prop :=
  ∃ (X : Matrix (Fin D) (Fin D) ℂ) (Λ : Fin D → ℝ) (U : MPSTensor d D),
    X.det ≠ 0 ∧
    (∀ k, 0 < Λ k) ∧
    (∑ k : Fin D, Λ k = 1) ∧
    (∀ p q : Fin D × Fin D,
      ∑ i : Fin d, star (U i p.1 p.2) * U i q.1 q.2 =
        if p = q then 1 else 0) ∧
    (∀ i, A i = X * Matrix.diagonal (fun k => (Real.sqrt (Λ k) : ℂ)) * U i * X⁻¹)

/-- Isometry canonical form is invariant under a virtual gauge change.

The diagonal weight and residual physical isometry are unchanged; only the
outer invertible matrix is composed with the gauge. This is the final
similarity step in arXiv:1606.00608, Lemma `charact-NT-pure-RFP`, line 1301. -/
theorem _root_.MPTensor.GaugeEquiv.isIsometryCanonicalForm_iff {A B : MPSTensor d D}
    (hGauge : GaugeEquiv A B) :
    IsIsometryCanonicalForm A ↔ IsIsometryCanonicalForm B := by
  suffices ∀ {C E : MPSTensor d D}, GaugeEquiv C E →
      IsIsometryCanonicalForm C → IsIsometryCanonicalForm E by
    exact ⟨this hGauge, this hGauge.symm⟩
  intro C E hCE hC
  obtain ⟨X, Λ, U, hX_det, hΛ_pos, hΛ_sum, hU_pair, hC_eq⟩ := hC
  let Xg : GL (Fin D) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero X hX_det
  have hCore : GaugeEquiv
      (fun i => Matrix.diagonal (fun k => (Real.sqrt (Λ k) : ℂ)) * U i) C := by
    refine ⟨Xg, fun i => ?_⟩
    simpa only [Xg, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Matrix.GeneralLinearGroup.coe_inv, Matrix.mul_assoc] using hC_eq i
  obtain ⟨Y, hY⟩ := hCore.trans hCE
  refine ⟨Y, Λ, U, Matrix.GeneralLinearGroup.det_ne_zero Y,
    hΛ_pos, hΛ_sum, hU_pair, fun i => ?_⟩
  simpa only [Matrix.GeneralLinearGroup.coe_inv, Matrix.mul_assoc] using hY i

/-- **Trace-normalized isometry canonical form of Lemma B.1**
(arXiv:1606.00608, Lemma charact-NT-pure-RFP, lines 1271--1301).

A normal tensor in canonical form II that is a renormalization fixed point is in
isometry canonical form: it admits a decomposition
\(A^i = X\sqrt\Lambda\,U^i X^{-1}\) with \(\Lambda\) diagonal, positive,
trace-normalized (\(\sum_k \Lambda_k = 1\), the source condition
\(\operatorname{tr}\Lambda = 1\)), and \(U\) a unit pair-index isometry.

The diagonal weight is \(\Lambda_k = \rho_{k,k}/\operatorname{tr}\rho\), the
normalized diagonal fixed point of the transfer map; trace-normalization is then
the trace identity \(\sum_k \rho_{k,k} = \operatorname{tr}\rho\). The square-root
dressing \(\sqrt\Lambda\) matches the source reference tensor
\(\widehat A = \sqrt\Lambda\cdot(\text{matrix unit})\) (arXiv:1606.00608,
line 1300) and keeps \(U\) a genuine unit isometry.

After a unitary gauge the transfer map is
\(Y \mapsto (\operatorname{tr}Y/\operatorname{tr}\rho)\rho\) with \(\rho\) diagonal.
The matrix units multiplied by \(\sqrt\Lambda\) form a Kraus family of the same map, so
`kraus_rectangular_freedom'` expresses the gauged tensor through them with an isometry, whose
entries are those of \(U\). -/
theorem isIsometryCanonicalForm_of_rfp_nt (A : MPSTensor d D) [NeZero D]
    (hNT : Kraus.IsNormal A) (hRFP : IsTransferIdempotent A)
    (hLeft : ∑ i : Fin d, (A i)ᴴ * A i = 1) :
    IsIsometryCanonicalForm A := by
  classical
  obtain ⟨X, ρ, hρ, hρ_diag, hB_left, hB_fix⟩ := rfp_nt_cfii_diagonal_fixedPoint A hNT hRFP hLeft
  have hGauge : GaugeEquiv A fun i ↦ (X : Mat)ᴴ * A i * X :=
    ⟨⟨(X : Mat)ᴴ, X, Unitary.star_mul_self_of_mem X.property,
      Unitary.mul_star_self_of_mem X.property⟩, fun _ ↦ rfl⟩
  rw [hGauge.isIsometryCanonicalForm_iff]
  set B : MPSTensor d D := fun i ↦ (X : Mat)ᴴ * A i * X
  have hB_inj : Kraus.IsInjective B :=
    isInjective_of_gaugeEquiv (rfp_nt_structural A hNT hRFP) hGauge
  have htr : Matrix.trace ρ ≠ 0 := hρ.trace_pos.ne'
  have hΛ (k) : ∃ r : ℝ, 0 < r ∧ (r : ℂ) = ρ k k / Matrix.trace ρ :=
    RCLike.pos_iff_exists_ofReal.mp (div_pos hρ.diag_pos hρ.trace_pos)
  choose Λ hΛ_pos hΛ using hΛ
  let L : Mat := Matrix.diagonal fun k ↦ (Real.sqrt (Λ k) : ℂ)
  have hL : L * L = (Matrix.trace ρ)⁻¹ • ρ := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hij
    · rw [← hij, ← Complex.ofReal_mul, Real.mul_self_sqrt (hΛ_pos i).le, hΛ, div_eq_inv_mul]
    · rw [hρ_diag hij, mul_zero]
  -- `B` and the weighted matrix units `L * |a⟩⟨b|` are Kraus families of the same map.
  have hmap (Y : Mat) : ∑ i, B i * Y * (B i)ᴴ = ∑ p : Fin D × Fin D,
      L * Matrix.single p.1 p.2 1 * Y * (L * Matrix.single p.1 p.2 1)ᴴ := by
    have hproj := congrArg (· Y) (transferMap_eq_fixedPointProj_of_isTransferIdempotent_injective
      B hB_inj (hGauge.isTransferIdempotent_iff.mp hRFP) hB_left ρ hρ hB_fix)
    have hLH : Lᴴ = L := by simp [L, Matrix.diagonal_conjTranspose]
    calc ∑ i, B i * Y * (B i)ᴴ = (Matrix.trace Y / Matrix.trace ρ) • ρ :=
          Eq.trans (by simp) hproj
      _ = L * (∑ p : Fin D × Fin D, Matrix.single p.1 p.2 (1 : ℂ) * Y *
            (Matrix.single p.1 p.2 (1 : ℂ))ᴴ) * L := by
          rw [matrixUnits_map, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hL, smul_smul,
            div_eq_mul_inv]
      _ = _ := by simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, hLH,
            Matrix.mul_assoc]
  obtain ⟨V, hV, hBV⟩ := kraus_rectangular_freedom' B
    (fun p : Fin D × Fin D ↦ L * Matrix.single p.1 p.2 1) hmap
    (card_prod_le_card_of_isInjective hB_inj)
  refine ⟨1, Λ, fun i ↦ Matrix.of fun a b ↦ V i (a, b), by simp, hΛ_pos, ?_, fun p q ↦
    Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one V hV p q, fun i ↦ ?_⟩
  · have h : ∑ k, (Λ k : ℂ) = 1 := by
      simp_rw [hΛ, ← Finset.sum_div]
      exact div_self htr
    exact_mod_cast h
  · rw [inv_one, Matrix.one_mul, Matrix.mul_one]
    change B i = L * Matrix.of fun a b ↦ V i (a, b)
    rw [hBV i, Matrix.matrix_eq_sum_single (Matrix.of fun a b ↦ V i (a, b)), Matrix.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Matrix.mul_sum, ← Matrix.mul_smul]

/-- Full Appendix B extraction with the diagonal-weight square-sum identity.

This is the structural decomposition \(A^i = X\Lambda U^i X^{-1}\) of Lemma B.1
with one extra recorded fact: the diagonal weights satisfy
\(\sum_k \Lambda_k^2 = D\) in the matrix-unit normalization used here. That
identity comes from \(\Lambda_k^2 = D\,\rho_{k,k}/\operatorname{tr}\rho\)
together with the trace identity \(\sum_k \rho_{k,k} = \operatorname{tr}\rho\)
for the diagonal fixed point \(\rho\) (arXiv:1606.00608, Lemma charact-NT-pure-RFP,
lines 1271--1301).

It is the trace-normalized form `isIsometryCanonicalForm_of_rfp_nt` with the weights
multiplied, and the residual tensor divided, by \(\sqrt D\). -/
theorem rfp_nt_structural_full_sqSum (A : MPSTensor d D) [NeZero D]
    (hNT : Kraus.IsNormal A) (hRFP : IsTransferIdempotent A)
    (hLeft : ∑ i : Fin d, (A i)ᴴ * A i = 1) :
    ∃ (X : Matrix (Fin D) (Fin D) ℂ) (Λ : Fin D → ℝ)
      (U : MPSTensor d D),
      X.det ≠ 0 ∧
      (∀ k, 0 < Λ k) ∧
      (∑ i : Fin d, (U i)ᴴ * U i = 1) ∧
      (∀ p q : Fin D × Fin D,
        ∑ i : Fin d, star (U i p.1 p.2) * U i q.1 q.2 =
          if p = q then (D : ℂ)⁻¹ else 0) ∧
      (∑ k : Fin D, (Λ k) ^ 2 = (D : ℝ)) ∧
      (∀ i, A i = X * Matrix.diagonal (fun k => (Λ k : ℂ)) * U i * X⁻¹) := by
  obtain ⟨X, Λ, U, hX, hΛ_pos, hΛ_sum, hU, hA⟩ := isIsometryCanonicalForm_of_rfp_nt A hNT hRFP hLeft
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hs : (Real.sqrt D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'
  have hss : (Real.sqrt D : ℂ)⁻¹ * (Real.sqrt D : ℂ)⁻¹ = (D : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hD.le, Complex.ofReal_natCast]
  have hU' (p q : Fin D × Fin D) : ∑ i, star (((Real.sqrt D : ℂ)⁻¹ • U i) p.1 p.2) *
      ((Real.sqrt D : ℂ)⁻¹ • U i) q.1 q.2 = if p = q then (D : ℂ)⁻¹ else 0 := by
    rw [← mul_boole, ← hU p q, ← hss, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_mul_mul_comm]
  refine ⟨X, fun k ↦ Real.sqrt D * Real.sqrt (Λ k), fun i ↦ (Real.sqrt D : ℂ)⁻¹ • U i, hX,
    fun k ↦ mul_pos (Real.sqrt_pos.mpr hD) (Real.sqrt_pos.mpr (hΛ_pos k)), ?_, hU', ?_,
    fun i ↦ ?_⟩
  · ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    simp only [hU' (_, a) (_, b), Matrix.one_apply, Prod.mk.injEq, true_and]
    split_ifs <;> simp
  · simp_rw [mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt (hΛ_pos _).le, ← Finset.mul_sum, hΛ_sum,
      mul_one]
  · have h : Matrix.diagonal (fun k ↦ ((Real.sqrt D * Real.sqrt (Λ k) : ℝ) : ℂ)) =
        (Real.sqrt D : ℂ) • Matrix.diagonal fun k ↦ (Real.sqrt (Λ k) : ℂ) := by
      rw [← Matrix.diagonal_smul]
      simp [Pi.smul_def]
    simp only [hA i, h, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ hs]

/-- **Lemma B.1** (arXiv:1606.00608, Appendix B): a normal tensor in canonical
form II that is an RFP admits the decomposition \(A^i = X\Lambda U^i X^{-1}\)
with diagonal positive \(\Lambda\) and a residual tensor \(U\) satisfying the
left-canonical equation and the scaled pair-index orthonormality
\[
  \sum_i \overline{(U^i)_{\alpha,\beta}}\,(U^i)_{\alpha',\beta'}
  =
  D^{-1}\delta_{(\alpha,\beta),(\alpha',\beta')}.
\]

This is `rfp_nt_structural_full_sqSum` without the square sum of the weights. -/
theorem rfp_nt_structural_full (A : MPSTensor d D) [NeZero D]
    (hNT : Kraus.IsNormal A) (hRFP : IsTransferIdempotent A)
    (hLeft : ∑ i : Fin d, (A i)ᴴ * A i = 1) :
    ∃ (X : Matrix (Fin D) (Fin D) ℂ) (Λ : Fin D → ℝ)
      (U : MPSTensor d D),
      X.det ≠ 0 ∧
      (∀ k, 0 < Λ k) ∧
      (∑ i : Fin d, (U i)ᴴ * U i = 1) ∧
      (∀ p q : Fin D × Fin D,
        ∑ i : Fin d, star (U i p.1 p.2) * U i q.1 q.2 =
          if p = q then (D : ℂ)⁻¹ else 0) ∧
      (∀ i, A i = X * Matrix.diagonal (fun k => (Λ k : ℂ)) * U i * X⁻¹) := by
  obtain ⟨X, Λ, U, hX_det, hΛ_pos, hU_left, hU_pair, _, hA_eq⟩ :=
    rfp_nt_structural_full_sqSum A hNT hRFP hLeft
  exact ⟨X, Λ, U, hX_det, hΛ_pos, hU_left, hU_pair, hA_eq⟩

/-- **Unit pair-index form of Lemma B.1.**  This is the same structural
decomposition as the isometry theorem above
(Theorem~\ref{thm:rfp_nt_structural_full}), rewritten in the source convention
for the pair-index isometry equation
\[
  \sum_i \overline{(U^i)_{\alpha,\beta}}\,(U^i)_{\alpha',\beta'}
  =
  \delta_{\alpha,\alpha'}\delta_{\beta,\beta'}.
\]

The theorem is only a normalization comparison: the diagonal factor is rescaled by
\(D^{-1/2}\), and the residual tensor by \(D^{1/2}\).

**Scope restriction (source isometry):** Corollary III.cor3 and the joint
isometry equation in arXiv:1606.00608, lines 550--554, also include the source
trace condition \(\operatorname{tr}\Lambda=1\) and cross-block
\(\delta_{j,j'}\) orthogonality.  Those conclusions are not proved here; this
theorem only compares the scalar normalization for a single block.  This
restriction is recorded in `docs/paper-gaps/cpsv16_rfp_isometry_scope.tex`.
Elimination: prove a whole-family isometry form with trace-normalized diagonal
weights and orthogonality between distinct blocks. -/
theorem rfp_nt_structural_full_unit_pair (A : MPSTensor d D) [NeZero D]
    (hNT : Kraus.IsNormal A) (hRFP : IsTransferIdempotent A)
    (hLeft : ∑ i : Fin d, (A i)ᴴ * A i = 1) :
    ∃ (X : Matrix (Fin D) (Fin D) ℂ) (Λ : Fin D → ℝ)
      (U : MPSTensor d D),
      X.det ≠ 0 ∧
      (∀ k, 0 < Λ k) ∧
      (∀ p q : Fin D × Fin D,
        ∑ i : Fin d, star (U i p.1 p.2) * U i q.1 q.2 =
          if p = q then 1 else 0) ∧
      (∀ i, A i = X * Matrix.diagonal (fun k => (Λ k : ℂ)) * U i * X⁻¹) := by
  obtain ⟨X, Λ, U, hX_det, hΛ_pos, _, hU_pair, hA_eq⟩ :=
    isIsometryCanonicalForm_of_rfp_nt A hNT hRFP hLeft
  exact ⟨X, fun k => Real.sqrt (Λ k), U, hX_det,
    fun k => Real.sqrt_pos.2 (hΛ_pos k), hU_pair, hA_eq⟩

/-- **Reference-tensor transfer identity for a unit pair-index isometry family.**

If a family `U` satisfies the unit pair-index isometry condition
\[
  \sum_i \overline{(U^i)_{\alpha,\beta}}\,(U^i)_{\alpha',\beta'}
    = \delta_{\alpha,\alpha'}\delta_{\beta,\beta'},
\]
then the contracted sum $Z \mapsto \sum_i U^i\,Z\,(U^i)^\dagger$ sends every $Z$
to $(\operatorname{tr} Z)\,I$.

This is the transfer identity behind the reference tensor in the proof of
arXiv:1606.00608, Lemma charact-NT-pure-RFP (lines 1271--1301): the reference
tensor $\widehat A^{(\alpha',\beta')}_{\alpha,\beta}
  = \delta_{\alpha,\alpha'}\delta_{\beta,\beta'}\sqrt{\Lambda_\alpha}$ gives the
rank-one transfer map $|R)(L|$ with $(L| = \sum_\alpha (\alpha,\alpha|$, and the
unit isometry dressing $U$ preserves this contracted identity. -/
theorem unitPairIsometry_transfer (U : MPSTensor d D)
    (hU : ∀ p q : Fin D × Fin D,
      ∑ i : Fin d, star (U i p.1 p.2) * U i q.1 q.2 = if p = q then 1 else 0)
    (Z : Mat) :
    ∑ i : Fin d, U i * Z * (U i)ᴴ = Matrix.trace Z • (1 : Mat) := by
  ext x y
  have h (j k : Fin D) : ∑ i, U i x k * Z k j * star (U i y j) =
      if (y, j) = (x, k) then Z k j else 0 := by
    rw [← mul_boole, ← hU (y, j) (x, k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d))), h]
  simp [Prod.ext_iff, ite_and, Matrix.trace, Matrix.one_apply, eq_comm]

/-- **Backward direction of the structural characterization of pure-state
renormalization fixed points** (arXiv:1606.00608, Theorem charact-MPS,
line 543; single-block Lemma charact-NT-pure-RFP, lines 1271--1301).

A tensor in isometry canonical form is a renormalization fixed point: if
$A^i = X\sqrt\Lambda\,U^i X^{-1}$ with $\Lambda$ diagonal, positive,
trace-normalized, and $U$ a unit pair-index isometry, then `Kraus.mapLM A` is
idempotent, so `IsTransferIdempotent A` holds. The source calls this implication trivial
(line 1297).

The transfer map has the rank-one closed form $E_A(Y) = \varphi(Y)\,R$ with
$R = X\,\Lambda\,X^\dagger$ and
$\varphi(Y) = \operatorname{tr}(X^{-1} Y (X^{-1})^\dagger)$, so idempotence
reduces to $\varphi(R) = \operatorname{tr}\Lambda = 1$, the trace normalization.
This is a faithful formalization of the source implication: it carries no
hypothesis beyond `IsIsometryCanonicalForm`. -/
theorem isTransferIdempotent_of_isIsometryCanonicalForm (A : MPSTensor d D)
    (h : IsIsometryCanonicalForm A) : IsTransferIdempotent A := by
  classical
  obtain ⟨X, Λ, U, hX_det, hΛ_pos, hΛ_sum, hU_pair, hA_eq⟩ := h
  set Dr : Mat := Matrix.diagonal (fun k => (Real.sqrt (Λ k) : ℂ)) with hDr
  have hDr_herm : Drᴴ = Dr := by
    rw [hDr, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    exact Complex.conj_ofReal _
  have hDr_sq : Dr * Dr = Matrix.diagonal (fun k => (Λ k : ℂ)) := by
    rw [hDr, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hΛ_pos k))]
  have hXunit : IsUnit X.det := Ne.isUnit hX_det
  have hXinvX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hXunit
  set R : Mat := X * Matrix.diagonal (fun k => (Λ k : ℂ)) * Xᴴ with hR
  have hXDrDrX : (X * Dr) * (Dr * Xᴴ) = R := by
    rw [hR, Matrix.mul_assoc X Dr (Dr * Xᴴ), ← Matrix.mul_assoc Dr Dr Xᴴ,
      ← Matrix.mul_assoc X (Dr * Dr) Xᴴ, hDr_sq]
  have hclosed : ∀ Y : Mat, Kraus.mapLM A Y =
      Matrix.trace (X⁻¹ * Y * (X⁻¹)ᴴ) • R := by
    intro Y
    have hsumm : ∀ i, A i * Y * (A i)ᴴ
        = (X * Dr) * (U i * (X⁻¹ * Y * (X⁻¹)ᴴ) * (U i)ᴴ) * (Dr * Xᴴ) := by
      intro i
      rw [hA_eq i]
      simp only [Matrix.conjTranspose_mul, hDr_herm, Matrix.mul_assoc]
    rw [Kraus.transferMap_apply]
    simp_rw [hsumm]
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      unitPairIsometry_transfer U hU_pair (X⁻¹ * Y * (X⁻¹)ᴴ),
      Matrix.mul_smul, mul_one, Matrix.smul_mul, hXDrDrX]
  have hφR : Matrix.trace (X⁻¹ * R * (X⁻¹)ᴴ) = 1 := by
    rw [hR,
      show X⁻¹ * (X * Matrix.diagonal (fun k => (Λ k : ℂ)) * Xᴴ) * (X⁻¹)ᴴ
          = (X⁻¹ * X) * Matrix.diagonal (fun k => (Λ k : ℂ)) * (Xᴴ * (X⁻¹)ᴴ) from by
        simp only [Matrix.mul_assoc],
      hXinvX, Matrix.one_mul,
      show Xᴴ * (X⁻¹)ᴴ = (X⁻¹ * X)ᴴ from (Matrix.conjTranspose_mul X⁻¹ X).symm,
      hXinvX, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_diagonal,
      ← Complex.ofReal_sum, hΛ_sum, Complex.ofReal_one]
  change Kraus.mapLM A ∘ₗ Kraus.mapLM A = Kraus.mapLM A
  apply LinearMap.ext
  intro Y
  simp only [LinearMap.comp_apply]
  rw [hclosed Y, map_smul, hclosed R, hφR, one_smul]

end MPSTensor
