/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.AreaLaw.MixedProjector.WeightedRealignment

/-!
# Unsmoothed product domination from the one-third moment

View the vectorized square root of a bipartite state as a matrix `R`.
If the squared Schmidt coefficients are `λᵢ`, put `wᵢ = λᵢ^(1/3)`.
Redistributing these weights among the two tensor factors and the
Cauchy–Schwarz inequality gives product domination by `(∑ wᵢ)^3`.
The construction below works directly with matrices, without adjoining
or tracing out any extra system.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- A product witness for max-information, using the optimized convention
of Arad, Firanko and Jain, arXiv:2310.19028v2, Definition 2.3. -/
def ProductBound (ρ : Matrix (α × β) (α × β) ℂ) (C : ℝ) : Prop :=
  ∃ (A : Matrix α α ℂ) (B : Matrix β β ℂ), A.PosSemidef ∧ A.trace = 1 ∧
    B.PosSemidef ∧ B.trace = 1 ∧ ρ ≤ C • (A ⊗ₖ B)

private theorem matrix_variance (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : 0 < ∑ i, w i) (T : ι → Matrix α α ℂ) :
    let R := ∑ i, w i • T i
    R * Rᴴ ≤ (∑ i, w i) • ∑ i, w i • (T i * (T i)ᴴ) := by
  classical
  intro R
  let z := ∑ i, w i
  let M := z⁻¹ • R
  have h1 : z • M = R := smul_inv_smul₀ hz.ne' R
  have h2 : ∑ i, w i • (T i * Mᴴ) = R * Mᴴ := by
    unfold R
    rw [Matrix.sum_mul]
    simp only [Matrix.smul_mul]
  have h3 : ∑ i, w i • (M * (T i)ᴴ) = M * Rᴴ := by
    unfold R
    rw [conjTranspose_sum, Matrix.mul_sum]
    simp only [conjTranspose_smul, star_trivial, Matrix.mul_smul]
  have h4 : ∑ i, w i • (M * Mᴴ) = R * Mᴴ := by
    rw [← Finset.sum_smul, ← Matrix.smul_mul, h1]
  have h : 0 ≤ ∑ i, w i • ((T i - M) * (T i - M)ᴴ) :=
    sum_nonneg fun i _ ↦ ((posSemidef_self_mul_conjTranspose _).smul (hw i)).nonneg
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
    sum_sub_distrib, h2, h3, h4, sub_self, sub_zero] at h
  have h' := smul_le_smul_of_nonneg_left (sub_nonneg.mp h) hz.le
  rwa [← Matrix.smul_mul, h1] at h'

omit [Fintype α] [Fintype β] in
private theorem diagonal_sum (A : ι → Matrix α α ℂ) (B : ι → Matrix β β ℂ)
    (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef) :
    ∑ i, A i ⊗ₖ B i ≤ (∑ i, A i) ⊗ₖ (∑ i, B i) := by
  have he : (∑ i, A i) ⊗ₖ (∑ i, B i) = ∑ i, ∑ j, A i ⊗ₖ B j := by
    ext x y
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact sum_comm
  rw [he]
  refine sum_le_sum fun i _ ↦ single_le_sum (f := fun j ↦ A i ⊗ₖ B j) ?_ (mem_univ i)
  exact fun j _ ↦ ((ha i).kronecker (hb j)).nonneg

private theorem weighted_product_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : 0 < ∑ i, w i) (U : ι → Matrix α α ℂ) (V : ι → Matrix β β ℂ)
    (hu : ∀ i, (U i * (U i)ᴴ).trace = (w i : ℂ))
    (hv : ∀ i, (V i * (V i)ᴴ).trace = 1) :
    let R := ∑ i, w i • (U i ⊗ₖ V i)
    ProductBound (R * Rᴴ) ((∑ i, w i) ^ 3) := by
  classical
  intro R
  let z := ∑ i, w i
  let A := fun i ↦ U i * (U i)ᴴ
  let B := fun i ↦ w i • (V i * (V i)ᴴ)
  have ha (i : ι) : (A i).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hb (i : ι) : (B i).PosSemidef :=
    (posSemidef_self_mul_conjTranspose _).smul (hw i)
  have ha' : (∑ i, A i).PosSemidef :=
    nonneg_iff_posSemidef.mp (sum_nonneg fun i _ ↦ (ha i).nonneg)
  have hb' : (∑ i, B i).PosSemidef :=
    nonneg_iff_posSemidef.mp (sum_nonneg fun i _ ↦ (hb i).nonneg)
  have za : (∑ i, A i).trace = (z : ℂ) := by simp [A, z, Matrix.trace_sum, hu]
  have zb : (∑ i, B i).trace = (z : ℂ) := by
    simp [B, z, Matrix.trace_sum, trace_smul, hv, Complex.real_smul]
  refine ⟨z⁻¹ • ∑ i, A i, z⁻¹ • ∑ i, B i, ha'.smul (inv_nonneg.mpr hz.le), ?_,
    hb'.smul (inv_nonneg.mpr hz.le), ?_, ?_⟩
  · rw [trace_smul, za, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
    exact_mod_cast hz.ne'
  · rw [trace_smul, zb, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
    exact_mod_cast hz.ne'
  · rw [smul_kronecker, kronecker_smul, smul_smul, smul_smul]
    have he : z ^ 3 * z⁻¹ * z⁻¹ = z := by
      have hz' : 0 < z := hz
      field_simp
    rw [he]
    refine (matrix_variance w hw hz (fun i ↦ U i ⊗ₖ V i)).trans ?_
    refine smul_le_smul_of_nonneg_left (le_trans (le_of_eq ?_) (diagonal_sum A B ha hb)) hz.le
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [A, B, conjTranspose_kronecker, ← mul_kronecker_mul, kronecker_smul]

variable [DecidableEq β]

private theorem split_root (R : Matrix (α × β) (α × β) ℂ)
    {H : Matrix (β × β) (β × β) ℂ} (hH : H.PosSemidef)
    (he : H = (realign R)ᵀ * (realign R)ᵀᴴ) :
    ∃ (X : β × β → Matrix α α ℂ) (V : β × β → Matrix β β ℂ),
      R = ∑ i, X i ⊗ₖ V i ∧
      (∀ i, (X i * (X i)ᴴ).trace = (hH.isHermitian.eigenvalues i : ℂ)) ∧
      ∀ i, (V i * (V i)ᴴ).trace = 1 := by
  let U : Matrix (β × β) (β × β) ℂ := hH.isHermitian.eigenvectorUnitary
  let T := Uᴴ * (realign R)ᵀ
  let X : β × β → Matrix α α ℂ := fun i ↦ Matrix.of fun a b ↦ T i (a, b)
  let V : β × β → Matrix β β ℂ := fun i ↦ Matrix.of fun a b ↦ U (a, b) i
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have hU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hT : U * T = (realign R)ᵀ := by unfold T; rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hD : T * Tᴴ = diagonal (RCLike.ofReal ∘ hH.isHermitian.eigenvalues) := by
    rw [← hH.isHermitian.conjStarAlgAut_star_eigenvectorUnitary,
      Unitary.conjStarAlgAut_star_apply]
    change T * Tᴴ = Uᴴ * H * U
    rw [he]
    unfold T
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  refine ⟨X, V, ?_, ?_, ?_⟩
  · ext x y
    have h := congrFun₂ hT (x.2, y.2) (x.1, y.1)
    simpa only [Matrix.mul_apply, transpose_apply, realign, Matrix.sum_apply,
      kroneckerMap_apply, X, V, Matrix.of_apply, Prod.mk.eta, mul_comm] using h.symm
  · intro i
    have h := congrFun₂ hD i i
    simpa only [Matrix.trace, diag_apply, X, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
      diagonal_apply_eq, Function.comp_apply, Fintype.sum_prod_type,
      RCLike.ofReal_eq_complex_ofReal] using h
  · intro i
    have h := congrFun₂ hU' i i
    simpa only [Matrix.trace, diag_apply, V, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
      one_apply_eq, Fintype.sum_prod_type, mul_comm] using h

private theorem split_weight (X : Matrix α α ℂ) {w : ℝ}
    (hx : (X * Xᴴ).trace = ((w ^ 3 : ℝ) : ℂ)) :
    w • (w⁻¹ • X) = X ∧ ((w⁻¹ • X) * (w⁻¹ • X)ᴴ).trace = (w : ℂ) := by
  classical
  by_cases hw : w = 0
  · have hX : X = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by
      rw [trace_mul_comm, hx, hw]
      norm_num)
    simp [hw, hX]
  refine ⟨smul_inv_smul₀ hw _, ?_⟩
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    trace_smul, hx, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  have hc : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  field_simp

/-- Product domination without smoothing. The eigenvalues of `H` are the
squared Schmidt coefficients of the vectorized factor `R`. -/
theorem productBound_of_moment {R : Matrix (α × β) (α × β) ℂ}
    {H : Matrix (β × β) (β × β) ℂ} (hH : H.PosSemidef)
    (ht : H.trace = 1) (he : H = (realign R)ᵀ * (realign R)ᵀᴴ) {C : ℝ}
    (hm : ∑ i, hH.isHermitian.eigenvalues i ^ (1 / 3 : ℝ) ≤ C) :
    ProductBound (R * Rᴴ) (C ^ 3) := by
  classical
  let w := fun i ↦ hH.isHermitian.eigenvalues i ^ (1 / 3 : ℝ)
  have hw (i) : 0 ≤ w i := Real.rpow_nonneg (hH.eigenvalues_nonneg i) _
  have hc (i) : w i ^ 3 = hH.isHermitian.eigenvalues i := by
    unfold w
    rw [← Real.rpow_mul_natCast (hH.eigenvalues_nonneg i)]
    norm_num
  have hz : 0 < ∑ i, w i := by
    by_contra! h
    have hw0 := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ ↦ hw i)).mp
      (le_antisymm h (sum_nonneg fun i _ ↦ hw i))
    have hzero (i) : hH.isHermitian.eigenvalues i = 0 := by
      rw [← hc, hw0 i (mem_univ _)]
      norm_num
    rw [hH.isHermitian.trace_eq_sum_eigenvalues] at ht
    simp [hzero] at ht
  obtain ⟨X, V, hx, hX, hV⟩ := split_root R hH he
  let U := fun i ↦ (w i)⁻¹ • X i
  have hU (i) : w i • U i = X i ∧ (U i * (U i)ᴴ).trace = (w i : ℂ) :=
    split_weight (X i) (by rw [hc, hX])
  have hR : R = ∑ i, w i • (U i ⊗ₖ V i) := by
    rw [hx]
    exact sum_congr rfl fun i _ ↦ by rw [← smul_kronecker, (hU i).1]
  rw [hR]
  obtain ⟨A, B, ha, hta, hb, htb, hab⟩ :=
    weighted_product_bound w hw hz U V (fun i ↦ (hU i).2) hV
  exact ⟨A, B, ha, hta, hb, htb, hab.trans (smul_le_smul_of_nonneg_right
    (pow_le_pow_left₀ hz.le hm _) (ha.kronecker hb).nonneg)⟩

/-- For a flat state the factor can be taken to be `√c • P`. -/
theorem productBound_projector {P ρ : Matrix (α × β) (α × β) ℂ}
    (hP : IsStarProjection P) {c : ℝ} (hc : 0 ≤ c) (he : ρ = c • P)
    (hH : (doubledRight ρ P).PosSemidef) (ht : (doubledRight ρ P).trace = 1)
    {C : ℝ} (hm : ∑ i, hH.isHermitian.eigenvalues i ^ (1 / 3 : ℝ) ≤ C) :
    ProductBound ρ (C ^ 3) := by
  classical
  let R := √c • P
  have hR : R * Rᴴ = ρ := by
    unfold R
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hc, hP.isSelfAdjoint.isHermitian.eq, hP.isIdempotentElem.eq, he]
  have hD : doubledRight ρ P = (realign R)ᵀ * (realign R)ᵀᴴ := by
    rw [he, doubledRight]
    change (c • (realign P)ᵀ) * (realign P)ᵀᴴ =
      (√c • (realign P)ᵀ) * (√c • (realign P)ᵀ)ᴴ
    rw [conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hc]
  exact hR ▸ productBound_of_moment hH ht hD hm

/-- The product witness lifts along independent local isometries.
In particular the reference states may vanish off the marginal supports. -/
theorem ProductBound.isometry {α' β' : Type*} [Fintype α'] [Fintype β']
    [DecidableEq α] {ρ : Matrix (α × β) (α × β) ℂ} {C : ℝ}
    (h : ProductBound ρ C) {A : Matrix α' α ℂ} {B : Matrix β' β ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ProductBound ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) C := by
  classical
  obtain ⟨X, Y, hx, htx, hy, hty, hxy⟩ := h
  refine ⟨A * X * Aᴴ, B * Y * Bᴴ, hx.mul_mul_conjTranspose_same A, ?_,
    hy.mul_mul_conjTranspose_same B, ?_, ?_⟩
  · rw [trace_mul_cycle, hA, Matrix.one_mul, htx]
  · rw [trace_mul_cycle, hB, Matrix.one_mul, hty]
  have hh := ((nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr hxy)).mul_mul_conjTranspose_same (A ⊗ₖ B)).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← mul_kronecker_mul, conjTranspose_kronecker, ← mul_kronecker_mul] at hh
  rw [conjTranspose_kronecker]
  exact sub_nonneg.mp hh

end TNLean.MPS.AreaLaw.MixedProjector
