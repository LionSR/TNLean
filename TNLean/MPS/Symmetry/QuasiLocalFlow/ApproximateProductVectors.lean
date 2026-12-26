/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import QICLean.Analysis.Exponential.HermitianUnitaryPath

/-!
# Uniqueness of the factors of an approximate product

Let `φ` be a vector whose correlations between two commuting algebras of operators are small, let
`L`, `L'` belong to the first algebra and `R`, `R'` to the second, and suppose that `L R φ` and
`L' R' φ` are close. Then `L' φ` is close to a multiple of `L φ`. This is the equality case of
the Cauchy--Schwarz inequality, with errors: small correlations make the inner products of the
vectors `L R φ` nearly multiplicative.

The statement is given first for six vectors, whose inner products are those of a product
approximately, and then for operators.

This is the finite-volume counterpart, with explicit errors, of the uniqueness up to a phase of
the unitaries implementing a symmetry on one half of a split state. The formulation with errors is
this library's own.

## Main results

* `norm_sub_inner_smul_sq_mul_le`: the bound for vectors.
* `norm_sub_smul_apply_sq_mul_le_of_clustering`: the bound for operators.
* `abs_norm_apply_apply_sq_sub_le_of_clustering`: the norm of the image of `φ` under a product.

## References

* Ogata, arXiv:1810.01045, the index of a split state with an on-site symmetry.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

variable {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℂ H₃]

/-- The squared distance of `x'` from its projection to the line of `x`, times `‖x‖ ^ 2`, is the
Gram determinant of `x` and `x'`. -/
theorem norm_sq_mul_norm_sub_inner_smul_sq (x x' : H₁) :
    ‖x‖ ^ 2 * ‖x' - (⟪x, x'⟫_ℂ / (‖x‖ : ℂ) ^ 2) • x‖ ^ 2 =
      ‖x‖ ^ 2 * ‖x'‖ ^ 2 - ‖⟪x, x'⟫_ℂ‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, norm_div, norm_pow, Complex.norm_real,
    norm_norm, ← inner_conj_symm x' x, div_mul_eq_mul_div, Complex.mul_conj']
  have : ((‖⟪x, x'⟫_ℂ‖ : ℂ) ^ 2 / (‖x‖ : ℂ) ^ 2) = ((‖⟪x, x'⟫_ℂ‖ ^ 2 / ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, RCLike.re_eq_complex_re, Complex.ofReal_re]
  field_simp
  ring

/-- The Gram determinant of two vectors is at most the squared norm of the first times the squared
distance. -/
theorem norm_sq_mul_norm_sq_sub_norm_inner_sq_le (z z' : H₁) :
    ‖z‖ ^ 2 * ‖z'‖ ^ 2 - ‖⟪z, z'⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖z - z'‖ ^ 2 := by
  have h : ‖z‖ ^ 2 * ‖z'‖ ^ 2 - ‖⟪z, z'⟫_ℂ‖ ^ 2 =
      ‖z‖ ^ 2 * ‖z' - z‖ ^ 2 - ‖⟪z, z' - z⟫_ℂ‖ ^ 2 := by
    have hre : ‖⟪z, z' - z⟫_ℂ‖ ^ 2 =
        ‖⟪z, z'⟫_ℂ‖ ^ 2 - 2 * (RCLike.re ⟪z, z'⟫_ℂ * ‖z‖ ^ 2) + ‖z‖ ^ 4 := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_sub]
      have h1 : ((‖z‖ : ℂ) ^ 2) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      simp only [Complex.coe_algebraMap, h1, Complex.conj_ofReal, Complex.re_mul_ofReal,
        Complex.normSq_ofReal, RCLike.re_eq_complex_re]
      ring
    rw [hre, @norm_sub_sq ℂ, ← inner_conj_symm z' z, RCLike.conj_re]
    ring
  rw [h, norm_sub_rev z z']
  linarith [sq_nonneg ‖⟪z, z' - z⟫_ℂ‖]

/-- **Uniqueness of the factors of an approximate product vector.** Suppose that the inner
products of `z`, `z'` agree up to `δ` with the products of those of `x`, `x'` and of `y`, `y'`, as
for `z = x ⊗ y` and `z' = x' ⊗ y'`. If `z` and `z'` differ by at most `δ`, then `x'` is close to
its projection to the line of `x`, unless one of `x`, `y`, `y'` is small. -/
theorem norm_sub_inner_smul_sq_mul_le {x x' : H₁} {y y' : H₂} {z z' : H₃} {M δ : ℝ}
    (hz : ‖z‖ ≤ M) (hz' : ‖z'‖ ≤ M)
    (h₁ : ‖⟪z, z⟫_ℂ - ⟪x, x⟫_ℂ * ⟪y, y⟫_ℂ‖ ≤ δ)
    (h₂ : ‖⟪z', z'⟫_ℂ - ⟪x', x'⟫_ℂ * ⟪y', y'⟫_ℂ‖ ≤ δ)
    (h₃ : ‖⟪z, z'⟫_ℂ - ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ‖ ≤ δ) (hzz' : ‖z - z'‖ ≤ δ) :
    ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖y'‖ ^ 2 * ‖x' - (⟪x, x'⟫_ℂ / (‖x‖ : ℂ) ^ 2) • x‖ ^ 2 ≤
      4 * M ^ 2 * δ + (M ^ 2 + 1) * δ ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h₁
  have key : ∀ {v : H₃} {w : H₁} {w' : H₂}, ‖⟪v, v⟫_ℂ - ⟪w, w⟫_ℂ * ⟪w', w'⟫_ℂ‖ ≤ δ →
      ‖w‖ ^ 2 * ‖w'‖ ^ 2 ≤ ‖v‖ ^ 2 + δ := fun {v w w'} h ↦ by
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h
    have h' : ‖((‖v‖ ^ 2 - ‖w‖ ^ 2 * ‖w'‖ ^ 2 : ℝ) : ℂ)‖ ≤ δ := by push_cast; exact h
    rw [Complex.norm_real, Real.norm_eq_abs] at h'
    linarith [neg_le_of_abs_le h']
  have e₁ := key h₁
  have e₂ := key h₂
  have e₃ : ‖⟪z, z'⟫_ℂ‖ ≤ ‖⟪x, x'⟫_ℂ‖ * ‖⟪y, y'⟫_ℂ‖ + δ := by
    rw [← norm_mul]
    linarith [norm_sub_norm_le ⟪z, z'⟫_ℂ (⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ)]
  have hgram := norm_sq_mul_norm_sq_sub_norm_inner_sq_le z z'
  have ht : ‖⟪z, z'⟫_ℂ‖ ≤ M ^ 2 := (norm_inner_le_norm z z').trans
    ((mul_le_mul hz hz' (norm_nonneg _) hM).trans_eq (sq M).symm)
  have hb : ‖⟪y, y'⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖y'‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hz2 : ‖z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hz2' : ‖z'‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz' 2
  have hd2 : ‖z‖ ^ 2 * ‖z - z'‖ ^ 2 ≤ M ^ 2 * δ ^ 2 :=
    mul_le_mul hz2 (pow_le_pow_left₀ (norm_nonneg _) hzz' 2) (by positivity) (by positivity)
  set a := ‖⟪x, x'⟫_ℂ‖
  set b := ‖⟪y, y'⟫_ℂ‖
  set t := ‖⟪z, z'⟫_ℂ‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have ht0 : 0 ≤ t := norm_nonneg _
  have hab : t ^ 2 ≤ (a * b) ^ 2 + 2 * M ^ 2 * δ := by
    rcases le_total t δ with h | h
    · nlinarith [sq_nonneg (a * b)]
    · nlinarith [mul_nonneg ha0 hb0]
  have hprod : (‖x‖ ^ 2 * ‖y‖ ^ 2) * (‖x'‖ ^ 2 * ‖y'‖ ^ 2) ≤
      (‖z‖ ^ 2 + δ) * (‖z'‖ ^ 2 + δ) :=
    mul_le_mul e₁ e₂ (by positivity) (by positivity)
  calc _ = ‖y‖ ^ 2 * ‖y'‖ ^ 2 *
        (‖x‖ ^ 2 * ‖x' - (⟪x, x'⟫_ℂ / (‖x‖ : ℂ) ^ 2) • x‖ ^ 2) := by ring
    _ = ‖y‖ ^ 2 * ‖y'‖ ^ 2 * (‖x‖ ^ 2 * ‖x'‖ ^ 2 - a ^ 2) := by
      rw [norm_sq_mul_norm_sub_inner_smul_sq]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg a)]

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For commuting operators the inner products of the vectors `X Y φ` are expectations of
products, so that clustering makes them nearly multiplicative. -/
theorem norm_inner_mul_apply_sub_le_of_clustering {φ : H} {S₁ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hcomm : ∀ P ∈ S₁, ∀ Q ∈ S₂, Commute P Q) {δ : ℝ}
    (hcl : ∀ P ∈ S₁, ∀ Q ∈ S₂,
      ‖⟪φ, (P * Q) φ⟫_ℂ - ⟪φ, P φ⟫_ℂ * ⟪φ, Q φ⟫_ℂ‖ ≤ δ * ‖P‖ * ‖Q‖) (hδ : 0 ≤ δ)
    {X X' Y Y' : H →L[ℂ] H} (hX : X ∈ S₁) (hX' : X' ∈ S₁) (hY : Y ∈ S₂) (hY' : Y' ∈ S₂) :
    ‖⟪X (Y φ), X' (Y' φ)⟫_ℂ - ⟪X φ, X' φ⟫_ℂ * ⟪Y φ, Y' φ⟫_ℂ‖ ≤
      δ * (‖X‖ * ‖X'‖) * (‖Y‖ * ‖Y'‖) := by
  have h := hcl (star X * X') (mul_mem (star_mem hX) hX') (star Y * Y')
    (mul_mem (star_mem hY) hY')
  have e : ∀ Z Z' : H →L[ℂ] H, ⟪φ, (star Z * Z') φ⟫_ℂ = ⟪Z φ, Z' φ⟫_ℂ := fun Z Z' ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right Z φ (Z' φ)
  have e' : star X * X' * (star Y * Y') = star (X * Y) * (X' * Y') := by
    have h1 := hcomm _ hX' _ (star_mem hY)
    have h2 := hcomm _ (star_mem hX) _ (star_mem hY)
    rw [star_mul, mul_assoc, ← mul_assoc X', h1.eq]
    simp only [← mul_assoc]
    rw [h2.eq]
  rw [e', e, e, e] at h
  refine h.trans ?_
  have n : ∀ Z Z' : H →L[ℂ] H, ‖star Z * Z'‖ ≤ ‖Z‖ * ‖Z'‖ := fun Z Z' ↦
    (norm_mul_le _ _).trans_eq
    (by rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map])
  exact mul_le_mul (mul_le_mul_of_nonneg_left (n X X') hδ) (n Y Y') (norm_nonneg _)
    (by positivity)

/-- Clustering makes the norm of `Q P φ` nearly the product of the norms of `P φ` and `Q φ`. -/
theorem abs_norm_apply_apply_sq_sub_le_of_clustering {φ : H} {S₁ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hcomm : ∀ P ∈ S₁, ∀ Q ∈ S₂, Commute P Q) {δ : ℝ}
    (hcl : ∀ P ∈ S₁, ∀ Q ∈ S₂,
      ‖⟪φ, (P * Q) φ⟫_ℂ - ⟪φ, P φ⟫_ℂ * ⟪φ, Q φ⟫_ℂ‖ ≤ δ * ‖P‖ * ‖Q‖) (hδ : 0 ≤ δ)
    {P Q : H →L[ℂ] H} (hP : P ∈ S₁) (hQ : Q ∈ S₂) {C : ℝ} (nP : ‖P‖ ≤ C) (nQ : ‖Q‖ ≤ C) :
    |‖Q (P φ)‖ ^ 2 - ‖P φ‖ ^ 2 * ‖Q φ‖ ^ 2| ≤ δ * C ^ 4 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans nP
  have key := norm_inner_mul_apply_sub_le_of_clustering hcomm hcl hδ hP hP hQ hQ
  have e : P (Q φ) = Q (P φ) := congrArg (· φ) (hcomm _ hP _ hQ).eq
  simp only [e, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at key
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  refine key.trans ?_
  calc _ ≤ δ * (C * C) * (C * C) := by gcongr
    _ = δ * C ^ 4 := by ring

/-- If `u φ` is close to `L R φ`, then `u T φ` is close to `R (u T u⁻¹) L φ`, when `R` commutes with
the operators in front of it. -/
theorem norm_apply_sub_apply_conj_le {u T L R : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (hR : Commute (u * T * star u * L) R) (φ : H) :
    ‖u (T φ) - R ((u * T * star u) (L φ))‖ ≤ ‖T‖ * ‖u φ - L (R φ)‖ := by
  have e1 : (u * T * star u) (u φ) = u (T φ) := by
    simpa using congrArg (fun S : H →L[ℂ] H ↦ u (T (S φ))) (Unitary.mem_iff.mp hu).1
  have e2 : (u * T * star u) (L (R φ)) = R ((u * T * star u) (L φ)) :=
    congrArg (fun S : H →L[ℂ] H ↦ S φ) hR.eq
  rw [← e1, ← e2, ← map_sub, ← CStarRing.norm_mem_unitary_mul T hu,
    ← CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu)]
  exact (u * T * star u).le_opNorm _

/-- **Uniqueness of edge operators.** Let the correlations of the unit vector `φ` between the
commuting algebras `S₁` and `S₂` be at most `δ`, let `L, L' ∈ S₁` and `R, R' ∈ S₂` have norm at
most `C`, and let `L R φ` and `L' R' φ` differ by at most `δ C ^ 4`, with `1 ≤ C`. Then `L' φ` is
close to a multiple of `L φ`, unless one of `L φ`, `R φ`, `R' φ` is small. -/
theorem norm_sub_smul_apply_sq_mul_le_of_clustering {φ : H} (hφ : ‖φ‖ = 1)
    {S₁ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hcomm : ∀ P ∈ S₁, ∀ Q ∈ S₂, Commute P Q) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcl : ∀ P ∈ S₁, ∀ Q ∈ S₂,
      ‖⟪φ, (P * Q) φ⟫_ℂ - ⟪φ, P φ⟫_ℂ * ⟪φ, Q φ⟫_ℂ‖ ≤ δ * ‖P‖ * ‖Q‖)
    {L L' R R' : H →L[ℂ] H} (hL : L ∈ S₁) (hL' : L' ∈ S₁) (hR : R ∈ S₂) (hR' : R' ∈ S₂)
    {C : ℝ} (nL : ‖L‖ ≤ C) (nL' : ‖L'‖ ≤ C) (nR : ‖R‖ ≤ C) (nR' : ‖R'‖ ≤ C)
    (hLR : ‖L (R φ) - L' (R' φ)‖ ≤ δ * C ^ 4) :
    ‖L φ‖ ^ 2 * ‖R φ‖ ^ 2 * ‖R' φ‖ ^ 2 *
        ‖L' φ - (⟪L φ, L' φ⟫_ℂ / (‖L φ‖ : ℂ) ^ 2) • L φ‖ ^ 2 ≤
      4 * C ^ 8 * δ + (C ^ 4 + 1) * C ^ 8 * δ ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans nL
  have app : ∀ {Z : H →L[ℂ] H} {v : H} {c : ℝ}, ‖Z‖ ≤ C → ‖v‖ ≤ c → ‖Z v‖ ≤ C * c :=
    fun {Z v c} hZ hv ↦ (Z.le_opNorm v).trans (mul_le_mul hZ hv (norm_nonneg _) hC)
  have b : ∀ {X X' Y Y' : H →L[ℂ] H}, X ∈ S₁ → X' ∈ S₁ → Y ∈ S₂ → Y' ∈ S₂ → ‖X‖ ≤ C →
      ‖X'‖ ≤ C → ‖Y‖ ≤ C → ‖Y'‖ ≤ C →
      ‖⟪X (Y φ), X' (Y' φ)⟫_ℂ - ⟪X φ, X' φ⟫_ℂ * ⟪Y φ, Y' φ⟫_ℂ‖ ≤ δ * C ^ 4 := by
    intro X X' Y Y' h1 h2 h3 h4 n1 n2 n3 n4
    refine (norm_inner_mul_apply_sub_le_of_clustering hcomm hcl hδ h1 h2 h3 h4).trans ?_
    calc δ * (‖X‖ * ‖X'‖) * (‖Y‖ * ‖Y'‖) ≤ δ * (C * C) * (C * C) := by gcongr
      _ = δ * C ^ 4 := by ring
  have hz : ‖L (R φ)‖ ≤ C ^ 2 := (app nL (app nR hφ.le)).trans_eq (by ring)
  have hz' : ‖L' (R' φ)‖ ≤ C ^ 2 := (app nL' (app nR' hφ.le)).trans_eq (by ring)
  refine (norm_sub_inner_smul_sq_mul_le hz hz' (b hL hL hR hR nL nL nR nR)
    (b hL' hL' hR' hR' nL' nL' nR' nR') (b hL hL' hR hR' nL nL' nR nR') hLR).trans_eq ?_
  ring

end Operators
