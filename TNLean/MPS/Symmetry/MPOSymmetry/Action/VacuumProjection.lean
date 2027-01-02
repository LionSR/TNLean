/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.CutDimension
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Identifying the invariant space of a closed line

Closing a simple line around a state gives an operator `O a`. The two orders of
passing the open line through the state give two maps `L a` and `R a`. Their
diagonal pairings multiply by the dimension and their mixed pairing closes the
line. The equality of the two open maps on a vector can therefore be tested on
a ring. The sum of squared discrepancies measures exactly the squared distance
to the invariant space, with a scale fixed by the fusion ring.

The fusion law alone gives an idempotent. The open pairings make it orthogonal.
Neither the dimension of the ambient space nor an injective tensor is required.
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ι → ι → ℕ} {e : ι}
  {dual : ι → ι} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {O : ι → End ℂ H}

/-- Average the closed lines with their Frobenius–Perron dimensions. -/
def fusionAverage (N : ι → ι → ι → ℕ) (O : ι → End ℂ H) : End ℂ H :=
  (fusionDimension N : ℂ)⁻¹ • ∑ a, (perronFrobeniusDim N a : ℂ) • O a

namespace IsFusionRing

private theorem dim_ne_zero (hN : IsFusionRing N e dual) : (fusionDimension N : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hN.fusionDimension_pos.ne'

/-- Every simple line acts by its dimension on the range of the average. -/
theorem mul_fusionAverage (hN : IsFusionRing N e dual)
    (ho : ∀ a b, O a * O b = ∑ c, (N a b c : ℂ) • O c) (a : ι) :
    O a * fusionAverage N O = (perronFrobeniusDim N a : ℂ) • fusionAverage N O := by
  let d (b) : ℂ := perronFrobeniusDim N b
  have he (c) : ∑ b, d b * (N a b c : ℂ) = d a * d c := by
    simpa [d] using congrArg Complex.ofReal (hN.sum_dim_mul a c)
  have hr : O a * ∑ b, d b • O b = d a • ∑ b, d b • O b := by
    rw [Finset.mul_sum, Finset.smul_sum]
    simp_rw [mul_smul_comm, ho, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.sum_smul, he]
  unfold fusionAverage
  rw [mul_smul_comm, hr, smul_comm]

/-- The average fixes exactly the simultaneous dimension eigenspace. -/
theorem fusionAverage_eq_self_iff (hN : IsFusionRing N e dual)
    (ho : ∀ a b, O a * O b = ∑ c, (N a b c : ℂ) • O c) (x : H) :
    fusionAverage N O x = x ↔ ∀ a, O a x = (perronFrobeniusDim N a : ℂ) • x := by
  constructor
  · intro hx a
    have h := LinearMap.congr_fun (hN.mul_fusionAverage ho a) x
    rwa [mul_apply_eq_comp, LinearMap.smul_apply, hx] at h
  · intro hx
    simp only [fusionAverage, LinearMap.smul_apply, LinearMap.sum_apply, hx, smul_smul]
    rw [← Finset.sum_smul, ← smul_assoc]
    have h : ∑ a, (perronFrobeniusDim N a : ℂ) * perronFrobeniusDim N a = fusionDimension N := by
      simp [fusionDimension, sq]
    rw [h, smul_eq_mul, inv_mul_cancel₀ hN.dim_ne_zero, one_smul]

theorem fusionAverage_idempotent (hN : IsFusionRing N e dual)
    (ho : ∀ a b, O a * O b = ∑ c, (N a b c : ℂ) • O c) :
    IsIdempotentElem (fusionAverage N O) := by
  apply LinearMap.ext
  intro x
  apply (hN.fusionAverage_eq_self_iff ho _).mpr
  exact fun a ↦ LinearMap.congr_fun (hN.mul_fusionAverage ho a) x

end IsFusionRing

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {L R : ι → H →ₗ[ℂ] K}

/-- Pairings of the two ways of passing an open line through a state.
A direct sum over labels can serve as the common target `K`. -/
structure IsOpenPairing (N : ι → ι → ι → ℕ) (O : ι → End ℂ H)
    (L R : ι → H →ₗ[ℂ] K) : Prop where
  /-- Closing the left construction with itself. -/
  left : ∀ a x y, ⟪L a x, L a y⟫_ℂ = (perronFrobeniusDim N a : ℂ) * ⟪x, y⟫_ℂ
  /-- Closing the right construction with itself. -/
  right : ∀ a x y, ⟪R a x, R a y⟫_ℂ = (perronFrobeniusDim N a : ℂ) * ⟪x, y⟫_ℂ
  /-- The mixed closure is the original periodic operator. -/
  mixed : ∀ a x y, ⟪R a x, L a y⟫_ℂ = ⟪x, O a y⟫_ℂ

namespace IsOpenPairing

private theorem difference (h : IsOpenPairing N O L R) (a : ι) (x : H) :
    ‖R a x - L a x‖ ^ 2 =
      2 * (perronFrobeniusDim N a * ‖x‖ ^ 2 - (⟪x, O a x⟫_ℂ).re) := by
  have hnorm (T : H →ₗ[ℂ] K) (ht : ⟪T x, T x⟫_ℂ =
      (perronFrobeniusDim N a : ℂ) * ⟪x, x⟫_ℂ) :
      ‖T x‖ ^ 2 = perronFrobeniusDim N a * ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ht]
    change ((perronFrobeniusDim N a : ℂ) * ⟪x, x⟫_ℂ).re = _
    rw [Complex.re_ofReal_mul, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  rw [norm_sub_sq (𝕜 := ℂ), hnorm _ (h.left a x x), hnorm _ (h.right a x x), h.mixed]
  change _ - 2 * (⟪x, O a x⟫_ℂ).re + _ = _
  ring

/-- Invariant vectors are exactly the vectors on which each open line
can be passed through in either order. -/
theorem invariant_iff (h : IsOpenPairing N O L R) (hN : IsFusionRing N e dual)
    (ho : ∀ a b, O a * O b = ∑ c, (N a b c : ℂ) • O c) (x : H) :
    fusionAverage N O x = x ↔ ∀ a, R a x = L a x := by
  rw [hN.fusionAverage_eq_self_iff ho]
  constructor
  · intro he a
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [h.difference, he a, inner_smul_right, Complex.re_ofReal_mul,
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change 2 * (_ - perronFrobeniusDim N a * (RCLike.re ⟪x, x⟫_ℂ)) = 0
    rw [sub_self, mul_zero]
  · intro he a
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [← h.mixed, ← he a, h.right, inner_smul_right]

private theorem inner_average (hN : IsFusionRing N e dual) (O : ι → End ℂ H) (x y : H) :
    ∑ a, (perronFrobeniusDim N a : ℂ) * ⟪x, O a y⟫_ℂ =
      (fusionDimension N : ℂ) * ⟪x, fusionAverage N O y⟫_ℂ := by
  simp only [fusionAverage, LinearMap.smul_apply, LinearMap.sum_apply,
    inner_smul_right, inner_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hN.dim_ne_zero, one_mul]

/-- Orthogonality holds on the given physical inner product. The fusion
relations alone would yield only an idempotent. -/
theorem inner_sub_average (h : IsOpenPairing N O L R) (hN : IsFusionRing N e dual)
    (ho : ∀ a b, O a * O b = ∑ c, (N a b c : ℂ) • O c)
    {x : H} (hx : fusionAverage N O x = x) (y : H) :
    ⟪x, y - fusionAverage N O y⟫_ℂ = 0 := by
  apply (mul_left_cancel₀ hN.dim_ne_zero)
  rw [inner_sub_right, mul_sub, ← inner_average hN, mul_zero]
  apply sub_eq_zero.mpr
  simp only [fusionDimension, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← h.mixed, (h.invariant_iff hN ho x).mp hx a, h.left, sq, mul_assoc]

/-- The weighted sum of open discrepancies is twice the global dimension
times the squared distance to the invariant space. -/
theorem distance_sq (h : IsOpenPairing N O L R) (hN : IsFusionRing N e dual)
    (ho : ∀ a b, O a * O b = ∑ c, (N a b c : ℂ) • O c) (x : H) :
    ∑ a, perronFrobeniusDim N a * ‖R a x - L a x‖ ^ 2 =
      2 * fusionDimension N * ‖x - fusionAverage N O x‖ ^ 2 := by
  let P := fusionAverage N O
  let y := x - P x
  have hid : P (P x) = P x := LinearMap.congr_fun (hN.fusionAverage_idempotent ho).eq x
  have hy : P y = 0 := by rw [show y = x - P x from rfl, map_sub, hid, sub_self]
  have hd (a) : R a x - L a x = R a y - L a y := by
    rw [show y = x - P x from rfl, map_sub, map_sub, (h.invariant_iff hN ho _).mp hid a]
    abel
  have hz := congrArg Complex.re (inner_average hN O y y)
  rw [show fusionAverage N O y = 0 from hy, inner_zero_right, mul_zero,
    Complex.zero_re, Complex.re_sum] at hz
  simp only [Complex.re_ofReal_mul] at hz
  calc
    _ = ∑ a, 2 * perronFrobeniusDim N a ^ 2 * ‖y‖ ^ 2 -
        ∑ a, 2 * (perronFrobeniusDim N a * (⟪y, O a y⟫_ℂ).re) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hd, h.difference]; ring
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hz, mul_zero, sub_zero]
      rfl

end IsOpenPairing

omit [DecidableEq ι] in
/-- On an actual finite ring, the product hypothesis for the average
is precisely the periodic fusion law. -/
theorem IsMPOFusionAlgebra.mul_periodic_end {d n : ℕ} {χ : ι → ℕ}
    {A : ∀ a, MPOTensor d (χ a)} (ha : IsMPOFusionAlgebra A N) (hn : 0 < n) (a b : ι) :
    Matrix.toEuclideanLin (mpo (A a) n) * Matrix.toEuclideanLin (mpo (A b) n) =
      ∑ c, (N a b c : ℂ) • Matrix.toEuclideanLin (mpo (A c) n) := by
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, End.mul_eq_comp, map_sum, map_smul]
    using congrArg Matrix.toEuclideanLin (ha a b n hn)

end MPOTensor
