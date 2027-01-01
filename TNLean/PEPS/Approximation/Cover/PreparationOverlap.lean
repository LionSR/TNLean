/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.SideRecovery
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Squaring the recovery overlap

An interpolated matrix element controls the overlap of the normalized
target with the output state. For a product input on disjoint regions,
the imaginary powers cancel separately.
-/

@[expose] public section

open ManyBody ManyBody.GlobalMarkov Matrix Complex
open scoped InnerProductSpace ComplexOrder

namespace TNLean.PEPS.TorusCover

theorem overlap_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    {Ω : EuclideanSpace ℂ α} (hΩ : ‖Ω‖ = 1) (M : Matrix α α ℂ) :
    ‖⟪Ω, toEuclideanLin M Ω⟫_ℂ‖ ^ 2 ≤ (⟪Ω, toEuclideanLin (M * Mᴴ) Ω⟫_ℂ).re := by
  rw [toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_left,
    ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, ofReal_re]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa [hΩ] using norm_inner_le_norm (toEuclideanLin Mᴴ Ω) Ω

private theorem pow_mul_adjoint {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosDef) {z : ℂ} (hz : z.re = 1) :
    posDefPow M (z * (1 / 2)) * (posDefPow M (z * (1 / 2)))ᴴ = M := by
  have he : z * (1 / 2) + star (z * (1 / 2)) = 1 := by
    apply Complex.ext <;> simp [hz]
    norm_num
  rw [posDefPow_conjTranspose, ← posDefPow_add, he, posDefPow_one hM]

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Ω : EuclideanSpace ℂ (Config X)} {A B C D S T : Finset V}

theorem product_input (h : Disjoint A C)
    {a : Matrix (RegionConfig X A) (RegionConfig X A) ℂ}
    {c : Matrix (RegionConfig X C) (RegionConfig X C) ℂ}
    (ha : a.PosDef) (hc : c.PosDef) {z : ℂ} (hz : z.re = 1) :
    let M := posDefPow (place A a) (z * (1 / 2)) * posDefPow (place C c) (z * (1 / 2))
    M * Mᴴ = place A a * place C c := by
  dsimp only
  rw [← place_posDefPow A ha.isHermitian, ← place_posDefPow C hc.isHermitian,
    conjTranspose_mul, ← place_conjTranspose, ← place_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (place C _), ← place_mul, pow_mul_adjoint hc hz]
  rw [(commute_of_mem_supportedOperators_of_disjoint
    (place_mem_supportedOperators c) (place_mem_supportedOperators _) h.symm).eq,
    ← Matrix.mul_assoc, ← place_mul, pow_mul_adjoint ha hz]

end TNLean.PEPS.TorusCover
