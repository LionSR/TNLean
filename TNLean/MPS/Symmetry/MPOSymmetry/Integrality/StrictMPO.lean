/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.ExtremalEigenvalue
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.NormBound
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.StrictFusion

/-!
# Global dimension of a symmetry by matrix product operators

A fusion ring represented by the periodic operators of finitely many admissible tensors, closed
under adjoints, has an integral global dimension `∑_a d_a²`. The proof uses only the operators on
periodic chains: no hypothesis on defect Hilbert spaces, on injectivity after blocking, or on
associators is made.

## Main results

* `MPOTensor.IsFusionRing.sum_norm_sq_mpo_le`: the operator of the label `a` has squared entries of
  sum at most `d_a² d ^ L`.
* `MPOTensor.IsMPOFusionAlgebra.exists_nat_eq_sum_sq_perronFrobeniusDim`: the global dimension of
  a symmetry by matrix product operators is an integer.
-/

@[expose] public section

open MPTensor

open scoped Matrix Matrix.Norms.L2Operator

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}

/-- The squared entries of the symmetry operator of the label `a` on a chain of length `L` sum to at
most `d_a² d ^ L`. -/
theorem IsMPOFusionAlgebra.sum_norm_sq_mpo_le (hO : IsMPOFusionAlgebra O N)
    (hN : IsFusionRing N e dual) (hadj : ∀ a L, 0 < L → (mpo (O a) L)ᴴ = mpo (O (dual a)) L)
    (a : ι) {L : ℕ} (hL : 0 < L) :
    ∑ σ, ∑ τ, ‖mpo (O a) L σ τ‖ ^ 2 ≤ perronFrobeniusDim N a ^ 2 * (d : ℝ) ^ L := by
  have h := sum_norm_sq_apply_le (hN.le_perronFrobeniusDim_of_sq_le
    (t := fun a => ‖mpo (O a) L‖) (fun _ => norm_nonneg _) (fun a => ?_) a)
  · simpa using h
  · rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hadj a L hL, hO _ _ L hL]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
      rw [norm_smul, Complex.norm_natCast])

/-- **Integral global dimension of a matrix product operator symmetry.** Let finitely many
admissible tensors `O_a` satisfy `O_a O_b = ∑_c N_{ab}^c O_c` at every positive length for a fusion
ring `N`, with `O_e = 1`, `O_a† = O_{a*}`, and `O_a ≠ 1` for `a ≠ e`. Then the global dimension
`∑_a d_a²` is an integer. -/
theorem IsMPOFusionAlgebra.exists_nat_eq_sum_sq_perronFrobeniusDim [NeZero d]
    (hO : IsMPOFusionAlgebra O N) (hN : IsFusionRing N e dual) (hA : ∀ a, (O a).IsAdmissible)
    (hunit : ∀ L, 0 < L → mpo (O e) L = 1)
    (hadj : ∀ a L, 0 < L → (mpo (O a) L)ᴴ = mpo (O (dual a)) L)
    (hne : ∀ a, a ≠ e → ∃ L, 0 < L ∧ mpo (O a) L ≠ 1) :
    ∃ m : ℕ, ∑ a, perronFrobeniusDim N a ^ 2 = m := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  refine hN.exists_nat_eq_sum_sq_perronFrobeniusDim (q := d) (by exact_mod_cast NeZero.ne d)
    (H := fun L => Fin L → Fin d) (fun a => physicalTrace (O a)) (fun a L => mpo (O a) L)
    (fun L hL a b => hO a b L hL) (fun a L _ => trace_mpo_eq_trace_pow _ _) fun a => ?_
  rw [Rat.cast_natCast]
  split_ifs with ha
  · subst ha
    exact Matrix.rootMultiplicity_eq_one_of_forall_trace_pow_eq hd fun L hL => by
      rw [← trace_mpo_eq_trace_pow, hunit _ hL, Matrix.trace_one]; simp
  · rw [← Polynomial.count_roots, Multiset.count_eq_zero]
    intro hμ
    obtain ⟨ω, hω, h⟩ := exists_mpo_eq_smul_one_of_le_norm_eigenvalue (hA a)
      (fun L hL => hO.sum_norm_sq_mpo_le hN hadj a hL) hμ (by simp)
    obtain ⟨L, hL, hL1⟩ := hne a ha
    have hω1 : ω = 1 := mul_right_cancel₀ hd (hω.symm.trans (one_mul _).symm)
    exact hL1 (by rw [h L, hω1, one_pow, one_smul])

end MPOTensor
