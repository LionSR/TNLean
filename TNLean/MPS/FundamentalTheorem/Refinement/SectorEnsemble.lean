/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.SectorCoordinates
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Channel.Twirl.WeylTwirl

/-!
# Pure states with a common noisy diagonal

On a noisy register of dimension \(m\) with probabilities \(w_a\), the vectors
with entries \(\sqrt{w_a}\,\zeta^{ba}\) for \(0\le b<m\) have the same measurement
probabilities. Their uniform mixture is the prescribed diagonal density
matrix. Tensoring each vector with the identity carries an arbitrary
noiseless quantum state. This ensemble gives exact loss of memory in two
steps at linear Kraus cost.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace MPSTensor.SectorTransport

/-- A Fourier phase array has orthogonal rows and entries of modulus one. -/
theorem exists_phases {n : ℕ} (hn : 0 < n) :
    ∃ c : Fin n → Fin n → ℂ, (∀ a b, c a b * star (c a b) = 1) ∧
      ∀ a a', ∑ b, c a b * star (c a' b) = if a = a' then (n : ℂ) else 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ))
    have hζ : IsPrimitiveRoot ζ (n + 1) := Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)
    refine ⟨fun a b ↦ ζ ^ (b.val * a.val), fun a b ↦ ?_, fun a a' ↦ ?_⟩
    · rw [Complex.star_def, map_pow, starRingEnd_eq_inv_of_isPrimitiveRoot hζ, inv_pow]
      exact mul_inv_cancel₀ (pow_ne_zero _ (hζ.ne_zero (Nat.succ_ne_zero _)))
    · exact sum_rootOfUnity_pow_eq hζ a a'

/-- The columns of the Fourier matrix, scaled entrywise by square roots of the
probabilities, form a uniform ensemble with the given noisy diagonal. -/
theorem exists_amplitudes {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ a, 0 < w a) :
    ∃ f : Fin n → Fin n → ℂ, (∀ a b, f a b * star (f a b) = (w a : ℂ)) ∧
      ∀ a a', (n : ℂ)⁻¹ * ∑ b, f a b * star (f a' b) = if a = a' then (w a : ℂ) else 0 := by
  obtain ⟨c, hc, ho⟩ := exists_phases hn
  let v (a) := (Real.sqrt (w a) : ℂ)
  have hv (a) : v a * star (v a) = (w a : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw a).le]
  refine ⟨fun a b ↦ v a * c a b, ?_, ?_⟩
  · intro a b
    rw [star_mul', mul_mul_mul_comm, hv, hc, mul_one]
  · intro a a'
    simp only [star_mul', mul_mul_mul_comm (v a) _ (star (v a')) _, ← Finset.mul_sum, ho]
    split_ifs with h
    · subst a'
      rw [hv, mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), mul_one]
    · simp

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} {m d : κ → ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}

/-- The prepared states agree on their noisy diagonals, and their uniform
mixture reinstates the whole noisy density matrix. -/
theorem exists_equal_diagonal_ensemble (hW : W.IsIsometry) (i : κ) (hm : 0 < m i)
    {w : Fin (m i) → ℝ} (hw : ∀ a, 0 < w a) :
    ∃ V : Fin (m i) → Matrix (Fin D) (Fin (d i)) ℂ,
      (∀ b, sectorProj W * V b = V b) ∧
      (∀ b X a, read W (V b * X * (V b)ᴴ) i a = (w a : ℂ) • X) ∧
      (∀ b X j, j ≠ i → ∀ a, read W (V b * X * (V b)ᴴ) j a = 0) ∧
      ∀ X : Matrix (Fin (d i)) (Fin (d i)) ℂ,
        (m i : ℂ)⁻¹ • ∑ b, V b * X * (V b)ᴴ =
          ∑ a, slice W i a * ((w a : ℂ) • X) * (slice W i a)ᴴ := by
  obtain ⟨f, hf, ho⟩ := exists_amplitudes hm hw
  let V (b) := ∑ a, f a b • slice W i a
  have hr (b) (X : Matrix (Fin (d i)) (Fin (d i)) ℂ) (j a) :
      read W (V b * X * (V b)ᴴ) j a =
        ((slice W j a)ᴴ * V b) * X * ((slice W j a)ᴴ * V b)ᴴ := by
    simp only [read, Matrix.mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨V, fun b ↦ ?_, fun b X a ↦ ?_, fun b X j hj a ↦ ?_, fun X ↦ ?_⟩
  · simp only [V, Matrix.mul_sum, Matrix.mul_smul, sectorProj_mul_slice hW]
  · have he : (slice W i a)ᴴ * V b = f a b • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      have h : (slice W i a)ᴴ * slice W i a = 1 := slice_isIsometry hW _ _
      simp only [V, Matrix.mul_sum, Matrix.mul_smul]
      rw [sum_eq_single a]
      · rw [h]
      · intro a' _ ha'
        rw [slice_orthogonal_of_ne hW (Ne.symm ha'), smul_zero]
      · simp
    rw [hr, he]
    simp only [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, mul_comm (star (f a b)), hf]
  · have he : (slice W j a)ᴴ * V b = 0 := by
      simp only [V, Matrix.mul_sum, Matrix.mul_smul, slice_orthogonal hW hj, smul_zero,
        sum_const_zero]
    rw [hr, he, Matrix.zero_mul, Matrix.zero_mul]
  · simp only [V, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [sum_comm, Finset.smul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.smul_sum (r := star (f a _)), smul_smul,
      mul_comm (star (f a _))]
    rw [sum_comm, Finset.smul_sum, sum_eq_single a]
    · rw [← Finset.sum_smul, smul_smul, ho, ite_eq_left rfl]
    · intro a' _ ha'
      rw [← Finset.sum_smul, smul_smul, ho, ite_eq_right ha', zero_smul]
    · simp

end MPSTensor.SectorTransport
