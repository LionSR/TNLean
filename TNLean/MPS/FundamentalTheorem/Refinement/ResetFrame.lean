/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Real sign measurements for two-step resets

In any prescribed eigenbasis, a rectangular part of a Sylvester Hadamard
matrix gives a tight frame with real entries of modulus one. Every basis
state is flat for this measurement. So is a superposition of two basis
vectors with relative phase `±i`. Averaging the two signs cancels the
cross terms without changing the measurement probabilities.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix

namespace MPSTensor.Reset

variable {D N : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Vec" => Fin D → ℂ

private theorem exists_sign_matrix (k : ℕ) :
    ∃ H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ, H.IsHadamard := by
  have h₂ : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHadamard := by
    constructor
    · intro i j
      rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
      fin_cases i <;> fin_cases j <;> simp
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨1, ?_⟩
    constructor
    · intro i j
      simp [Matrix.one_apply, Subsingleton.elim i j]
    all_goals simp
  | succ k ih =>
    obtain ⟨H, h⟩ := ih
    let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    exact ⟨_, (h.kronecker h₂).reindex e e⟩

private theorem exists_frame_matrix (hD : 2 ≤ D) :
    ∃ (n : ℕ) (B : Matrix (Fin D) (Fin n) ℂ), 0 < n ∧ n ≤ 2 * D - 2 ∧
      B * Bᴴ = (n : ℂ) • 1 ∧ ∀ i j, B i j = 1 ∨ B i j = -1 := by
  let k := (D - 1).log2 + 1
  have hle : D ≤ 2 ^ k := by
    unfold k
    have := Nat.lt_log2_self (n := D - 1)
    omega
  have hhi : 2 ^ k ≤ 2 * D - 2 := by
    unfold k
    rw [pow_succ]
    have := Nat.log2_self_le (by omega : D - 1 ≠ 0)
    omega
  obtain ⟨H, hH⟩ := exists_sign_matrix k
  let f : Fin D ↪ Fin (2 ^ k) := Fin.castLEEmb hle
  refine ⟨2 ^ k, Matrix.of fun i j ↦ (H (f i) j : ℂ), by omega, hhi, ?_, ?_⟩
  · ext i j
    have he := congrArg Complex.ofReal (congrFun₂ hH.mul_conjTranspose (f i) (f j))
    simpa [Matrix.mul_apply, Complex.ofReal_sum, Matrix.one_apply, apply_ite Complex.ofReal]
      using he
  · intro i j
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem (f i) j) with h | h
    · left; simp [h]
    · right; simp [h]

/-- A real sign frame in the given eigenbasis. The sum of the rank-one effects is
the number of outcomes times the identity. -/
theorem exists_sign_frame (hD : 2 ≤ D) {U : Mat} (hU : Uᴴ * U = 1) :
    ∃ (n : ℕ) (f : Fin n → Vec), 0 < n ∧ n ≤ 2 * D - 2 ∧
      (∑ b, vecMulVec (f b) (star (f b))) = (n : ℂ) • 1 ∧
      ∀ i b, star (f b) ⬝ᵥ U.col i = 1 ∨ star (f b) ⬝ᵥ U.col i = -1 := by
  obtain ⟨n, B, hn, hu, he, hb⟩ := exists_frame_matrix hD
  let A := U * B
  refine ⟨n, A.col, hn, hu, ?_, fun i b ↦ ?_⟩
  · have h : A * Aᴴ = (n : ℂ) • 1 := by
      rw [show A = U * B from rfl, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc B, he, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        mul_eq_one_comm.mp hU]
    apply Eq.trans _ h
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.col_apply, vecMulVec_apply]
  · have h : Aᴴ * U = Bᴴ := by
      rw [show A = U * B from rfl, conjTranspose_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    have hi : star (A.col b) ⬝ᵥ U.col i = star (B i b) := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.col_apply,
        Pi.star_apply] using congrFun₂ h b i
    rw [hi]
    rcases hb i b with h | h <;> simp [h]

/-- The value of a rank-one measurement on a pure state. -/
theorem frame_value (f u : Vec) :
    (vecMulVec f (star f) * vecMulVec u (star u)).trace =
      (star f ⬝ᵥ u) * star (star f ⬝ᵥ u) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, Matrix.trace_smul, trace_vecMulVec]
  simp only [smul_eq_mul, dotProduct, star_sum, star_mul, Pi.star_apply, star_star,
    mul_comm]

private theorem imaginary_superposition {u v f : Vec} {a b : ℝ}
    (ha : a * a + b * b = 1)
    (hu : star f ⬝ᵥ u = 1 ∨ star f ⬝ᵥ u = -1)
    (hv : star f ⬝ᵥ v = 1 ∨ star f ⬝ᵥ v = -1) :
    let w := (a : ℂ) • u + ((b : ℂ) * Complex.I) • v
    (vecMulVec f (star f) * vecMulVec w (star w)).trace = 1 := by
  have he : (a : ℂ) * a + b * b = 1 := by exact_mod_cast ha
  dsimp only
  rw [frame_value, dotProduct_add, dotProduct_smul, dotProduct_smul]
  rcases hu with h | h <;> rcases hv with g | g <;>
    simp only [h, g, smul_eq_mul, Complex.star_def, map_mul, map_neg, map_one,
      map_add, Complex.conj_ofReal, Complex.conj_I] <;>
    linear_combination he - (b : ℂ)^2 * Complex.I_sq

/-- The two signs prepare the prescribed mixture. Both return the same
measurement values as the original two basis states. -/
theorem exists_flat_pair {u v : Vec} {f : Fin N → Vec}
    (hu : ∀ i, star (f i) ⬝ᵥ u = 1 ∨ star (f i) ⬝ᵥ u = -1)
    (hv : ∀ i, star (f i) ⬝ᵥ v = 1 ∨ star (f i) ⬝ᵥ v = -1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    ∃ w z : Vec, (∀ i, (vecMulVec (f i) (star (f i)) * vecMulVec w (star w)).trace = 1) ∧
      (∀ i, (vecMulVec (f i) (star (f i)) * vecMulVec z (star z)).trace = 1) ∧
      vecMulVec w (star w) + vecMulVec z (star z) =
        (2 - x) • vecMulVec u (star u) + x • vecMulVec v (star v) := by
  let a := Real.sqrt ((2 - x) / 2)
  let b := Real.sqrt (x / 2)
  have h₁ : a * a = (2 - x) / 2 := Real.mul_self_sqrt (by linarith)
  have h₂ : b * b = x / 2 := Real.mul_self_sqrt (by linarith)
  refine ⟨_, _, fun i ↦ imaginary_superposition (a := a) (b := b)
    (by linarith) (hu i) (hv i), fun i ↦ imaginary_superposition (a := a) (b := -b)
    (by linarith) (hu i) (hv i), ?_⟩
  have ha : (a : ℂ) * a = (2 - x) / 2 := by exact_mod_cast h₁
  have hb : (b : ℂ) * b = x / 2 := by exact_mod_cast h₂
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.ofReal_neg, Complex.real_smul,
    Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_sub, Complex.ofReal_ofNat]
  linear_combination 2 * u i * starRingEnd ℂ (u j) * ha +
    2 * v i * starRingEnd ℂ (v j) * hb - 2 * (b : ℂ)^2 * v i * starRingEnd ℂ (v j) * Complex.I_sq

end MPSTensor.Reset
