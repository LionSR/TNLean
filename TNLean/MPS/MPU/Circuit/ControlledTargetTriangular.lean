/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# The triangular factor of an approximate unitary

If the positive-diagonal triangular factor has a Gram matrix close to
identity, the factor itself is close to identity. The proof bounds a row
using the errors in earlier rows and then passes to the operator norm.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

/-- An upper triangular matrix with diagonal bounded below by one half is
close to the identity if its Gram matrix is close to the identity, with a
bound depending only on the size and an upper bound on its norm.
Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem norm_upperTriangular_sub_one_le {q : ℕ} (R : Matrix (Fin q) (Fin q) ℂ)
    (diag : Fin q → ℝ) (hdiag : ∀ i, R i i = (diag i : ℂ))
    (hpos : ∀ i, (1 : ℝ) / 2 ≤ diag i) (hupper : ∀ i j, j < i → R i j = 0)
    (hR : ‖R‖ ≤ 2) {γ : ℝ} (hγ : 0 ≤ γ) (hGram : ‖Rᴴ * R - 1‖ ≤ γ) :
    ‖R - 1‖ ≤ (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * γ := by
  let C := (2 : ℝ) + 4 * (q : ℝ)
  have hC : 1 ≤ C := by
    have := Nat.cast_nonneg (α := ℝ) q
    dsimp [C]
    linarith
  have hentries (m : ℕ) (i j : Fin q) (hi : i.val = m) : ‖(R - 1) i j‖ ≤ C ^ (m + 1) * γ := by
    induction m using Nat.strongRecOn generalizing i j with
    | ind m ih =>
      let S := (Finset.univ : Finset (Fin q)).filter (· < i)
      let E := (Rᴴ * R - 1) i j
      have hE : ‖E‖ ≤ γ := (norm_apply_le_l2_opNorm (Rᴴ * R - 1) i j).trans hGram
      have hG : E =
          (∑ l ∈ S, star (R l i) * R l j) +
            ((diag i : ℂ) * R i j - (1 : Matrix (Fin q) (Fin q) ℂ) i j) := by
        dsimp [E]
        rw [Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have hrest : (∑ l ∈ (Finset.univ : Finset (Fin q)).erase i, Rᴴ i l * R l j) =
            ∑ l ∈ S, Rᴴ i l * R l j := by
          symm
          apply Finset.sum_subset
          · intro l hl
            have hli : l < i := (Finset.mem_filter.mp hl).2
            exact Finset.mem_erase.mpr ⟨ne_of_lt hli, Finset.mem_univ _⟩
          · intro l hl hnot
            have hli : ¬ l < i := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hil : i < l := lt_of_le_of_ne (le_of_not_gt hli)
              (Ne.symm (Finset.mem_erase.mp hl).1)
            simp [Matrix.conjTranspose_apply, hupper l i hil]
        rw [hrest, Matrix.conjTranspose_apply, hdiag]
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal, add_sub_assoc]
      have hsum : ‖∑ l ∈ S, star (R l i) * R l j‖ ≤ (2 * q : ℝ) * (C ^ m * γ) := by
        have hx : ∀ l ∈ S, ‖star (R l i) * R l j‖ ≤ 2 * (C ^ m * γ) := by
          intro l hl
          have hli : l < i := (Finset.mem_filter.mp hl).2
          have hlt : l.val < m := hi ▸ hli
          have hprev : ‖R l i‖ ≤ C ^ (l.val + 1) * γ := by
            simpa [Matrix.sub_apply, Matrix.one_apply, ne_of_lt hli] using
              ih l.val hlt l i rfl
          have hbound := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hC (Nat.succ_le_of_lt hlt)) hγ
          have hother := (norm_apply_le_l2_opNorm R l j).trans hR
          rw [norm_mul, norm_star]
          calc
            _ ≤ (C ^ m * γ) * 2 :=
              mul_le_mul (hprev.trans hbound) hother (norm_nonneg _) (by positivity)
            _ = _ := by ring
        calc
          _ ≤ ∑ l ∈ S, ‖star (R l i) * R l j‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ S, 2 * (C ^ m * γ) := Finset.sum_le_sum hx
          _ = (S.card : ℝ) * (2 * (C ^ m * γ)) := by simp [nsmul_eq_mul]
          _ ≤ (q : ℝ) * (2 * (C ^ m * γ)) := by
            have hcard : S.card ≤ q := by simpa using Finset.card_le_univ S
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
      have hscaled :
          ‖(diag i : ℂ) * R i j - (1 : Matrix (Fin q) (Fin q) ℂ) i j‖ ≤
            γ + (2 * q : ℝ) * (C ^ m * γ) := by
        have he : (diag i : ℂ) * R i j - (1 : Matrix (Fin q) (Fin q) ℂ) i j =
            E - ∑ l ∈ S, star (R l i) * R l j := by rw [hG]; abel
        rw [he]
        exact (norm_sub_le _ _).trans (add_le_add hE hsum)
      have hd : (1 : ℝ) / 2 ≤ diag i + if i = j then 1 else 0 := by
        have hi0 := hpos i
        split_ifs <;> linarith
      have hfac : ((diag i + if i = j then 1 else 0 : ℝ) : ℂ) * (R - 1) i j =
          (diag i : ℂ) * R i j - (1 : Matrix (Fin q) (Fin q) ℂ) i j := by
        by_cases hij : i = j
        · subst j
          simp [Matrix.sub_apply, hdiag]
          ring
        · simp [Matrix.sub_apply, hij]
      have hlow :
          (1 / 2 : ℝ) * ‖(R - 1) i j‖ ≤
            ‖((diag i + if i = j then 1 else 0 : ℝ) : ℂ) * (R - 1) i j‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      have hprevγ : γ ≤ C ^ m * γ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hC : 1 ≤ C ^ m) hγ
      rw [hfac] at hlow
      have hfinal := hlow.trans hscaled
      rw [pow_succ]
      have hbounded : (1 / 2 : ℝ) * ‖(R - 1) i j‖ ≤ (1 / 2 : ℝ) * (C ^ m * C * γ) := by
        calc
          _ ≤ γ + (2 * q : ℝ) * (C ^ m * γ) := hfinal
          _ ≤ C ^ m * γ + (2 * q : ℝ) * (C ^ m * γ) := add_le_add hprevγ le_rfl
          _ = _ := by dsimp [C]; ring
      nlinarith only [hbounded]
  let entryNorm := @norm (Matrix (Fin q) (Fin q) ℂ) Matrix.normedAddCommGroup.toNorm
  have hbound : entryNorm (R - 1) ≤ C ^ q * γ := by
    apply (Matrix.norm_le_iff (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) hγ)).2
    intro i j
    exact (hentries i.val i j rfl).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.succ_le_of_lt i.isLt)) hγ)
  have hcard : Real.sqrt (Fintype.card (Fin q) * Fintype.card (Fin q)) = q := by
    simp [Fintype.card_fin, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg q)]
  calc
    ‖R - 1‖ ≤ Real.sqrt (Fintype.card (Fin q) * Fintype.card (Fin q)) *
        entryNorm (R - 1) := l2_opNorm_le_sqrt_card_mul_norm _
    _ ≤ (q : ℝ) * (C ^ q * γ) := by
      rw [hcard]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by dsimp [C]; ring

end MPUCircuit
