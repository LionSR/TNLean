/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Linear independence of almost orthonormal vectors

The statements concern inner product spaces only. They belong in QICLean and move there with its
next update.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix Product States: Theory
  and Applications*, arXiv:1708.00029, lines 512--519.
-/

public section

open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Vectors whose inner products `⟪v i, v j⟫`, `i ≠ j`, have modulus at most `ε` and whose squared
norms are at least `1 - ε` are linearly independent when there are fewer than `1 / ε` of them: their
Gram matrix is strictly diagonally dominant. -/
theorem linearIndependent_of_norm_inner_le {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {ε : ℝ} (hε : Fintype.card ι * ε < 1)
    {v : ι → V} (hoff : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_𝕜‖ ≤ ε)
    (hdiag : ∀ i, 1 - ε ≤ ‖⟪v i, v i⟫_𝕜‖) : LinearIndependent 𝕜 v := by
  classical
  refine (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := 𝕜) (v := v)).mp
    (det_ne_zero_of_sum_row_lt_diag fun i ↦ ?_)
  simp only [Matrix.gram_apply]
  calc ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_𝕜‖ ≤ ∑ _j ∈ Finset.univ.erase i, ε :=
        Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    _ = Fintype.card ι * ε - ε := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul,
          Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩)]
        push_cast; ring
    _ < 1 - ε := by linarith
    _ ≤ _ := hdiag i

/-- **Almost orthonormal vectors are linearly independent.** For every `g` there is one `ε > 0` that
serves for all families of `g` vectors in all real, or all complex, inner product spaces.

Source: arXiv:1708.00029, Lemma `Lem1`, lines 512--519. -/
theorem exists_pos_forall_linearIndependent_of_norm_inner_le (𝕜 : Type*) [RCLike 𝕜] (g : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (w : Fin g → V),
      (∀ i j, i ≠ j → ‖⟪w i, w j⟫_𝕜‖ ≤ ε) → (∀ i, 1 - ε ≤ ‖⟪w i, w i⟫_𝕜‖) →
        LinearIndependent 𝕜 w := by
  refine ⟨1 / (g + 1), by positivity, fun w ↦ linearIndependent_of_norm_inner_le ?_⟩
  rw [Fintype.card_fin, mul_one_div, div_lt_one (by positivity)]
  linarith
