/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.EntropyDecomposition
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Entanglement of superpositions of states with different charges

Let the vectors `ψ a` of a bipartite system carry charges `a` that can be measured on either side:
there are projections `P a` on the first and `Q a` on the second factor, orthogonal for different
`a`, that leave `ψ a` invariant. The entanglement entropy of a superposition is then the mean of the
entropies of the `ψ a` plus the entropy of the distribution of the charge. Hence among the ground
states of a topological phase the ones with a definite charge have minimal entanglement.

A vector `ψ` is given by its matrix `M` of coefficients, and its reduced density matrix on the first
factor is `M * Mᴴ`.

**Scope restriction (measurable sectors):** that the topological sector of a ground state on the
torus can be measured on either side of the cut is a hypothesis here, in the form of the projections
`P a` and `Q a`. The source states the consequence without this step. Documented in
`docs/paper-gaps/cpgsv21_minimally_entangled_states.tex`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 1597 (Section III.B)](https://arxiv.org/abs/2011.12127)
-/

public section

open Matrix
open scoped ComplexOrder

namespace TNLean

variable {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
  {M : κ → Matrix m n ℂ} {P : κ → Matrix m m ℂ} {Q : κ → Matrix n n ℂ}
  [DecidableEq m]

/-- **Entropy of a superposition of charges.** The entropy of the reduced density matrix of
`∑ c a • ψ a` is `∑ p a * S (ψ a) + H (p)` with `p a = ‖c a‖ ^ 2`.
Source: arXiv:2011.12127, line 1597. -/
theorem vonNeumannEntropy_superposition_eq (hM : ∀ a, (M a * (M a)ᴴ).trace = 1)
    (hP : ∀ a, (P a).IsHermitian) (hQ : ∀ a, (Q a).IsHermitian)
    (hPP : ∀ a b, a ≠ b → P a * P b = 0) (hQQ : ∀ a b, a ≠ b → Q a * Q b = 0)
    (hPM : ∀ a, P a * M a = M a) (hMQ : ∀ a, M a * Q a = M a) (c : κ → ℂ) :
    vonNeumannEntropy ((∑ a, c a • M a) * (∑ a, c a • M a)ᴴ)
        (posSemidef_self_mul_conjTranspose _).isHermitian =
      ∑ a, ‖c a‖ ^ 2 * vonNeumannEntropy (M a * (M a)ᴴ)
          (posSemidef_self_mul_conjTranspose _).isHermitian +
        ∑ a, Real.negMulLog (‖c a‖ ^ 2) := by
  obtain rfl : ‹DecidableEq m› = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  classical
  have hcross (a b) (hab : a ≠ b) : M a * (M b)ᴴ = 0 := by
    rw [← hMQ a, ← hMQ b, conjTranspose_mul, (hQ b).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (Q a),
      hQQ a b hab, Matrix.zero_mul, Matrix.mul_zero]
  have hsum : (∑ a, c a • M a) * (∑ a, c a • M a)ᴴ =
      ∑ a, ((‖c a‖ ^ 2 : ℝ) : ℂ) • (M a * (M a)ᴴ) := by
    rw [conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single a]
    · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro b _ hb
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hcross a b hb.symm, smul_zero,
        smul_zero]
    · simp
  have hherm (a) : (((‖c a‖ ^ 2 : ℝ) : ℂ) • (M a * (M a)ᴴ)).IsHermitian :=
    (posSemidef_self_mul_conjTranspose _).isHermitian.smul
      (isSelfAdjoint_iff.mpr (by rw [RCLike.star_def, Complex.conj_ofReal]))
  rw [vonNeumannEntropy_eq_sum_of_pairwise_annihilating_supports _ _ _ P hherm hsum
    (fun a ↦ ⟨?_, ?_⟩) hPP, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun a _ ↦
      vonNeumannEntropy_smul (posSemidef_self_mul_conjTranspose _) (hM a) _
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hPM]
  · have h : (M a)ᴴ * P a = (M a)ᴴ := by
      rw [← (hP a).eq, ← conjTranspose_mul, hPM]
    rw [Matrix.smul_mul, Matrix.mul_assoc, h]

/-- **States of definite charge have minimal entanglement.** The entropy of a normalized
superposition is at least the mean of the entropies of its components, with equality if and only if
it has only one component. Source: arXiv:2011.12127, line 1597. -/
theorem sum_mul_vonNeumannEntropy_le_superposition (hM : ∀ a, (M a * (M a)ᴴ).trace = 1)
    (hP : ∀ a, (P a).IsHermitian) (hQ : ∀ a, (Q a).IsHermitian)
    (hPP : ∀ a b, a ≠ b → P a * P b = 0) (hQQ : ∀ a b, a ≠ b → Q a * Q b = 0)
    (hPM : ∀ a, P a * M a = M a) (hMQ : ∀ a, M a * Q a = M a) {c : κ → ℂ}
    (hc : ∑ a, ‖c a‖ ^ 2 = 1) :
    ∑ a, ‖c a‖ ^ 2 * vonNeumannEntropy (M a * (M a)ᴴ)
          (posSemidef_self_mul_conjTranspose _).isHermitian ≤
        vonNeumannEntropy ((∑ a, c a • M a) * (∑ a, c a • M a)ᴴ)
          (posSemidef_self_mul_conjTranspose _).isHermitian ∧
      (∑ a, ‖c a‖ ^ 2 * vonNeumannEntropy (M a * (M a)ᴴ)
          (posSemidef_self_mul_conjTranspose _).isHermitian =
        vonNeumannEntropy ((∑ a, c a • M a) * (∑ a, c a • M a)ᴴ)
          (posSemidef_self_mul_conjTranspose _).isHermitian ↔ ∃ a, ∀ b, b ≠ a → c b = 0) := by
  have h0 (a) : 0 ≤ ‖c a‖ ^ 2 := by positivity
  have h1 (a) : ‖c a‖ ^ 2 ≤ 1 := hc ▸ Finset.single_le_sum (fun b _ ↦ h0 b) (Finset.mem_univ a)
  have hnn (a) : 0 ≤ Real.negMulLog (‖c a‖ ^ 2) := Real.negMulLog_nonneg (h0 a) (h1 a)
  rw [vonNeumannEntropy_superposition_eq hM hP hQ hPP hQQ hPM hMQ c, left_eq_add]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hnn a), fun h ↦ ?_, ?_⟩
  · have h2 (a) := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hnn a).mp h a (Finset.mem_univ a)
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc ▸ one_ne_zero)
    have ha1 : ‖c a‖ ^ 2 = 1 := by
      have h3 := h2 a
      rw [Real.negMulLog, mul_eq_zero, neg_eq_zero, Real.log_eq_zero] at h3
      have h4 := h0 a
      rcases h3 with h3 | h3 | h3 | h3
      · exact absurd h3 ha
      · exact absurd h3 ha
      · exact h3
      · linarith
    refine ⟨a, fun b hb ↦ ?_⟩
    have h5 := Finset.add_le_sum (fun a _ ↦ h0 a) (Finset.mem_univ a) (Finset.mem_univ b) hb.symm
    rw [hc, ha1] at h5
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (h0 b)))
  · rintro ⟨a, ha⟩
    have h2 : ‖c a‖ ^ 2 = 1 := by
      rw [← hc, Finset.sum_eq_single a (fun b _ hb ↦ by simp [ha b hb]) (by simp)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = a
    · rw [hb, h2, Real.negMulLog_one]
    · simp [ha b hb]

end TNLean
