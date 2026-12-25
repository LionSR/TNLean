/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ConvexGap
public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# The segment between two positive interactions with the same ground spaces

Two positive two-site interactions of norm at most one whose periodic Hamiltonians have the same
kernel on every ring, both gapped uniformly in the length, are joined by the straight segment. The
segment keeps the kernels, the gap and every common symmetry.

Source context: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1240–1259.
-/

@[expose] public section

open ManyBody ManyBody.Interaction

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace MPSTensor

variable {d : ℕ} {h₀ h₁ : MPOTensor.ChainOperator d 2} {t : ℝ}

/-- The point `(1 - t) h₀ + t h₁` of the segment between two interactions. -/
noncomputable def convexInteraction (h₀ h₁ : MPOTensor.ChainOperator d 2) (t : ℝ) :
    MPOTensor.ChainOperator d 2 :=
  ((1 - t : ℝ) : ℂ) • h₀ + (t : ℂ) • h₁

theorem posSemidef_convexInteraction (hp₀ : h₀.PosSemidef) (hp₁ : h₁.PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (convexInteraction h₀ h₁ t).PosSemidef :=
  (hp₀.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht.2))).add
    (hp₁.smul (Complex.zero_le_real.mpr ht.1))

theorem hamiltonian_translationInvariant_convexInteraction (N : ℕ) [NeZero N] :
    (translationInvariant N (convexInteraction h₀ h₁ t)).hamiltonian =
      ((1 - t : ℝ) : ℂ) • (translationInvariant N h₀).hamiltonian +
        (t : ℂ) • (translationInvariant N h₁).hamiltonian := by
  rw [← hamiltonian_translationInvariant_smul, ← hamiltonian_translationInvariant_smul]
  simp only [convexInteraction, ManyBody.Interaction.hamiltonian, translationInvariant_term_add,
    Finset.sum_add_distrib]

/-- The kernels on a ring are constant along the segment. -/
theorem ker_hamiltonian_convexInteraction (hp₀ : h₀.PosSemidef) (hp₁ : h₁.PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} [NeZero N]
    (hker : LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h₀).hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h₁).hamiltonian)) :
    LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N (convexInteraction h₀ h₁ t)).hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h₀).hamiltonian) := by
  rw [hamiltonian_translationInvariant_convexInteraction, map_add, map_smul, map_smul]
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_translationInvariant hp₀)).ker_convex
      (Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_hamiltonian_translationInvariant hp₁)) hker ht

/-- The symmetric gapped path along the segment between two positive interactions with the same
nonzero periodic kernels. -/
noncomputable def MPOSymmetricGappedPath.ofConvex {ι : Type*} {χ : ι → ℕ}
    {O : ∀ a, MPOTensor d (χ a)}
    (hp₀ : h₀.PosSemidef) (hp₁ : h₁.PosSemidef) (hn₀ : ‖h₀‖ ≤ 1) (hn₁ : ‖h₁‖ ≤ 1)
    (hker : ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h₀).hamiltonian) =
        LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h₁).hamiltonian))
    (hbot : ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h₀).hamiltonian) ≠ ⊥)
    (hgap₀ : ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (translationInvariant N h₀).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ)
    (hgap₁ : ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (translationInvariant N h₁).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ)
    (hc₀ : ∀ a (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N h₀).hamiltonian (MPOTensor.mpo (O a) N))
    (hc₁ : ∀ a (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N h₁).hamiltonian (MPOTensor.mpo (O a) N)) :
    MPOSymmetricGappedPath O h₀ h₁ where
  interaction := convexInteraction h₀ h₁
  interaction_zero := by simp [convexInteraction]
  interaction_one := by simp [convexInteraction]
  hermitian t ht := (posSemidef_convexInteraction hp₀ hp₁ ht).isHermitian
  norm_le_one t ht := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
    linarith [mul_le_mul_of_nonneg_left hn₀ (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hn₁ ht.1]
  continuous := by unfold convexInteraction; fun_prop
  gap := by
    obtain ⟨δ₀, hδ₀, hg₀⟩ := hgap₀
    obtain ⟨δ₁, hδ₁, hg₁⟩ := hgap₁
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t ht N hN ↦ ⟨0, ?_, fun μ hμ ↦ ?_⟩⟩ <;>
      have : NeZero N := ⟨by omega⟩
    · rw [ManyBody.groundSpace_zero, ker_hamiltonian_convexInteraction hp₀ hp₁ ht (hker N hN)]
      exact hbot N hN
    · rw [hamiltonian_translationInvariant_convexInteraction, map_add, map_smul, map_smul] at hμ
      simpa only [Complex.ofReal_zero, zero_add] using
        (Matrix.isPositive_toEuclideanLin_iff.mpr
          (posSemidef_hamiltonian_translationInvariant hp₀)).forall_hasEigenvalue_convex
          (Matrix.isPositive_toEuclideanLin_iff.mpr
            (posSemidef_hamiltonian_translationInvariant hp₁)) (hker N hN) ht
          (ManyBody.forall_hasEigenvalue_mono (min_le_left _ _) (hg₀ N hN))
          (ManyBody.forall_hasEigenvalue_mono (min_le_right _ _) (hg₁ N hN)) μ hμ
  symmetric t _ a N hN := by
    have : NeZero N := ⟨by omega⟩
    rw [hamiltonian_translationInvariant_convexInteraction]
    exact ((hc₀ a N hN).smul_left _).add_left ((hc₁ a N hN).smul_left _)

end MPSTensor
