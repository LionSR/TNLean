/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Parity

/-!
# Gap from the one- and two-particle sectors

For nonnegative modes with a parity-dependent boundary condition one
only needs to test single particles in the odd sector and distinct pairs
in the even sector. The statement includes zero modes on either side.
-/

@[expose] public section

open Matrix Polynomial
open scoped ComplexOrder

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}

/-- Express the parity-dependent subset sums using finite subsets
rather than occupation strings. -/
theorem hasEigenvalue_iff_of_parity_charpoly (d : ℂ → V → ℝ)
    (h : H.charpoly = ∏ σ : V → Fin 2, (X - C (energy (fun i ↦ d (parity σ) i) σ)))
    {μ : ℂ} :
    Module.End.HasEigenvalue (toEuclideanLin H) μ ↔
      ∃ s : Finset V, μ = ↑(∑ i ∈ s, d ((-1) ^ s.card) i) := by
  rw [Matrix.hasEigenvalue_iff_of_charpoly h]
  simp only [energy_eq_sum, parity, ← Complex.ofReal_sum]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨occupied σ, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨σ, rfl⟩ := (occupiedEquiv (V := V)).surjective s
    exact ⟨σ, rfl⟩

/-- **Two-sector gap test.** No sector with more than two particles can
improve the best positive energy of the one- and two-particle sectors. -/
theorem isGapped_iff_of_parity_spectrum (d : ℂ → V → ℝ)
    (hd : ∀ p : ℂ, p = 1 ∨ p = -1 → ∀ i, 0 ≤ d p i)
    (h : ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin H) μ ↔
      ∃ s : Finset V, μ = ↑(∑ i ∈ s, d ((-1) ^ s.card) i)) {γ : ℝ} :
    IsGapped H 0 γ ↔
      (∀ i, d (-1) i = 0 ∨ γ ≤ d (-1) i) ∧
      ∀ i j, i ≠ j → d 1 i + d 1 j = 0 ∨ γ ≤ d 1 i + d 1 j := by
  rw [isGapped_zero_iff]
  have h0 : groundSpace H 0 ≠ ⊥ := Module.End.hasEigenvalue_iff.mp
    ((h _).mpr ⟨∅, by simp⟩)
  rw [and_iff_right h0]
  constructor
  · intro hg
    have hs (s : Finset V) := hg _ ((h _).mpr ⟨s, rfl⟩)
    exact ⟨fun i ↦ by simpa only [Finset.card_singleton, pow_one, Finset.sum_singleton,
      Complex.ofReal_eq_zero, Complex.real_le_real] using hs {i}, fun i j hij ↦ by
      simpa only [Finset.card_pair hij, neg_sq, one_pow, Finset.sum_pair hij,
        Complex.ofReal_eq_zero, Complex.real_le_real] using hs {i, j}⟩
  rintro ⟨hodd, heven⟩ μ hμ
  obtain ⟨s, rfl⟩ := (h _).mp hμ
  rw [Complex.ofReal_eq_zero, Complex.real_le_real]
  have hpos := hd _ (neg_one_pow_eq_or ℂ s.card)
  rcases (Finset.sum_nonneg (s := s) fun i _ ↦ hpos i).eq_or_lt with hz | hp
  · exact Or.inl hz.symm
  right
  obtain ⟨i, hi, hpi⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦ hpos j).mp hp
  rcases neg_one_pow_eq_or ℂ s.card with hs | hs
  · have hc : 1 < s.card := by
      have hne : s.card ≠ 1 := by intro h1; norm_num [h1] at hs
      have := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    obtain ⟨j, hj, hij⟩ := s.exists_mem_ne hc i
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({i, j} : Finset V) ⊆ s by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hi, hj⟩) (fun k _ _ ↦ hpos k)
    rw [Finset.sum_pair hij.symm] at hle
    refine le_trans ?_ hle
    have hsum := add_pos_of_pos_of_nonneg hpi (hpos j)
    rw [hs] at hsum ⊢
    exact (heven i j hij.symm).resolve_left hsum.ne'
  · refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ hpos k) hi)
    rw [hs] at hpi ⊢
    exact (hodd i).resolve_left hpi.ne'

end ManyBody.Fermion
