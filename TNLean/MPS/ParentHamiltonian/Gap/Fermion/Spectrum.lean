/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.FiniteSpectrum
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.OccupationBasis
public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Spectrum and gap of a quadratic fermion Hamiltonian

For arbitrary real mode energies the ground state fills the negative
modes, leaves the positive modes empty and chooses the zero modes freely.
The gap condition reduces exactly to a lower bound on the absolute
values of individual nonzero mode energies. The formulas include a
zero Hamiltonian and an empty set of sites.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial
open scoped BigOperators ComplexOrder MatrixOrder

namespace ManyBody.Fermion

variable {V ι : Type*} [Fintype V] [Fintype ι]

section SpectralTheorem

variable [LinearOrder V] {A : Matrix V V ℂ}

/-- Second quantization commutes with taking adjoints. -/
theorem quadratic_conjTranspose (A : Matrix V V ℂ) :
    quadratic Aᴴ = (quadratic A)ᴴ := by
  simp only [quadratic, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_apply]
  exact Finset.sum_comm

/-- A Hermitian one-particle matrix gives a Hermitian Hamiltonian. -/
theorem isHermitian_quadratic (hA : A.IsHermitian) : (quadratic A).IsHermitian :=
  (quadratic_conjTranspose A).symm.trans (congrArg quadratic hA.eq)

/-- The exact characteristic polynomial for all occupation numbers. -/
theorem charpoly_quadratic (hA : A.IsHermitian) :
    (quadratic A).charpoly = ∏ σ, (X - C (energy (fun i ↦ hA.eigenvalues i) σ)) := by
  have h := charpoly_quadratic_of_diagonalization hA.eigenvectorUnitary.property.1
    (fun i ↦ hA.eigenvalues i)
  conv_lhs => rw [hA.spectral_theorem]
  exact h

/-- An arbitrary list of one-particle energies, with correct
multiplicities, gives a factorization on the full spin space. -/
theorem charpoly_quadratic_of_charpoly [DecidableEq ι] (hA : A.IsHermitian) {d : ι → ℂ}
    (h : A.charpoly = ∏ i, (X - C (d i))) :
    (quadratic A).charpoly = ∏ σ, (X - C (energy d σ)) := by
  obtain ⟨e, he⟩ := hA.exists_equiv_eigenvalues_of_charpoly h
  rw [charpoly_quadratic hA, ← (e.arrowCongr <| Equiv.refl (Fin 2)).prod_comp]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  simp only [energy, ← e.sum_comp, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Equiv.refl_apply, he]

/-- A distinguished zero mode squares the characteristic polynomial
of the remaining modes. Extra zero modes among the latter are allowed. -/
theorem charpoly_quadratic_of_zero_mode [DecidableEq ι] (hA : A.IsHermitian) {d : ι → ℂ}
    (h : A.charpoly = ∏ i : Option ι, (X - C (i.elim 0 d))) :
    (quadratic A).charpoly = (∏ σ, (X - C (energy d σ))) ^ 2 := by
  let e : (Option ι → Fin 2) ≃ Fin 2 × (ι → Fin 2) := Equiv.piOptionEquivProd
  have he (x : Fin 2 × (ι → Fin 2)) :
      energy (fun i : Option ι ↦ i.elim 0 d) (e.symm x) = energy d x.2 := by
    rw [energy, Fintype.sum_option]
    simp only [Option.elim_none, ite_self, zero_add, Option.elim_some]
    rfl
  rw [charpoly_quadratic_of_charpoly hA h, ← e.symm.prod_comp, Fintype.prod_prod_type]
  simp [he]

/-- Spectral characterization by subset sums of the single-mode energies. -/
theorem hasEigenvalue_quadratic_iff (hA : A.IsHermitian) {μ : ℂ} :
    Module.End.HasEigenvalue (toEuclideanLin (quadratic A)) μ ↔
      ∃ σ, μ = energy (fun i ↦ hA.eigenvalues i) σ :=
  Matrix.hasEigenvalue_iff_of_charpoly (charpoly_quadratic hA)

end SpectralTheorem

/-- The filling that occupies exactly the negative modes. -/
def sea (d : V → ℝ) : V → Fin 2 := fun i ↦ if d i < 0 then 1 else 0

/-- Energy obtained by filling the negative modes. -/
def groundEnergy (d : V → ℝ) : ℝ := ∑ i, min (d i) 0

/-- The excitation energy relative to the filled negative modes. -/
def excitationCost (d : V → ℝ) (σ : V → Fin 2) : ℝ :=
  ∑ i, if σ i = sea d i then 0 else |d i|

/-- Changing an occupation costs the absolute value of the mode energy. -/
theorem energy_eq_groundEnergy_add (d : V → ℝ) (σ : V → Fin 2) :
    energy (fun i ↦ d i) σ = ↑(groundEnergy d + excitationCost d σ) := by
  rw [energy, groundEnergy, excitationCost, ← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases show σ i = 0 ∨ σ i = 1 by omega with hi | hi <;>
    by_cases h : d i < 0 <;>
    simp [hi, sea, h, abs_of_neg,
      abs_of_nonneg, le_of_not_gt, le_of_lt]

omit [Fintype V] in
private theorem cost_nonneg (d : V → ℝ) (σ : V → Fin 2) (i : V) :
    0 ≤ if σ i = sea d i then 0 else |d i| := by
  split <;> simp

/-- Zero-energy changes are supported exactly on the zero modes. -/
theorem excitationCost_eq_zero_iff (d : V → ℝ) (σ : V → Fin 2) :
    excitationCost d σ = 0 ↔ ∀ i, d i ≠ 0 → σ i = sea d i := by
  rw [excitationCost, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ cost_nonneg d σ i]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i ↦ by split <;> simp_all

private theorem exists_cost_abs (d : V → ℝ) (i : V) :
    ∃ σ, excitationCost d σ = |d i| := by
  classical
  obtain ⟨b, hb⟩ := exists_ne (sea d i)
  refine ⟨Function.update (sea d) i b, ?_⟩
  rw [excitationCost, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [hb]
  · intro j _ hj
    simp [hj]

/-- The gap test on the full Fock space has only one condition per mode.
No sign or nondegeneracy assumption on the one-particle matrix is needed. -/
theorem isGapped_quadratic_iff [LinearOrder V] {A : Matrix V V ℂ} (hA : A.IsHermitian)
    {Δ : ℝ} :
    IsGapped (quadratic A) (groundEnergy hA.eigenvalues) Δ ↔
      ∀ i, hA.eigenvalues i = 0 ∨ Δ ≤ |hA.eigenvalues i| := by
  constructor
  · intro h i
    obtain ⟨σ, hσ⟩ := exists_cost_abs hA.eigenvalues i
    have he := h.2 _ ((hasEigenvalue_quadratic_iff hA).mpr ⟨σ, rfl⟩)
    rw [energy_eq_groundEnergy_add, hσ] at he
    simpa only [Complex.ofReal_inj, Complex.real_le_real, add_eq_left, abs_eq_zero,
      add_le_add_iff_left] using he
  intro h
  refine ⟨Module.End.hasEigenvalue_iff.mp <| (hasEigenvalue_quadratic_iff hA).mpr
    ⟨sea hA.eigenvalues, by simp [energy_eq_groundEnergy_add, excitationCost]⟩, ?_⟩
  intro μ hμ
  obtain ⟨σ, rfl⟩ := (hasEigenvalue_quadratic_iff hA).mp hμ
  rw [energy_eq_groundEnergy_add, Complex.ofReal_inj, Complex.real_le_real, add_eq_left,
    add_le_add_iff_left, excitationCost_eq_zero_iff]
  by_cases hz : ∀ i, hA.eigenvalues i ≠ 0 → σ i = sea hA.eigenvalues i
  · exact Or.inl hz
  right
  push Not at hz
  obtain ⟨i, hi, hσ⟩ := hz
  refine ((h i).resolve_left hi).trans ?_
  simpa only [excitationCost, ite_eq_right hσ] using Finset.single_le_sum
    (fun j _ ↦ cost_nonneg hA.eigenvalues σ j) (Finset.mem_univ i)

/-- For a positive one-particle matrix, the gap above the vacuum is the
smallest strictly positive one-particle energy. -/
theorem isGapped_quadratic_zero_iff [LinearOrder V] {A : Matrix V V ℂ} (hA : A.PosSemidef)
    {Δ : ℝ} :
    IsGapped (quadratic A) 0 Δ ↔ ∀ i,
      hA.isHermitian.eigenvalues i = 0 ∨ Δ ≤ hA.isHermitian.eigenvalues i := by
  simpa only [groundEnergy, min_eq_right (hA.eigenvalues_nonneg _), Finset.sum_const_zero,
    abs_of_nonneg (hA.eigenvalues_nonneg _)] using
    (isGapped_quadratic_iff hA.isHermitian (Δ := Δ))

/-- For positive matrices with a zero mode, the one-particle and
many-particle gap conditions coincide. -/
theorem isGapped_quadratic_iff_of_zero_mode [LinearOrder V] {A : Matrix V V ℂ}
    (hA : A.PosSemidef) (h : groundSpace A 0 ≠ ⊥) {Δ : ℝ} :
    IsGapped (quadratic A) 0 Δ ↔ IsGapped A 0 Δ := by
  rw [isGapped_quadratic_zero_iff hA, isGapped_iff_eigenvalues hA.isHermitian,
    and_iff_right h, zero_add]

private def freeOccupations (d : V → ℝ) :
    {σ : V → Fin 2 // energy (fun i ↦ d i) σ = ↑(groundEnergy d)} ≃
      ({i // (d i : ℂ) = 0} → Fin 2) where
  toFun σ i := σ.val i.val
  invFun f := ⟨fun i ↦ if h : (d i : ℂ) = 0 then f ⟨i, h⟩ else sea d i, by
    rw [energy_eq_groundEnergy_add, Complex.ofReal_inj, add_eq_left, excitationCost_eq_zero_iff]
    intro i hi
    simp [hi]⟩
  left_inv σ := by
    have h := σ.property
    rw [energy_eq_groundEnergy_add, Complex.ofReal_inj, add_eq_left,
      excitationCost_eq_zero_iff] at h
    apply Subtype.ext
    funext i
    dsimp
    split
    · rfl
    · rename_i hi
      exact (h i (by simpa using hi)).symm
  right_inv f := by
    funext i
    exact dite_eq_left i.property

/-- Each independent zero mode doubles the ground-state degeneracy,
even when the one-particle matrix also has negative eigenvalues. -/
theorem finrank_groundSpace_quadratic [LinearOrder V] {A : Matrix V V ℂ}
    (hA : A.IsHermitian) :
    Module.finrank ℂ (groundSpace (quadratic A) (groundEnergy hA.eigenvalues)) =
      2 ^ Module.finrank ℂ (groundSpace A 0) := by
  have h : A.charpoly = ∏ i, (X - C (hA.eigenvalues i : ℂ)) := hA.charpoly_eq
  rw [groundSpace, groundSpace, (isHermitian_quadratic hA).finrank_eigenspace_of_charpoly
    (charpoly_quadratic hA), hA.finrank_eigenspace_of_charpoly h, Complex.ofReal_zero,
    Fintype.card_congr (freeOccupations hA.eigenvalues), Fintype.card_fun, Fintype.card_fin]

end ManyBody.Fermion
