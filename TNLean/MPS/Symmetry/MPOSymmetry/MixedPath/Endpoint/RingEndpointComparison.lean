/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointProjectorComparison
public import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
public import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import QICLean.Spectral.Gap.PositiveComparisonGap
public import TNLean.MPS.ParentHamiltonian.Continuity.CompactBlockParentGap
public import TNLean.MPS.Tensor.GroundSpace.UniqueGroundState
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace

/-!
# Periodic comparison at mixed endpoints

Factors the shared periodic three-term comparison engine for a local interaction `h'` and embedded
tensor `B` satisfying `h' ≤ h ≤ h' + R₀ + C₁` with diagonal site-selector bounds `R₁ ≤ h'` and
`C₀ ≤ h'`, yielding `H' ≤ K ≤ 3 H'`, kernel equality, factor-three gap transfer, and a uniform
spectral gap over all rings `N ≥ 2`. Specializes to the first endpoint (`p = 0`); the second
endpoint (`p = 1`) instantiates the same engine in `RingEndpointRightComparison`.

Source: arXiv:2203.12563, Section 5, lines 1690–1692.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace MPSTensor
namespace MPOSymmetry

open scoped MatrixOrder
open ManyBody.Interaction (translationInvariant)

variable {N D₀ D₁ : ℕ}

section SharedPeriodicComparison

private theorem toEuclideanLin_diagonal_one_sub {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℂ) :
    Matrix.toEuclideanLin (Matrix.diagonal fun a => 1 - u a) =
      1 - Matrix.toEuclideanLin (Matrix.diagonal u) := by
  have h : Matrix.diagonal (fun a => 1 - u a) = 1 - Matrix.diagonal u := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [h, map_sub]; congr 1
  exact LinearMap.ext fun v => Matrix.toEuclideanLin_one_apply v

/-- Local diagonal bounds `h ≤ h' + R₀ + C₁`, `R₁ ≤ h'`, `C₀ ≤ h'` yield the three-translate
periodic term bound on any ring `N ≥ 2`. Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem parentRingInteraction_term_le_three_of_diagonal_bounds
    {d D : ℕ} (B : MPSTensor d D) (h' : Matrix (Cfg d 2) (Cfg d 2) ℂ) (f g : Fin d → ℂ)
    (hlocal : Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction B 2)) ≤
      Matrix.toEuclideanLin h' +
        Matrix.toEuclideanLin (Matrix.diagonal fun σ : Cfg d 2 => f (σ 0)) +
        Matrix.toEuclideanLin (Matrix.diagonal fun σ : Cfg d 2 => g (σ 1)))
    (hrow : Matrix.toEuclideanLin (Matrix.diagonal fun σ : Cfg d 2 => f (σ 1)) ≤
      Matrix.toEuclideanLin h')
    (hcol : Matrix.toEuclideanLin (Matrix.diagonal fun σ : Cfg d 2 => g (σ 0)) ≤
      Matrix.toEuclideanLin h')
    (hN : 2 ≤ N) (i : Fin N) :
    haveI : NeZero N := ⟨by omega⟩;
    (parentRingInteraction B 2 N).term i ≤
      (translationInvariant N h').term i +
      (translationInvariant N h').term ((finRotate N).symm i) +
      (translationInvariant N h').term (finRotate N i) := by
  have : NeZero N := ⟨by omega⟩
  let Rm (s : Fin 2) : Matrix (Cfg d 2) (Cfg d 2) ℂ := Matrix.diagonal fun σ => f (σ s)
  let Cm (s : Fin 2) : Matrix (Cfg d 2) (Cfg d 2) ℂ := Matrix.diagonal fun σ => g (σ s)
  have h0 (j : Fin N) : j + Fin.castLE hN (0 : Fin 2) = j :=
    Fin.ext (by simp [Fin.add_def, Nat.mod_eq_of_lt j.isLt])
  have h1 (j : Fin N) : j + Fin.castLE hN (1 : Fin 2) = finRotate N j :=
    Fin.ext (by simp [finRotate_apply, Fin.add_def])
  have hprev : (translationInvariant N (Rm 0)).term i =
      (translationInvariant N (Rm 1)).term ((finRotate N).symm i) := by
    rw [ManyBody.Interaction.translationInvariant_term_diagonal hN,
      ManyBody.Interaction.translationInvariant_term_diagonal hN]
    simp only [h0, h1, Equiv.apply_symm_apply]
  have hnext : (translationInvariant N (Cm 1)).term i =
      (translationInvariant N (Cm 0)).term (finRotate N i) := by
    rw [ManyBody.Interaction.translationInvariant_term_diagonal hN,
      ManyBody.Interaction.translationInvariant_term_diagonal hN]
    simp only [h0, h1]
  have hlocalM : LinearMap.toMatrix' (parentInteraction B 2) ≤ h' + Rm 0 + Cm 1 := by
    rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff]; simpa only [map_add] using hlocal
  have hK := ManyBody.Interaction.translationInvariant_term_mono (N := N) hlocalM i
  have hP := ManyBody.Interaction.translationInvariant_term_mono (N := N)
    (Matrix.toEuclideanLin_le_toEuclideanLin_iff.mp hrow) ((finRotate N).symm i)
  have hQ := ManyBody.Interaction.translationInvariant_term_mono (N := N)
    (Matrix.toEuclideanLin_le_toEuclideanLin_iff.mp hcol) (finRotate N i)
  simp only [ManyBody.Interaction.translationInvariant_term_add] at hK
  rw [← hprev] at hP; rw [← hnext] at hQ
  exact hK.trans (add_le_add (add_le_add le_rfl hP) hQ)

/-- Local lower and three-translate periodic upper bounds for a positive-semidefinite interaction
`h'` yield `H' ≤ K ≤ 3 H'`, kernel equality, and factor-three spectral-gap transfer.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem hamiltonian_translationInvariant_three_comparison
    {d D : ℕ} (B : MPSTensor d D) (h' : Matrix (Cfg d 2) (Cfg d 2) ℂ) (hPos : h'.PosSemidef)
    (hLower : Matrix.toEuclideanLin h' ≤
      Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction B 2)))
    (hN : 2 ≤ N)
    (hTerm : haveI : NeZero N := ⟨by omega⟩; ∀ i : Fin N,
      (parentRingInteraction B 2 N).term i ≤
        (translationInvariant N h').term i +
        (translationInvariant N h').term ((finRotate N).symm i) +
        (translationInvariant N h').term (finRotate N i)) :
    haveI : NeZero N := ⟨by omega⟩;
    ((translationInvariant N h').hamiltonian ≤ (parentRingInteraction B 2 N).hamiltonian ∧
      (parentRingInteraction B 2 N).hamiltonian ≤
        (3 : ℂ) • (translationInvariant N h').hamiltonian) ∧
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h').hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin (parentRingInteraction B 2 N).hamiltonian) ∧
    ∀ {δ : ℝ},
      (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentRingInteraction B 2 N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ) →
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (translationInvariant N h').hamiltonian) μ →
        μ = 0 ∨ ((δ / 3 : ℝ) : ℂ) ≤ μ := by
  have : NeZero N := ⟨by omega⟩
  have hL : (translationInvariant N h').hamiltonian ≤ (parentRingInteraction B 2 N).hamiltonian :=
    ManyBody.Interaction.hamiltonian_translationInvariant_mono
      (Matrix.toEuclideanLin_le_toEuclideanLin_iff.mp hLower)
  have hU : (parentRingInteraction B 2 N).hamiltonian ≤
      (3 : ℂ) • (translationInvariant N h').hamiltonian := by
    have h := Finset.sum_le_sum fun (i : Fin N) (_ : i ∈ Finset.univ) => hTerm i
    simp only [Finset.sum_add_distrib, Equiv.sum_comp] at h
    change ∑ i, (parentRingInteraction B 2 N).term i ≤
      (3 : ℂ) • ∑ i, (translationInvariant N h').term i
    refine h.trans_eq ?_; module
  have hHpos := ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant hPos (N := N)
  have hKpos := posSemidef_hamiltonian_parentRingInteraction B 2 N
  have h1 := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hL
  have h2 := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hU
  rw [map_smul] at h2
  refine ⟨⟨hL, hU⟩, ?_, fun hGap μ hμ => ?_⟩
  · exact (Matrix.isPositive_toEuclideanLin_iff.mpr hHpos).ker_eq_of_smul_le_of_le_smul
      (Matrix.isPositive_toEuclideanLin_iff.mpr hKpos)
      (a := 1) (b := 1) (c := 3) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Complex.ofReal_one, one_smul] using h1)
      (by simpa only [Complex.ofReal_one, Complex.ofReal_ofNat, one_smul] using h2)
  · have hκ : ((1 / 3 : ℝ) : ℂ) • (parentRingInteraction B 2 N).hamiltonian ≤
        (translationInvariant N h').hamiltonian := by
      rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, map_smul]
      have h3 := smul_le_smul_of_nonneg_left h2
        (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 3))
      rwa [smul_smul, show ((1 / 3 : ℝ) : ℂ) * 3 = 1 by norm_num, one_smul] at h3
    have h := ManyBody.forall_hasEigenvalue_of_smul_le_of_le_smul hKpos hHpos
      (κ := 1 / 3) (C := 1) (by norm_num) one_pos hκ
      (by simpa only [Complex.ofReal_one, one_smul] using hL) hGap μ hμ
    rwa [show (1 / 3 * _ : ℝ) = _ / 3 by ring] at h

/-- An injective positive-bond tensor `B` with local lower and three-translate periodic upper
bounds yields a strictly positive spectral gap for `H'` uniform over all rings `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem exists_uniform_isGapped_hamiltonian_translationInvariant_of_three_comparison
    {d D : ℕ} [NeZero D] (B : MPSTensor d D) (hB : Kraus.IsInjective B)
    (h' : Matrix (Cfg d 2) (Cfg d 2) ℂ) (hPos : h'.PosSemidef)
    (hLower : Matrix.toEuclideanLin h' ≤
      Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction B 2)))
    (hTerm : ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∀ i : Fin N,
      (parentRingInteraction B 2 N).term i ≤
        (translationInvariant N h').term i +
        (translationInvariant N h').term ((finRotate N).symm i) +
        (translationInvariant N h').term (finRotate N i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (translationInvariant N h').hamiltonian 0 δ := by
  obtain ⟨δ, hδ, hGap⟩ :=
    exists_uniform_hamiltonian_parentRingInteraction_gap_of_compact_isInjective_all_lengths
      (fun _ : Unit => B) continuous_const (fun _ => hB) (K := Set.univ) isCompact_univ
  refine ⟨δ / 3, div_pos hδ (by norm_num), fun N hN => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have hC := hamiltonian_translationInvariant_three_comparison B h' hPos hLower hN (hTerm N hN)
  have hK := ManyBody.isGapped_zero_iff.mp (hGap () (Set.mem_univ ()) N hN)
  refine ManyBody.isGapped_zero_iff.mpr ⟨?_, hC.2.2 hK.2⟩
  rw [ManyBody.groundSpace_zero, hC.2.1, ← ManyBody.groundSpace_zero]
  exact hK.1

end SharedPeriodicComparison

/-- One term of the embedded first-endpoint parent interaction on the ring is at most three
adjacent translates of the extended interaction.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem parentRingInteraction_mixedEndpointLeftTensor_term_le_three_extended
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 2 ≤ N) (i : Fin N) :
    haveI : NeZero N := ⟨by omega⟩;
    (parentRingInteraction (mixedEndpointLeftTensor A₀ D₁) 2 N).term i ≤
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).term i +
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).term
        ((finRotate N).symm i) +
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).term (finRotate N i) :=
  parentRingInteraction_term_le_three_of_diagonal_bounds
    (mixedEndpointLeftTensor A₀ D₁) (mixedEndpointParentInteraction A₀ A₁ 0)
    (fun q => 1 - bondInterpolationWeight D₀ D₁ 0 (finProdFinEquiv.symm q).1)
    (fun q => 1 - bondInterpolationWeight D₀ D₁ 0 (finProdFinEquiv.symm q).2)
    (by simpa only [toEuclideanLin_diagonal_one_sub, mixedEndpointRowSector,
      mixedEndpointColumnSector] using parentInteraction_mixedEndpointLeftTensor_le A₀ A₁)
    (by simpa only [toEuclideanLin_diagonal_one_sub, mixedEndpointRowSector] using
      mixedEndpoint_one_sub_rowSector_one_le_parentInteraction A₀ A₁)
    (by simpa only [toEuclideanLin_diagonal_one_sub, mixedEndpointColumnSector] using
      mixedEndpoint_one_sub_columnSector_zero_le_parentInteraction A₀ A₁)
    hN i

/-- Factor-three Hamiltonian comparison `H′ ≤ K ≤ 3 H′` at the first mixed endpoint on any ring
`N ≥ 2`. Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem mixedEndpoint_hamiltonian_translationInvariant_comparison
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian ≤
        (parentRingInteraction (mixedEndpointLeftTensor A₀ D₁) 2 N).hamiltonian ∧
      (parentRingInteraction (mixedEndpointLeftTensor A₀ D₁) 2 N).hamiltonian ≤
        (3 : ℂ) •
          (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian :=
  (hamiltonian_translationInvariant_three_comparison (mixedEndpointLeftTensor A₀ D₁)
    (mixedEndpointParentInteraction A₀ A₁ 0) (posSemidef_mixedEndpointParentInteraction A₀ A₁ 0)
    (mixedEndpointParentInteraction_zero_le_parentInteraction A₀ A₁) hN
    (parentRingInteraction_mixedEndpointLeftTensor_term_le_three_extended A₀ A₁ hN)).1

/-- Kernel equality at the first mixed endpoint on any ring `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem mixedEndpoint_ker_hamiltonian_translationInvariant_eq
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction (mixedEndpointLeftTensor A₀ D₁) 2 N).hamiltonian) :=
  (hamiltonian_translationInvariant_three_comparison (mixedEndpointLeftTensor A₀ D₁)
    (mixedEndpointParentInteraction A₀ A₁ 0) (posSemidef_mixedEndpointParentInteraction A₀ A₁ 0)
    (mixedEndpointParentInteraction_zero_le_parentInteraction A₀ A₁) hN
    (parentRingInteraction_mixedEndpointLeftTensor_term_le_three_extended A₀ A₁ hN)).2.1

/-- Spectral-gap transfer `δ ↦ δ / 3` at the first mixed endpoint on any ring `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem mixedEndpoint_hamiltonian_translationInvariant_gap
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 2 ≤ N) {δ : ℝ}
    (hGap : haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (parentRingInteraction (mixedEndpointLeftTensor A₀ D₁) 2 N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ) :
    haveI : NeZero N := ⟨by omega⟩;
    ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian) μ →
      μ = 0 ∨ ((δ / 3 : ℝ) : ℂ) ≤ μ :=
  (hamiltonian_translationInvariant_three_comparison (mixedEndpointLeftTensor A₀ D₁)
    (mixedEndpointParentInteraction A₀ A₁ 0) (posSemidef_mixedEndpointParentInteraction A₀ A₁ 0)
    (mixedEndpointParentInteraction_zero_le_parentInteraction A₀ A₁) hN
    (parentRingInteraction_mixedEndpointLeftTensor_term_le_three_extended A₀ A₁ hN)).2.2 hGap

/-- Unique embedded periodic MPS ground line at an injective first endpoint on any ring `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem mixedEndpoint_groundSpace_hamiltonian_translationInvariant_eq_span [NeZero D₀]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₀ : Kraus.IsInjective A₀) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.groundSpace
        (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian 0 =
        ℂ ∙ mpvState (mixedEndpointLeftTensor A₀ D₁) N ∧
      mpvState (mixedEndpointLeftTensor A₀ D₁) N ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.groundSpace_zero, mixedEndpoint_ker_hamiltonian_translationInvariant_eq A₀ A₁ hN,
    ← ManyBody.groundSpace_zero]
  exact groundSpace_unique_periodic
    (isInjective_mixedEndpointLeftTensor A₀ hA₀ D₁) (by decide) hN

/-- Uniform spectral gap at an injective first mixed endpoint over all rings `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant [NeZero D₀]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₀ : Kraus.IsInjective A₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped
        (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian 0 δ :=
  exists_uniform_isGapped_hamiltonian_translationInvariant_of_three_comparison
    (mixedEndpointLeftTensor A₀ D₁) (isInjective_mixedEndpointLeftTensor A₀ hA₀ D₁)
    (mixedEndpointParentInteraction A₀ A₁ 0) (posSemidef_mixedEndpointParentInteraction A₀ A₁ 0)
    (mixedEndpointParentInteraction_zero_le_parentInteraction A₀ A₁)
    (fun _ hN => parentRingInteraction_mixedEndpointLeftTensor_term_le_three_extended A₀ A₁ hN)

end MPOSymmetry
end MPSTensor
