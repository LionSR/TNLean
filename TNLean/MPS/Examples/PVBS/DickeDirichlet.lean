/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeRowSums
public import TNLean.MPS.Examples.PVBS.DickeGap
public import TNLean.MPS.ParentHamiltonian.Gap.DirichletKernel
public import TNLean.Algebra.SubsetKurtosis
public import TNLean.Algebra.SubsetVariance

/-!
# Density modes and local variance in a Dicke sector

The density of a profile is its sum over the occupied sites. Its
double commutator preserves locality. For a term supported on a set
`D`, restrict to the layers of `D` and center the profile on `D`.
A fourth-moment estimate then controls the energy uniformly in the
local particle count. Pascal recursion lifts it to the whole system.

These are project results.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate Real

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Finset V}
  {H : Matrix (V → Fin 2) (V → Fin 2) ℂ} {k : ℕ} {E Δ : ℝ} {z : V → ℂ}

/-- The sum of a profile over occupied sites. -/
def densityProfile (z : V → ℂ) (σ : V → Fin 2) : ℂ :=
  ∑ i ∈ Fermion.occupied σ, z i

theorem densityProfile_sectorConfig (z : V → ℂ) (A : Finset V) :
    densityProfile z (sectorConfig true A) = ∑ i ∈ A, z i := by
  have h : Fermion.occupied (sectorConfig true A) = A :=
    Fermion.occupiedEquiv.apply_symm_apply A
  rw [densityProfile, h]

omit [DecidableEq V] in
private theorem densityProfile_sum (z : V → ℂ) (σ : V → Fin 2) :
    densityProfile z σ = ∑ i, if σ i = 1 then z i else 0 := by
  rw [densityProfile, Fermion.occupied, sum_filter]

/-- The density double commutator preserves the support of the operator. -/
theorem dirichletKernel_mem_supportedOperators
    (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D) (z : V → ℂ) :
    H.dirichletKernel (densityProfile z) ∈ supportedOperators (fun _ : V ↦ Fin 2) D := by
  obtain ⟨h₁,h₂⟩ := mem_supportedOperators_iff.mp hH
  apply mem_supportedOperators_iff.mpr
  constructor
  · intro σ τ hd
    simp [dirichletKernel, h₁ σ τ hd]
  intro σ τ σ' τ' hσ hτ he he'
  have hd : densityProfile z σ - densityProfile z τ =
      densityProfile z σ' - densityProfile z τ' := by
    simp only [densityProfile_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ D
    · rw [hσ i hi, hτ i hi]
    · rw [he i hi, he' i hi, sub_self, sub_self]
  simp only [dirichletKernel, Matrix.of_apply, hd, h₂ σ τ σ' τ' hσ hτ he he']

private theorem norm_modulate_layer (D : Finset V) (j : ℕ) (z : V → ℂ) (c : ℂ) (g : ℂ → ℂ) :
    ‖(markedLayer D true j).modulate
      (fun σ ↦ g (densityProfile z σ - j * c))‖ ^ 2 =
        ∑ A ∈ D.powersetCard j, ‖g (∑ i ∈ A, (z i - c))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← (sectorConfig true).sum_comp]
  simp only [EuclideanSpace.modulate, markedLayer, WithLp.ofLp_toLp, Equiv.symm_apply_apply,
    densityProfile_sectorConfig, mul_ite, mul_zero, mul_one, apply_ite norm, norm_zero, ite_pow,
    zero_pow (by decide : 2 ≠ 0), ← sum_filter, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun A ha ↦ ?_
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp ha).2]

private theorem norm_modulate_layer_sq (D : Finset V) (j : ℕ) (z : V → ℂ) {c : ℂ}
    (hc : ∑ i ∈ D, (z i - c) = 0) :
    ‖(markedLayer D true j).modulate (fun σ ↦ densityProfile z σ - j * c)‖ ^ 2 =
      Nat.subsetVarianceCoeff D.card j * ∑ i ∈ D, ‖z i - c‖ ^ 2 :=
  (norm_modulate_layer D j z c (fun u ↦ u)).trans
    (sum_powersetCard_norm_sq_of_sum_eq_zero D j hc)

/-- The variance of the density fluctuation on a Dicke state. -/
theorem norm_modulate_densityProfile_sq (hk : 0 < k) (hk' : k < Fintype.card V)
    (hz : ∑ i, z i = 0) :
    ‖(state V k).modulate (densityProfile z)‖ ^ 2 =
      pairCount (Fintype.card V) k * ∑ i, ‖z i‖ ^ 2 := by
  have h := norm_modulate_layer_sq univ k z (c := 0) (by simpa using hz)
  rw [card_univ, Nat.subsetVarianceCoeff_eq_choose (by omega) hk, markedLayer_univ true hk'.le] at h
  simpa [sectorWeight, pairCount] using h

private theorem modulate_mem_orthogonal (k : ℕ) (hz : ∑ i, z i = 0)
    (hsymm : ∀ ψ ∈ groundSpace H E, Function.FactorsThrough ψ.ofLp weight) :
    (state V k).modulate (densityProfile z) ∈ (groundSpace H E)ᗮ := by
  have he : (state V k).modulate (densityProfile z) = ∑ i, z i • occupiedAt k i := by
    ext σ
    simp only [EuclideanSpace.modulate, densityProfile_sum, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, state, occupiedAt, sum_mul, ite_mul,
      mul_ite, zero_mul, mul_zero]
  rw [he, Submodule.mem_orthogonal]
  intro ψ hψ
  rcases isEmpty_or_nonempty V with h | hi
  · simp
  obtain ⟨i⟩ := hi
  simp only [inner_sum, inner_smul_right, inner_occupiedAt_eq (hsymm ψ hψ) k _ i, ← sum_mul,
    hz, zero_mul]


/-- Lower bound on the density double commutator. The ground space
may be any subspace of the symmetric subspace containing this layer. -/
theorem gap_le_dirichletKernel (hk : 0 < k) (hk' : k < Fintype.card V)
    (hH : H.IsHermitian) (hg : IsGapped H E Δ) (hψ : state V k ∈ groundSpace H E)
    (hsymm : ∀ ψ ∈ groundSpace H E, Function.FactorsThrough ψ.ofLp weight)
    (hz : ∑ i, z i = 0) :
    Δ * (pairCount (Fintype.card V) k * ∑ i, ‖z i‖ ^ 2) ≤
      (⟪state V k, toEuclideanLin (H.dirichletKernel (densityProfile z)) (state V k)⟫_ℂ).re := by
  have hc := modulate_mem_orthogonal k (z := fun i ↦ conj (z i))
    (by rw [← map_sum, hz, map_zero]) hsymm
  have he : densityProfile (fun i ↦ conj (z i)) = fun σ ↦ conj (densityProfile z σ) := by
    ext σ : 1
    rw [densityProfile, densityProfile, map_sum]
  rw [he] at hc
  rw [← norm_modulate_densityProfile_sq hk hk' hz]
  exact hg.mul_norm_sq_le_dirichletKernel hH hψ (modulate_mem_orthogonal _ hz hsymm) hc

private theorem fourth_moment_le (j : ℕ) {c : ℂ} {R : ℝ}
    (hc : ∑ i ∈ D, (z i - c) = 0) (hR : 0 ≤ R)
    (hu : D.card * (∑ i ∈ D, ‖z i - c‖ ^ 4) ≤ R ^ 2)
    (hq : 3 * (∑ i ∈ D, ‖z i - c‖ ^ 2) ^ 2 ≤ R ^ 2) :
    ‖markedLayer D true j‖ * ‖(markedLayer D true j).modulate
      (fun σ ↦ (‖densityProfile z σ - j * c‖ ^ 2 : ℝ))‖ ≤ Nat.subsetVarianceCoeff D.card j * R := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Nat.subsetVarianceCoeff_nonneg _ _) hR)
  rw [mul_pow, mul_pow, norm_markedLayer_sq,
    norm_modulate_layer D j z c (fun a ↦ (‖a‖ ^ 2 : ℝ))]
  refine le_trans (le_of_eq ?_) (sum_powersetCard_norm_pow_four_le D j hc hu hq)
  refine congrArg ((D.card.choose j : ℝ) * ·) (sum_congr rfl fun A ha ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  ring

private theorem local_energy_le (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D)
    {c : ℂ} {R : ℝ} (hc : ∑ i ∈ D, (z i - c) = 0) (hR : 0 ≤ R)
    (hu : D.card * (∑ i ∈ D, ‖z i - c‖ ^ 4) ≤ R ^ 2)
    (hq : 3 * (∑ i ∈ D, ‖z i - c‖ ^ 2) ^ 2 ≤ R ^ 2) (j : ℕ) :
    ∑ A ∈ D.powersetCard j, sectorRow (H.dirichletKernel (densityProfile z)) true A ≤
      Nat.subsetVarianceCoeff D.card j * (‖H‖ * ((∑ i ∈ D, ‖z i - c‖ ^ 2) + R)) := by
  rw [sum_sectorRow_local (dirichletKernel_mem_supportedOperators hH z),
    ← dirichletKernel_sub_const _ _ (j * c)]
  refine (re_inner_dirichletKernel_le _ _ _).trans ?_
  rw [norm_modulate_layer_sq _ j z hc, mul_left_comm (Nat.subsetVarianceCoeff D.card j),
    mul_add (Nat.subsetVarianceCoeff D.card j)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (fourth_moment_le j hc hR hu hq)) (norm_nonneg _)

/-- Local variance and kurtosis control the energy cost of a density
mode. Both the profile and the operator may be centered independently. -/
theorem re_inner_dirichletKernel_le (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D)
    (hk : 0 < k) (hk' : k < Fintype.card V) (a : ℂ)
    {c : ℂ} {R : ℝ} (hc : ∑ i ∈ D, (z i - c) = 0) (hR : 0 ≤ R)
    (hu : D.card * (∑ i ∈ D, ‖z i - c‖ ^ 4) ≤ R ^ 2)
    (hq : 3 * (∑ i ∈ D, ‖z i - c‖ ^ 2) ^ 2 ≤ R ^ 2) :
    (⟪state V k, toEuclideanLin (H.dirichletKernel (densityProfile z)) (state V k)⟫_ℂ).re ≤
      pairCount (Fintype.card V) k * (‖H - a • 1‖ * ((∑ i ∈ D, ‖z i - c‖ ^ 2) + R)) := by
  have hs : H - a • 1 ∈ supportedOperators (fun _ : V ↦ Fin 2) D :=
    sub_mem hH (SMulMemClass.smul_mem a (one_mem _))
  have hl := isLocalOn_sectorRow (dirichletKernel_mem_supportedOperators hs z) true
  have h := hl.sum_powersetCard_le
    (mul_nonneg (norm_nonneg _) (add_nonneg (sum_nonneg (fun _ _ ↦ sq_nonneg _)) hR))
    (local_energy_le hs hc hR hu hq) (subset_univ _) k
  rw [dirichletKernel_sub_smul_one, sum_sectorRow _ true hk'.le, card_univ,
    Nat.subsetVarianceCoeff_eq_choose (by omega) hk] at h
  exact h

end MPSTensor.Dicke
