/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateReduction
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberOrder

/-!
# The W optimization problem is a two-particle problem

At the proposed gap, the vacuum has exactly the threshold energy.
The only test needed is the compression to weight two. Indeed, its
upper bound on the gap is already small enough to control every
larger count by the monotonicity of the free addition energies. The
one-particle sector is controlled by its own excitation gap.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Real
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N k : ℕ} {δ : ℝ}

local notation "η" => pvbsOpenGap (1 : ℂ) N

private theorem sector_one (hN : 2 ≤ N) : pvbsRingSectorEnergy 1 N 1 = 0 := by
  simpa [pvbsFieldCost] using pvbsFieldCost_one hN 0

/-- Convexity with the exact two-particle energy controls all higher
fillings, without a continuum approximation. -/
theorem sector_lower (hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    2 * ((k : ℝ) - 1) * η ≤ pvbsRingSectorEnergy 1 N k := by
  induction k, hk using Nat.le_induction with
  | base => simp [sector_one hN]
  | succ j hj ih =>
    have h := monotoneOn_pvbsRingThreshold 1 hN (show 1 ∈ Set.Iio N from hN)
      (show j ∈ Set.Iio N from hkN) hj
    rw [pvbsRingThreshold_eq_sub 1 hN, pvbsRingThreshold_eq_sub 1 hN,
      pvbsRingSectorEnergy_two hN, sector_one hN] at h
    push_cast
    linarith [ih (by omega)]

theorem eta_le_half (hN : 3 ≤ N) : η ≤ 1 / 2 := by
  have h := cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ π / N)
    (by linarith [pi_pos] : π / 3 ≤ π)
    (div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hN))
  rw [cos_pi_div_three] at h
  rw [pvbsOpenGap_one]
  linarith

variable [NeZero N]

local notation "H₀" => LocalInteraction.hamiltonian (parentRingInteraction (pvbsTensor 1) 2 N)
local notation "D" => stateProjection (Fin N)
local notation "Q" => quadratic (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Kinetic energy plus a nearest-neighbour pair repulsion, with no
chemical potential. -/
def kinetic (N : ℕ) [NeZero N] (δ : ℝ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (parentRingInteraction (pvbsTensor 1) 2 N).hamiltonian + (δ / 2) • repulsion N

/-- The two-particle test uses a matrix of size `N.choose 2`. -/
def PairTest (N : ℕ) [NeZero N] (δ : ℝ) : Prop :=
  (2 * δ) • (1 : Matrix _ _ ℂ) ≤ numberSector (kinetic N δ) 2

theorem emptyBonds_eq :
    emptyBonds N = (N : ℝ) • 1 - (2 : ℝ) • Q + repulsion N := by
  rw [emptyBonds, repulsion, quadratic_one, ← Complex.coe_smul, smul_one_eq_diagonal,
    ← diagonal_smul, diagonal_sub, diagonal_add]
  congr 1
  funext σ
  simp [energy_one, Complex.real_smul]
  rfl

/-- **Affine operator test.** The feasible gaps are given by a single
operator inequality whose left side is linear in the gap. -/
theorem feasible_iff_le (hN : 2 ≤ N) :
    Feasible N δ ↔ δ • (Q - D 1) ≤ kinetic N δ := by
  have he : (Interaction.translationInvariant N (bond δ)).hamiltonian -
      (referenceEnergy N δ • 1 + δ • (1 - D 1)) = kinetic N δ - δ • (Q - D 1) := by
    rw [hamiltonian_bond hN, emptyBonds_eq, referenceEnergy, kinetic]
    module
  rw [← sub_nonneg, ← he, sub_nonneg]
  exact ⟨fun h ↦ h.lower, fun h ↦ ⟨bond_mul_one hN δ, h⟩⟩

theorem numberSector_stateProjection_of_ne {V : Type*} [Fintype V] {j : ℕ} (h : k ≠ j) :
    numberSector (stateProjection V j) k = 0 := by
  ext σ τ
  have he : weight σ.val = k := σ.property
  simp [numberSector, stateProjection_apply, he, h]

theorem Feasible.pairTest (h : Feasible N δ) (hN : 2 ≤ N) : PairTest N δ := by
  have h' := numberSector_mono 2 ((feasible_iff_le hN).mp h)
  rw [numberSector_smul, numberSector_sub, numberSector_quadratic_one,
    numberSector_stateProjection_of_ne (by decide : 2 ≠ 1), sub_zero, smul_smul, mul_comm,
    Nat.cast_ofNat] at h'
  exact h'

/-- A first sharp-order upper bound using the repulsion as a
subprojection of the free parent term. -/
theorem PairTest.mul_bound (h : PairTest N δ) (hN : 2 ≤ N) (hδ : 0 ≤ δ) :
    δ * (1 - η / 2) ≤ η := by
  have hh := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor 1) 2 N).isHermitian
  have hl : kinetic N δ ≤ (1 + δ / 2) • H₀ := by
    rw [kinetic, add_smul, one_smul]
    exact add_le_add_right (smul_le_smul_of_nonneg_left (repulsion_le_parent hN)
      (by positivity)) _
  have hm := LE.le.trans h (numberSector_mono 2 hl)
  have hd : 0 < 1 + δ / 2 := by positivity
  rw [numberSector_smul] at hm
  have he : (2 * δ / (1 + δ / 2)) • (1 : Matrix _ _ ℂ) ≤ numberSector H₀ 2 := by
    refine le_of_smul_le_smul_left ?_ hd
    rw [smul_smul, mul_div_cancel₀ _ hd.ne']
    exact hm
  have hb := (smul_one_le_iff_of_isLeast (hh.submatrix _)
    (isLeast_numberSector_parentRingInteraction_pvbs 1 hN hN)).mp he
  rw [pvbsRingSectorEnergy_two hN, div_le_iff₀ hd] at hb
  linarith

theorem PairTest.le_two_mul (h : PairTest N δ) (hN : 2 ≤ N) (hδ : 0 ≤ δ) : δ ≤ 2 * η := by
  nlinarith [h.mul_bound hN hδ, pvbsOpenGap_one_le_one hN]

theorem PairTest.le_sector (h : PairTest N δ) (hδ : 0 ≤ δ) (hk : 3 ≤ k) (hkN : k ≤ N) :
    δ * k ≤ pvbsRingSectorEnergy 1 N k := by
  have hn : 3 ≤ N := hk.trans hkN
  have hN : 2 ≤ N := by omega
  have ha : 3 * δ ≤ 4 * η := by nlinarith [h.mul_bound hN hδ, eta_le_half hn]
  have ht : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ (sector_lower hN (by omega) hkN)
  nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    mul_le_mul_of_nonneg_right ht (pvbsOpenGap_pos 1 hN).le]

private theorem one_bound (hN : 2 ≤ N) (hδ : 0 < δ) (hd : δ ≤ 2 * η) :
    δ • (1 - numberSector (D 1) 1) ≤ numberSector H₀ 1 := by
  have hk : 1 ≤ N := by omega
  have h₁ : 1 ≤ Fintype.card (Fin N) := by simpa using hk
  have hg : IsGapped (numberSector H₀ 1) 0 δ := by
    rw [← sector_one hN, isGapped_numberSector_parentRingInteraction_pvbs_iff 1 hN hk]
    intro _ _ _
    norm_num [pvbsRingSpacing, pi_pos.ne]
    rw [pvbsOpenGap_one] at hd
    have hp := pvbsOpenGap_pos 1 hN
    have hu := pvbsOpenGap_one_le_one hN
    rw [pvbsOpenGap_one] at hp hu
    nlinarith [sin_sq_add_cos_sq (π / N)]
  have hr : Module.finrank ℂ (ManyBody.groundSpace (numberSector H₀ 1) 0) = 1 := by
    rw [← sector_one hN, finrank_groundSpace_numberSector_parentRingInteraction_pvbs 1 hN hk]
    norm_num [pvbsRingSectorMultiplicity, pi_pos.ne]
  have hh := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor 1) 2 N).isHermitian
  have hs : normalizedState (Fin N) 1 ∈ ManyBody.groundSpace H₀ 0 :=
    Submodule.smul_mem _ _ (state_one_mem_groundSpace_parentRingInteraction_pvbs hN)
  have he := gapBounds_subtype_of_finrank_one (fun σ ↦ (occupied σ).card = 1)
    hh (norm_normalizedState h₁) (fun σ h ↦ by
      simp [normalizedState, state, amplitude, show weight σ ≠ 1 from h]) hs hδ hg hr
  simpa only [zero_smul, zero_add, numberSector, stateProjection] using he.lower

/-- **Exact reduction to two particles.** There is no unresolved
condition on any other charge sector. -/
theorem feasible_iff_pairTest (hN : 2 ≤ N) (hδ : 0 < δ) : Feasible N δ ↔ PairTest N δ := by
  refine ⟨fun h ↦ h.pairTest hN, fun h ↦ (feasible_iff_le hN).mpr ?_⟩
  have hp : H₀ ≤ kinetic N δ :=
    le_add_of_nonneg_right (smul_nonneg (by positivity) (repulsion_nonneg N))
  have hd := h.le_two_mul hN hδ.le
  refine (le_iff_numberSector ?_).mpr ?_
  · intro σ τ hn
    have hh : H₀ σ τ = 0 := eq_zero_of_parity_quadratic (fun _ he ↦
      ⟨_, fun _ hx ↦ hamiltonian_parentRingInteraction_pvbs_eq_quadratic 1 hN he hx⟩) hn
    have hs : σ ≠ τ := fun e ↦ hn (by rw [e])
    have hw : weight σ ≠ weight τ := hn
    simp only [Matrix.smul_apply, Matrix.sub_apply, quadratic_one, diagonal_apply,
      ite_eq_right hs, stateProjection_apply,
      ite_eq_right (fun e : weight σ = 1 ∧ weight τ = 1 ↦ hw (e.1.trans e.2.symm)),
      kinetic, Matrix.add_apply, hh, repulsion, sub_zero, smul_zero, add_zero]
  intro j hj
  rw [Fintype.card_fin] at hj
  rw [numberSector_smul, numberSector_sub, numberSector_quadratic_one]
  by_cases hj₁ : j = 1
  · subst j
    rw [Nat.cast_one, one_smul]
    exact (one_bound hN hδ hd).trans (numberSector_mono 1 hp)
  rw [numberSector_stateProjection_of_ne hj₁, sub_zero, smul_smul]
  by_cases hj₂ : j = 2
  · subst j
    rw [Nat.cast_ofNat, mul_comm]
    exact h
  refine le_trans ?_ (numberSector_mono j hp)
  have hh := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor 1) 2 N).isHermitian
  apply (smul_one_le_iff_of_isLeast (hh.submatrix _)
    (isLeast_numberSector_parentRingInteraction_pvbs 1 hN hj)).mpr
  rcases eq_zero_or_pos j with rfl | hj₀
  · simp [pvbsRingSectorEnergy]
  exact h.le_sector hδ.le (by omega) hj

end MPSTensor.WState
