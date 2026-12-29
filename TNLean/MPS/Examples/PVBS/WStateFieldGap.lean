/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingPlateau
public import TNLean.MPS.Examples.PVBS.PVBSOpenSpectrum
public import TNLean.MPS.Examples.PVBS.PVBSPeriodicDispersion

/-!
# A nearest-neighbour W ground state with an exact inverse-square gap

At unit hopping the periodic parent plus a field charging each empty
site selects the W state. Its optimal field equals the open-chain gap
`1 - cos (π/N)`, and this is also the exact resulting many-body gap.
The project construction has two positive contractions per site and
matches the inverse-square order of the universal variational bound.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody ManyBody.Fermion Real Filter
open scoped ComplexOrder Topology

namespace MPSTensor

variable {N : ℕ} {μ δ : ℝ}

theorem Dicke.weight_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V] (σ : V → Fin 2) :
    Dicke.weight σ = 1 ↔ ∃ i, σ = SpinChain.singleDown i := by
  have he (i : V) : occupied (SpinChain.singleDown i) = {i} := by
    ext j
    simp [occupied, SpinChain.singleDown]
  change (occupied σ).card = 1 ↔ _
  rw [Finset.card_eq_one]
  exact exists_congr fun i ↦ by
    rw [← he i]
    exact (occupiedEquiv (V := V)).injective.eq_iff

/-- The W vector is the zero-momentum one-particle mode. -/
theorem Dicke.state_one_eq_oneMagnon (V : Type*) [Fintype V] [DecidableEq V] :
    Dicke.state V 1 = WithLp.toLp 2 (SpinChain.oneMagnon fun _ : V ↦ 1) := by
  ext σ
  change Dicke.amplitude V 1 σ = _
  simp only [Dicke.amplitude, Dicke.weight_eq_one_iff]
  split
  · rename_i he
    obtain ⟨i, rfl⟩ := he
    simp
  rename_i hn
  exact (SpinChain.oneMagnon_eq_zero_of_not_singleDown _ (not_exists.mp hn)).symm

theorem pvbsOpenGap_one (N : ℕ) : pvbsOpenGap 1 N = 1 - cos (π / N) := by
  norm_num [pvbsOpenGap]

theorem pvbsOpenGap_one_le_one (hN : 2 ≤ N) : pvbsOpenGap 1 N ≤ 1 := by
  rw [pvbsOpenGap_one]
  exact sub_le_self _ (cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (by positivity)).trans
    (by positivity), div_le_div_of_nonneg_left pi_pos.le (by positivity) (by exact_mod_cast hN)⟩)

theorem pvbsFieldCost_one (hN : 2 ≤ N) (μ : ℝ) :
    pvbsFieldCost 1 N μ 1 = μ * ((N : ℝ) - 1) := by
  have ht := pvbsRingThreshold_eq_sub 1 hN 0
  rw [pvbsRingThreshold_zero 1 hN, show pvbsRingSectorEnergy 1 N 0 = 0 by
    simp [pvbsRingSectorEnergy], sub_zero] at ht
  norm_num [pvbsFieldCost, ← ht, pvbsEffectiveHopping]

theorem pvbsRingCentre_one (N : ℕ) : pvbsRingCentre 1 N 1 = pvbsOpenGap 1 N := by
  norm_num [pvbsRingCentre, pvbsEffectiveHopping, pvbsOpenGap_one]

theorem pvbsRingHalfWidth_one (hN : 2 ≤ N) : pvbsRingHalfWidth 1 N 1 = pvbsOpenGap 1 N := by
  have h := (pvbsRingThreshold_pair 1 hN (by decide : 0 < 1)).1
  rw [Nat.sub_self, pvbsRingCentre_one, pvbsRingThreshold_zero 1 hN] at h
  norm_num [pvbsEffectiveHopping] at h
  linarith

/-- The first two-particle energy is twice the open-chain gap. -/
theorem pvbsRingSectorEnergy_two (hN : 2 ≤ N) :
    pvbsRingSectorEnergy 1 N 2 = 2 * pvbsOpenGap 1 N := by
  have ht := pvbsRingThreshold_eq_sub 1 hN 1
  rw [(pvbsRingThreshold_pair 1 hN (by decide : 0 < 1)).2, pvbsRingCentre_one,
    pvbsRingHalfWidth_one hN] at ht
  have he : pvbsRingSectorEnergy 1 N 1 = 0 := by
    simpa [pvbsFieldCost] using pvbsFieldCost_one hN 0
  rw [he, sub_zero] at ht
  exact ht.symm.trans (two_mul _).symm

variable [NeZero N]

/-- The unperturbed parent annihilates the W state at every length. -/
theorem state_one_mem_groundSpace_parentRingInteraction_pvbs (hN : 2 ≤ N) :
    Dicke.state (Fin N) 1 ∈ ManyBody.groundSpace
      (parentRingInteraction (pvbsTensor 1) 2 N).hamiltonian 0 := by
  rw [Dicke.state_one_eq_oneMagnon, mem_groundSpace_iff]
  have h := toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_fourierMode 1 0 hN 0
  norm_num [pvbsPeriodicDispersion, pvbsFourierMode] at h ⊢
  exact h

/-- The fixed W vector stays an eigenstate for every real field. -/
theorem state_one_mem_groundSpace_pvbsRingWithField (hN : 2 ≤ N) (μ : ℝ) :
    Dicke.state (Fin N) 1 ∈ ManyBody.groundSpace (pvbsRingWithField 1 N μ).hamiltonian
      (μ * ((N : ℝ) - 1)) := by
  have he := mem_groundSpace_iff_mulVec.mp
    (state_one_mem_groundSpace_parentRingInteraction_pvbs hN)
  rw [Complex.ofReal_zero, zero_smul] at he
  rw [mem_groundSpace_iff_mulVec, hamiltonian_pvbsRingWithField, addNumberPotential,
    add_mulVec, he, zero_add]
  funext σ
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  change _ * Dicke.amplitude _ 1 σ = _ * Dicke.amplitude _ 1 σ
  by_cases h : (occupied σ).card = 1
  · rw [h, Nat.cast_one]
  simp [Dicke.amplitude, show Dicke.weight σ ≠ 1 from h]

/-- **Necessary and sufficient gap test for the W ground state.**
Every positive gap is included, so the endpoints with degeneracy
are excluded without a separate hypothesis on the field. -/
theorem isGapped_groundSpace_w_iff (hN : 2 ≤ N) (hδ : 0 < δ) :
    (IsGapped (pvbsRingWithField 1 N μ).hamiltonian (μ * ((N : ℝ) - 1)) δ ∧
      ManyBody.groundSpace (pvbsRingWithField 1 N μ).hamiltonian (μ * ((N : ℝ) - 1)) =
        Submodule.span ℂ {Dicke.state (Fin N) 1}) ↔
      δ ≤ μ ∧ δ ≤ 2 * pvbsOpenGap 1 N - μ := by
  have he := state_one_mem_groundSpace_pvbsRingWithField hN μ
  have hn := Dicke.state_ne_zero (Fin N) (show 1 ≤ Fintype.card (Fin N) by simp; omega)
  have h := isGapped_and_finrank_pvbsRingWithField_iff_of_small_arg (q := 1) (μ := μ)
    (k := 1) (N := N) (by decide) hN hδ (by
      simp only [one_pow, Complex.arg_one, abs_zero]; positivity)
  rw [pvbsFieldCost_one hN, pvbsRingHalfWidth_one hN, pvbsRingCentre_one, le_sub_comm, abs_le] at h
  refine Iff.trans (and_congr Iff.rfl ?_) (h.trans ?_)
  · constructor
    · intro hs
      rw [hs, finrank_span_singleton hn]
    intro hr
    refine (Submodule.eq_of_le_of_finrank_le ?_
      (by rw [finrank_span_singleton hn, hr])).symm
    rwa [Submodule.span_singleton_le_iff_mem]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The midpoint field realizes the largest W gap in this family.
The exact gap is `1 - cos(π/N)`. -/
theorem optimal_w_field (hN : 2 ≤ N) :
    let μ := pvbsOpenGap 1 N
    let H := (pvbsRingWithField 1 N μ).hamiltonian
    let E := μ * ((N : ℝ) - 1)
    ManyBody.groundSpace H E = Submodule.span ℂ {Dicke.state (Fin N) 1} ∧
      ∀ δ : ℝ, IsGapped H E δ ↔ δ ≤ μ := by
  have hp := pvbsOpenGap_pos 1 hN
  have hg := (isGapped_groundSpace_w_iff (μ := pvbsOpenGap 1 N) hN hp).mpr ⟨le_rfl, by linarith⟩
  refine ⟨hg.2, fun δ ↦ ?_⟩
  constructor
  · intro h
    rcases le_or_gt δ 0 with hδ | hδ
    · exact hδ.trans hp.le
    exact ((isGapped_groundSpace_w_iff hN hδ).mp ⟨h, hg.2⟩).1
  intro h
  exact hg.1.mono h

end MPSTensor
