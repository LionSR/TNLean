/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateAchievable
public import TNLean.MPS.Examples.PVBS.WStateQuantization
import QICLean.ManyBody.Dynamics.LocalInteractionOperations

/-!
# The exact optimum for the nearest-neighbour W gap

Among arbitrary inhomogeneous interactions of range two and centred
norm budget `N/2`, the best possible gap at a unique W ground state is
`1 - cos θ`. The wave number is the unique root in `[π/N,π/(N-1)]` of

`cos (N θ/2) + (1 - cos θ)/2 * cos ((N/2 - 1) θ) = 0`.

The optimum is attained with one positive contraction per oriented
bond. The original terms need neither symmetry nor separate
Hermiticity. This is a project result.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody ManyBody.Fermion Real Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPSTensor.WState

open Dicke

variable {N : ℕ} {δ θ : ℝ}

/-- Wave numbers for simultaneous contact quantization and equality
of the vacuum and lowest two-particle excitation energies. -/
def IsOptimalAngle (N : ℕ) (θ : ℝ) : Prop :=
  θ ∈ Set.Icc (π / N) (π / (N - 1 : ℝ)) ∧ quantization N (1 - cos θ) θ = 0

theorem exists_optimalAngle (hN : 2 ≤ N) : ∃ θ, IsOptimalAngle N θ :=
  exists_quantization_of_continuous hN (g := fun θ ↦ 1 - cos θ)
    (by fun_prop) (sub_nonneg.mpr (cos_le_one _)) (by linarith [neg_one_le_cos (π / (N - 1 : ℝ))])

/-- The wave number realizing the optimum. Set to zero below two sites. -/
def optimalAngle (N : ℕ) : ℝ :=
  if h : 2 ≤ N then Classical.choose (exists_optimalAngle h) else 0

/-- Exact best gap at a unique W ground state, with one unit of
spectral width per site on average. -/
def optimalGap (N : ℕ) : ℝ := 1 - cos (optimalAngle N)

theorem optimalAngle_spec (hN : 2 ≤ N) : IsOptimalAngle N (optimalAngle N) := by
  rw [optimalAngle, dite_eq_left hN]
  exact Classical.choose_spec (exists_optimalAngle hN)

theorem IsOptimalAngle.lt (h : IsOptimalAngle N θ) (hN : 2 ≤ N) : π / N < θ := by
  refine h.1.1.lt_of_ne fun he ↦ ?_
  subst θ
  have hq := h.2
  rw [quantization_free hN] at hq
  have hp := pvbsOpenGap_pos 1 hN
  rw [pvbsOpenGap_one] at hp
  have hs := sin_pos_of_pos_of_lt_pi (by positivity : 0 < π / N)
    (div_lt_self pi_pos (by exact_mod_cast (show 1 < N from hN)))
  exact (mul_pos (half_pos hp) hs).ne' hq

theorem IsOptimalAngle.lt_gap (h : IsOptimalAngle N θ) (hN : 2 ≤ N) :
    pvbsOpenGap 1 N < 1 - cos θ := by
  rw [pvbsOpenGap_one]
  exact sub_lt_sub_left (cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (h.1.2.trans (endpoint_le_pi hN)) (h.lt hN)) _

theorem openGap_lt_optimalGap (hN : 2 ≤ N) : pvbsOpenGap 1 N < optimalGap N :=
  (optimalAngle_spec hN).lt_gap hN

theorem optimalGap_pos (hN : 2 ≤ N) : 0 < optimalGap N :=
  (pvbsOpenGap_pos 1 hN).trans (openGap_lt_optimalGap hN)

variable [NeZero N]

/-- Each particle starts at most one occupied bond. -/
theorem repulsion_le_number :
    repulsion N ≤ quadratic (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [repulsion, quadratic_one, Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
  intro σ
  rw [energy_one, sub_nonneg, Nat.cast_le]
  exact adjacentCount_le σ

/-- Raising the parameter by `d` raises the entire two-particle Hamiltonian
by at most `d`. The required spectral threshold rises by `2d`. -/
theorem pair_increment_le {α β : ℝ} (h : α ≤ β) :
    numberSector (kinetic N β) 2 ≤
      numberSector (kinetic N α) 2 + (β - α) • 1 := by
  have hl : kinetic N β ≤ kinetic N α +
      ((β - α) / 2) • quadratic (1 : Matrix (Fin N) (Fin N) ℂ) := by
    refine le_trans ?_ (add_le_add_right
      (smul_le_smul_of_nonneg_left repulsion_le_number (div_nonneg (sub_nonneg.mpr h)
        (by norm_num))) _)
    unfold kinetic
    exact le_of_eq (by module)
  have he := numberSector_mono 2 hl
  rwa [numberSector_add, numberSector_smul, numberSector_quadratic_one, smul_smul,
    Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he

/-- **Sharpness of every physical solution.** The candidate saturates
the two-particle inequality, and no larger charge can satisfy it. -/
theorem IsOptimalAngle.isGreatest (h : IsOptimalAngle N θ) (hN : 2 ≤ N) :
    IsGreatest {δ | Achievable N δ} (1 - cos θ) := by
  let α := 1 - cos θ
  have hh : (numberSector (kinetic N α) 2).IsHermitian := (kinetic_isHermitian N α).submatrix _
  have hx : θ ∈ Set.Icc 0 (π / (N - 1 : ℝ)) := ⟨(by positivity : 0 ≤ π / N).trans h.1.1, h.1.2⟩
  have he := isLeast_kinetic hN hx h.2
  refine ⟨(achievable_iff hN).mpr ⟨(pvbsOpenGap_pos 1 hN).trans (h.lt_gap hN),
    (smul_one_le_iff_of_isLeast hh he).mpr le_rfl⟩, ?_⟩
  intro β hβ
  by_contra! hlt
  have hu := ((achievable_iff hN).mp hβ).2
  have hl := LE.le.trans hu (pair_increment_le hlt.le)
  rw [← sub_le_iff_le_add, ← sub_smul] at hl
  have ha := (smul_one_le_iff_of_isLeast hh he).mp hl
  linarith

/-- **Exact optimal W gap.** The maximum is over all allowed
interaction families. No compactness or limiting construction is used. -/
theorem isGreatest_optimalGap (hN : 2 ≤ N) :
    IsGreatest {δ | Achievable N δ} (optimalGap N) :=
  (optimalAngle_spec hN).isGreatest hN

theorem achievable_iff_le (hN : 2 ≤ N) :
    Achievable N δ ↔ 0 < δ ∧ δ ≤ optimalGap N := by
  have hs : Achievable N (optimalGap N) := (isGreatest_optimalGap hN).1
  exact ⟨fun h ↦ ⟨h.1, (isGreatest_optimalGap hN).2 h⟩, fun h ↦ hs.mono h.1 h.2⟩

theorem isOptimalAngle_iff (hN : 2 ≤ N) : IsOptimalAngle N θ ↔ θ = optimalAngle N := by
  refine ⟨fun h ↦ ?_, fun he ↦ he.symm ▸ optimalAngle_spec hN⟩
  have he := (h.isGreatest hN).unique (isGreatest_optimalGap hN)
  unfold optimalGap at he
  have hi := (optimalAngle_spec hN).1
  have h₀ : 0 ≤ π / N := by positivity
  rcases lt_trichotomy θ (optimalAngle N) with ht | ht | ht
  · linarith [cos_lt_cos_of_nonneg_of_le_pi (h₀.trans h.1.1)
      (hi.2.trans (endpoint_le_pi hN)) ht]
  · exact ht
  linarith [cos_lt_cos_of_nonneg_of_le_pi (h₀.trans hi.1)
    (h.1.2.trans (endpoint_le_pi hN)) ht]

/-- The maximizing Hamiltonian is a repeated positive contraction,
and the actual spectral gap on its full spin space equals the optimum. -/
theorem optimal_interaction (hN : 2 ≤ N) :
    let Φ := Interaction.translationInvariant N (bond (optimalGap N))
    let E := referenceEnergy N (optimalGap N)
    (∀ i, 0 ≤ Φ.term i ∧ Φ.term i ≤ 1) ∧
      ManyBody.groundSpace Φ.hamiltonian E = Submodule.span ℂ {state (Fin N) 1} ∧
      ∀ γ : ℝ, IsGapped Φ.hamiltonian E γ ↔ γ ≤ optimalGap N := by
  have hp := optimalGap_pos hN
  have h := (feasible_iff_pairTest hN hp).mpr
    (((achievable_iff hN).mp (isGreatest_optimalGap hN).1).2)
  exact ⟨h.term_bounds hN hp.le, (h.exact_gap hN hp).2⟩

/-- Universal bound, allowing any index universe for the local terms. -/
theorem gap_le_optimalGap {ι : Type*} [Fintype ι] {S : ι → Finset (Fin N)}
    (Φ : Interaction (fun _ : Fin N ↦ Fin 2) S) (hN : 2 ≤ N)
    (hS : ∀ t, ZMod.FitsCyclicInterval (ZMod.finEquiv N).toEquiv (S t) 2)
    (hH : Φ.hamiltonian.IsHermitian) {E : ℝ} (hg : IsGapped Φ.hamiltonian E δ)
    (hw : ManyBody.groundSpace Φ.hamiltonian E = Submodule.span ℂ {state (Fin N) 1})
    (c : ι → ℂ) (hc : 2 * ∑ t, ‖Φ.term t - c t • 1‖ ≤ N) : δ ≤ optimalGap N := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact hδ.trans (optimalGap_pos hN).le
  have h := (feasible_of_unique Φ hN hS hH hδ hg hw c hc).2
  exact (isGreatest_optimalGap hN).2 (h.achievable hN hδ)


/-- **Sharp homogeneous inequality.** Arbitrary scalar shifts and
arbitrary total strength are allowed, including the zero-budget case.
The bound is attained by the optimal bond and its positive multiples. -/
theorem gap_mul_le {ι : Type*} [Fintype ι] {S : ι → Finset (Fin N)}
    (Φ : Interaction (fun _ : Fin N ↦ Fin 2) S) (hN : 2 ≤ N)
    (hS : ∀ t, ZMod.FitsCyclicInterval (ZMod.finEquiv N).toEquiv (S t) 2)
    (hH : Φ.hamiltonian.IsHermitian) {E : ℝ} (hg : IsGapped Φ.hamiltonian E δ)
    (hw : ManyBody.groundSpace Φ.hamiltonian E = Submodule.span ℂ {state (Fin N) 1})
    (c : ι → ℂ) : N * δ ≤ 2 * (∑ t, ‖Φ.term t - c t • 1‖) * optimalGap N := by
  let J := 2 * ∑ t, ‖Φ.term t - c t • 1‖
  have hn : (0 : ℝ) < N := by positivity
  have hp := optimalGap_pos hN
  have hJ : 0 ≤ J := by unfold J; positivity
  by_contra! hn'
  have hx : J / N < δ / optimalGap N := (div_lt_div_iff₀ hn hp).mpr (by
    unfold J
    linarith)
  obtain ⟨b, hb, hb'⟩ := exists_between hx
  have hb₀ := lt_of_le_of_lt (div_nonneg hJ hn.le) hb
  have hs : 0 < b⁻¹ := inv_pos.mpr hb₀
  have hc : 2 * ∑ i, ‖(b⁻¹ • Φ).term i - (↑(b⁻¹) * c i) • 1‖ ≤ N := by
    have hm : b⁻¹ * J ≤ N := (inv_mul_le_iff₀ hb₀).mpr ((div_lt_iff₀ hn).mp hb).le
    simpa only [J, LocalInteraction.smul_term, mul_smul, Complex.coe_smul, ← smul_sub,
      norm_smul, Real.norm_of_nonneg hs.le, ← Finset.mul_sum, mul_left_comm] using hm
  have he := gap_le_optimalGap (b⁻¹ • Φ) hN hS
    (by rw [LocalInteraction.hamiltonian_smul]; exact hH.smul (IsSelfAdjoint.all _))
    (E := b⁻¹ * E) (δ := b⁻¹ * δ)
    (by rw [LocalInteraction.hamiltonian_smul, ← Complex.coe_smul]; exact hg.smul hs)
    (by rw [LocalInteraction.hamiltonian_smul, ← Complex.coe_smul, groundSpace_smul hs.ne', hw])
    _ hc
  rw [inv_mul_le_iff₀ hb₀] at he
  rw [lt_div_iff₀ hp] at hb'
  exact hb'.not_ge he

/-- The maximizing positive contractions use the entire available
budget. No choice of individual scalar offsets lowers it. -/
theorem optimal_centered_cost (hN : 2 ≤ N) :
    let Φ := Interaction.translationInvariant N (bond (optimalGap N))
    IsLeast (Set.range fun c : Fin N → ℂ ↦ 2 * ∑ i, ‖Φ.term i - c i • 1‖) (N : ℝ) := by
  intro Φ
  obtain ⟨hb, hw, hg⟩ := optimal_interaction hN
  have hh := (Interaction.posSemidef_hamiltonian (Φ := Φ)
    (fun i ↦ nonneg_iff_posSemidef.mp (hb i).1)).isHermitian
  have hl (c : Fin N → ℂ) : (N : ℝ) ≤ 2 * ∑ i, ‖Φ.term i - c i • 1‖ := by
    refine le_of_mul_le_mul_right (gap_mul_le Φ hN ?_ hh
      ((hg _).mpr le_rfl) hw c) (optimalGap_pos hN)
    intro i
    exact (fitsCyclicInterval_iff_ringWindow hN).mpr ⟨i, by rw [map_ringWindow]⟩
  refine ⟨⟨fun _ ↦ 1 / 2, le_antisymm ?_ (hl _)⟩, ?_⟩
  · exact Φ.centered_budget_of_contractions hb (Fintype.card_fin N).le
  rintro _ ⟨c, rfl⟩
  exact hl c

end MPSTensor.WState
