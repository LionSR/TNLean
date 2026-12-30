/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeSymmetrization
public import TNLean.MPS.ParentHamiltonian.Gap.Centering
public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Realization
import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Ring
import TNLean.MPS.Examples.PVBS.DickeRange
import TNLean.MPS.Examples.PVBS.DickeCubicGap

/-!
# Attainable gaps for Dicke states

We fix the total centered width at most `N`. Every positive gap
realizable by any Hermitian sum with that width can be obtained by
translating just one reflection-invariant, number-conserving positive
contraction. We also give a way to use fewer, stronger terms and the
exact threshold for a nonempty feasible set. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody Fin.CommRing
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real

namespace MPSTensor.Dicke

/-- Positive gaps obtainable with a given range and a total centered
width at most the number of sites, without local symmetry requirements. -/
def AdmitsGap (N k L : ℕ) [NeZero N] (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset (Fin N))
    (Φ : Interaction (fun _ : Fin N ↦ Fin 2) T) (c : ι → ℂ) (E : ℝ),
    (∀ t, ZMod.FitsCyclicInterval (ZMod.finEquiv N).toEquiv (T t) L) ∧
    2 * ∑ t, ‖Φ.term t - c t • 1‖ ≤ N ∧ Φ.hamiltonian.IsHermitian ∧
    IsGapped Φ.hamiltonian E δ ∧
    ManyBody.groundSpace Φ.hamiltonian E = Submodule.span ℂ {state (Fin N) k}

variable {N k L R : ℕ} [NeZero N] {E δ γ : ℝ}

theorem AdmitsGap.mono (h : AdmitsGap N k L δ) (hγ : 0 < γ) (hle : γ ≤ δ) :
    AdmitsGap N k L γ := by
  obtain ⟨_, ι, hf, S, Φ, c, F, hs, hc, hH, hg, hw⟩ := h
  exact ⟨hγ, ι, hf, S, Φ, c, F, hs, hc, hH, hg.mono hle, hw⟩

theorem AdmitsGap.range_mono (h : AdmitsGap N k L δ) (hL : L ≤ R) :
    AdmitsGap N k R δ := by
  obtain ⟨hp, ι, hf, S, Φ, c, F, hs, hc, hH, hg, hw⟩ := h
  refine ⟨hp, ι, hf, S, Φ, c, F, fun t ↦ ?_, hc, hH, hg, hw⟩
  obtain ⟨a, ha⟩ := hs t
  exact ⟨a, ha.trans (image_mono _ (Finset.range_mono hL))⟩

/-- Every positive contraction on a window can be repeated within budget. -/
theorem admitsGap_of_translationInvariant (hL : L ≤ N) (hδ : 0 < δ)
    {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}
    (h : (Interaction.translationInvariant N A).RealizesGap (amplitude (Fin N) k) E δ) :
    AdmitsGap N k L δ := by
  refine ⟨hδ, Fin N, inferInstance, _, Interaction.translationInvariant N A,
    fun _ ↦ 1 / 2, E, ?_, Interaction.centered_budget_of_contractions _
      (fun i ↦ ⟨h.nonneg i, h.le_one i⟩) (Fintype.card_fin _).le,
      Interaction.isHermitian_hamiltonian h.isHermitian, h.gap, h.ground⟩
  intro i
  exact (fitsCyclicInterval_iff_ringWindow hL).mpr ⟨i, by rw [map_ringWindow]⟩

/-- Scale a realization by the available width per term. In particular
a sparse construction with `n` terms gains a factor `N / n`. -/
theorem admitsGap_of_realizesGap {ι : Type} [Fintype ι] {T : ι → Finset (Fin N)}
    {Φ : Interaction (fun _ : Fin N ↦ Fin 2) T}
    (hT : ∀ i, ZMod.FitsCyclicInterval (ZMod.finEquiv N).toEquiv (T i) L)
    (h : Φ.RealizesGap (amplitude (Fin N) k) E δ) (hδ : 0 < δ)
    {s : ℝ} (hs : 0 < s) (hcost : s * Fintype.card ι ≤ N) :
    AdmitsGap N k L (s * δ) := by
  have hh := Interaction.isHermitian_hamiltonian h.isHermitian
  refine ⟨mul_pos hs hδ, ι, inferInstance, T, s • Φ, fun _ ↦ (s : ℂ) * (1 / 2),
    s * E, hT, ?_, ?_, ?_, ?_⟩
  · have hb := Interaction.centered_budget_of_contractions Φ
      (fun i ↦ ⟨h.nonneg i, h.le_one i⟩) le_rfl
    simpa only [LocalInteraction.smul_term, mul_smul, Complex.coe_smul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hs.le, ← Finset.mul_sum, mul_left_comm] using
      (mul_le_mul_of_nonneg_left hb hs.le).trans hcost
  · rw [LocalInteraction.hamiltonian_smul]
    exact hh.smul (IsSelfAdjoint.all _)
  · rw [LocalInteraction.hamiltonian_smul, ← Complex.coe_smul]
    exact h.gap.smul hs
  · rw [LocalInteraction.hamiltonian_smul, ← Complex.coe_smul, groundSpace_smul hs.ne']
    exact h.ground

/-- Symmetry reduction at an arbitrary filling and range. -/
theorem AdmitsGap.exists_symmetric (h : AdmitsGap N k L δ) (hk : k ≤ N) (hL : L ≤ N) :
    ∃ (A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) (F : ℝ), 0 ≤ A ∧ A ≤ 1 ∧
      permuteSites Fin.revPerm A = A ∧ (∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) ∧
      (Interaction.translationInvariant N A).RealizesGap (amplitude (Fin N) k) F δ := by
  obtain ⟨hp, _, _, _, Φ, c, E, hT, hc, hh, hg, hs⟩ := h
  have hk' : k ≤ Fintype.card (Fin N) := by simpa
  obtain ⟨A, F, h₀, h₁, hr, hn, ha⟩ := exists_symmetric_of_gapBounds Φ hL hT hh
    ((gapBounds_stateProjection_iff hk' hp).mpr ⟨hh, hg, hs⟩) c (b := 1) (by simpa using hc)
  rw [one_smul] at h₁
  obtain ⟨_, hgap, hground⟩ := (gapBounds_stateProjection_iff hk' hp).mp ha
  exact ⟨A, F, h₀, h₁, hr, hn, Interaction.translationInvariant_term_nonneg h₀,
    Interaction.translationInvariant_term_le_one h₁, hgap, hground⟩

/-- A unique ground line cannot have a larger gap than the range.
This improves the cubic estimate at large interaction lengths. -/
theorem AdmitsGap.le_range (h : AdmitsGap N k L δ) (hk : k ≤ N) (hL : L ≤ N) : δ ≤ L := by
  obtain ⟨A, F, _, _, _, _, ha⟩ := h.exists_symmetric hk hL
  let v : Fin N := 0
  let D := SiteExtension.activeSites (SiteExtension.exceptSite v)
  have hsize : 2 ≤ Fintype.card (ComplConfig (fun _ : Fin N ↦ Fin 2) D) := by
    have hv : v ∉ D := by simp [D, SiteExtension.activeSites_exceptSite]
    simpa using SiteExtension.card_le_card_complConfig (X := fun _ ↦ Fin 2) hv
  by_contra! hgt
  have hd := Interaction.dvd_finrank_of_incidentWeight_lt ha.isHermitian
    (D := D) (ℓ := 0) (r := fun _ ↦ 1)
    (fun i ↦ by simpa using ha.nonneg i) (fun i ↦ by simpa using ha.le_one i) ha.gap (by
      rw [sub_zero, incidentWeight_exceptSite, sum_ringWindow_incident hL, mul_one]
      exact hgt)
  rw [ha.finrank] at hd
  exact (by omega : ¬ 2 ≤ (1 : ℕ)) (hsize.trans (Nat.le_of_dvd one_pos hd))

/-- Uniform cubic upper bound in the normalized problem. -/
theorem AdmitsGap.cubic (h : AdmitsGap N k L δ) (hk : 0 < k) (hkN : k < N) :
    6 * δ * (N : ℝ) ^ 2 ≤ (1 + √3) * π ^ 2 * L * (L ^ 2 - 1) := by
  obtain ⟨_, _, _, _, Φ, c, _, ht, hc, hh, hg, hs⟩ := h
  have hb := gap_mul_sq_le_cubic_of_unique (ZMod.finEquiv N).toEquiv hk hkN
    hh hg hs c ht (J := 1 / 2) (by linarith)
  linarith

/-- The exact range threshold is unchanged by imposing the width budget. -/
theorem exists_admitsGap_iff (hk : 0 < k) (hkN : k < N) :
    (∃ δ, AdmitsGap N k L δ) ↔ min k (N - k) < L := by
  constructor
  · rintro ⟨_, hp, _, _, _, Φ, _, _, ht, _, hh, hg, hs⟩
    exact min_lt_range_of_unique _ ht hk hkN (hg.posSemidef_sub_ground hh hp.le) hs
  · intro h
    obtain ⟨ι, hι, T, Φ, E, δ, ht, hp, hd, hg, hs⟩ :=
      (exists_unique_ring_groundState_iff.{0} (ZMod.finEquiv N).toEquiv hk hkN).mpr h
    let s := 1 / ((Fintype.card ι : ℝ) + 1)
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hcost : s * Fintype.card ι ≤ 1 := by
      unfold s
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨_, admitsGap_of_realizesGap ht
      ⟨fun i ↦ (hp i).1, fun i ↦ (hp i).2, hg, hs⟩ hd (s := s)
      (by unfold s; positivity) (hcost.trans hN)⟩

end MPSTensor.Dicke
