/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeAdmissible
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# An attained optimal gap at each filling and interaction range

The set of Hamiltonians with a unique ground state need not be
closed. We work instead with a fixed projection and closed spectral
inequalities on a compact set of local terms and energies. Once a
single positive gap is feasible, the optimizer has the required
unique ground state. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real

namespace ManyBody

/-- Maximizing the gap for a fixed projection in a compact family.
Both energy and trial gap are restricted to compact sets. -/
theorem GapBounds.exists_maximum {α m : Type*} [TopologicalSpace α] [Fintype m] [DecidableEq m]
    {H : α → Matrix m m ℂ} (hH : Continuous H) (P : Matrix m m ℂ)
    {S : Set α} {B D : Set ℝ} (hs : IsCompact S) (hb : IsCompact B) (hd : IsCompact D)
    {a : α} {E δ : ℝ} (ha : a ∈ S) (he : E ∈ B) (hδ : δ ∈ D)
    (hf : GapBounds (H a) P E δ) :
    ∃ x ∈ S, ∃ b ∈ B, ∃ d ∈ D, GapBounds (H x) P b d ∧
      ∀ y ∈ S, ∀ c ∈ B, ∀ e ∈ D, GapBounds (H y) P c e → e ≤ d := by
  let A := {p : α × ℝ × ℝ | GapBounds (H p.1) P p.2.1 p.2.2}
  have hc : IsClosed A := by
    have heq : A = {p : α × ℝ × ℝ | H p.1 * P = p.2.1 • P} ∩
        {p | p.2.1 • (1 : Matrix m m ℂ) + p.2.2 • (1 - P) ≤ H p.1} := by
      ext x
      exact ⟨fun h ↦ ⟨GapBounds.eigen h, GapBounds.lower h⟩, fun h ↦ ⟨h.1, h.2⟩⟩
    rw [heq]
    exact (isClosed_eq ((hH.comp continuous_fst).mul continuous_const)
      (by fun_prop)).inter (isClosed_le (by fun_prop) (hH.comp continuous_fst))
  obtain ⟨⟨x, b, d⟩, ⟨⟨hx, hb', hd'⟩, hg⟩, hm⟩ :=
    ((hs.prod (hb.prod hd)).inter_right hc).exists_isMaxOn
      ⟨(a, E, δ), ⟨ha, he, hδ⟩, hf⟩ (continuous_snd.snd.continuousOn)
  exact ⟨x, hx, b, hb', d, hd', hg,
    fun y hy c hc e he h ↦ hm (a := (y, c, e)) ⟨⟨hy, hc, he⟩, h⟩⟩

/-- The ground energy of a sum of positive contractions is between
zero and the number of terms. -/
theorem Interaction.RealizesGap.energy_bounds {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {T : ι → Finset V} {Φ : Interaction X T} {ψ : Config X → ℂ} {E δ : ℝ}
    (h : Φ.RealizesGap ψ E δ) : E ∈ Set.Icc (0 : ℝ) (Fintype.card ι) := by
  have hp := Interaction.posSemidef_hamiltonian (Φ := Φ)
    fun i ↦ Matrix.nonneg_iff_posSemidef.mp (h.nonneg i)
  have hu : Φ.hamiltonian ≤ ∑ _i : ι, (1 : Matrix (Config X) (Config X) ℂ) :=
    sum_le_sum fun i _ ↦ h.le_one i
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at hu
  obtain ⟨i, rfl⟩ := (groundSpace_ne_bot_iff_exists_eigenvalue hp.isHermitian E).mp h.gap.1
  refine ⟨hp.eigenvalues_nonneg i, ?_⟩
  have h0 : (0 : Matrix (Config X) (Config X) ℂ).IsHermitian := isHermitian_zero
  simpa only [h0.eigenvalues_eq_zero_iff.mpr rfl, Pi.zero_apply, zero_add] using
    hp.isHermitian.eigenvalues_le_add h0 (w := Fintype.card ι) (by simpa using hu) i

end ManyBody

namespace MPSTensor.Dicke

variable {N k L R : ℕ} [NeZero N] {δ : ℝ}

/-- The optimal positive gap with the given filling and range, set
to zero when no positive gap exists. -/
def maximumGap (N k L : ℕ) [NeZero N] : ℝ :=
  sSup {δ : ℝ | AdmitsGap N k L δ}

private theorem AdmitsGap.in_box (h : AdmitsGap N k L δ) (hk : k ≤ N) (hL : L ≤ N) :
    ∃ A ∈ Set.Icc (0 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) 1,
      ∃ E ∈ Set.Icc (0 : ℝ) N, δ ∈ Set.Icc (0 : ℝ) L ∧
        GapBounds (Interaction.translationInvariant N A).hamiltonian
          (stateProjection (Fin N) k) E δ := by
  obtain ⟨A, E, hp, hu, _, _, ha⟩ := h.exists_symmetric hk hL
  exact ⟨A, ⟨hp, hu⟩, E, by simpa using ha.energy_bounds, ⟨h.1.le, h.le_range hk hL⟩,
    (gapBounds_stateProjection_iff (by simpa : k ≤ Fintype.card (Fin N)) h.1).mpr
      ⟨Interaction.isHermitian_hamiltonian ha.isHermitian, ha.gap, ha.ground⟩⟩

/-- **Attainment**, even though uniqueness alone is not a closed constraint. -/
theorem AdmitsGap.isGreatest (h : AdmitsGap N k L δ) (hk : k ≤ N) (hL : L ≤ N) :
    IsGreatest {γ | AdmitsGap N k L γ} (maximumGap N k L) := by
  have hc : IsCompact (Set.Icc (0 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) 1) := by
    refine (isCompact_closedBall 0 1).of_isClosed_subset isClosed_Icc fun A ha ↦ ?_
    simpa [Metric.mem_closedBall] using (CStarAlgebra.norm_le_one_iff_of_nonneg A ha.1).mpr ha.2
  obtain ⟨A, ha, E, he, hd, hg⟩ := h.in_box hk hL
  obtain ⟨B, hb, F, _, γ, _, hγ, hm⟩ := GapBounds.exists_maximum
    (Interaction.continuous_hamiltonian_translationInvariant (α := Fin 2) L N)
    (stateProjection (Fin N) k) hc isCompact_Icc isCompact_Icc ha he hd hg
  have hp := h.1.trans_le (hm A ha E he δ hd hg)
  have hl : IsGreatest {d | AdmitsGap N k L d} γ := by
    constructor
    · obtain ⟨_, hgap, hgs⟩ :=
        (gapBounds_stateProjection_iff (by simpa : k ≤ Fintype.card (Fin N)) hp).mp hγ
      exact admitsGap_of_translationInvariant hL hp (A := B) (E := F)
        ⟨Interaction.translationInvariant_term_nonneg hb.1,
          Interaction.translationInvariant_term_le_one hb.2, hgap, hgs⟩
    · rintro d (h : AdmitsGap N k L d)
      obtain ⟨C, hc, G, he, hd, hg⟩ := h.in_box hk hL
      exact hm C hc G he d hd hg
  rwa [maximumGap, hl.csSup_eq]

theorem AdmitsGap.le_maximumGap (h : AdmitsGap N k L δ) (hk : k ≤ N) (hL : L ≤ N) :
    δ ≤ maximumGap N k L := (h.isGreatest hk hL).2 h

/-- The maximum is attained by an identical reflection-symmetric,
number-conserving positive contraction on every cyclic window. -/
theorem exists_maximumGap (h : AdmitsGap N k L δ) (hk : k ≤ N) (hL : L ≤ N) :
    ∃ (A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) (E : ℝ), 0 ≤ A ∧ A ≤ 1 ∧
      permuteSites Fin.revPerm A = A ∧ (∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) ∧
      (Interaction.translationInvariant N A).RealizesGap
        (amplitude (Fin N) k) E (maximumGap N k L) :=
  AdmitsGap.exists_symmetric (h.isGreatest hk hL).1 hk hL

/-- Sharp zero/positive dichotomy at nontrivial fillings. -/
theorem maximumGap_pos_iff (hk : 0 < k) (hkN : k < N) (hL : L ≤ N) :
    0 < maximumGap N k L ↔ min k (N - k) < L := by
  rw [← exists_admitsGap_iff hk hkN]
  constructor
  · intro hp
    by_contra hn
    have he : {δ | AdmitsGap N k L δ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ hn ⟨_, h⟩
    rw [maximumGap, he, Real.sSup_empty] at hp
    exact lt_irrefl _ hp
  · rintro ⟨δ, h⟩
    exact h.1.trans_le (h.le_maximumGap hkN.le hL)

/-- The permitted gaps form the half-open interval ending at the optimum. -/
theorem admitsGap_iff_le_maximumGap (hk : k ≤ N) (hL : L ≤ N) :
    AdmitsGap N k L δ ↔ 0 < δ ∧ δ ≤ maximumGap N k L := by
  refine ⟨fun h ↦ ⟨h.1, h.le_maximumGap hk hL⟩, ?_⟩
  rintro ⟨hp, hle⟩
  by_cases h : ∃ d, AdmitsGap N k L d
  · obtain ⟨d, hd⟩ := h
    exact AdmitsGap.mono (hd.isGreatest hk hL).1 hp hle
  have he : {γ | AdmitsGap N k L γ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hx ↦ h ⟨_, hx⟩
  rw [maximumGap, he, Real.sSup_empty] at hle
  exact (hp.not_ge hle).elim

/-- The empty feasible set is assigned value zero. -/
theorem maximumGap_nonneg (N k L : ℕ) [NeZero N] : 0 ≤ maximumGap N k L :=
  Real.sSup_nonneg fun _ (h : AdmitsGap N k L _) ↦ h.1.le

/-- A nonnegative upper bound valid for every admissible gap also
bounds the optimum, including when no positive gap is achievable. -/
theorem maximumGap_le (hk : k ≤ N) (hL : L ≤ N) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ δ, AdmitsGap N k L δ → δ ≤ u) : maximumGap N k L ≤ u := by
  rcases le_or_gt (maximumGap N k L) 0 with hp | hp
  · exact hp.trans hu
  exact h _ ((admitsGap_iff_le_maximumGap hk hL).mpr ⟨hp, le_rfl⟩)

theorem maximumGap_mono (hk : k ≤ N) (hl : L ≤ R) (hr : R ≤ N) :
    maximumGap N k L ≤ maximumGap N k R := by
  by_contra! h
  have hp : 0 < maximumGap N k L := by
    refine lt_of_le_of_lt ?_ h
    exact Real.sSup_nonneg fun _ (ha : AdmitsGap N k R _) ↦ ha.1.le
  have hle := (admitsGap_iff_le_maximumGap hk (hl.trans hr)).mpr ⟨hp, le_rfl⟩
  exact h.not_ge ((hle.range_mono hl).le_maximumGap hk hr)

open Fin.CommRing in
/-- The full-range upper bound is exact at every size, including
odd rings. -/
theorem maximumGap_full (hkN : k ≤ N) : maximumGap N k N = N := by
  let A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := 1 - stateProjection (Fin N) k
  have hk : k ≤ Fintype.card (Fin N) := by simpa using hkN
  have hP : IsStarProjection (stateProjection (Fin N) k) := by
    exact isStarProjection_stateProjection hk
  have hA : 0 ≤ A := hP.one_sub.nonneg
  have hA' : A ≤ 1 := sub_le_self _ hP.nonneg
  have hgap : GapBounds A (stateProjection (Fin N) k) 0 1 := by
    constructor
    · rw [zero_smul]
      exact hP.one_sub_mul_self
    · simp [A]
  obtain ⟨_, hg, hs⟩ := (gapBounds_stateProjection_iff hk one_pos).mp hgap
  let Φ : Interaction (fun _ : Fin N ↦ Fin 2) (fun _ : Unit ↦ univ) :=
    ⟨fun _ ↦ A, fun _ ↦ by simp⟩
  have he : Φ.hamiltonian = A := by simp [Φ, LocalInteraction.hamiltonian]
  have hf : Φ.RealizesGap (amplitude (Fin N) k) 0 1 :=
    ⟨fun _ ↦ hA, fun _ ↦ hA', by rwa [he], by rw [he]; exact hs⟩
  have ht (u : Unit) : ZMod.FitsCyclicInterval (ZMod.finEquiv N).toEquiv
      (univ : Finset (Fin N)) N := by
    refine (fitsCyclicInterval_iff_ringWindow le_rfl).mpr ⟨0, ?_⟩
    rw [map_ringWindow]
    intro i _
    exact mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, by simp⟩
  have hN := NeZero.pos N
  have ha := admitsGap_of_realizesGap ht hf one_pos
    (s := N) (by positivity) (by simp)
  rw [mul_one] at ha
  have hm : AdmitsGap N k N (maximumGap N k N) := (ha.isGreatest hkN le_rfl).1
  exact (hm.le_range hkN le_rfl).antisymm (ha.le_maximumGap hkN le_rfl)

end MPSTensor.Dicke
