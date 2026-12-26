/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.Interpolation
public import QICLean.Analysis.Gevrey.InterpolatedInverse
public import QICLean.Analysis.Gevrey.Reparametrization
public import QICLean.Spectral.Adiabatic.Gevrey
public import QICLean.ManyBody.Hamiltonian.KernelGap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The staged Hamiltonian paths

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Eqs. (7)–(9), (12).
The filters `Q_1, …, Q_N` are switched on one after the other. In the `n`-th step the filters before
`n` are on, those after `n` are off, and the filter `n` is interpolated along the Gevrey
reparametrization `f`. The resulting path of parent Hamiltonians `G̃ₙ(f(s))` satisfies the
hypotheses of the adiabatic theorem with constants independent of `N`.

## Main results

* `CommutingFilters.stage` — Eq. (9).
* `CommutingFilters.stagePath` — the terms `G_{n,μ}(f(s))` of Eq. (8), whose sum is Eq. (12).
* `CommutingFilters.isGappedGevreyPath_stagePath` — smoothness and gap of the staged path.
-/

@[expose] public section

open Matrix ManyBody Gevrey Adiabatic
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace TNLean.PEPS.CommutingFilters

variable {V E : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

/-- The parameters with the first `k` filters on and the others off. -/
def prefixStage (N k : ℕ) : Fin N → unitInterval := fun m ↦ if (m : ℕ) < k then 1 else 0

/-- The parameters of the `n`-th step: Eq. (9) of arXiv:1508.00570v2 with `s = t`. -/
def stage (n : Fin N) (t : unitInterval) : Fin N → unitInterval :=
  Function.update (prefixStage N n) n t

/-- Eq. (9): the filters before `n` are on, the filter `n` is interpolated, and those after `n`
are off. -/
theorem stage_apply (n m : Fin N) (t : unitInterval) :
    stage n t m = if m < n then 1 else if m = n then t else 0 := by
  rcases lt_trichotomy m n with h | rfl | h
  · simp [stage, prefixStage, Function.update_of_ne h.ne, h]
  · simp [stage]
  · simp [stage, prefixStage, h.not_gt, h.ne']

theorem stage_zero (n : Fin N) : stage n 0 = prefixStage N n := by
  refine Function.update_eq_self_iff.mpr ?_
  simp [prefixStage]

theorem stage_one (n : Fin N) : stage n 1 = prefixStage N (n + 1) := by
  funext m
  rw [stage_apply]
  rcases lt_trichotomy m n with h | rfl | h
  · simp [prefixStage, h, Nat.lt_succ_of_lt (Fin.lt_def.mp h)]
  · simp [prefixStage]
  · have h1 : ¬ (m : ℕ) < n + 1 := by have := Fin.lt_def.mp h; omega
    simp [prefixStage, h.not_gt, h.ne', h1]

theorem prefixStage_self : prefixStage N N = fun _ ↦ 1 := by
  funext m; simp [prefixStage]

variable (Q : CommutingFilters X S) (P : Interaction X T)

/-- The reparametrized parameter `f(s)` in the unit interval. -/
def clampedReparam (α s : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one (reparam α s)

/-- The local terms `G_{n,μ}(f(s))` of Eq. (8) of arXiv:1508.00570v2. -/
def stagePath (α : ℝ) (n : Fin N) (s : ℝ) : Interaction X (fun e ↦ region S (T e)) :=
  (Q.interpolate (stage n (clampedReparam α s))).parent P

theorem clampedReparam_zero {α : ℝ} (hα : 0 < α) : clampedReparam α 0 = 0 := by
  rw [clampedReparam, (exists_reparametrization hα).2.1]
  exact Set.projIcc_left zero_le_one

theorem clampedReparam_one {α : ℝ} (hα : 0 < α) : clampedReparam α 1 = 1 := by
  rw [clampedReparam, (exists_reparametrization hα).2.2.1]
  exact Set.projIcc_right zero_le_one

theorem stagePath_zero {α : ℝ} (hα : 0 < α) (n : Fin N) :
    Q.stagePath P α n 0 = (Q.interpolate (prefixStage N n)).parent P := by
  rw [stagePath, clampedReparam_zero hα, stage_zero]

theorem stagePath_one {α : ℝ} (hα : 0 < α) (n : Fin N) :
    Q.stagePath P α n 1 = (Q.interpolate (prefixStage N (n + 1))).parent P := by
  rw [stagePath, clampedReparam_one hα, stage_one]

/-! ### Bounds of the local terms -/

variable {q₀ : ℝ} {z : ℕ}

theorem IsBounded.norm_rest_le {Q : CommutingFilters X S} (h : Q.IsBounded q₀) (hq : q₀ ≤ 1)
    (n : Fin N) {t : Finset V} (hz : (touching S t).card ≤ z) : ‖Q.rest n t‖ ≤ q₀⁻¹ ^ z :=
  (h.norm_inv_product_le _).trans (pow_le_pow_right₀ ((one_le_inv₀ h.pos).mpr hq)
    ((Finset.card_erase_le).trans hz))

theorem IsBounded.norm_restTerm_le {Q : CommutingFilters X S} (h : Q.IsBounded q₀) (hq : q₀ ≤ 1)
    {P : Interaction X T} (n : Fin N) {e : E} (hP : ‖P.term e‖ ≤ 1)
    (hz : (touching S (T e)).card ≤ z) : ‖Q.restTerm P n e‖ ≤ (q₀⁻¹ ^ z) ^ 2 := by
  have h1 := h.norm_rest_le hq n hz
  have h0 := h.pos
  calc ‖Q.restTerm P n e‖ ≤ ‖Q.rest n (T e)‖ * ‖P.term e‖ * ‖Q.rest n (T e)‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ q₀⁻¹ ^ z * 1 * q₀⁻¹ ^ z := by gcongr
    _ = _ := by ring

theorem IsBounded.norm_parent_term_le {Q : CommutingFilters X S} (h : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {P : Interaction X T} {e : E} (hP : ‖P.term e‖ ≤ 1)
    (hz : (touching S (T e)).card ≤ z) : ‖(Q.parent P).term e‖ ≤ (q₀⁻¹ ^ z) ^ 2 := by
  have h0 := h.pos
  have h1 : ‖Q.dressing (T e)‖ ≤ q₀⁻¹ ^ z :=
    (h.norm_inv_product_le _).trans (pow_le_pow_right₀ ((one_le_inv₀ h.pos).mpr hq) hz)
  calc _ ≤ ‖Q.dressing (T e)‖ * ‖P.term e‖ * ‖Q.dressing (T e)‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ q₀⁻¹ ^ z * 1 * q₀⁻¹ ^ z := by gcongr
    _ = _ := by ring

variable [Fintype E]

theorem IsBounded.norm_nearPart_le {Q : CommutingFilters X S} (h : Q.IsBounded q₀) (hq : q₀ ≤ 1)
    {P : Interaction X T} (hP : ∀ e, ‖P.term e‖ ≤ 1) (n : Fin N) {m : ℕ}
    (hz : ∀ e, (touching S (T e)).card ≤ z)
    (hm : (Finset.univ.filter fun e ↦ n ∈ touching S (T e)).card ≤ m) :
    ‖Q.nearPart P n‖ ≤ m * (q₀⁻¹ ^ z) ^ 2 := by
  have h0 := h.pos
  refine (norm_sum_le_of_le _ fun e _ ↦ h.norm_restTerm_le hq n (hP e) (hz e)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr

/-! ### Smoothness and gap -/

/-- **The staged path satisfies the hypotheses of the adiabatic theorem.** For each `α > 0` the
constants `K`, `c` depend only on `α`, on the lower bound `q₀` of the filters and on the bound `B`
of the part of the Hamiltonian that changes. -/
theorem exists_isGappedGevreyPath_stagePath {α : ℝ} (hα : 0 < α) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) {B : ℝ} (hB : 0 ≤ B) : ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧
    ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
      {Q : CommutingFilters X S} (_ : Q.IsBounded q₀) (P : Interaction X T)
      (_ : ∀ e, (P.term e).PosSemidef) (n : Fin N)
      (_ : ‖(Q.interpolate (prefixStage N n)).nearPart P n‖ ≤ B) {δ : ℝ} (_ : 0 < δ)
      {v₀ : EuclideanSpace ℂ (Config X)} (_ : ‖v₀‖ = 1)
      (_ : toEuclideanCLM (𝕜 := ℂ)
        ((Q.interpolate (prefixStage N n)).parent P).hamiltonian v₀ = 0)
      (_ : ∀ y, inner ℂ v₀ y = 0 → δ * ‖y‖ ^ 2 ≤ (inner ℂ y (toEuclideanCLM (𝕜 := ℂ)
        ((Q.interpolate (prefixStage N n)).parent P).hamiltonian y) : ℂ).re),
      IsGappedGevreyPath α K c (q₀ ^ 2 * δ)
        fun s ↦ toEuclideanCLM (𝕜 := ℂ) (Q.stagePath P α n s).hamiltonian := by
  obtain ⟨hf, hf0, hf1, hf01, hfd0, hfd1, Kf, cf, hKf, hcf, hfb⟩ := exists_reparametrization hα
  have hS := sumConst_pos
  refine ⟨sumConst * (q₀⁻¹ * B * q₀⁻¹), q₀⁻¹ * max Kf 1 * cf * sumConst, by positivity,
    by positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T Q hQ P hP n hnear δ hδ v₀ hv₀ hker hgap
  have hJ : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  set ι := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  set C := (Q.interpolate (prefixStage N n)).farPart P n
  set D := (Q.interpolate (prefixStage N n)).nearPart P n
  let pr : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hpr : ∀ u ∈ Set.Icc (0 : ℝ) 1, ((pr u : unitInterval) : ℝ) = u := fun u hu ↦ by
    simp only [pr, Set.projIcc_of_mem zero_le_one hu]
  have hinterp : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      1 - u • ι (1 - Q.term n) = ι (Q.interpolateTerm n (pr u)) := by
    intro u hu
    have e : u • ι (1 - Q.term n) = (u : ℂ) • ι (1 - Q.term n) :=
      ContinuousLinearMap.ext fun x ↦ (Complex.coe_smul u _).symm
    rw [interpolateTerm, hpr u hu, e, ← map_smul, ← map_one ι, ← map_sub]
    congr 1
    push_cast; module
  have hdet : ∀ t, IsUnit (Q.interpolateTerm n t).det := fun t ↦
    (isUnit_iff_isUnit_det _).mp (Q.interpolateTerm_posDef n t).isUnit
  obtain ⟨g, hg, hg0, hgd, hgb⟩ := exists_isJet_interpolated hα.le hf
    (f := reparamDeriv α) (N := ι (1 - Q.term n)) (R := fun u ↦ ι (Q.interpolateTerm n (pr u))⁻¹)
    hf01 (ρ := q₀⁻¹) hcf.le ((one_le_inv₀ hq0).mpr hq) hfb
    (by
      rw [l2_opNorm_toEuclideanCLM]
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hQ.le_one n).nonneg).mpr
        (Matrix.le_iff.mpr ?_)
      simpa using (Q.positive n).posSemidef)
    (fun u hu ↦ by rw [hinterp u hu, ← map_mul, mul_nonsing_inv _ (hdet _), map_one])
    (fun u hu ↦ by rw [hinterp u hu, ← map_mul, nonsing_inv_mul _ (hdet _), map_one])
    (fun u _ ↦ by
      rw [l2_opNorm_toEuclideanCLM]
      exact (hQ.interpolate hq fun _ ↦ pr u).norm_inv_term_le n)
    (ι C) (ι D)
  have hform : ∀ s, g 0 s = ι (Q.stagePath P α n s).hamiltonian := by
    intro s
    rw [hg0, stagePath, stage, Q.hamiltonian_interpolate, map_add, map_mul, map_mul]
    rfl
  have hiter : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin k
      (fun s ↦ ι (Q.stagePath P α n s).hamiltonian) (Set.Icc 0 1) s = g k s := by
    intro k s hs
    rw [hg.eq_iteratedDerivWithin hJ k hs]
    exact iteratedDerivWithin_congr (fun t _ ↦ (hform t).symm) hs
  have hpos : ∀ s, (Q.stagePath P α n s).hamiltonian.PosSemidef := fun s ↦
    Interaction.posSemidef_hamiltonian (parent_positive _ P hP)
  have hstage0 : prefixStage N n = Function.update (prefixStage N n) n 0 :=
    (stage_zero n).symm
  refine ⟨(hg.contDiffOn hJ).congr fun s _ ↦ (hform s).symm, fun s _ ↦
    isSymmetric_toEuclideanLin_iff.mpr (hpos s).isHermitian, hα.le, by positivity, by positivity,
    fun s _ ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk s hs ↦ ?_⟩
  · rw [hstage0] at hker hgap
    obtain ⟨w, hw1, hw2, hw3⟩ := quadratic_gap_interpolate hQ hq P hP (prefixStage N n) n hδ.le
      hv₀ hker hgap (clampedReparam α s)
    exact ⟨w, hw1, hw2, fun x hx ↦ norm_ge_of_quadratic_gap (hw3 x hx)⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [hiter _ 0 h0]
    exact hgd 0 h0 hfd0 k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [hiter _ 1 h1]
    exact hgd 1 h1 hfd1 k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [hiter _ s hs]
    refine (hgb k s hs).trans ?_
    have hw := weight_pos α (k + 1)
    have hD : ‖ι D‖ ≤ B := by rw [l2_opNorm_toEuclideanCLM]; exact hnear
    change _ ≤ _ * weight α (k + 1)
    gcongr

end TNLean.PEPS.CommutingFilters
