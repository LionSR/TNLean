/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.CouplingExponential
public import TNLean.MPS.AreaLaw.ProjectorFactorization.SiteDistance
public import TNLean.MPS.AreaLaw.ProjectorFactorization.RangePropagation

/-!
# Time cones from spatial moments

Project estimates for Hastings, arXiv:0705.2024v4, lines 96–112. The row
moment charges each ordered pair at its own distance. It omits fields and
requires no uniform estimates on individual terms. The weight of a source
is capped by two geometric sums per interval.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody.ChainInteraction

variable {L q R : ℕ} {b : ℝ} {h : ChainInteraction L q R}

local notation "acts" => supportedOperators (fun _ : Fin L ↦ Fin q)

open Real

variable {μ d : ℝ} {S Y : Finset (Fin L)} {A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}

local notation "thicken" => graphNeighborhood (SimpleGraph.pathGraph L)

/-- A bound on the exponential moment of every row of the coupling matrix.
The rate can be zero even for nonzero interactions. -/
structure HasSiteMoment (h : ChainInteraction L q R) (μ b : ℝ) : Prop where
  nonneg : 0 ≤ b
  row : ∀ i : Fin L,
    ∑ j, h.couplingMatrix i j * exp (μ * Nat.dist i.val j.val) ≤ b

/-- The exponential weight towards any target is a supersolution of the
site inequality, with the same moment bound. -/
theorem HasSiteMoment.row_siteDecay (hm : h.HasSiteMoment μ b)
    (hμ : 0 ≤ μ) (Y : Finset (Fin L)) (i : Fin L) :
    ∑ j, h.couplingMatrix i j * siteDecay Y μ j ≤ b * siteDecay Y μ i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm.row i) (siteDecay_nonneg _ _ _))
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ ↦ by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (siteDecay_step Y hμ i j) (h.couplingMatrix_nonneg _ _)

/-- Cost of a source at inverse length `μ>0`. -/
def sitePrefactor (μ : ℝ) (S : Finset (Fin L)) : ℝ :=
  min (S.card : ℝ) (2 * intervalCount S / (1 - exp (-μ)))

/-- A small set and a long interval incur different costs. -/
theorem sum_siteDecay_le (hμ : 0 < μ) (hs : Disjoint S Y)
    (hd : ∀ i ∈ S, ∀ j ∈ Y, d ≤ (Nat.dist i.val j.val : ℝ)) :
    ∑ i ∈ S, siteDecay Y μ i ≤ sitePrefactor μ S * exp (-μ * d) := by
  rw [sitePrefactor, min_mul_of_nonneg _ _ (exp_pos _).le]
  exact le_min (sum_siteDecay_le_card hμ.le hd) (sum_siteDecay_le_intervals hμ hs hd)

namespace HasSiteMoment

variable (hh : ∀ X, (h.term X).IsHermitian) (hm : h.HasSiteMoment μ b)

include hh hm

/-- Moment bound between disjoint observables. No loss at time zero and
no dependence on the cardinality of the target. -/
theorem norm_commutator_exp (hμ : 0 < μ) (hA : A ∈ acts S) (hB : B ∈ acts Y)
    (hs : Disjoint S Y) (hd : ∀ i ∈ S, ∀ j ∈ Y, d ≤ (Nat.dist i.val j.val : ℝ)) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ *
        (sitePrefactor μ S * exp (-μ * d) * (exp (2 * b * |t|) - 1)) := by
  refine (h.norm_commutator_le_of_site_weight hh hA hB hs (siteDecay_nonneg Y μ)
    (one_le_siteDecay _) hm.nonneg (fun i _ ↦ hm.row_siteDecay hμ.le Y i) t).trans ?_
  have := hm.nonneg
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sum_siteDecay_le hμ hs hd)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))) (by positivity)

/-- Localization with the identical prefactor, including for an interleaved
support. -/
theorem norm_sub_regionExpectation_exp (hμ : 0 < μ)
    (hA : A ∈ acts S) (ℓ t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
        regionExpectation (thicken S ⌊ℓ⌋₊) (heisenbergEvolution h.hamiltonian t A)‖ ≤
      2 * ‖A‖ * (sitePrefactor μ S * exp (-μ * ℓ) * (exp (2 * b * |t|) - 1)) := by
  let D := thicken S ⌊ℓ⌋₊
  have hs : S ⊆ D := subset_graphNeighborhood
  have hd (i) (hi : i ∈ S) (j) (hj : j ∈ Dᶜ) : ℓ ≤ (Nat.dist i.val j.val : ℝ) := by
    by_contra! h
    refine mem_compl.mp hj (mem_graphNeighborhood.mpr ⟨i, hi, ?_⟩)
    simpa only [SimpleGraph.pathGraph_edist, ENat.natCast_le_natCast] using
      Nat.le_floor h.le
  have hdis : Disjoint S Dᶜ := Disjoint.mono_left hs disjoint_compl_right
  refine (h.norm_sub_regionExpectation_le_of_site_weight hh hA hs
    (siteDecay_nonneg Dᶜ μ) (fun i hi ↦ one_le_siteDecay _ i (mem_compl.mpr hi))
    hm.nonneg (fun i _ ↦ hm.row_siteDecay hμ.le Dᶜ i) t).trans ?_
  have := hm.nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_siteDecay_le hμ hdis hd)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))) (by positivity)

end HasSiteMoment

/-- When the inverse length is `1/ρ`, one endpoint costs at most `ρ+1`. -/
theorem sitePrefactor_le (S : Finset (Fin L)) {ρ : ℝ} (hρ : 0 < ρ) :
    sitePrefactor ρ⁻¹ S ≤ 2 * intervalCount S * (ρ + 1) := by
  have ht : 0 < 1 - exp (-ρ⁻¹) := sub_pos.mpr (exp_lt_one_iff.mpr (by simp [hρ]))
  have hb : 1 / (1 - exp (-ρ⁻¹)) ≤ ρ + 1 := by
    rw [div_le_iff₀ ht, exp_neg, ← one_div]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp ρ⁻¹) hρ.le
    rw [mul_add, mul_inv_cancel₀ hρ.ne'] at h
    field_simp
    rw [one_div]
    linarith
  refine (min_le_right _ _).trans ?_
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 2 * (intervalCount S : ℝ))

/-- The moment time cone at inverse length `1/ρ`. -/
theorem HasSiteMoment.norm_sub_regionExpectation_le
    (hh : ∀ X, (h.term X).IsHermitian) {ρ : ℝ} (hm : h.HasSiteMoment ρ⁻¹ b)
    (hρ : 0 < ρ) (hA : A ∈ acts S) {m : ℕ} (hs : intervalCount S ≤ m) (ℓ t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
        regionExpectation (thicken S ⌊ℓ⌋₊) (heisenbergEvolution h.hamiltonian t A)‖ ≤
      4 * (ρ + 1) * m * ‖A‖ * exp (2 * b * |t| - ℓ / ρ) := by
  have hpre : sitePrefactor ρ⁻¹ S ≤ 2 * m * (ρ + 1) := by
    refine (sitePrefactor_le S hρ).trans ?_
    gcongr
  have := hm.nonneg
  refine (HasSiteMoment.norm_sub_regionExpectation_exp hh hm (inv_pos.mpr hρ) hA ℓ t).trans ?_
  have hh' := mul_le_mul
    (mul_le_mul_of_nonneg_right hpre (exp_pos (-ρ⁻¹ * ℓ)).le)
    (sub_le_self (exp (2 * b * |t|)) zero_le_one)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  refine (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 2 * ‖A‖)).trans_eq ?_
  rw [sub_eq_add_neg, exp_add, neg_mul, ← div_eq_inv_mul]
  ring

end ManyBody.ChainInteraction
