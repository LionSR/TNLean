/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Renyi.VonNeumannBound
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Rényi entropies decrease with their order

The Rényi entropy `S_α(ρ) = (1 - α)⁻¹ log tr(ρ ^ α)` of a density matrix, with
`S_0 = log rank ρ` and `S_1` the von Neumann entropy, is a decreasing function of `α ≥ 0`.

By Hölder's inequality `f(α) = log ∑ pᵢ ^ α`, with the sum over the nonzero eigenvalues, is a
convex function of `α`, and `f(1) = 0`. Hence `S_α = -(f(α) - f(1)) / (α - 1)` is minus the slope
of a secant through a fixed point, and `S_1 = -f'(1)`.

The theorem belongs in QICLean, next to `renyiEntropy_le_vonNeumannEntropy_of_one_lt`.

Source: arXiv:2011.12127, Section II.C, `Papers/2011.12127/TN-Review-main.tex`, lines 234–235.
-/

public section

open Finset Matrix
open scoped ComplexOrder

namespace Entropy

variable {ι : Type*}

/-- Hölder's inequality: the logarithm of a power sum is convex in the exponent. -/
theorem convexOn_log_sum_rpow (t : Finset ι) {p : ι → ℝ} (hp : ∀ i ∈ t, 0 < p i) :
    ConvexOn ℝ Set.univ fun α : ℝ => Real.log (∑ i ∈ t, p i ^ α) := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simpa using convexOn_const (0 : ℝ) convex_univ
  have hpos (α : ℝ) : 0 < ∑ i ∈ t, p i ^ α :=
    sum_pos (fun i hi => Real.rpow_pos_of_pos (hp i hi) α) ht
  refine convexOn_iff_forall_pos.mpr ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have hpq : (a⁻¹).HolderConjugate b⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ ha).mpr (by linarith), by simpa using hab⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg t hpq (f := fun i => (p i ^ u) ^ a)
    (g := fun i => (p i ^ v) ^ b)
    (fun i hi => Real.rpow_nonneg (Real.rpow_nonneg (hp i hi).le _) _)
    (fun i hi => Real.rpow_nonneg (Real.rpow_nonneg (hp i hi).le _) _)
  have h1 (w c : ℝ) (hc : 0 < c) :
      ∑ i ∈ t, ((p i ^ w) ^ c) ^ c⁻¹ = ∑ i ∈ t, p i ^ w :=
    sum_congr rfl fun i hi => Real.rpow_rpow_inv (Real.rpow_nonneg (hp i hi).le _) hc.ne'
  have h2 : ∑ i ∈ t, (p i ^ u) ^ a * (p i ^ v) ^ b = ∑ i ∈ t, p i ^ (a • u + b • v) :=
    sum_congr rfl fun i hi => by
      rw [← Real.rpow_mul (hp i hi).le, ← Real.rpow_mul (hp i hi).le, ← Real.rpow_add (hp i hi),
        smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]
  rw [h1 u a ha, h1 v b hb, h2, one_div, one_div, inv_inv, inv_inv] at h
  calc Real.log (∑ i ∈ t, p i ^ (a • u + b • v))
      ≤ Real.log ((∑ i ∈ t, p i ^ u) ^ a * (∑ i ∈ t, p i ^ v) ^ b) :=
        Real.log_le_log (hpos _) h
    _ = _ := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (hpos u) a).ne'
          (Real.rpow_pos_of_pos (hpos v) b).ne', Real.log_rpow (hpos u), Real.log_rpow (hpos v)]
        rfl

end Entropy

namespace Matrix.PosSemidef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Rényi entropies decrease with their order.** For a density matrix `ρ`, `S_α(ρ)` is a
decreasing function of `α ≥ 0`; at `α = 0` it is the logarithm of the rank and at `α = 1` the von
Neumann entropy. Source: arXiv:2011.12127, lines 234–235. -/
theorem antitoneOn_renyiEntropy {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    AntitoneOn (renyiEntropy ρ hρ.isHermitian) (Set.Ici 0) := by
  let p := hρ.isHermitian.eigenvalues
  let t : Finset n := univ.filter fun i => p i ≠ 0
  have hp : ∀ i ∈ t, 0 < p i := fun i hi =>
    lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (mem_filter.mp hi).2.symm
  have hsum : ∑ i ∈ t, p i = 1 := by
    have h := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    rw [sum_filter_ne_zero]
    simpa using h.symm
  let f : ℝ → ℝ := fun α => Real.log (∑ i ∈ t, p i ^ α)
  have hf : ConvexOn ℝ Set.univ f := Entropy.convexOn_log_sum_rpow t hp
  have hf1 : f 1 = 0 := by simp [f, hsum]
  have hS {α : ℝ} (h1 : α ≠ 1) :
      renyiEntropy ρ hρ.isHermitian α = -((f α - f 1) / (α - 1)) := by
    have hc : -((f α - f 1) / (α - 1)) = (1 - α)⁻¹ * f α := by
      rw [hf1, sub_zero, ← neg_sub 1 α, div_neg, neg_neg, div_eq_inv_mul]
    rw [hc]
    by_cases h0 : α = 0
    · subst h0
      simp only [renyiEntropy, ite_true, f, Real.rpow_zero, sum_const, nsmul_eq_mul, mul_one,
        sub_zero, inv_one, one_mul]
      rw [hρ.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    · simp only [renyiEntropy, h0, h1, ↓reduceIte]
      congr 2
      change RCLike.re ((hρ.isHermitian.cfc fun x => x ^ α).trace) = _
      rw [hρ.isHermitian.trace_cfc_eq_sum_re]
      refine (sum_subset (subset_univ t) fun i _ hi => ?_).symm
      have : p i = 0 := by simpa [t] using hi
      change p i ^ α = 0
      rw [this, Real.zero_rpow h0]
  have hd : HasDerivAt f (-renyiEntropy ρ hρ.isHermitian 1) 1 := by
    have h1 : HasDerivAt (fun α : ℝ => ∑ i ∈ t, p i ^ α)
        (∑ i ∈ t, p i ^ (1 : ℝ) * Real.log (p i)) 1 :=
      HasDerivAt.fun_sum fun i hi => (Real.hasStrictDerivAt_const_rpow (hp i hi) 1).hasDerivAt
    have h2 := h1.log (by simp [hsum])
    simp only [Real.rpow_one, hsum, div_one] at h2
    refine h2.congr_deriv ?_
    simp only [renyiEntropy, one_ne_zero, ↓reduceIte]
    rw [vonNeumannEntropy, ← sum_neg_distrib,
      ← sum_subset (subset_univ t) fun i _ hi => by
        have : p i = 0 := by simpa [t] using hi
        change -Real.negMulLog (p i) = 0
        simp [this]]
    exact sum_congr rfl fun i _ => by simp [Real.negMulLog, p]
  intro α _ β _ hαβ
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases hα : α = 1
  · subst hα
    have h := hf.le_slope_of_hasDerivAt trivial trivial hlt hd
    rw [slope_def_field] at h
    rw [hS hlt.ne']
    linarith
  by_cases hβ : β = 1
  · subst hβ
    have h := hf.slope_le_of_hasDerivAt trivial trivial hlt hd
    rw [slope_comm, slope_def_field] at h
    rw [hS hα]
    linarith
  rw [hS hα, hS hβ]
  exact neg_le_neg (hf.secant_mono trivial trivial trivial hα hβ hαβ)

end Matrix.PosSemidef
