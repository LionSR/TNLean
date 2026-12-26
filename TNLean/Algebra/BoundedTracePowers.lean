/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.TracePowers
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bounded power traces

A finite bound on the tail of the power traces forces every eigenvalue
into the closed unit disk, even in the presence of exact cancellations.
The resulting bound depends only on dimension and applies to all powers.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 5.
-/

@[expose] public section

namespace Matrix

private theorem norm_le_one_of_power_sum_bounded (s : Finset ℂ) (w : ℂ → ℂ) (z : ℂ)
    (hz : z ∈ s) (hw : w z ≠ 0) {k : ℕ} {C : ℝ}
    (h : ∀ n : ℕ, k ≤ n → ‖∑ x ∈ s, w x * x ^ n‖ ≤ C) :
    ‖z‖ ≤ 1 := by
  classical
  induction s using Finset.strongInductionOn generalizing w C with
  | _ s ih =>
    by_cases he : ∃ y ∈ s, y ≠ z
    · obtain ⟨y, hy, hyz⟩ := he
      refine ih (s.erase y) (Finset.erase_ssubset hy) (fun x ↦ (x - y) * w x)
        (Finset.mem_erase.mpr ⟨hyz.symm, hz⟩) (mul_ne_zero (sub_ne_zero.mpr hyz.symm) hw)
        (C := C + ‖y‖ * C) ?_
      intro n hn
      have hd : (∑ x ∈ s.erase y, (x - y) * w x * x ^ n) =
          (∑ x ∈ s, w x * x ^ (n + 1)) - y * ∑ x ∈ s, w x * x ^ n := by
        refine Eq.trans (Finset.sum_subset (Finset.erase_subset _ _) ?_) ?_
        · intro x hx hn
          have hxy : x = y := by_contra fun hne ↦ hn (Finset.mem_erase.mpr ⟨hne, hx⟩)
          simp [hxy]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hd]
      refine (norm_sub_le _ _).trans (add_le_add (h _ (by omega)) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h n hn) (norm_nonneg y)
    · have hsingle : s = {z} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨fun hx ↦ by_contra fun hne ↦ he ⟨x, hx, hne⟩, fun h ↦ h.symm ▸ hz⟩
      by_contra! hgt
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖w z‖) hgt
      have hlt : C / ‖w z‖ < ‖z‖ ^ (k + m) :=
        hm.trans_le (pow_le_pow_right₀ hgt.le (by omega))
      have hb := h (k + m) (by omega)
      rw [hsingle, Finset.sum_singleton, norm_mul, norm_pow] at hb
      exact (not_lt.mpr hb) ((div_lt_iff₀' (norm_pos_iff.mpr hw)).mp hlt)

/-- A bound of any size on the tail of the power traces gives the
dimension bound on all power traces, uniformly in the initial bound. -/
theorem norm_trace_pow_le_card_of_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) {k : ℕ} {C : ℝ}
    (h : ∀ n : ℕ, k ≤ n → ‖trace (T ^ n)‖ ≤ C) (m : ℕ) :
    ‖trace (T ^ m)‖ ≤ Fintype.card ι := by
  classical
  have he (z) (hz : z ∈ T.charpoly.roots) : ‖z‖ ≤ 1 := by
    refine norm_le_one_of_power_sum_bounded T.charpoly.roots.toFinset
      (fun x ↦ T.charpoly.roots.count x) z (Multiset.mem_toFinset.mpr hz)
      (by exact_mod_cast (Multiset.count_pos.mpr hz).ne') (k := k) (C := C) ?_
    intro n hn
    simpa only [trace_pow_eq_sum_roots_charpoly, Finset.sum_multiset_map_count,
      nsmul_eq_mul] using h n hn
  rw [trace_pow_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have hb := Multiset.sum_le_card_nsmul (T.charpoly.roots.map fun z ↦ ‖z ^ m‖) 1 fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (he z hz)
  simpa only [Multiset.card_map, ← (IsAlgClosed.splits T.charpoly).natDegree_eq_card_roots,
    charpoly_natDegree_eq_dim, nsmul_eq_mul, mul_one, Function.comp_def] using hb

end Matrix
