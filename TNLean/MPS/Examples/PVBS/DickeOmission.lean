/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeOmissionBlocks
public import TNLean.MPS.Examples.PVBS.DickeEdgeBounds
public import TNLean.MPS.Examples.PVBS.DickePolarized

/-!
# Exact optimal gap when each term can omit one site

A local sum of two orthogonal Dicke projections, with relative weight
chosen to balance the competing particle counts, attains the optimum
over arbitrary Hermitian interactions of smaller than full range.
The centered modes in the selected sector lie below the competing
rewards. This finite-volume formula is a project result.
-/

@[expose] public section

noncomputable section

open ManyBody Fin.CommRing

namespace MPSTensor.Dicke

variable {N m k : ℕ}

/-- Unit reward at local count `m` and partial reward at `m-1`. -/
def omitOneProfile (N m j : ℕ) : ℝ :=
  if j = m then 1 else if j + 1 = m then omitOneWeight N m else 0

theorem omitOneProfile_mem (h : 2 * m ≤ N) (j : ℕ) :
    omitOneProfile N m j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold omitOneProfile
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact omitOneWeight_mem h
  exact ⟨le_rfl, zero_le_one⟩

theorem omissionScore_self (hm : 0 < m) (N : ℕ) :
    omissionScore N m (omitOneProfile N m) = (m + 1 : ℝ) + omitOneGap N m := by
  have h : m - 1 ≠ m := by omega
  simp [omissionScore, omitOneProfile, h, Nat.sub_add_cancel hm, omitOneGap]

/-- The two adjacent counts both score `m+1`, and every other
competing count receives zero. -/
theorem omissionScore_of_ne (hm : 0 < m) (h : m ≤ N) {j : ℕ} (hj : j ≠ m) :
    omissionScore N j (omitOneProfile N m) =
      if j + 1 = m ∨ j = m + 1 then (m + 1 : ℝ) else 0 := by
  by_cases h₀ : j + 1 = m
  · subst m
    rw [omissionScore, ite_eq_left (Or.inl rfl)]
    have he : ((N : ℝ) - j) * omitOneWeight N (j + 1) = ((j + 1 : ℕ) : ℝ) + 1 := by
      rw [← omitOneWeight_mul h]
      push_cast
      ring
    cases j with
    | zero => simpa [omitOneProfile] using he
    | succ j =>
      simpa [omitOneProfile, show j ≠ j + 1 + 1 by omega] using he
  by_cases h₁ : j = m + 1
  · subst j
    simp [omissionScore, omitOneProfile, h₀]
  rw [omissionScore, ite_eq_right (not_or.mpr ⟨h₀, h₁⟩)]
  cases j with
  | zero => simp [omitOneProfile, h₀, hj]
  | succ j =>
    simp [omitOneProfile, h₀, hj, show j ≠ m by omega]

variable [NeZero N]

/-- An explicit optimal Hamiltonian for every minority count, obtained
by translating one positive contraction. -/
theorem realizesGap_omitOne (hm : 0 < m) (h : 2 * m ≤ N) (hn : 3 ≤ N) :
    (Interaction.translationInvariant N
      (1 - layerReward (Fin (N - 1)) (omitOneProfile N m))).RealizesGap
        (amplitude (Fin N) m) ((N : ℝ) - ((m + 1 : ℝ) + omitOneGap N m)) (omitOneGap N m) := by
  refine realizesGap_of_omission hm (by omega) (by positivity) (omitOneGap_pos hm h hn)
    (omitOneProfile_mem h) (omissionScore_self hm N) ?_ ?_
  · refine (omissionFluctuation_le hm (by omega : m < N)
      (fun i ↦ (omitOneProfile_mem h i).2)).trans ?_
    have hn' : 3 ≤ (N : ℝ) := by exact_mod_cast hn
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_iff₀ (by linarith : 0 < (N : ℝ) - 1)]
    nlinarith
  intro j _ hj
  rw [omissionScore_of_ne hm (by omega) hj]
  split
  · exact le_rfl
  positivity

/-- **Exact optimum over all proper cyclic intervals.** For minority
count `m` the gap is `N-2m-1 + m(m+1)/(N-m+1)`. The empty feasible
set on two sites gives zero in the same formula. -/
theorem maximumGap_pred (hkN : k ≤ N) :
    maximumGap N k (N - 1) = omitOneGap N (min k (N - k)) := by
  have hz : omitOneGap N 0 = ↑(N - 1) := by
    rw [Nat.cast_sub (NeZero.pos N)]
    simp [omitOneGap]
  rcases hkN.eq_or_lt with he | hkN
  · subst k
    simp [maximumGap_full_filling (Nat.sub_le N 1), hz]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [maximumGap_zero_filling (Nat.sub_le N 1), hz]
  refine le_antisymm (maximumGap_pred_le hk hkN) ?_
  by_cases hn : 3 ≤ N
  · let m := min k (N - k)
    have hm : 0 < m := by unfold m; omega
    have hl : 2 * m ≤ N := by unfold m; omega
    have ha := admitsGap_of_translationInvariant (Nat.sub_le N 1)
      (omitOneGap_pos hm hl hn) (realizesGap_omitOne hm hl hn)
    have he : maximumGap N m (N - 1) = maximumGap N k (N - 1) := by
      rcases min_choice k (N - k) with h | h
      · rw [show m = k from h]
      rw [show m = N - k from h, maximumGap_complement hkN.le (Nat.sub_le N 1)]
    exact (ha.le_maximumGap (by omega) (Nat.sub_le N 1)).trans_eq he
  have he : omitOneGap N (min k (N - k)) = 0 := by
    rw [show k = 1 by omega, show N = 2 by omega]
    norm_num [omitOneGap, omitOneWeight]
  rw [he]
  exact maximumGap_nonneg _ _ _

end MPSTensor.Dicke
