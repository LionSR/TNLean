/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.MainTheorem
public import TNLean.MPS.AreaLaw.ProjectorFactorization.RelativeEntropyGain
import TNLean.MPS.AreaLaw.ProjectorFactorization.Window
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import QICLean.ManyBody.Entropy.RegionEntropy

/-!
# Entropy on a centered dyadic window

Each dyadic split of an interval of length `2l` gains `2l/ξ - d`.
Summing over the tree counts every site once per generation and charges
the constant exactly once per internal node. The cut at the center of a
subinterval is at least `l` sites from both ends of the window.

Project strengthening of Hastings, arXiv:0705.2024v4, lines 148–232.
See `docs/paper-gaps/hastings07_doubling_constants.tex`.
-/

@[expose] public section

open ManyBody (card_interval_le interval)
open Real
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.Hastings

/-- **Dyadic summation.** A full binary tree with `2^n` leaves has
`2^n - 1` internal nodes. Each of its `n` levels gains the full width
divided by `ξ`, before subtracting the cost per node. -/
theorem dyadic_entropy_le (S : ℕ → ℕ → ℝ) {D d ξ : ℝ} (i b n : ℕ)
    (hbase : ∀ a, S a b ≤ b * D)
    (hsplit : ∀ a l, i ≤ a → a + 2 * l ≤ i + b * 2 ^ n →
      S a (2 * l) ≤ S a l + S (a + l) l - 2 * l / ξ + d) :
    S i (b * 2 ^ n) ≤ (b * 2 ^ n : ℝ) * D - n * (b * 2 ^ n : ℝ) / ξ +
      ((2 : ℝ) ^ n - 1) * d := by
  induction n generalizing i with
  | zero => simpa using hbase i
  | succ n ih =>
    have hw : b * 2 ^ (n + 1) = 2 * (b * 2 ^ n) := by ring
    rw [hw] at hsplit ⊢
    have h₁ := ih i (fun a l ha hl ↦ hsplit a l ha (by omega))
    have h₂ := ih (i + b * 2 ^ n) (fun a l ha hl ↦ hsplit a l (by omega) (by omega))
    refine (hsplit i (b * 2 ^ n) le_rfl le_rfl).trans ?_
    push_cast
    rw [pow_succ]
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

/-- A nonnegative entropy forbids a window once the gains exceed all
leaf entropies and the cost per internal node. -/
theorem dyadic_entropy_obstruction (S : ℕ → ℕ → ℝ) {D d ξ : ℝ}
    (hξ : 0 < ξ) (hd : 0 < d) (i b n : ℕ)
    (hsize : ξ * d ≤ ((n : ℝ) - ξ * D) * b)
    (hpos : 0 ≤ S i (b * 2 ^ n)) (hbase : ∀ a, S a b ≤ b * D)
    (hsplit : ∀ a l, i ≤ a → a + 2 * l ≤ i + b * 2 ^ n →
      S a (2 * l) ≤ S a l + S (a + l) l - 2 * l / ξ + d) : False := by
  have h := hpos.trans (dyadic_entropy_le S i b n hbase hsplit)
  have hcost := mul_le_mul_of_nonneg_left hsize (by positivity : (0 : ℝ) ≤ 2 ^ n)
  have h₁ := mul_le_mul_of_nonneg_left h hξ.le
  rw [mul_add, mul_sub, mul_div_cancel₀ _ hξ.ne'] at h₁
  linarith only [h₁, hcost, mul_pos hξ hd]

variable {L q : ℕ} {Ω : EuclideanSpace ℂ (Fin L → Fin q)}

private theorem prefix_sub_le_left (hΩ : ‖Ω‖ = 1) {k i : ℕ} (hk : k ≤ i) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) -
        ((i : ℝ) - k) * log q ≤
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 k) := by
  have h := ManyBody.regionEntropy_union_le _ Ω hΩ _ _
    (ManyBody.disjoint_interval_interval 0 k i)
  rw [ManyBody.interval_union_interval (Nat.zero_le k) hk] at h
  have hcard : ((interval L k i).card : ℝ) ≤ (i : ℝ) - k := by
    rw [← Nat.cast_sub hk]
    exact_mod_cast card_interval_le k i
  have he := (ManyBody.regionEntropy_le_card_mul_log hΩ (interval L k i)).trans
    (mul_le_mul_of_nonneg_right hcard (log_natCast_nonneg _))
  linarith only [h, he]

/-- A centered window of width `2w` with entropy at its center at
least `2w log q + F` supplies `2l log q + F` at the midpoint of
every subinterval of width `2l`. -/
theorem centered_cut_entropy (hΩ : ‖Ω‖ = 1) {i w k l : ℕ} {F : ℝ}
    (hS : 2 * w * log q + F ≤
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i))
    (hl : l ≤ w) (h₁ : i + l ≤ k + w) (h₂ : k + l ≤ i + w) :
    2 * l * log q + F ≤ ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 k) := by
  have hd (a b : ℕ) (h : a + l ≤ b + w) :
      (a : ℝ) - b ≤ 2 * w - 2 * l := by
    have : a + 2 * l ≤ b + 2 * w := by omega
    have hc : (a : ℝ) + 2 * l ≤ b + 2 * w := by exact_mod_cast this
    linarith only [hc]
  rcases le_total k i with hk | hk
  · linarith only [hS, prefix_sub_le_left hΩ hk,
      mul_le_mul_of_nonneg_right (hd i k h₁) (log_natCast_nonneg q)]
  · linarith only [hS, cutEntropy_sub_le hΩ hk,
      mul_le_mul_of_nonneg_right (hd k i h₂) (log_natCast_nonneg q)]

/-- The remainder in the Schmidt bootstrap is nonnegative, also in
local dimension one. -/
theorem tailEntropyRemainder_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (q : ℕ) :
    0 ≤ Entropy.tailEntropyRemainder ξ q := by
  have h₁ : 0 ≤ log (ξ / 2 + 1) := log_nonneg (by linarith)
  have h₂ : 0 ≤ log ((q : ℝ) ^ 2 - 1) := by
    rcases lt_or_ge q 2 with h | h
    · interval_cases q <;> simp
    · have hq : (2 : ℝ) ≤ q := by exact_mod_cast h
      exact log_nonneg (by nlinarith)
  unfold Entropy.tailEntropyRemainder
  have := log_natCast_nonneg q
  positivity

/-- **Area law with a free number of levels and a free leaf width.**
For error `C exp(-l/ξ)` and a full tree of `2^(n+1)` intervals of
length `b`, it suffices that `(n+1-ξ log q)b ≥ ξ(2 log C+5)`.
The size of the window enters only once. Project strengthening of
Hastings, arXiv:0705.2024v4, lines 148–232 and 478–503. -/
theorem regionEntropy_prefix_le_of_dyadic (hq : 2 ≤ q) (hΩ : ‖Ω‖ = 1)
    {ξ C : ℝ} (hξ : 0 < ξ) (hC : 1 ≤ C)
    (hfact : ∀ c l : ℕ, c + l ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c l (C * exp (-(l / ξ))) OB OL OR)
    (b n : ℕ) (hsize : ξ * (2 * log C + relentConst) ≤ ((n : ℝ) + 1 - ξ * log q) * b)
    (i : ℕ) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤
      ((b * 2 ^ (n + 1) : ℕ) : ℝ) * log q + Entropy.tailEntropyRemainder ξ q := by
  let w := b * 2 ^ n
  have hw : b * 2 ^ (n + 1) = 2 * w := by unfold w; ring
  have hf := tailEntropyRemainder_nonneg hξ.le q
  have hlog := log_natCast_nonneg q
  rw [hw, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hfit : w ≤ i ∧ i + w ≤ L
  · by_contra! h
    let S (a l : ℕ) := ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L a (a + l))
    have hd : 0 < 2 * log C + relentConst := by
      have := log_nonneg hC
      unfold relentConst
      positivity
    refine dyadic_entropy_obstruction S hξ hd (i - w) b (n + 1) (D := log q)
      (by push_cast; exact hsize) (ManyBody.regionEntropy_nonneg hΩ _) ?_ ?_
    · intro a
      refine (ManyBody.regionEntropy_le_card_mul_log hΩ (interval L a (a + b))).trans
        (mul_le_mul_of_nonneg_right ?_ hlog)
      exact_mod_cast (card_interval_le a (a + b)).trans (by omega : a + b - a ≤ b)
    · intro a l ha hal
      rw [hw] at hal
      have hs := centered_cut_entropy hΩ (i := i) (w := w) (k := a + l) (l := l)
        h.le (by omega) (by omega) (by omega)
      have hr := relent_of_projectorFactorization_of_le_entropy hq hΩ (c := a + l) (l := l)
        (by omega) hξ hC (fun m hm ↦ hfact (a + l) m hm) le_rfl hs
      rw [Nat.add_sub_cancel, show a + l + l = a + 2 * l by ring] at hr
      unfold S
      rw [show a + l + l = a + 2 * l by ring]
      exact hr
  · refine le_trans ?_ (le_add_of_nonneg_right hf)
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
    rcases lt_or_ge i w with hi | hi
    · refine (ManyBody.regionEntropy_le_card_mul_log hΩ _).trans
        (mul_le_mul_of_nonneg_right ?_ hlog)
      exact_mod_cast (card_interval_le 0 i).trans (by omega : i - 0 ≤ 2 * w)
    · exact (regionEntropy_interval_zero_le hΩ (by omega) i).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : L - i ≤ 2 * w)) hlog)

end TNLean.MPS.AreaLaw.Hastings
