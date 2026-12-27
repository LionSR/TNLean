/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Spin

/-!
# A pairwise budget for coherent ordered laws

Here the state is arbitrary. We use neither a Hamiltonian nor a gap.
Keeping the capped binary entropy instead of a square root is important
for algebraically decaying covariances.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory Entropy Real

noncomputable section

namespace ManyBody.Ferromagnet

/-- Cost in bits of a threshold covariance bounded above by `u`. -/
def pairCost (u : ℝ) := cappedBinaryEntropy (2 * u) / log 2

@[simp] theorem pairCost_zero : pairCost 0 = 0 := by simp [pairCost]

theorem pairCost_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : pairCost x ≤ pairCost y :=
  div_le_div_of_nonneg_right (cappedBinaryEntropy_mono (by positivity) (by gcongr))
    (log_nonneg (by norm_num))

theorem pairCost_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ pairCost x :=
  pairCost_zero.symm.le.trans (pairCost_mono le_rfl hx)

private theorem scale_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : x ≤ y) :
    x / y * pairCost y ≤ pairCost x := by
  have ha : 0 ≤ x / y := by positivity
  have hb : 0 ≤ 1 - x / y := sub_nonneg.mpr ((div_le_one hy).mpr h)
  have he := concaveOn_cappedBinaryEntropy.2 (show 2 * y ∈ Set.Ici (0 : ℝ) from
    by exact mul_nonneg (by norm_num) hy.le)
    (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) ha hb (by ring)
  have hid : x / y * (2 * y) = 2 * x := by field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, cappedBinaryEntropy_zero, hid] at he
  rw [pairCost, pairCost, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (log_nonneg (by norm_num))

private theorem pairCost_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : pairCost (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pairCost (f i) := by
  rcases (sum_nonneg hf).eq_or_lt with he | ht
  · rw [← he, pairCost_zero]
    exact sum_nonneg fun i hi ↦ pairCost_nonneg (hf _ hi)
  have H := sum_le_sum fun i hi ↦
    scale_le (hf i hi) ht (single_le_sum hf hi)
  rwa [← sum_mul, ← sum_div, div_self ht.ne', one_mul] at H

variable {V : Type} {X : V → Type} [∀ i, LinearOrder (X i)]

/-- The canonical nonnegative amplitude vector. -/
def coherent (p : Config X → ℝ) : EuclideanSpace ℂ (Config X) :=
  WithLp.toLp 2 fun x ↦ (√(p x) : ℂ)

variable [Fintype V] [∀ i, Fintype (X i)]

/-- Covariance of two local upper-level indicators in the uncut system. -/
def thresholdCov [DecidableEq V] (p : Config X → ℝ) (i j : V) (a : X i) (b : X j) : ℝ :=
  bitCov p (siteThreshold X ⟨i, a⟩) (fun x ↦ if siteThreshold X ⟨j, b⟩ x then 1 else 0)

private theorem threshold_sum (Y : V → Type) [∀ v, LinearOrder (Y v)]
    [∀ v, Fintype (Y v)] (q : ℕ) (hsize : ∀ i, Fintype.card (Y i) ≤ q + 1)
    (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ siteThresholds Y, f i.1) ≤ q * ∑ i, f i := by
  classical
  unfold siteThresholds
  rw [sum_filter, Fintype.sum_sigma, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  change (∑ a : Y i, if ∃ b, b < a then f i else 0) ≤ _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf i)
  apply Nat.cast_le.mpr
  cases isEmpty_or_nonempty (Y i) with
  | inl => simp
  | inr h =>
    obtain ⟨t, -, ht⟩ := exists_min_image (univ : Finset (Y i)) id univ_nonempty
    have hh : (univ.filter fun a : Y i ↦ ∃ b, b < a) ⊂ univ := by
      refine ⟨filter_subset _ _, fun he ↦ ?_⟩
      obtain ⟨b, hb⟩ := (mem_filter.mp (he (mem_univ t))).2
      exact hb.not_ge (ht b (mem_univ b))
    exact Nat.le_of_lt_succ ((card_lt_card hh).trans_le (by simpa using hsize i))

variable [DecidableEq V]

/-- **Pairwise entropy estimate.** A site with at most `q + 1` levels
contributes at most `q` nonconstant threshold observations. -/
theorem regionEntropy_le_pairs {p : Config X → ℝ} (hp : IsMTP2 p)
    (hn : ∑ x, p x = 1) (A : Finset V) (q : ℕ)
    (hsize : ∀ i, Fintype.card (X i) ≤ q + 1)
    (f : V → V → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (hc : ∀ i ∈ A, ∀ j ∉ A, ∀ a b, thresholdCov p i j a b ≤ f i j) :
    regionEntropy (coherent p) A / log 2 ≤ (q : ℝ) ^ 2 * ∑ i ∈ A, ∑ j ∈ Aᶜ, pairCost (f i j) := by
  let Y := fun i : {i // i ∈ A} ↦ X i.val
  let Z := fun j : {j // j ∉ A} ↦ X j.val
  let e := cutOrderIso X A
  let P := fun z ↦ p (e.symm z)
  have hP : IsMTP2 P := ⟨fun z ↦ hp.1 _, fun z w ↦ by
    simpa only [P, map_inf, map_sup] using hp.2 (e.symm z) (e.symm w)⟩
  have h1 : ∑ z, P z = 1 := (e.symm.toEquiv.sum_comp p).trans hn
  refine (IsMTP2.site_entropy_le Y Z hP h1).trans ?_
  let r := fun i : Σ i, Y i ↦ fun j : Σ j, Z j ↦
    crossCov P (siteThreshold Y i) (siteThreshold Z j)
  have hr (i j) : 0 ≤ r i j := hP.crossCov_nonneg h1 _ _
  have hrf (i j) : r i j ≤ f i.1.val j.1.val := by
    have he (g : RegionConfig X A × ComplConfig X A → ℝ) :
        ∑ z, g z = ∑ x, g (e x) := (e.toEquiv.sum_comp g).symm
    refine le_trans (le_of_eq ?_) (hc _ i.1.property _ j.1.property i.2 j.2)
    unfold r crossCov bitCov bitMass
    conv_lhs => simp only [he, P, e.symm_apply_apply]
    rfl
  let g := fun i : {i // i ∈ A} ↦ fun j : {j // j ∉ A} ↦ pairCost (f i.val j.val)
  have hg (i j) : 0 ≤ g i j := pairCost_nonneg (hf _ _)
  refine le_trans (b := ∑ i ∈ siteThresholds Y, q * ∑ j, g i.1 j) ?_ ?_
  · refine sum_le_sum fun i _ ↦ (pairCost_sum _ (r i) fun j _ ↦ hr i j).trans ?_
    refine le_trans ?_ (threshold_sum Z q (fun j ↦ hsize j.val) (g i.1) (hg i.1))
    exact sum_le_sum fun j _ ↦ pairCost_mono (hr i j) (hrf i j)
  · rw [← mul_sum, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he : (∑ i ∈ A, ∑ j ∈ Aᶜ, pairCost (f i j)) = ∑ i, ∑ j, g i j := by
      rw [sum_subtype A (p := fun i ↦ i ∈ A) (fun _ ↦ Iff.rfl)]
      exact sum_congr rfl fun i _ ↦ sum_subtype Aᶜ (p := fun j ↦ j ∉ A)
        (fun _ ↦ mem_compl) _
    rw [he]
    exact threshold_sum Y q (fun i ↦ hsize i.val) (fun i ↦ ∑ j, g i j)
      fun i ↦ sum_nonneg fun j _ ↦ hg i j

end ManyBody.Ferromagnet
