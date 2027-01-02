/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-volume ground-energy slopes in a field

For a ground energy density `e t` at field strength `t`, every ground-state expectation of
the field per site is a slope of an affine upper support of `e`. A surface bound on the
energy densities controls these slopes at *all* volumes off a small exceptional set.

A discrepancy at one field strength forces a drop of the slope of every sufficiently large
volume across a nearby interval. On a finite disjoint collection of such intervals we may
use a single volume and charge the drops to the total variation of its slopes. A covering
argument then controls the full supremum. We never select a limiting ground state.
-/

@[expose] public section

open MeasureTheory Metric Set

namespace TNLean.PEPS.TorusEnergy

/-- An affine upper support of the energy at the given field strength. -/
def Supports (e : ℝ → ℝ) (t a : ℝ) : Prop :=
  ∀ s : ℝ, e s ≤ e t + (s - t) * a

theorem Supports.antitone {e : ℝ → ℝ} {p : ℝ → ℝ} (h : ∀ t, Supports e t (p t)) :
    Antitone p := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    linarith [h x y, h y x]

variable {e : ℕ → ℝ → ℝ} {n₀ : ℕ} {T B C K : ℝ}

/-- Pairwise surface control, uniform in the field on a bounded interval.
Here the index is a side length, so the surface-to-volume ratio is of order `1 / n`. -/
def SurfaceBound (e : ℕ → ℝ → ℝ) (n₀ : ℕ) (T C : ℝ) : Prop :=
  ∀ ⦃n m : ℕ⦄, n₀ ≤ n → n ≤ m → ∀ ⦃t : ℝ⦄, |t| ≤ T → |e n t - e m t| ≤ C / n

private theorem slope_bracket (hs : SurfaceBound e n₀ (T + 1) C)
    {n m : ℕ} (hn : n₀ ≤ n) (hm : n ≤ m)
    {t a r l u : ℝ} (ht : |t| ≤ T) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : Supports (e n) t a) (hl : Supports (e m) (t - r) l)
    (hu : Supports (e m) (t + r) u) :
    r * (a - l) ≤ 2 * (C / n) ∧ r * (u - a) ≤ 2 * (C / n) := by
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  have h := (abs_sub_le_iff.mp (hs hn hm (t := t) (by linarith))).1
  have h₁ := (abs_sub_le_iff.mp (hs hn hm (t := t - r) (abs_le.mpr (by constructor <;>
    linarith)))).2
  have h₂ := (abs_sub_le_iff.mp (hs hn hm (t := t + r) (abs_le.mpr (by constructor <;>
    linarith)))).2
  constructor
  · linarith [ha (t - r), hl t]
  · linarith [ha (t + r), hu t]

/-- A large discrepancy between two volumes costs variation in every larger volume. -/
private theorem discrepancy_drop (hs : SurfaceBound e n₀ (T + 1) C)
    (hC : 0 < C) (hK : 0 < K)
    {n m N : ℕ} (hn₀ : 0 < n₀) (hn : n₀ ≤ n) (hm : n ≤ m) (hN : m ≤ N)
    {t a b r l u : ℝ} (ht : |t| ≤ T)
    (ha : Supports (e n) t a) (hb : Supports (e m) t b)
    (hbad : K ≤ n * |a - b| ^ 2) (hr : 0 < r) (hr' : r ≤ 1)
    (heq : r * |a - b| = 8 * (C / n))
    (hl : Supports (e N) (t - r) l) (hu : Supports (e N) (t + r) u) :
    r ≤ 16 * C / K * (l - u) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (hn₀.trans_le hn)
  have hcmp := div_le_div_of_nonneg_left hC.le hn' (Nat.cast_le.mpr hm)
  obtain ⟨hal, hau⟩ := slope_bracket hs hn (hm.trans hN) ht hr.le hr' ha hl hu
  obtain ⟨hbl, hbu⟩ := slope_bracket hs (hn.trans hm) hN ht hr.le hr' hb hl hu
  have hdrop : |a - b| ≤ 2 * (l - u) := by
    apply le_of_mul_le_mul_left _ hr
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at heq ⊢
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at heq ⊢
      linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hK]
  calc
    _ ≤ r * (n * |a - b| ^ 2) := mul_le_mul_of_nonneg_left hbad hr.le
    _ = (r * |a - b|) * n * |a - b| := by ring
    _ = 8 * C * |a - b| := by rw [heq]; field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hdrop hC.le]

/-- The total drop of a bounded decreasing function over disjoint intervals. -/
private theorem sum_drop {ι : Type*} (x r : ι → ℝ) (p : ℝ → ℝ)
    (hr : ∀ i, 0 < r i) (hd : Pairwise (Function.onFun Disjoint fun i ↦ ball (x i) (r i)))
    (hp : Antitone p) (hB : ∀ t, |p t| ≤ B) (s : Finset ι) :
    ∑ i ∈ s, (p (x i - r i) - p (x i + r i)) ≤ 2 * B := by
  classical
  suffices ∀ b : ℝ, -B ≤ b → (∀ i ∈ s, p (x i - r i) ≤ b) →
      ∑ i ∈ s, (p (x i - r i) - p (x i + r i)) ≤ b + B by
    have h := this B (by linarith [abs_nonneg (p 0), hB 0]) fun i _ ↦
      (abs_le.mp (hB _)).2
    linarith
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro b hb h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.sum_empty]
      linarith
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun j ↦ x j - r j) hs
    have hnext : ∀ j ∈ s.erase i, p (x j - r j) ≤ p (x i + r i) := by
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      have hij : Disjoint (ball (x i) (r i)) (ball (x j) (r j)) := hd hne.symm
      rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo, Ioo_disjoint_Ioo, max_eq_right (hmin j hj),
        min_le_iff] at hij
      exact hp (hij.resolve_right (by linarith [hr j]))
    rw [← Finset.sum_erase_add _ _ hi]
    linarith [ih _ (Finset.erase_ssubset hi) _ (abs_le.mp (hB _)).1 hnext, h i hi]

/-- Field strengths where two finite-volume supporting slopes in `[-B,B]` differ by at
least `√(K/n)`, with `n` the smaller side. The two volumes may be equal. -/
def largeDiscrepancy (e : ℕ → ℝ → ℝ) (n₀ : ℕ) (B K : ℝ) : Set ℝ :=
  {t | ∃ (n m : ℕ) (a b : ℝ), n₀ ≤ n ∧ n ≤ m ∧
    Supports (e n) t a ∧ Supports (e m) t b ∧ |a| ≤ B ∧ |b| ≤ B ∧
    K ≤ n * |a - b| ^ 2}

private theorem exists_drop_interval (hs : SurfaceBound e n₀ (T + 1) C)
    (hn₀ : 0 < n₀) (hC : 0 < C) (hK : 0 < K) (hKB : 16 * C * B ≤ K)
    {t : ℝ} (ht : |t| ≤ T) (hbad : t ∈ largeDiscrepancy e n₀ B K) :
    ∃ (r : ℝ) (m : ℕ), 0 < r ∧ r ≤ 1 ∧ ∀ N ≥ m, ∀ p : ℝ → ℝ,
      (∀ s, Supports (e N) s (p s)) →
        r ≤ 16 * C / K * (p (t - r) - p (t + r)) := by
  obtain ⟨n, m, a, b, hn, hm, ha, hb, haB, hbB, h⟩ := hbad
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (hn₀.trans_le hn)
  have hd : 0 < |a - b| := by
    by_contra! hle
    rw [le_antisymm hle (abs_nonneg _)] at h
    linarith
  let r := 8 * (C / n) / |a - b|
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    have hdiff : |a - b| ≤ 2 * B := by
      linarith [abs_sub a b]
    have hprod : 8 * C ≤ n * |a - b| := by
      apply le_of_mul_le_mul_right _ hd
      linarith [mul_le_mul_of_nonneg_left hdiff hC.le]
    unfold r
    field_simp
    linarith
  refine ⟨r, m, hr, hr', fun N hN p hp ↦ ?_⟩
  exact discrepancy_drop hs hC hK hn₀ hn hm hN ht ha hb h hr hr'
    (div_mul_cancel₀ _ hd.ne') (hp _) (hp _)

/-- A weak `L²` estimate for the maximal discrepancy over all pairs of volumes.
Only an upper support and a bound on the expectation are needed at a fixed volume.
There is no assumption on the limiting energy, its differentiability or its rate of change. -/
theorem volume_largeDiscrepancy_le (hs : SurfaceBound e n₀ (T + 1) C)
    (hp : ∀ N ≥ n₀, ∀ t, ∃ a, Supports (e N) t a ∧ |a| ≤ B)
    (hn₀ : 0 < n₀) (hC : 0 < C) (hK : 0 < K) (hKB : 16 * C * B ≤ K) :
    volume (Icc (-T) T ∩ largeDiscrepancy e n₀ B K) ≤ ENNReal.ofReal (256 * C * B / K) := by
  let A := Icc (-T) T ∩ largeDiscrepancy e n₀ B K
  choose r m hr hr' hdrop using fun t : A ↦
    exists_drop_interval hs hn₀ hC hK hKB (abs_le.mpr t.property.1) t.property.2
  obtain ⟨s, -, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (univ : Set A) Subtype.val r 1 (fun t _ ↦ hr' t) 4 (by norm_num)
  have : Countable s := (hd.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun t _ ↦ ⟨t.val, mem_ball_self (hr t)⟩)).to_subtype
  have hcov : A ⊆ ⋃ i : s, ball i.val.val (4 * r i) := by
    intro t ht
    obtain ⟨i, hi, h⟩ := hc ⟨t, ht⟩ (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, h (mem_ball_self (hr ⟨t, ht⟩))⟩
  refine (measure_mono hcov).trans ((measure_iUnion_le _).trans ?_)
  simp only [Real.volume_ball, tsum_eq_iSup_sum]
  refine iSup_le fun u ↦ ?_
  -- After fixing a finite subfamily, one common volume works on every interval.
  let N := max n₀ (u.sup fun i ↦ m i)
  choose p hsupport hB using hp N (le_max_left _ _)
  have hpair : Pairwise (Function.onFun Disjoint fun i : s ↦ ball i.val.val (r i)) :=
    fun i j hij ↦ hd i.property j.property (Subtype.val_injective.ne hij)
  have hvar := sum_drop (fun i : s ↦ i.val.val) (fun i ↦ r i) p (fun i ↦ hr i)
    hpair (Supports.antitone hsupport) hB u
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by have := hr i.val; positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ u, (8 * (16 * C / K)) * (p (i.val.val - r i) - p (i.val.val + r i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hN : m i ≤ N := le_trans (Finset.le_sup (f := fun i : s ↦ m i) hi)
        (le_max_right _ _)
      linarith [hdrop i N hN p hsupport]
    _ ≤ 8 * (16 * C / K) * (2 * B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = _ := by ring

/-- At almost every field strength one constant bounds the discrepancy of *all*
finite-volume slopes, including all choices inside a degenerate ground space. -/
theorem ae_bounded_discrepancy (hs : SurfaceBound e n₀ (T + 1) C)
    (hp : ∀ N ≥ n₀, ∀ t, ∃ a, Supports (e N) t a ∧ |a| ≤ B)
    (hn₀ : 0 < n₀) (hC : 0 < C) :
    ∀ᵐ t : ℝ, |t| ≤ T → ∃ K : ℕ, t ∉ largeDiscrepancy e n₀ B K := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have hlim := ENNReal.tendsto_ofReal
    (tendsto_const_nhds (x := 256 * C * B) |>.div_atTop
      (Filter.tendsto_id : Filter.Tendsto (fun x : ℝ ↦ x) Filter.atTop Filter.atTop))
  rw [ENNReal.ofReal_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    Filter.eventually_ge_atTop (16 * C * B)] with K hK hKB
  refine le_trans (measure_mono ?_) (volume_largeDiscrepancy_le hs hp hn₀ hC hK hKB)
  intro t ht
  simp only [mem_ofPred_eq, not_forall, not_exists, not_not] at ht
  refine ⟨abs_le.mp ht.1, ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt K
  obtain ⟨n, m, a, b, hn, hm, ha, hb, haB, hbB, h⟩ := ht.2 k
  exact ⟨n, m, a, b, hn, hm, ha, hb, haB, hbB, hk.le.trans h⟩

end TNLean.PEPS.TorusEnergy
