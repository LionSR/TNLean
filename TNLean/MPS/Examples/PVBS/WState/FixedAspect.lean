/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Shape

/-!
# Macroscopic limit of the optimal W gap

At a fixed interaction fraction, or along any sequence converging
to that fraction, the optimal gap per site tends to `gapShape`.
The supremum formula is a lower-approximation principle: one finite
ring suffices for every strictly smaller target density, at every
sufficiently large volume. These are project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


/-- Every strict target below the envelope already works on a finite
ring at a strictly smaller aspect ratio. -/
theorem exists_density_lt_gapShape {d : ℝ} (hd : 0 ≤ d) (h : d < gapShape x) :
    ∃ (n : ℕ) (_ : NeZero n) (k : ℕ),
      2 ≤ k ∧ k ≤ n ∧ (k : ℝ) / n < x ∧ d < maximumGap n 1 k / n := by
  obtain ⟨y, hy, ht⟩ := ((frequently_lt_nhds x).and_eventually
    ((continuous_gapShape.tendsto x).eventually (lt_mem_nhds h))).exists
  obtain ⟨a, ha, ha'⟩ := exists_lt_of_lt_csSup ⟨0, Or.inl rfl⟩ (show d < gapShape y from ht)
  rcases ha with rfl | ⟨n, hn, k, hk, hu, hr, rfl⟩
  · exact (not_lt_of_ge hd ha').elim
  exact ⟨n, hn, k, hk, hu, hr.trans_lt hy, ha'⟩

variable {ι : Type*} {l : Filter ι} {M R : ι → ℕ} [∀ i, NeZero (M i)]

private theorem eventually_blocks (hm : Tendsto M l atTop)
    (ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 x))
    (h : (k : ℝ) / n < x) :
    ∀ᶠ i in l, BalancedIntervals.Fits (M i) n k (R i) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos n)
  have h₂ := (tendsto_natCast_atTop_atTop.comp hm).const_div_atTop (2 : ℝ)
  have hs : Tendsto (fun i ↦ (k : ℝ) / n + 2 / M i) l (𝓝 ((k : ℝ) / n)) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ) / n)).add h₂
  filter_upwards [hm.eventually (eventually_ge_atTop (2 * n)), hs.eventually_lt ht h]
    with i hi hx
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (M i))
  refine Or.inr ⟨hi, ?_⟩
  change (k : ℝ) / n + 2 / M i < (R i : ℝ) / M i at hx
  field_simp at hx
  exact_mod_cast (show (k : ℝ) * M i + 2 * n ≤ (R i : ℝ) * n by linarith only [hx])

/-- **Macroscopic W gap.** No divisibility condition or rate of approach
to the limiting aspect ratio is required. The result includes zero and
full range, and the width budget is optimized over arbitrary interactions. -/
theorem tendsto_gapShape (hm : Tendsto M l atTop) (hr : ∀ᶠ i in l, R i ≤ M i)
    (ht : Tendsto (fun i ↦ (R i : ℝ) / M i) l (𝓝 x)) :
    Tendsto (fun i ↦ maximumGap (M i) 1 (R i) / M i) l (𝓝 (gapShape x)) := by
  rw [tendsto_order]
  constructor
  · intro d hd
    rcases lt_or_ge d 0 with h | h
    · exact Eventually.of_forall fun i ↦ h.trans_le
        (div_nonneg (maximumGap_nonneg _ _ _) (Nat.cast_nonneg _))
    obtain ⟨n, hn, k, hk, hu, hs, hv⟩ := exists_density_lt_gapShape h hd
    filter_upwards [hr, eventually_blocks hm ht hs] with i hi hf
    exact hv.trans_le (density_blocks hk hu hi hf)
  intro d hd
  filter_upwards [hr, ((continuous_gapShape.tendsto x).comp ht).eventually
    (gt_mem_nhds hd)] with i hi hv
  exact (density_le_gapShape hi).trans_lt hv

/-- In particular integer parts `⌊xN⌋` realize the full curve. -/
theorem tendsto_gapShape_floor (hm : Tendsto M l atTop) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i ↦ maximumGap (M i) 1 ⌊x * M i⌋₊ / M i) l (𝓝 (gapShape x)) := by
  apply tendsto_gapShape hm
  · exact Eventually.of_forall fun i ↦ Nat.cast_le.mp ((Nat.floor_le
      (mul_nonneg hx.1 (Nat.cast_nonneg _))).trans (mul_le_of_le_one_left
        (Nat.cast_nonneg (M i)) hx.2))
  exact (tendsto_nat_floor_mul_div_atTop hx.1).comp (tendsto_natCast_atTop_atTop.comp hm)

/-- To prove an estimate uniformly for all ranges it suffices to treat
sequences with a convergent aspect ratio. -/
theorem uniform_of_aspect (p : ∀ (N : ℕ) [NeZero N], ℕ → Prop) {k : ℕ}
    (h : ∀ (M R : ℕ → ℕ) [∀ i, NeZero (M i)] (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto M atTop atTop → (∀ i, k ≤ R i ∧ R i ≤ M i) →
      Tendsto (fun i ↦ (R i : ℝ) / M i) atTop (𝓝 x) → ∀ᶠ i in atTop, p (M i) (R i)) :
    ∃ n₀, ∀ (N : ℕ) [NeZero N] (L : ℕ), n₀ ≤ N → (k ≤ L ∧ L ≤ N) → p N L := by
  by_contra! hf
  choose m hm r hmr using hf
  have hM : Tendsto m atTop atTop := tendsto_atTop_mono (fun i ↦ (hmr i).1) tendsto_id
  let a (i : ℕ) := (r i : ℝ) / m i
  have ha (i : ℕ) : a i ∈ Set.Icc (0 : ℝ) 1 := by
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (m i))
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr
      (Nat.cast_le.mpr (hmr i).2.1.2)⟩
  obtain ⟨x, hx, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq ha
  let _ : ∀ i, NeZero ((m ∘ φ) i) := fun i ↦ hm (φ i)
  obtain ⟨i, hi⟩ := (h (m ∘ φ) (r ∘ φ) x hx (hM.comp hφ.tendsto_atTop)
    (fun i ↦ (hmr (φ i)).2.1) ht).exists
  exact (hmr (φ i)).2.2 hi

/-- **Uniform absolute error**, simultaneously for every range on the
ring. In particular the order of optimizing the fraction and taking
the thermodynamic limit can be exchanged. -/
theorem gapShape_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ n₀, ∀ (N : ℕ) [NeZero N] (L : ℕ), n₀ ≤ N → L ≤ N →
      gapShape ((L : ℝ) / N) - maximumGap N 1 L / N < ε := by
  suffices h : ∃ n₀, ∀ (N : ℕ) [NeZero N] (L : ℕ), n₀ ≤ N → (0 ≤ L ∧ L ≤ N) →
      gapShape ((L : ℝ) / N) - maximumGap N 1 L / N < ε by simpa using h
  apply uniform_of_aspect
  intro M R hM x _ hm hmr ht
  have hu := tendsto_gapShape hm (Eventually.of_forall fun i ↦ (hmr i).2) ht
  have hv := ((continuous_gapShape.tendsto x).comp ht).sub hu
  rw [sub_self] at hv
  exact hv.eventually (gt_mem_nhds he)

end MPSTensor.WState
