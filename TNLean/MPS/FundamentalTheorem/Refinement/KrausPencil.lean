/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.KrausStabilizer
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Wielandt.KrausRectangularComposition
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Two-dimensional spaces of Kraus products

Suppose the products of two matrix spaces span a plane. If the first
space has trivial common kernel and the second has dimension at least
two, one fixed matrix in the first space already sweeps out the plane
by multiplying the second. This forces a nonscalar left multiplier
whenever the first space too has dimension at least two.

The argument does not require an invertible matrix in the plane.
-/

@[expose] public section

open Matrix Finset Channel Module

namespace MPSTensor.LayerCut

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation:max "space " K:max => Submodule.span ℂ (Set.range K)

variable {S T V : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)}

private theorem exists_outside_line (hv : 1 < finrank ℂ V) {q : Mat} (hq : q ∈ V) (hn : q ≠ 0) :
    ∃ r ∈ V, r ∉ ℂ ∙ q := by
  apply exists_mem_notMem_of_lt
  refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hq) fun he ↦ ?_
  rw [← he, finrank_span_singleton hn] at hv
  exact lt_irrefl _ hv

private theorem line_of_ne_plane (hs : finrank ℂ S = 2)
    (h : ∀ p ∈ T, ∀ q ∈ V, p * q ∈ S)
    (hne : ∀ p ∈ T, V.map (LinearMap.mulLeft ℂ p) ≠ S)
    {p q : Mat} (hp : p ∈ T) (hq : q ∈ V) (hn : p * q ≠ 0) :
    ∀ y ∈ V, p * y ∈ ℂ ∙ (p * q) := by
  let W := V.map (LinearMap.mulLeft ℂ p)
  have hlt : W < S := by
    refine lt_of_le_of_ne ?_ (hne p hp)
    rintro _ ⟨x, hx, rfl⟩
    exact h p hp x hx
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hs] at hr
  have he : ℂ ∙ (p * q) = W := by
    refine Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨q, hq, rfl⟩) ?_
    rw [finrank_span_singleton hn]
    exact Nat.le_of_lt_succ hr
  rw [he]
  exact fun y hy ↦ ⟨y, hy, rfl⟩

private theorem exists_plane (hs : finrank ℂ S = 2) (hv : 1 < finrank ℂ V)
    (h : ∀ p ∈ T, ∀ q ∈ V, p * q ∈ S)
    (hspan : ∀ W : Submodule ℂ Mat, (∀ p ∈ T, ∀ q ∈ V, p * q ∈ W) → S ≤ W)
    (hsep : ∀ x : Mat, x ≠ 0 → ∃ p ∈ T, p * x ≠ 0) :
    ∃ p ∈ T, V.map (LinearMap.mulLeft ℂ p) = S := by
  by_contra! hne
  have line := @line_of_ne_plane D S T V hs h hne
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show V ≠ ⊥ from by
      intro he
      rw [he, finrank_bot] at hv
      exact absurd hv (by decide))
  obtain ⟨p, hp, hn⟩ := hsep q hq0
  -- Choose a nonzero vector killed by p in the second space.
  obtain ⟨r, hr, hr'⟩ := exists_outside_line hv hq hq0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (line hp hq hn r hr)
  let x := r - c • q
  have hx : x ∈ V := V.sub_mem hr (V.smul_mem _ hq)
  have hx0 : x ≠ 0 := fun he ↦
    hr' (Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp he).symm⟩)
  have hpx : p * x = 0 := by
    unfold x
    rw [Matrix.mul_sub, Matrix.mul_smul, hc, sub_self]
  -- On matrices not killing x, compare the two lines for b and b + p.
  have aux (b : Mat) (hb : b ∈ T) (hb' : b * x ≠ 0) : ∀ y ∈ V, b * y ∈ ℂ ∙ (p * q) := by
    have he : (b + p) * x = b * x := by rw [Matrix.add_mul, hpx, add_zero]
    have hm := line (T.add_mem hb hp) hx (by rwa [he]) q hq
    rw [he, Matrix.add_mul] at hm
    have hi : p * q ∈ ℂ ∙ (b * x) := by
      simpa only [add_sub_cancel_left] using
        (ℂ ∙ (b * x)).sub_mem hm (line hb hx hb' q hq)
    have heq : ℂ ∙ (p * q) = ℂ ∙ (b * x) := by
      refine Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hi) ?_
      rw [finrank_span_singleton hn, finrank_span_singleton hb']
    rw [heq]
    exact line hb hx hb'
  -- Translation by one such matrix handles the remaining matrices.
  obtain ⟨a, ha, ha'⟩ := hsep x hx0
  suffices hle : S ≤ ℂ ∙ (p * q) by
    have hh := Submodule.finrank_mono hle
    rw [hs, finrank_span_singleton hn] at hh
    exact absurd hh (by decide)
  apply hspan
  intro b hb y hy
  by_cases hb' : b * x = 0
  · have he : (b + a) * x ≠ 0 := by rw [Matrix.add_mul, hb', zero_add]; exact ha'
    simpa only [Matrix.add_mul, add_sub_cancel_right] using
      (ℂ ∙ (p * q)).sub_mem (aux _ (T.add_mem hb ha) he y hy) (aux a ha ha' y hy)
  · exact aux b hb hb' y hy

private theorem multiplier_of_plane (hs : finrank ℂ S = 2) (ht : 1 < finrank ℂ T)
    (h : ∀ p ∈ T, ∀ q ∈ V, p * q ∈ S) {p : Mat} (hp : p ∈ T)
    (he : V.map (LinearMap.mulLeft ℂ p) = S) :
    ∃ A : Mat, (∀ c : ℂ, A ≠ c • (1 : Mat)) ∧ ∀ X ∈ S, A * X ∈ S := by
  have hp0 : p ≠ 0 := by
    intro h0
    have hz : LinearMap.mulLeft ℂ (0 : Mat) = 0 := by ext X : 1; simp
    rw [← he, h0, hz, Submodule.map_zero, finrank_bot] at hs
    exact absurd hs (by decide)
  -- Every A with Ap ∈ T preserves pV. If only scalars can do this,
  -- right multiplication by p is injective and hence surjective.
  by_contra! hn
  have scalar (A : Mat) (hA : A * p ∈ T) : ∃ c : ℂ, A = c • (1 : Mat) := by
    by_contra! ha
    obtain ⟨X, hx, hax⟩ := hn A ha
    rw [← he] at hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.mulLeft_apply, ← Matrix.mul_assoc] at hax
    exact hax (h _ hA y hy)
  have hinj : Function.Injective (LinearMap.mulRight ℂ p) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun A ha ↦ ?_
    rw [LinearMap.mulRight_apply] at ha
    obtain ⟨c, rfl⟩ := scalar A (by rw [ha]; exact T.zero_mem)
    rw [Matrix.smul_mul, Matrix.one_mul] at ha
    rw [(smul_eq_zero.mp ha).resolve_right hp0, zero_smul]
  obtain ⟨b, hb, hb'⟩ := exists_outside_line ht hp hp0
  obtain ⟨A, ha⟩ := LinearMap.injective_iff_surjective.mp hinj b
  rw [LinearMap.mulRight_apply] at ha
  obtain ⟨c, rfl⟩ := scalar A (ha.symm ▸ hb)
  rw [Matrix.smul_mul, Matrix.one_mul] at ha
  exact hb' (Submodule.mem_span_singleton.mpr ⟨c, ha⟩)

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

omit [Fintype α] [Fintype β] in
private theorem product_mem [Finite α] [Finite β] (P : α → Mat) (Q : β → Mat) {p q : Mat}
    (hp : p ∈ space P) (hq : q ∈ space Q) :
    p * q ∈ space (fun z : α × β ↦ P z.1 * Q z.2) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hp
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hq
  rw [Matrix.sum_mul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
  rw [Matrix.mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- One fixed matrix from the left Kraus space generates the whole
plane by multiplying the right Kraus space. -/
theorem exists_left_translate {K : γ → Mat} (P : α → Mat) (Q : β → Mat)
    (hs : choiRank (Kraus.mapLM K) = 2) (hv : 1 < choiRank (Kraus.mapLM Q))
    (hp : ∑ i, (P i)ᴴ * P i = 1) (he : Kraus.mapLM P * Kraus.mapLM Q = Kraus.mapLM K) :
    ∃ p ∈ space P, (space Q).map (LinearMap.mulLeft ℂ p) = space K := by
  rw [Module.End.mul_eq_comp, Kraus.mapLM_comp] at he
  rw [choiRank_mapLM_eq_finrank_span] at hs hv
  refine exists_plane hs hv ?_ ?_ ?_
  · intro p h₁ q h₂
    rw [← span_eq_of_mapLM_eq he]
    exact product_mem _ _ h₁ h₂
  · intro W hw
    rw [← span_eq_of_mapLM_eq he]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact hw _ (Submodule.subset_span (Set.mem_range_self i)) _
      (Submodule.subset_span (Set.mem_range_self j))
  · intro x hx
    by_contra! hn
    apply hx
    calc
      x = (∑ i, (P i)ᴴ * P i) * x := by rw [hp, Matrix.one_mul]
      _ = 0 := by
        rw [Matrix.sum_mul]
        apply Finset.sum_eq_zero
        intro i _
        rw [Matrix.mul_assoc, hn _ (Submodule.subset_span (Set.mem_range_self i)), Matrix.mul_zero]

/-- A nontrivial channel cut through a two-dimensional Kraus space
forces a nonscalar left multiplier. Only the left factor needs the
trace-preserving normalization. -/
theorem hasLeftMultiplier_of_prod {K : γ → Mat} (P : α → Mat) (Q : β → Mat)
    (hs : choiRank (Kraus.mapLM K) = 2)
    (ht : 1 < choiRank (Kraus.mapLM P)) (hv : 1 < choiRank (Kraus.mapLM Q))
    (hp : ∑ i, (P i)ᴴ * P i = 1) (he : Kraus.mapLM P * Kraus.mapLM Q = Kraus.mapLM K) :
    HasLeftMultiplier K := by
  obtain ⟨p, h₁, h₂⟩ := exists_left_translate P Q hs hv hp he
  rw [Module.End.mul_eq_comp, Kraus.mapLM_comp] at he
  rw [choiRank_mapLM_eq_finrank_span] at hs ht
  refine multiplier_of_plane hs ht ?_ h₁ h₂
  intro p hp q hq
  rw [← span_eq_of_mapLM_eq he]
  exact product_mem _ _ hp hq

end MPSTensor.LayerCut
