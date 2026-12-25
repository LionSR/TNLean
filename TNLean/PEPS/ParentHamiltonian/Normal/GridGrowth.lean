/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Region.UnionClosure
public import TNLean.PEPS.ParentHamiltonian.Normal.RegionGluing

/-!
# Regional ground-space conditions on rectangles

A grid chart places a rectangle of integer points in a graph so that adjacent sites share a
coordinate. If all \(H\times K\) rectangles are injective, the conditions of the
\((H+1)\times K\) and \(H\times(K+1)\) rectangles imply those of the
\((H+1)\times(K+1)\) rectangles (`IsGridChart.corner`): two L-shapes are glued first, and their
overlap is a union of two injective rectangles. Longer rectangles follow by gluing two translates
(`IsGridChart.grow_right`, `IsGridChart.grow_up`).

Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2076--2095.
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The \(a\times b\) rectangle of integer points with lower left corner \((x,y)\). -/
def gridBox (x y a b : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico x (x + a) ×ˢ Finset.Ico y (y + b)

/-- Membership in a rectangle of integer points. -/
@[simp] theorem mem_gridBox {x y a b : ℕ} {p : ℕ × ℕ} :
    p ∈ gridBox x y a b ↔ (x ≤ p.1 ∧ p.1 < x + a) ∧ y ≤ p.2 ∧ p.2 < y + b := by
  simp [gridBox]

/-- An injective placement of the points of a \(B_1\times B_2\) rectangle in a graph such that
adjacent sites share a coordinate. -/
structure IsGridChart (Γ : SimpleGraph V) (φ : ℕ × ℕ → V) (B₁ B₂ : ℕ) : Prop where
  /-- Distinct points are placed at distinct sites. -/
  injOn : Set.InjOn φ (gridBox 0 0 B₁ B₂)
  /-- Adjacent sites share a coordinate. -/
  eq_or_eq : ∀ p ∈ gridBox 0 0 B₁ B₂, ∀ q ∈ gridBox 0 0 B₁ B₂, Γ.Adj (φ p) (φ q) →
    p.1 = q.1 ∨ p.2 = q.2

variable {A : Tensor Γ d} {φ : ℕ × ℕ → V} {B₁ B₂ H K : ℕ} {ψ : (V → Fin d) → ℂ}

/-- `SatisfiesRegionCondition.union` in the coordinates of a grid chart. -/
theorem IsGridChart.union (hφ : IsGridChart Γ φ B₁ B₂) (hpos : ∀ e, 0 < A.bondDim e)
    {T₁ T₂ T M : Finset (ℕ × ℕ)} (hT₁ : T₁ ⊆ gridBox 0 0 B₁ B₂) (hT₂ : T₂ ⊆ gridBox 0 0 B₁ B₂)
    (hT : T₁ ∪ T₂ = T) (hM : T₁ ∩ T₂ = M)
    (h₁ : SatisfiesRegionCondition A (T₁.image φ) ψ)
    (h₂ : SatisfiesRegionCondition A (T₂.image φ) ψ)
    (hinj₁ : RegionBlockedTensorInjective A (T₁.image φ))
    (hinj : RegionBlockedTensorInjective A (M.image φ))
    (hadj : ∀ p ∈ T₁, p ∉ T₂ → ∀ q ∈ T₂, q ∉ T₁ → ¬ Γ.Adj (φ p) (φ q)) :
    SatisfiesRegionCondition A (T.image φ) ψ := by
  subst hT hM
  rw [Finset.image_union]
  rw [Finset.image_inter_of_injOn _ _ (hφ.injOn.mono (by
    intro p hp
    rcases hp with hp | hp
    exacts [hT₁ hp, hT₂ hp]))] at hinj
  refine h₁.union h₂ hinj₁ hinj hpos fun u hu v hv => ?_
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu₁
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv₁
  exact hadj p hp (fun h => hu₂ (Finset.mem_image_of_mem _ h)) q hq
    (fun h => hv₂ (Finset.mem_image_of_mem _ h))

/-- A rectangle inside the coordinate range. -/
theorem gridBox_subset {x y a b : ℕ} (hx : x + a ≤ B₁) (hy : y + b ≤ B₂) :
    gridBox x y a b ⊆ gridBox 0 0 B₁ B₂ := by
  intro p hp
  rw [mem_gridBox] at hp ⊢
  omega

omit [Fintype V] [LinearOrder V] [DecidableRel Γ.Adj] in
/-- A grid chart restricts to smaller rectangles. -/
theorem IsGridChart.mono (hφ : IsGridChart Γ φ B₁ B₂) {C₁ C₂ : ℕ} (h₁ : C₁ ≤ B₁) (h₂ : C₂ ≤ B₂) :
    IsGridChart Γ φ C₁ C₂ :=
  have h := gridBox_subset (x := 0) (y := 0) (by omega) (by omega)
  ⟨hφ.injOn.mono (Finset.coe_subset.mpr h), fun p hp q hq => hφ.eq_or_eq p (h hp) q (h hq)⟩

/-- If all \(H\times K\) rectangles are injective, so is every larger rectangle. -/
theorem regionBlockedTensorInjective_image_gridBox (hpos : ∀ e, 0 < A.bondDim e)
    (hinj : ∀ x y, x + H ≤ B₁ → y + K ≤ B₂ →
      RegionBlockedTensorInjective A ((gridBox x y H K).image φ))
    {x y a b : ℕ} (ha : H ≤ a) (hb : K ≤ b) (hH : 0 < H) (hK : 0 < K)
    (hx : x + a ≤ B₁) (hy : y + b ≤ B₂) :
    RegionBlockedTensorInjective A ((gridBox x y a b).image φ) := by
  have h : gridBox x y a b = (Finset.range (a - H + 1) ×ˢ Finset.range (b - K + 1)).biUnion
      fun p => gridBox (x + p.1) (y + p.2) H K := by
    ext p
    simp only [Finset.mem_biUnion, mem_gridBox, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨min (p.1 - x) (a - H), min (p.2 - y) (b - K), by omega, by omega⟩
    · rintro ⟨i, j, h₁, h₂⟩
      omega
  rw [h, Finset.biUnion_image]
  refine (regionInjectivityUnionClosure_of_overlap A hpos).biUnion_injective ?_ _
    fun p hp => ?_
  · exact ⟨(0, 0), by simp⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact hinj _ _ (by omega) (by omega)

/-- **The corner step.** If all \(H\times K\) rectangles are injective, the conditions of the
\((H+1)\times K\) and \(H\times(K+1)\) rectangles imply those of the
\((H+1)\times(K+1)\) rectangles. Source: CPGSV21, arXiv:2011.12127, lines 2076--2095. -/
theorem IsGridChart.corner (hφ : IsGridChart Γ φ B₁ B₂) (hpos : ∀ e, 0 < A.bondDim e)
    (hH : 0 < H) (hK : 0 < K)
    (hinj : ∀ x y, x + H ≤ B₁ → y + K ≤ B₂ →
      RegionBlockedTensorInjective A ((gridBox x y H K).image φ))
    (h₁ : ∀ x y, x + (H + 1) ≤ B₁ → y + K ≤ B₂ →
      SatisfiesRegionCondition A ((gridBox x y (H + 1) K).image φ) ψ)
    (h₂ : ∀ x y, x + H ≤ B₁ → y + (K + 1) ≤ B₂ →
      SatisfiesRegionCondition A ((gridBox x y H (K + 1)).image φ) ψ)
    {x y : ℕ} (hx : x + (H + 1) ≤ B₁) (hy : y + (K + 1) ≤ B₂) :
    SatisfiesRegionCondition A ((gridBox x y (H + 1) (K + 1)).image φ) ψ := by
  have hno : ∀ p q : ℕ × ℕ, p ∈ gridBox x y (H + 1) (K + 1) → q ∈ gridBox x y (H + 1) (K + 1) →
      p.1 ≠ q.1 → p.2 ≠ q.2 → ¬ Γ.Adj (φ p) (φ q) := fun p q hp hq h h' hadj =>
    (hφ.eq_or_eq p (gridBox_subset hx hy hp) q (gridBox_subset hx hy hq) hadj).elim h h'
  have hsub := gridBox_subset (B₁ := B₁) (B₂ := B₂) hx hy
  have hI : ∀ x y, x + (H + 1) ≤ B₁ → y + K ≤ B₂ →
      RegionBlockedTensorInjective A ((gridBox x y (H + 1) K).image φ) := fun x y hx hy =>
    regionBlockedTensorInjective_image_gridBox hpos hinj (Nat.le_succ H) le_rfl hH hK hx hy
  -- the rectangle without its upper right corner
  have hL₁ : SatisfiesRegionCondition A
      (((gridBox x y (H + 1) (K + 1)).erase (x + H, y + K)).image φ) ψ := by
    refine hφ.union hpos (gridBox_subset (by omega) (by omega))
      (gridBox_subset (by omega) (by omega)) ?_ ?_ (h₁ x y (by omega) (by omega))
      (h₂ x y (by omega) (by omega)) (hI x y (by omega) (by omega))
      (hinj x y (by omega) (by omega)) ?_
    · ext p; simp only [Finset.mem_union, mem_gridBox, Finset.mem_erase, ne_eq, Prod.ext_iff]; omega
    · ext p; simp only [Finset.mem_inter, mem_gridBox]; omega
    · intro p hp hp' q hq hq'
      rw [mem_gridBox] at hp hp' hq hq'
      exact hno p q (by rw [mem_gridBox]; omega) (by rw [mem_gridBox]; omega)
        (by omega) (by omega)
  -- the rectangle without its lower left corner
  have hL₂ : SatisfiesRegionCondition A
      (((gridBox x y (H + 1) (K + 1)).erase (x, y)).image φ) ψ := by
    refine hφ.union hpos (gridBox_subset (by omega) (by omega))
      (gridBox_subset (by omega) (by omega)) ?_ ?_ (h₁ x (y + 1) (by omega) (by omega))
      (h₂ (x + 1) y (by omega) (by omega)) (hI x (y + 1) (by omega) (by omega))
      (hinj (x + 1) (y + 1) (by omega) (by omega)) ?_
    · ext p; simp only [Finset.mem_union, mem_gridBox, Finset.mem_erase, ne_eq, Prod.ext_iff]; omega
    · ext p; simp only [Finset.mem_inter, mem_gridBox]; omega
    · intro p hp hp' q hq hq'
      rw [mem_gridBox] at hp hp' hq hq'
      exact hno p q (by rw [mem_gridBox]; omega) (by rw [mem_gridBox]; omega)
        (by omega) (by omega)
  refine hφ.union hpos ((Finset.erase_subset _ _).trans hsub)
    ((Finset.erase_subset _ _).trans hsub) (M := gridBox x (y + 1) H K ∪ gridBox (x + 1) y H K)
    ?_ ?_ hL₁ hL₂ ?_ ?_ ?_
  · ext p; simp only [Finset.mem_union, mem_gridBox, Finset.mem_erase, ne_eq, Prod.ext_iff]; omega
  · ext p
    simp only [Finset.mem_inter, Finset.mem_union, mem_gridBox, Finset.mem_erase, ne_eq,
      Prod.ext_iff]
    omega
  · have e : (gridBox x y (H + 1) (K + 1)).erase (x + H, y + K) =
        gridBox x y (H + 1) K ∪ gridBox x y H (K + 1) := by
      ext p
      simp only [Finset.mem_union, mem_gridBox, Finset.mem_erase, ne_eq, Prod.ext_iff]; omega
    rw [e, Finset.image_union]
    exact (regionInjectivityUnionClosure_of_overlap A hpos).union_injective
      (hI x y (by omega) (by omega)) (regionBlockedTensorInjective_image_gridBox hpos hinj le_rfl
        (Nat.le_succ K) hH hK (by omega) (by omega))
  · rw [Finset.image_union]
    exact (regionInjectivityUnionClosure_of_overlap A hpos).union_injective
      (hinj x (y + 1) (by omega) (by omega))
      (hinj (x + 1) y (by omega) (by omega))
  · intro p hp hp' q hq hq'
    simp only [mem_gridBox, Finset.mem_erase, ne_eq, Prod.ext_iff] at hp hp' hq hq'
    exact hno p q (by rw [mem_gridBox]; omega) (by rw [mem_gridBox]; omega) (by omega) (by omega)

/-- **Growing rectangles to the right.** In a strip of height \(b\) whose rectangles of width at
least \(a\) are injective, the conditions of the rectangles of width \(a+1\) imply those of all wider
ones. -/
theorem IsGridChart.grow_right (hφ : IsGridChart Γ φ B₁ B₂)
    (hsucc : ∀ p ∈ gridBox 0 0 B₁ B₂, ∀ q ∈ gridBox 0 0 B₁ B₂, Γ.Adj (φ p) (φ q) →
      p.1 ≤ q.1 + 1) (hpos : ∀ e, 0 < A.bondDim e)
    {a b y : ℕ} (hy : y + b ≤ B₂)
    (hinj : ∀ x a', a ≤ a' → x + a' ≤ B₁ →
      RegionBlockedTensorInjective A ((gridBox x y a' b).image φ)) (ha : 0 < a)
    (h : ∀ x, x + (a + 1) ≤ B₁ → SatisfiesRegionCondition A ((gridBox x y (a + 1) b).image φ) ψ)
    {a' : ℕ} (haa' : a < a') : ∀ {x : ℕ}, x + a' ≤ B₁ →
    SatisfiesRegionCondition A ((gridBox x y a' b).image φ) ψ := by
  induction a', haa' using Nat.le_induction with
  | base => exact fun hx => h _ hx
  | succ c hc ih =>
    intro x hx
    refine hφ.union hpos (T₁ := gridBox x y c b) (T₂ := gridBox (x + 1) y c b)
      (M := gridBox (x + 1) y (c - 1) b) (gridBox_subset (by omega) hy)
      (gridBox_subset (by omega) hy) ?_ ?_ (ih (by omega)) (ih (by omega))
      (hinj _ _ (by omega) (by omega)) (hinj _ _ (by omega) (by omega)) ?_
    · ext p; simp only [Finset.mem_union, mem_gridBox]; omega
    · ext p; simp only [Finset.mem_inter, mem_gridBox]; omega
    · intro p hp hp' q hq hq' hadj
      have := hsucc q (gridBox_subset (by omega) hy hq) p (gridBox_subset (by omega) hy hp)
        hadj.symm
      rw [mem_gridBox] at hp hp' hq hq'
      omega

omit [Fintype V] in
private theorem image_swap_gridBox (φ : ℕ × ℕ → V) (x y a b : ℕ) :
    (gridBox y x b a).image (φ ∘ Prod.swap) = (gridBox x y a b).image φ := by
  rw [← Finset.image_image]
  congr 1
  ext p
  simp only [Finset.mem_image, mem_gridBox, Prod.exists, Prod.swap_prod_mk]
  exact ⟨by rintro ⟨i, j, h, rfl⟩; exact h.symm, fun h => ⟨p.2, p.1, h.symm, rfl⟩⟩

/-- **Growing rectangles upwards.** This is `IsGridChart.grow_right` with the coordinates
exchanged. -/
theorem IsGridChart.grow_up (hφ : IsGridChart Γ φ B₁ B₂)
    (hsucc : ∀ p ∈ gridBox 0 0 B₁ B₂, ∀ q ∈ gridBox 0 0 B₁ B₂, Γ.Adj (φ p) (φ q) →
      p.2 ≤ q.2 + 1) (hpos : ∀ e, 0 < A.bondDim e)
    {a b x : ℕ} (hx : x + a ≤ B₁)
    (hinj : ∀ y b', b ≤ b' → y + b' ≤ B₂ →
      RegionBlockedTensorInjective A ((gridBox x y a b').image φ)) (hb : 0 < b)
    (h : ∀ y, y + (b + 1) ≤ B₂ → SatisfiesRegionCondition A ((gridBox x y a (b + 1)).image φ) ψ)
    {b' : ℕ} (hbb' : b < b') {y : ℕ} (hy : y + b' ≤ B₂) :
    SatisfiesRegionCondition A ((gridBox x y a b').image φ) ψ := by
  have hs : ∀ p ∈ gridBox 0 0 B₂ B₁, p.swap ∈ gridBox 0 0 B₁ B₂ := fun p hp => by
    rw [mem_gridBox] at hp ⊢; exact hp.symm
  have hφ' : IsGridChart Γ (φ ∘ Prod.swap) B₂ B₁ :=
    ⟨fun p hp q hq h => Prod.swap_injective (hφ.injOn (hs p hp) (hs q hq) h),
      fun p hp q hq h => (hφ.eq_or_eq _ (hs p hp) _ (hs q hq) h).symm⟩
  simp only [← image_swap_gridBox φ] at hinj h ⊢
  exact hφ'.grow_right (fun p hp q hq => hsucc _ (hs p hp) _ (hs q hq)) hpos hx hinj hb h hbb' hy

end TNLean.PEPS
