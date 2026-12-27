/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBoundary
public import QICLean.ManyBody.Sites.Lattice.IntegerBoxGraph
public import QICLean.ManyBody.Sites.Lattice.RectangularTorus
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Counting crossings at fixed displacement

A single induction works for partial translations inside a box and
translations modulo arbitrary periods. Peel off one prescribed unit step.
Pairs which leave the set on that step inject into the boundary in its
direction. The remaining pairs inject into those for the shorter translation.
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

namespace ManyBody.Ferromagnet

variable {d : ℕ} {V : Type} {G : SimpleGraph V}

/-- Length of an integer displacement. -/
def steps (z : Fin d → ℤ) := ∑ i, (z i).natAbs

/-- One unit along an active coordinate. -/
def unitStep (z : Fin d → ℤ) (i : Fin d) : Fin d → ℤ :=
  Pi.single i (if 0 < z i then 1 else -1)

private theorem peel (z : Fin d → ℤ) (i : Fin d) (hi : z i ≠ 0) (b : Fin d → ℕ) :
    (∑ j, (z j).natAbs * b j) =
    b i + ∑ j, ((z - unitStep z i) j).natAbs * b j := by
  have he : b i = ∑ j, if j = i then b j else 0 := by simp
  conv_rhs => lhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst j
    have ha : (z i).natAbs = 1 + ((z - unitStep z i) i).natAbs := by
      simp only [Pi.sub_apply, unitStep, Pi.single_eq_same]
      split <;> omega
    rw [ha, add_mul, one_mul, ite_eq_left rfl]
  · simp [hj, unitStep]

/-- A displacement acts by a partial bijection. Each allowed translation
can be factored at any active coordinate without leaving the domain. -/
structure Translations (d : ℕ) (G : SimpleGraph V) where
  move : (Fin d → ℤ) → V → V → Prop
  start : ∀ {z x x' y}, move z x y → move z x' y → x = x'
  finish : ∀ {z x y y'}, move z x y → move z x y' → y = y'
  zero : ∀ {x y}, move 0 x y → x = y
  factor : ∀ {z x y}, move z x y → ∀ i, z i ≠ 0 →
    ∃ w, move (unitStep z i) x w ∧ move (z - unitStep z i) w y ∧ (x ≠ w → G.Adj x w)

namespace Translations

variable [Fintype V] [DecidableEq V] (D : Translations d G) (A : Finset V)

open scoped Classical in
/-- The part of the undirected edge boundary in one coordinate direction. -/
def axis (i : Fin d) :=
  (edgeBoundary G A).filter fun e ↦ ∃ x y z, e = s(x, y) ∧ D.move (unitStep z i) x y

omit [DecidableEq V] in
theorem axis_subset (i : Fin d) : D.axis A i ⊆ edgeBoundary G A := by
  classical
  exact filter_subset _ _

open scoped Classical in
/-- Ordered pairs leaving the set under a given translation. -/
def crossings (z : Fin d → ℤ) :=
  (A ×ˢ Aᶜ).filter fun p ↦ D.move z p.1 p.2

theorem mem_crossings {p : V × V} {z : Fin d → ℤ} :
    p ∈ D.crossings A z ↔ p.1 ∈ A ∧ p.2 ∉ A ∧ D.move z p.1 p.2 := by
  simp [crossings, and_assoc]

private theorem split_count (z : Fin d → ℤ) (i : Fin d) (hi : z i ≠ 0) :
    (D.crossings A z).card ≤
      (D.axis A i).card + (D.crossings A (z - unitStep z i)).card := by
  classical
  let P := D.crossings A z
  have hm (p : V × V) : ∃ w, p ∈ P → D.move (unitStep z i) p.1 w ∧
      D.move (z - unitStep z i) w p.2 ∧ (p.1 ≠ w → G.Adj p.1 w) := by
    by_cases hp : p ∈ P
    · exact (D.factor ((D.mem_crossings A).mp hp).2.2 i hi).imp fun _ hw _ ↦ hw
    · exact ⟨p.1, fun h ↦ (hp h).elim⟩
  choose w hw using hm
  have inj {p q : V × V} (hp : p ∈ P) (hq : q ∈ P) (he : w p = w q) : p = q := by
    obtain ⟨ha, hb, -⟩ := hw p hp
    rw [he] at ha hb
    exact Prod.ext (D.start ha (hw q hq).1) (D.finish hb (hw q hq).2.1)
  rw [← card_filter_add_card_filter_not (s := P) (p := fun p ↦ w p ∉ A)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (fun p ↦ s(p.1, w p))
    · intro p hp
      obtain ⟨hp, hwp⟩ := mem_filter.mp hp
      have hx := ((D.mem_crossings A).mp hp).1
      exact mem_filter.mpr ⟨mk_mem_edgeBoundary_iff.mpr
        ⟨(hw p hp).2.2 (fun h ↦ hwp (h ▸ hx)), Or.inl ⟨hx, hwp⟩⟩,
        p.1, w p, z, rfl, (hw p hp).1⟩
    · intro p hp q hq he
      obtain ⟨hp, hwp⟩ := mem_filter.mp hp
      obtain ⟨hq, hwq⟩ := mem_filter.mp hq
      rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
      · exact inj hp hq h
      · exact (hwq (h ▸ ((D.mem_crossings A).mp hp).1)).elim
  · apply card_le_card_of_injOn (fun p ↦ (w p, p.2))
    · intro p hp
      obtain ⟨hp, hwp⟩ := mem_filter.mp hp
      exact (D.mem_crossings A).mpr ⟨not_not.mp hwp, ((D.mem_crossings A).mp hp).2.1,
        (hw p hp).2.1⟩
    · intro p hp q hq he
      exact inj (mem_filter.mp hp).1 (mem_filter.mp hq).1 (congrArg Prod.fst he)

/-- Each unit of displacement costs at most the boundary in its direction. -/
theorem count (z : Fin d → ℤ) :
    (D.crossings A z).card ≤ ∑ i, (z i).natAbs * (D.axis A i).card := by
  by_cases hz : z = 0
  · subst z
    have he : D.crossings A 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      obtain ⟨hx, hy, h⟩ := (D.mem_crossings A).mp hp
      exact hy ((D.zero h) ▸ hx)
    simp [he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  change z i ≠ 0 at hi
  rw [peel z i hi (fun j ↦ (D.axis A j).card)]
  exact (D.split_count A z i hi).trans
    (Nat.add_le_add_left (count (z - unitStep z i)) _)
termination_by steps z
decreasing_by
  have h := peel z i hi (fun _ ↦ 1)
  simp only [mul_one] at h
  unfold steps
  omega

theorem count_le (z : Fin d → ℤ) :
    (D.crossings A z).card ≤ steps z * (edgeBoundary G A).card := by
  refine (D.count A z).trans ?_
  rw [steps, sum_mul]
  exact sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (card_le_card (D.axis_subset A i))

/-- Charge an arbitrary nonnegative cost to displacements. The chosen
representative need only execute the specified move. -/
theorem sum_le (δ : V → V → Fin d → ℤ) (hδ : ∀ x y, D.move (δ x y) x y)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (w : (Fin d → ℤ) → ℕ) (hw : ∀ z, (D.crossings A z).card ≤ w z) :
    (∑ x ∈ A, ∑ y ∈ Aᶜ, f (δ x y)) ≤
      ∑ z ∈ (A ×ˢ Aᶜ).image (Function.uncurry δ), w z * f z := by
  let P := A ×ˢ Aᶜ
  let g := Function.uncurry δ
  have he := sum_fiberwise_of_maps_to (s := P) (t := P.image g)
    (g := g) (fun p hp ↦ mem_image_of_mem _ hp) (fun p ↦ f (g p))
  rw [show (∑ x ∈ A, ∑ y ∈ Aᶜ, f (δ x y)) = ∑ p ∈ P, f (g p) from
    (sum_product A Aᶜ (fun p ↦ f (g p))).symm, ← he]
  refine sum_le_sum fun z _ ↦ ?_
  have hs : (P.filter fun p ↦ g p = z) ⊆ D.crossings A z := by
    intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    rw [← he]
    obtain ⟨ha, hb⟩ := mem_product.mp hp'
    exact (D.mem_crossings A).mpr ⟨ha, mem_compl.mp hb, hδ _ _⟩
  calc
    _ = ∑ _p ∈ P with g _p = z, f z :=
      sum_congr rfl fun p hp ↦ congrArg f (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hs).trans (hw z))) (hf z)

end Translations

/-- Partial translations of a free box. -/
def boxTranslations (a b : Fin d → ℤ) : Translations d (integerBoxGraph a b) where
  move z x y := y.val - x.val = z
  start := by
    intro z x x' y h h'
    exact Subtype.ext (sub_right_injective (h.trans h'.symm))
  finish := by
    intro z x y y' h h'
    exact Subtype.ext (sub_left_injective (h.trans h'.symm))
  zero := by
    intro x y h
    exact Subtype.ext (sub_eq_zero.mp h).symm
  factor := by
    intro z x y h i hi
    have hm : x.val + unitStep z i ∈ integerBox a b := by
      apply mem_integerBox.mpr
      intro j
      have hx := mem_integerBox.mp x.property j
      by_cases hji : j = i
      · subst j
        have hy := mem_integerBox.mp y.property i
        have hi' := congrFun h i
        simp only [Pi.sub_apply, Pi.add_apply, unitStep, Pi.single_eq_same] at hi' ⊢
        split <;> omega
      · simpa [unitStep, hji] using hx
    refine ⟨⟨_, hm⟩, add_sub_cancel_left _ _, ?_, fun _ ↦ ?_⟩
    · change y.val - (x.val + unitStep z i) = z - unitStep z i
      rw [← h, sub_add_eq_sub_sub]
    · change l1Dist x.val (x.val + unitStep z i) = 1
      rw [l1Dist_comm]
      simp only [l1Dist, Pi.add_apply, add_sub_cancel_left]
      rw [sum_eq_single i]
      · simp only [unitStep, Pi.single_eq_same]
        split <;> decide
      · exact fun j _ hj ↦ by simp [unitStep, hj]
      · simp

/-- Translations on a torus. A step in a collapsed axis need not be an edge. -/
def torusTranslations (P : Fin d → ℕ) : Translations d (rectangularTorusGraph P) where
  move z x y := y - x = fun j ↦ (z j : ZMod (P j))
  start := by
    intro z x x' y h h'
    exact sub_right_injective (h.trans h'.symm)
  finish := by
    intro z x y y' h h'
    exact sub_left_injective (h.trans h'.symm)
  zero := by
    intro x y h
    exact (sub_eq_zero.mp (by simpa using! h : y - x = 0)).symm
  factor := by
    intro z x y h i hi
    let u : ∀ j, ZMod (P j) := fun j ↦ (unitStep z i j : ZMod (P j))
    refine ⟨x + u, add_sub_cancel_left _ _, ?_, fun hne ↦ ?_⟩
    · rw [sub_add_eq_sub_sub, h]
      funext j
      simp [u]
    · rw [rectangularTorusGraph, circulantGraph_adj]
      refine ⟨hne, ?_⟩
      by_cases hs : 0 < z i
      · refine Or.inr ⟨i, ?_⟩
        rw [add_sub_cancel_left]
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [u, unitStep, hs]
        · simp [u, unitStep, hj]
      · refine Or.inl ⟨i, ?_⟩
        rw [← neg_sub, add_sub_cancel_left]
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [u, unitStep, hs]
        · simp [u, unitStep, hj]

/-- A shortest coordinate representative with positive sign at a half-period. -/
def periodicShift {P : Fin d → ℕ} (x y : ∀ j, ZMod (P j)) : Fin d → ℤ :=
  fun j ↦ (y j - x j).valMinAbs

theorem periodicShift_move {P : Fin d → ℕ} (x y : ∀ j, ZMod (P j)) :
    (torusTranslations P).move (periodicShift x y) x y := by
  change y - x = _
  funext j
  simp [periodicShift, ZMod.coe_valMinAbs]

end ManyBody.Ferromagnet
