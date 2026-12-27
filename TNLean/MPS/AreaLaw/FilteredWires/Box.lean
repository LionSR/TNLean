/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.SlabCounts

/-!
# Counting the gates crossing a cube

A crossing gate touches the inside of a boundary strip. Each of the
six strips has at most the range times the area many sites. The bound
uses only a count of the occurrences meeting a single site.
-/

@[expose] public section

open Finset Matrix ManyBody

namespace TNLean.MPS.AreaLaw.FilteredWires.Box

open Gate

/-- Horizontal coordinates in the rectangular box. -/
abbrev Columns (X Y : ℕ) := Fin X × Fin Y

/-- Physical sites, with vertical coordinate last. -/
abbrev Site (X Y L : ℕ) := Columns X Y × Fin L

variable {X Y L q r d : ℕ} {l : List (Gate (Columns X Y) L q)}

/-- Coordinate diameter at most `r`. The two sites range over ordered pairs. -/
def Range (r : ℕ) (S : Finset (Site X Y L)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    x.1.1.val ≤ y.1.1.val + r ∧ x.1.2.val ≤ y.1.2.val + r ∧ x.2.val ≤ y.2.val + r

/-- The gate list can be in any order. A depth-`d` circuit with disjoint
supports in each layer has at most `d` occurrences meeting any site. -/
structure Circuit (l : List (Gate (Columns X Y) L q)) (r d : ℕ) : Prop where
  nonempty : ∀ h ∈ l, h.S.Nonempty
  diameter : ∀ h ∈ l, Range r h.S
  depth : ∀ v, l.countP (fun h ↦ decide (v ∈ h.S)) ≤ d

private theorem card_ball (n a r : ℕ) : (interval n (a - r) (a + r + 1)).card ≤ 2 * r + 1 :=
  (card_interval_le _ _).trans (by omega)

theorem Circuit.sparse (p : Circuit l r d) : Sparse l ((2 * r + 1) ^ 3) d := by
  refine ⟨p.nonempty, ?_, p.depth⟩
  intro h hh
  obtain ⟨⟨⟨i, j⟩, k⟩, hk⟩ := p.nonempty h hh
  let T := (interval X (i.val - r) (i.val + r + 1) ×ˢ interval Y (j.val - r) (j.val + r + 1)) ×ˢ
    interval L (k.val - r) (k.val + r + 1)
  have he : h.S ⊆ T := by
    intro x hx
    have hu := p.diameter _ hh _ hk _ hx
    have hv := p.diameter _ hh _ hx _ hk
    simp only [T, mem_product, mem_interval] at hu hv ⊢
    omega
  refine (card_le_card he).trans ?_
  simp only [T, card_product, pow_succ, pow_zero, one_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (card_ball ..) (card_ball ..)) (card_ball ..)

/-- Two inner strips in one coordinate. -/
def ends (n a R r : ℕ) :=
  interval n a (a + r) ∪ interval n (a + R - r) (a + R)

private theorem card_ends (n a R r : ℕ) : (ends n a R r).card ≤ 2 * r := by
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add ((card_interval_le _ _).trans (by omega))
    ((card_interval_le _ _).trans (by omega))

def side (n a R : ℕ) := interval n a (a + R)

theorem card_side (n a R : ℕ) : (side n a R).card ≤ R :=
  (card_interval_le _ _).trans (by omega)

variable (a b c R : ℕ)

/-- Region with lower corner `(a,b,c)`. -/
def cube (X Y L : ℕ) (a b c R : ℕ) :=
  (side X a R ×ˢ side Y b R) ×ˢ side L c R

def shell (X Y L : ℕ) (a b c R r : ℕ) :=
  ((ends X a R r ×ˢ side Y b R) ×ˢ side L c R) ∪
  ((side X a R ×ˢ ends Y b R r) ×ˢ side L c R) ∪
  ((side X a R ×ˢ side Y b R) ×ˢ ends L c R r)

theorem card_shell :
    (shell X Y L a b c R r).card ≤ 6 * r * R ^ 2 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) le_rfl).trans ?_)
  simp only [card_product]
  have hx := card_side X a R
  have hy := card_side Y b R
  have hz := card_side L c R
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul (card_ends _ _ _ _) hy) hz)
    (Nat.mul_le_mul (Nat.mul_le_mul hx (card_ends _ _ _ _)) hz))
    (Nat.mul_le_mul (Nat.mul_le_mul hx hy) (card_ends _ _ _ _))).trans_eq ?_
  ring

private theorem in_side {n i R r : ℕ} {x y : Fin n} (hx : x ∈ side n i R)
    (ho : x ∉ ends n i R r) (hl : x.val ≤ y.val + r) (hu : y.val ≤ x.val + r) :
    y ∈ side n i R := by
  simp only [side, ends, mem_union, mem_interval] at hx ho ⊢
  omega

theorem crossing {S : Finset (Site X Y L)} (hr : Range r S)
    (h : ¬(S ⊆ cube X Y L a b c R ∨ Disjoint S (cube X Y L a b c R))) :
    ∃ x ∈ shell X Y L a b c R r, x ∈ S := by
  obtain ⟨x, hx, hi⟩ := not_disjoint_iff.mp (fun h' ↦ h (Or.inr h'))
  obtain ⟨y, hy, ho⟩ := not_subset.mp (fun h' ↦ h (Or.inl h'))
  refine ⟨x, ?_, hx⟩
  by_contra hn
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_product.mp hi |>.imp_left mem_product.mp
  obtain ⟨l₁, l₂, l₃⟩ := hr _ hx _ hy
  obtain ⟨u₁, u₂, u₃⟩ := hr _ hy _ hx
  simp only [shell, mem_union, mem_product, h₁, h₂, h₃, and_true, true_and, not_or] at hn
  exact ho (mem_product.mpr ⟨mem_product.mpr ⟨in_side h₁ hn.1.1 l₁ u₁,
    in_side h₂ hn.1.2 l₂ u₂⟩, in_side h₃ hn.2 l₃ u₃⟩)

private theorem charge_le (p : Circuit l r d) :
    (l.map (charge (cube X Y L a b c R))).sum ≤
      (2 * r + 1) ^ 3 * ∑ v ∈ shell X Y L a b c R r,
        l.countP (fun h ↦ decide (v ∈ h.S)) := by
  induction l with
  | nil => simp
  | cons h l ih =>
    have he := List.mem_cons_self (a := h) (l := l)
    have pt : Circuit l r d := by
      refine ⟨fun i hi ↦ p.nonempty i (List.mem_cons_of_mem _ hi),
        fun i hi ↦ p.diameter i (List.mem_cons_of_mem _ hi), fun v ↦ ?_⟩
      exact le_trans (by rw [List.countP_cons]; exact Nat.le_add_right _ _) (p.depth v)
    simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq,
      sum_add_distrib, mul_add]
    rw [add_comm]
    apply Nat.add_le_add (ih pt)
    rw [charge]
    split
    · exact Nat.zero_le _
    rename_i hn
    obtain ⟨x, hx, hs⟩ := crossing a b c R (p.diameter h he) hn
    refine (p.sparse.size _ he).trans (Nat.le_mul_of_pos_right _ ?_)
    exact sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨x, hx, by simp [hs]⟩

theorem Circuit.surface (p : Circuit l r d) :
    (l.map (charge (cube X Y L a b c R))).sum ≤ (2 * r + 1) ^ 3 * (6 * r * d) * R ^ 2 := by
  have he := sum_le_card_nsmul (shell X Y L a b c R r)
    (fun v ↦ l.countP (fun h ↦ decide (v ∈ h.S))) d (fun v _ ↦ p.depth v)
  rw [smul_eq_mul] at he
  refine (charge_le a b c R p).trans ((Nat.mul_le_mul_left _
    (he.trans (Nat.mul_le_mul_right _ (card_shell a b c R)))).trans_eq ?_)
  ring

end TNLean.MPS.AreaLaw.FilteredWires.Box
