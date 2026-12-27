/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Normalization

/-!
# Exact elimination of private defect variables

Each cell has one private binary variable. With a fixed selection of gate
summands, adding its two transfers gives a swept identity on an untouched
cell and the physical operator on a touched cell. Multilinearity eliminates
all private variables under the same pins, without interchanging factors on
a wire or taking absolute values.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V W E : Type*} [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Wire

/-- All the cells, excluding the two intervening pins. -/
def blocks (w : Wire V E) :=
  w.before ++ [w.lower] ++ w.middle ++ [w.upper] ++ w.after

variable [CompleteSpace E] {w : Wire V E}

/-- A word has two constant factors, the prescribed pins. -/
def slots (i : w.Labels) : List (Block V E ⊕ (E →L[ℂ] E)) :=
  (w.before ++ [w.lower]).map Sum.inl ++ [Sum.inr i.left.select] ++
    w.middle.map Sum.inl ++ [Sum.inr i.right.select] ++
    (w.upper :: w.after).map Sum.inl

/-- Evaluate a word at a specified transfer in each cell. -/
def evaluate (i : w.Labels) (f : Block V E → E →L[ℂ] E) : ℂ :=
  ⟪w.Ω, ((slots i).map (Sum.elim f id)).prod w.Ω⟫_ℂ

omit [DecidableEq V] in
theorem evaluate_eq (i : w.Labels) (f : Block V E → E →L[ℂ] E) :
    evaluate i f =
      ⟪i.left.select (adjoint ((w.before ++ [w.lower]).map f).prod w.Ω),
        (w.middle.map f).prod (i.right.select (((w.upper :: w.after).map f).prod w.Ω))⟫_ℂ := by
  rw [IsStarProjection.inner_apply_left i.left.isStarProjection_select, adjoint_inner_left]
  simp [evaluate, slots, List.map_map, Function.comp_def, mul_apply_eq_comp]

theorem evaluate_eq_weight (i : w.Labels) (A : Finset V) :
    evaluate i (fun x ↦ x.eval w.Ω A) = w.weight i A := by
  rw [evaluate_eq, weight, left, right, reverse_prod_adjoint]
  rfl

omit [DecidableEq V] in
private theorem key_slots (i : w.Labels) (key : Block V E → V) :
    (slots i).filterMap (Sum.elim (some ∘ key) fun _ ↦ none) = w.blocks.map key := by
  simp [slots, blocks, List.filterMap_map, Function.comp_def, List.filterMap_cons]

omit [DecidableEq V] in
private theorem mem_slots (i : w.Labels) (c : Block V E) :
    Sum.inl c ∈ slots i ↔ c ∈ w.blocks := by
  simp [slots, blocks]

omit [DecidableEq V] [CompleteSpace E] in
private theorem map_same {α : Type*} (k : α → Option V) (x : V)
    (l : List α) (h : x ∉ l.filterMap k) (f g : α → E →L[ℂ] E)
    (hs : ∀ y ∈ l, k y ≠ some x → f y = g y) : l.map f = l.map g :=
  List.map_congr_left fun y hy ↦ hs y hy
    (fun he ↦ h (List.mem_filterMap.mpr ⟨y, hy, he⟩))

omit [CompleteSpace E] in
private theorem prod_map_add {α : Type*} (k : α → Option V) (x : V)
    (l : List α) (hc : (l.filterMap k).count x = 1) (f g r : α → E →L[ℂ] E) (a : ℂ)
    (hs : ∀ y ∈ l, k y ≠ some x → f y = g y ∧ g y = r y)
    (ha : ∀ y ∈ l, k y = some x → f y = g y + a • r y) :
    (l.map f).prod = (l.map g).prod + a • (l.map r).prod := by
  obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp
    (List.count_pos_iff.mp (by omega : 0 < (l.filterMap k).count x))
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hy
  rw [List.filterMap_append, List.filterMap_cons, hxy, List.count_append,
    List.count_cons_self] at hc
  have hp : x ∉ p.filterMap k := List.count_eq_zero.mp (by omega)
  have hq : x ∉ q.filterMap k := List.count_eq_zero.mp (by omega)
  have hfg (z) (hz : z ∈ p ++ y :: q) (hne : k z ≠ some x) := (hs z hz hne).1
  have hgr (z) (hz : z ∈ p ++ y :: q) (hne : k z ≠ some x) := (hs z hz hne).2
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ha y hy hxy,
    map_same k x p hp f g (fun z hz ↦ hfg z (by simp [hz])),
    map_same k x q hq f g (fun z hz ↦ hfg z (by simp [hz])),
    map_same k x p hp g r (fun z hz ↦ hgr z (by simp [hz])),
    map_same k x q hq g r (fun z hz ↦ hgr z (by simp [hz])),
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm]

/-- Changing only the transfer in a cell with a unique key acts linearly
on the entire pinned contraction. -/
theorem evaluate_add (i : w.Labels) (key : Block V E → V) (x : V)
    (hc : (w.blocks.map key).count x = 1) (f g r : Block V E → E →L[ℂ] E) (a : ℂ)
    (hs : ∀ y ∈ w.blocks, key y ≠ x → f y = g y ∧ g y = r y)
    (ha : ∀ y ∈ w.blocks, key y = x → f y = g y + a • r y) :
    evaluate i f = evaluate i g + a * evaluate i r := by
  have h := prod_map_add (Sum.elim (some ∘ key) fun _ ↦ none) x (slots i)
    (by rwa [key_slots]) (Sum.elim f id) (Sum.elim g id) (Sum.elim r id) a
    (by
      rintro (y|y) hy h
      · exact hs y ((mem_slots i y).mp hy) (fun he ↦ h (congrArg some he))
      · exact ⟨rfl, rfl⟩)
    (by
      rintro (y|y) hy h
      · exact ha y ((mem_slots i y).mp hy) (Option.some.inj h)
      · cases h)
  simp only [evaluate, h, add_apply, smul_apply, inner_add_right, inner_smul_right]

omit [DecidableEq V] in
theorem evaluate_congr (i : w.Labels) {f g : Block V E → E →L[ℂ] E}
    (h : ∀ y ∈ w.blocks, f y = g y) : evaluate i f = evaluate i g := by
  have he : (slots i).map (Sum.elim f id) = (slots i).map (Sum.elim g id) := by
    refine List.map_congr_left ?_
    rintro (y | y) hy
    · exact h y ((mem_slots i y).mp hy)
    · rfl
  rw [evaluate, evaluate, he]

end Wire

variable {w : W → Wire V E} {G : Finset V} {key : W → Block V E → V}

/-- Each variable outside `G` is a private defect variable of precisely one
cell. Gate events in `G` may touch several cells of several wires. -/
structure Private (w : W → Wire V E) (G : Finset V) (key : W → Block V E → V) : Prop where
  cell : ∀ j c, c ∈ (w j).blocks → key j c ∉ G
  unique : ∀ x, x ∉ G → ∃ j, ((w j).blocks.map (key j)).count x = 1 ∧
    ∀ k, k ≠ j → x ∉ (w k).blocks.map (key k)
  private_event : ∀ j c, c ∈ (w j).blocks → ∀ x ∈ c.incident, x ∉ G → key j c = x

/-- Eliminate all private events in `U`. The two terms sum to the clean
sweep when untouched and to the gate operator otherwise. -/
def recombine (w : W → Wire V E) (key : W → Block V E → V) (a : V → ℂ)
    (U A : Finset V) (j : W) (c : Block V E) : E →L[ℂ] E :=
  if key j c ∈ U then
    c.eval (w j).Ω A + a (key j c) • c.eval (w j).Ω (insert (key j c) A)
  else c.eval (w j).Ω A

private theorem recombine_other (h : Private w G key) {x : V} (hx : x ∉ G)
    {j : W} {c : Block V E} (hc : c ∈ (w j).blocks) (hne : key j c ≠ x)
    (a : V → ℂ) (U A : Finset V) :
    recombine w key a (insert x U) A j c = recombine w key a U A j c ∧
    recombine w key a U A j c = recombine w key a U (insert x A) j c := by
  have hn : x ∉ c.incident := fun hi ↦ hne (h.private_event _ _ hc _ hi hx)
  have he (T : Finset V) : insert x T ∩ c.incident = T ∩ c.incident := by
    ext z
    by_cases hz : z = x <;> simp [hz, hn]
  simp only [recombine, mem_insert, hne, false_or, Block.eval, he,
    insert_comm (key j c) x, and_self]

variable [Fintype W] [CompleteSpace E]

/-- The gate coefficients and the ordered wire contractions after summing
the private events in `U`. -/
def partialWeight {w : W → Wire V E} (i : ∀ j, (w j).Labels) (key : W → Block V E → V)
    (a : V → ℂ) (U A : Finset V) : ℂ :=
  (∏ x ∈ A, a x) * ∏ j, Wire.evaluate (i j) (recombine w key a U A j)

private theorem partialWeight_insert (h : Private w G key) {x : V} (hx : x ∉ G)
    (i : ∀ j, (w j).Labels) (a : V → ℂ) (U A : Finset V) (hu : x ∉ U) (ha : x ∉ A) :
    partialWeight i key a (insert x U) A =
      partialWeight i key a U A + partialWeight i key a U (insert x A) := by
  classical
  obtain ⟨j, hj, hj'⟩ := h.unique x hx
  let f (U A : Finset V) (k : W) := Wire.evaluate (i k) (recombine w key a U A k)
  have he : f (insert x U) A j = f U A j + a x * f U (insert x A) j := by
    refine Wire.evaluate_add (i j) (key j) x hj _ _ _ _ (fun c hc hn ↦
      recombine_other h hx hc hn a U A) ?_
    intro c _ he
    simp [recombine, he, hu]
  have hs (k : W) (hk : k ∈ univ.erase j) (c : Block V E) (hc : c ∈ (w k).blocks) :=
    recombine_other h hx hc
      (show key k c ≠ x from fun he ↦ hj' k (ne_of_mem_erase hk)
        (List.mem_map.mpr ⟨c, hc, he⟩)) a U A
  have h₁ : ∏ k ∈ univ.erase j, f (insert x U) A k = ∏ k ∈ univ.erase j, f U A k :=
    prod_congr rfl fun k hk ↦ Wire.evaluate_congr _ fun c hc ↦ (hs k hk c hc).1
  have h₂ : ∏ k ∈ univ.erase j, f U A k = ∏ k ∈ univ.erase j, f U (insert x A) k :=
    prod_congr rfl fun k hk ↦ Wire.evaluate_congr _ fun c hc ↦ (hs k hk c hc).2
  change (∏ z ∈ A, a z) * (∏ k, f (insert x U) A k) =
    (∏ z ∈ A, a z) * (∏ k, f U A k) + (∏ z ∈ insert x A, a z) * ∏ k, f U (insert x A) k
  rw [prod_insert ha, ← mul_prod_erase _ (f (insert x U) A) (mem_univ j),
    ← mul_prod_erase _ (f U A) (mem_univ j),
    ← mul_prod_erase _ (f U (insert x A)) (mem_univ j), he, h₁, h₂]
  ring

variable [Fintype V]

/-- Exact reduction to the ordinary gate expansion, for any assignment of
the two labels on each wire, including the trivial assignment. -/
theorem partition_eq_gate_sum (h : Private w G key) (i : ∀ j, (w j).Labels) (a : V → ℂ) :
    partition (weight w a i) univ = partition (partialWeight i key a Gᶜ) G := by
  suffices ∀ U : Finset V, U ⊆ Gᶜ →
      partition (weight w a i) univ = partition (partialWeight i key a U) Uᶜ by
    simpa using this Gᶜ (Subset.refl _)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    have he (A : Finset V) (j : W) : recombine w key a ∅ A j =
        fun c ↦ c.eval (w j).Ω A := by funext c; simp [recombine]
    simp [partition, weight, partialWeight, he, Wire.evaluate_eq_weight]
  | @insert x U hu ih =>
    intro hU
    obtain ⟨hx, hsub⟩ := insert_subset_iff.mp hU
    rw [ih hsub]
    have he : Uᶜ = insert x (insert x U)ᶜ := by
      ext z
      by_cases hz : z = x <;> simp [hz, hu]
    unfold partition
    rw [he, sum_powerset_insert (by simp), ← sum_add_distrib]
    refine sum_congr rfl fun A hA ↦ (partialWeight_insert h (mem_compl.mp hx) i a U A hu ?_).symm
    exact fun ha ↦ mem_compl.mp (mem_powerset.mp hA ha) (mem_insert_self _ _)

end TNLean.MPS.AreaLaw.FilteredWires

end
