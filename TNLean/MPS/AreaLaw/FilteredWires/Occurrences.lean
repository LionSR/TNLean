/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.CellConstruction

/-!
# Canonical indices for a physical list of gates

Use a disjoint sum of cell positions and matrix units labelled by the
occurrence in the list. Repeated gates remain distinct. All coefficients
and site factors are determined by the list.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody
open scoped Matrix

namespace TNLean.MPS.AreaLaw.FilteredWires.Gate

variable {W C : Type*} [DecidableEq W] {L q : ℕ} (l : List (Gate W L q))

/-- The two indices of a matrix unit, local to the support of occurrence `i`. -/
abbrev Entry (i : Fin l.length) := Local q (l.get i).S × Local q (l.get i).S

/-- A private cell or one alternative of an occurrence. -/
abbrev Event (C : Type*) := (W × C) ⊕ Σ i, Entry l i

namespace Event

variable [DecidableEq C]

def tag (C : Type*) (i : Fin l.length) : Entry l i ↪ Event l C :=
  (Function.Embedding.sigmaMk i).trans Function.Embedding.inr

def group (C : Type*) (i : Fin l.length) := univ.map (tag l C i)

def groups (C : Type*) := List.ofFn (group l C)

def coeff (δ : ℝ) : Event l C → ℂ
  | .inl _ => δ
  | .inr ⟨i, u⟩ => ((l.get i).matrix - 1) u.1 u.2

def factor : Event l C → W × Fin L → Matrix (Fin q) (Fin q) ℂ
  | .inl _ => fun _ ↦ 1
  | .inr ⟨i, u⟩ => (l.get i).unitAt u

omit [DecidableEq C] in
theorem mem_group {i : Fin l.length} {x : Event l C} :
    x ∈ group l C i ↔ ∃ u : Entry l i, x = Sum.inr ⟨i, u⟩ := by
  simp [group, tag, eq_comm]

omit [DecidableEq C] in
theorem disjoint : (groups l C).Pairwise Disjoint := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  refine disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨u, rfl⟩ := (mem_group l).mp hx
  obtain ⟨v, h⟩ := (mem_group l).mp hy
  exact hij.ne (congrArg Sigma.fst (Sum.inr.inj h))

@[simp] theorem private_not_mem (p : W × C) : Sum.inl p ∉ events (groups l C) := by
  simp [events, groups, mem_group]

@[simp] theorem tag_mem (i : Fin l.length) (u : Entry l i) :
    Sum.inr ⟨i, u⟩ ∈ events (groups l C) := by
  simpa [events, groups, mem_group] using (show ∃ a b, u = (a, b) from ⟨_, _, rfl⟩)

omit [DecidableEq C] in
theorem tagged (δ : ℝ) :
    List.Forall₂ (Tagged (coeff l δ) (factor l)) l (groups l C) := by
  refine List.forall₂_of_length_eq_of_get (by simp [groups]) fun k hk hk' ↦ ?_
  unfold groups
  rw [List.get_ofFn]
  let i : Fin l.length := ⟨k, hk⟩
  let f : Entry l i → group l C i :=
    fun u ↦ ⟨Sum.inr ⟨i, u⟩, (mem_group l).mpr ⟨u, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h ↦ (tag l C i).injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨u, rfl⟩ := (mem_group l).mp hx
      exact ⟨u, rfl⟩
  let e := Equiv.ofBijective f hf
  refine ⟨e.symm, ?_⟩
  change ∀ x : group l C i, _
  intro x
  obtain ⟨u, rfl⟩ := e.surjective x
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl, rfl⟩

omit [DecidableEq C] in
theorem card_group (i : Fin l.length) :
    (group l C i).card = q ^ (l.get i).S.card * q ^ (l.get i).S.card := by
  rw [group, card_map, card_univ, Fintype.card_prod]
  simp [Local, RegionConfig]

end Event
end TNLean.MPS.AreaLaw.FilteredWires.Gate

end
