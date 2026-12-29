/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Routing.Tensors

/-!
# Contracting a tensor network in parts

Assign each vertex to a block. All wires internal to a block can be
summed out before summing over the wires joining distinct blocks. The
resulting table for each block uses only the physical indices of its
vertices and the wires crossing its cut. These are precisely the
parameters in the polynomial obstruction to universality.
-/

@[expose] public section

open Finset
namespace TNLean.Network.Routing.Graph

variable {V E B : Type*} (G : Graph V E) (a : V → ℕ) (f : E → ℤ) (b : V → B)

/-- Wires between different blocks. -/
abbrev Between := {w : Wire f // b (G.src f w) ≠ b (G.dst f w)}

/-- Wires internal to a particular block. -/
abbrev Inside (i : B) :=
  {w : Wire f // b (G.src f w) = i ∧ b (G.dst f w) = i}

/-- Wires crossing the boundary of a particular block, in either direction. -/
abbrev Across (i : B) :=
  {w : Wire f // (b (G.src f w) = i ∧ b (G.dst f w) ≠ i) ∨
    (b (G.src f w) ≠ i ∧ b (G.dst f w) = i)}

/-- A block has the physical indices of all its vertices. -/
abbrev Physical (i : B) := (v : {v // b v = i}) → Fin (a v.val) → Bool

/-- A single entry of the table at a block. -/
abbrev Key (i : B) := Physical a b i × (G.Across f b i → Bool)

/-- One parameter per entry per block. -/
abbrev Parameter := (i : B) × G.Key a f b i

def restrictBetween (u : Wire f → Bool) : G.Between f b → Bool := fun w ↦ u w.val

def restrictInside (u : Wire f → Bool) (i : B) : G.Inside f b i → Bool := fun w ↦ u w.val

/-- This substitution has an inverse even for loops, isolated vertices,
and partitions with empty blocks. -/
theorem split_bijective :
    Function.Bijective (fun u ↦ (G.restrictBetween f b u, G.restrictInside f b u)) := by
  classical
  constructor
  · intro u v h
    funext w
    by_cases hw : b (G.src f w) = b (G.dst f w)
    · exact congrFun (congrFun (congrArg Prod.snd h) _) ⟨w, rfl, hw.symm⟩
    · exact congrFun (congrArg Prod.fst h) ⟨w, hw⟩
  · rintro ⟨t, s⟩
    refine ⟨fun w ↦ if h : b (G.src f w) = b (G.dst f w) then s _ ⟨w, rfl, h.symm⟩
      else t ⟨w, h⟩, ?_⟩
    apply Prod.ext
    · funext w
      exact dite_eq_right w.property
    · funext i w
      obtain ⟨w, rfl, hw⟩ := w
      exact dite_eq_left hw.symm

/-- The physical and virtual indices seen by the contracted block. -/
def keyAt (x : Config a) (t : G.Between f b → Bool) (i : B) : G.Key a f b i :=
  (fun v ↦ x v.val, fun w ↦ t ⟨w.val, by
    intro he
    rcases w.property with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact hr (he.symm.trans hl)
    · exact hl (he.trans hr)⟩)

variable [DecidableEq B] {G a f b} {R : Type*} [CommSemiring R]

/-- At each end of an incoming wire use its internal or boundary bit. -/
def inputBit (i : B) (k : G.Key a f b i) (s : G.Inside f b i → Bool)
    (v : {v // b v = i}) (w : G.Incoming f v.val) : Bool :=
  if h : b (G.src f w.val) = i then s ⟨w.val, h, w.property.symm ▸ v.property⟩
  else k.2 ⟨w.val, Or.inr ⟨h, w.property.symm ▸ v.property⟩⟩

/-- Use the destination of the wire to distinguish a boundary bit from an internal bit. -/
def outputBit (i : B) (k : G.Key a f b i) (s : G.Inside f b i → Bool)
    (v : {v // b v = i}) (w : G.Outgoing f v.val) : Bool :=
  if h : b (G.dst f w.val) = i then s ⟨w.val, w.property.symm ▸ v.property, h⟩
  else k.2 ⟨w.val, Or.inl ⟨w.property.symm ▸ v.property, h⟩⟩

variable [Fintype V]

/-- The contribution of one choice of all the internal indices of this block. -/
def blockProduct (T : G.Tensors a f R) (i : B) (k : G.Key a f b i)
    (s : G.Inside f b i → Bool) : R :=
  ∏ v : {v // b v = i}, T v.val (k.1 v) (inputBit i k s v) (outputBit i k s v)

private theorem blockProduct_eq (T : G.Tensors a f R) (x : Config a)
    (u : Wire f → Bool) (i : B) :
    blockProduct T i (G.keyAt a f b x (G.restrictBetween f b u) i) (G.restrictInside f b u i) =
      ∏ v : {v // b v = i}, entry T x u v.val := by
  refine prod_congr rfl fun v _ ↦ ?_
  unfold entry
  congr 1
  · funext w
    unfold inputBit
    split <;> rfl
  · funext w
    unfold outputBit
    split <;> rfl

variable [Fintype E] [DecidableEq E] (b)

/-- Sum out precisely the internal wires of this block. -/
def blockTable (T : G.Tensors a f R) (k : G.Parameter a f b) : R :=
  ∑ s, blockProduct T k.1 k.2 s

/-- **Block contraction.** The original contraction is a sum over only
the wires between distinct blocks, with a product of one table entry per
block. No bound on those entries occurs. -/
theorem contract_blocks [Fintype B] (T : G.Tensors a f R) (x : Config a) :
    contract T x = ∑ t : G.Between f b → Bool,
      ∏ i, blockTable b T ⟨i, G.keyAt a f b x t i⟩ := by
  let L := fun p : (G.Between f b → Bool) × ((i : B) → G.Inside f b i → Bool) ↦
    ∏ i, blockProduct T i (G.keyAt a f b x p.1 i) (p.2 i)
  have he : contract T x = ∑ p, L p := by
    refine Fintype.sum_bijective _ (G.split_bijective f b) _ _ ?_
    intro u
    simp only [L, blockProduct_eq]
    exact (Fintype.prod_fiberwise b (entry T x u)).symm
  rw [he, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ ↦ ?_
  unfold blockTable
  rw [Fintype.prod_sum]

end TNLean.Network.Routing.Graph
