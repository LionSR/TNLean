/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.SlabCounts

/-!
# Constructing the cell presentation of a slab array

The input consists of physical states, Hamiltonians, the gate list,
a footprint and the partition of the vertical axis. The operators in
every cell and their private indices are constructed from this input.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody ContinuousLinearMap
open scoped Matrix MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

open Gate

/-- A common partition, footprint, physical gates and possibly different
full-wire Hamiltonians. -/
structure SlabArray (W C : Type*) [DecidableEq W] [DecidableEq C] (L q t s d : ℕ) (g : ℝ) where
  o : Slabs C L t
  footprint : Finset W
  l : List (Gate W L q)
  sparse : Sparse l s d
  Ω : W → WireSpace L q
  unit : ∀ j, ‖Ω j‖ = 1
  Φ : W → BondInteraction L q
  nonneg : ∀ j i, 0 ≤ (Φ j).term i
  le : ∀ j i, (Φ j).term i ≤ 1
  ff : ∀ j, Ω j ∈ (Φ j).zeroSpace
  gap : ∀ j, ((Φ j).hamiltonian - (g : ℂ) •
    (1 - vecMulVec (Ω j).ofLp (star (Ω j).ofLp))).PosSemidef

namespace SlabArray

variable {W C : Type*} [DecidableEq W] [DecidableEq C] {L q t d s : ℕ} {g : ℝ}
  (a : SlabArray W C L q t s d g)

/-- Occurrences in the Gram product. -/
abbrev gates := doubled a.l

abbrev Index := Event a.gates C

def clean (j : W) (c : C) : WireOp L q :=
  if a.o.lo c + t + 1 ≤ a.o.hi c then sqrtComplementProd (bondOps (a.Φ j)) (L - 1) ^ t
  else vacuum (a.Ω j)

def block (j : W) (c : C) : Block a.Index (WireSpace L q) :=
  let H := a.o.alternatives a.gates (j, c)
  Block.withDefect (a.Ω j) (a.clean j c) (budget (s * 3)) (Sum.inl (j, c)) H
    (fun A ↦ along (collect (Event.groups a.gates C)
      (fun x i ↦ Event.factor a.gates x (j, i)) H A (a.o.heights c)))

def wire (j : W) : Wire a.Index (WireSpace L q) where
  Ω := a.Ω j
  unit := a.unit j
  before := a.o.before.map (a.block j)
  lower := a.block j a.o.lower
  middle := a.o.middle.map (a.block j)
  upper := a.block j a.o.upper
  after := a.o.after.map (a.block j)
  marked := decide (j ∈ a.footprint)

theorem blocks (j : W) : (a.wire j).blocks = a.o.order.map (a.block j) := by
  simp [wire, Wire.blocks, Slabs.order]

theorem incident (j : W) (c : C) :
    (a.block j c).incident = a.o.incident a.gates (j, c) := rfl

theorem private_iff (j : W) (c : C) (p : W × C) :
    Sum.inl p ∈ (a.block j c).incident ↔ (j, c) = p := by
  rw [incident, Slabs.mem_incident, Slabs.touches, mem_singleton]

theorem injective (j : W) : Function.Injective (a.block j) := by
  intro c e he
  have h := (a.private_iff j c (j, c)).mpr rfl
  rw [he, a.private_iff] at h
  exact (Prod.mk.inj h).2.symm

/-- Recover the slab name from the private incident index. -/
def name (j : W) : Block a.Index (WireSpace L q) → C :=
  let _ : Nonempty C := ⟨a.o.lower⟩
  Function.invFun (a.block j)

@[simp] theorem name_block (j : W) (c : C) : a.name j (a.block j c) = c := by
  let _ : Nonempty C := ⟨a.o.lower⟩
  exact Function.leftInverse_invFun (a.injective j) c

def key (j : W) (b : Block a.Index (WireSpace L q)) : a.Index := Sum.inl (j, a.name j b)

theorem keys (j : W) :
    ((a.wire j).blocks.map (a.key j)) = a.o.order.map fun c ↦ Sum.inl (j, c) := by
  simp [a.blocks, List.map_map, Function.comp_def, key]

theorem privateCells : Private a.wire (events (Event.groups a.gates C)) a.key := by
  constructor
  · exact fun _ _ _ ↦ Event.private_not_mem _ _
  · rintro (⟨j, c⟩ | ⟨i, u⟩) hx
    · refine ⟨j, ?_, ?_⟩
      · rw [a.keys, @List.count_eq_countP a.Index instBEqOfDecidableEq _ _,
          List.countP_map, ← a.o.once c,
          List.count_eq_countP]
        apply List.countP_congr
        intro x _
        simp only [Function.comp_apply, @beq_iff_eq a.Index (instBEqOfDecidableEq) _ _ _,
          beq_iff_eq, Sum.inl.injEq, Prod.mk.injEq, true_and, eq_self]
      · intro k hk
        simp [a.keys, hk]
    · exact (hx (Event.tag_mem _ _ _)).elim
  · intro j b hb x hx hn
    rw [a.blocks] at hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    rcases mem_insert.mp hx with rfl | hx
    · simp [key]
    exact (hn (Slabs.alt_subset hx)).elim

variable [Fintype W]

/-- Every physical gate, its adjoint, and every private defect now have
the correct place in the expansion. -/
def presentation : Presentation a.wire (Event.coeff a.gates (budget (s * 3))) a.l where
  groups := Event.groups a.gates C
  distinct := Event.disjoint _
  X := Event.factor a.gates
  alternatives := Event.tagged _ _
  key := a.key
  privateCells := a.privateCells
  support j b := a.o.heights (a.name j b)
  cover j i := by
    rw [a.blocks, List.countP_map, ← a.o.once (a.o.owner i), List.count_eq_countP]
    apply List.countP_congr
    intro c _
    simp only [Function.comp_apply, name_block, Slabs.heights, decide_eq_true_eq,
      a.o.owns, beq_iff_eq]
    exact eq_comm
  visible j b hb i hi x _ hx := by
    rw [a.blocks] at hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    rw [a.name_block] at hi
    exact Slabs.visible hi hx
  shared S hs := by
    obtain ⟨j, c, hc, hne⟩ := Slabs.shared a.sparse.doubled.nonempty hs a.o
    refine ⟨j, a.block j c, ?_, hc, ?_⟩
    · rw [a.blocks]
      exact List.mem_map.mpr ⟨c, a.o.member _, rfl⟩
    · rwa [a.name_block]

end SlabArray
end TNLean.MPS.AreaLaw.FilteredWires

end
