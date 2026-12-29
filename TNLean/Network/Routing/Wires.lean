/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Routing.Flow
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Local equality tests for transmitting tensor indices

A unit of integral flow gives one binary wire. At a vertex other than
the source, the incoming wires are matched bijectively to the physical
bits and the outgoing wires. For any assignment of physical bits there
is a solution of all these equality tests. Conversely the physical bits
are determined by what the source sees in any solution.

The first assertion follows by taking a fixed point of a monotone map.
For the second, count the disagreements of two solutions. A cycle can
carry a disagreement but cannot feed it to a physical bit. Thus there
is no need to decompose the integral flow into paths.
-/

@[expose] public section

open Finset
namespace TNLean.Network.Routing.Graph

variable {V E : Type*}

/-- Physical bits, grouped by vertex. -/
abbrev Config (a : V → ℕ) := (i : V) → Fin (a i) → Bool

/-- Each unit of flow is a separate wire. -/
abbrev Wire (f : E → ℤ) := (e : E) × Fin (f e).natAbs

variable (G : Graph V E) (f : E → ℤ)

/-- Initial endpoint, allowing flow against the reference orientation. -/
def src (w : Wire f) : V :=
  if 0 ≤ f w.1 then G.left w.1 else G.right w.1

/-- Terminal endpoint. -/
def dst (w : Wire f) : V :=
  if 0 ≤ f w.1 then G.right w.1 else G.left w.1

abbrev Incoming (i : V) := {w : Wire f // G.dst f w = i}
abbrev Outgoing (i : V) := {w : Wire f // G.src f w = i}

variable [DecidableEq V] [Fintype E]

theorem card_balance (i : V) :
    (Fintype.card (G.Incoming f i) : ℤ) - Fintype.card (G.Outgoing f i) = G.net f i := by
  unfold Incoming Outgoing
  rw [Fintype.card_subtype, Fintype.card_subtype, ← sum_boole, ← sum_boole,
    ← sum_sub_distrib, Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  have ha := abs_choice (f e)
  have hh := abs_nonneg (f e)
  by_cases hs : 0 ≤ f e <;> by_cases hl : G.left e = i <;> by_cases hr : G.right e = i <;>
    simp [src, dst, hs, hl, hr, eq_comm (a := i)] <;> omega

variable {G f} {a : V → ℕ} {z : V}

/-- A bijection of local wires at each vertex except the source. -/
abbrev Wiring (G : Graph V E) (a : V → ℕ) (z : V) (f : E → ℤ) :=
  ∀ i, i ≠ z → G.Incoming f i ≃ Fin (a i) ⊕ G.Outgoing f i

/-- The bijections exist by exact conservation at the nonsource vertices. -/
noncomputable def Supplies.wiring (h : G.Supplies a z f) : G.Wiring a z f := by
  intro i hi
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  have hcard := G.card_balance f i
  rw [h.2 i hi] at hcard
  omega

variable (σ : G.Wiring a z f)

omit [Fintype E] [DecidableEq V] in
/-- Each slot is either a physical bit or the value of an outgoing wire. -/
def slot (x : Config a) (u : Wire f → Bool) (i : V) :
    Fin (a i) ⊕ G.Outgoing f i → Bool :=
  Sum.elim (x i) fun w ↦ u w.val

/-- All equality tests at a vertex. There are no tests at the source. -/
def Matches (x : Config a) (u : Wire f → Bool) (i : V) : Prop :=
  ∀ (hi : i ≠ z) (w : G.Incoming f i), u w.val = slot x u i (σ i hi w)

/-- Read each wire from its destination. The source ignores the values
on incoming wires. -/
private def update (x : Config a) : (Wire f → Bool) →o (Wire f → Bool) where
  toFun u w :=
    if h : G.dst f w ≠ z then slot x u _ (σ _ h ⟨w, rfl⟩) else false
  monotone' := by
    intro u v huv w
    dsimp
    split
    · rename_i h
      cases σ _ h ⟨w, rfl⟩ with
      | inl j => exact le_rfl
      | inr t => exact huv t.val
    · exact le_rfl

omit [Fintype E] [DecidableEq V] in
theorem exists_match (x : Config a) :
    ∃ u, ∀ i, Matches σ x u i := by
  classical
  let F := update σ x
  refine ⟨F.lfp, ?_⟩
  intro i hi w
  have he := congrFun F.map_lfp w.val
  obtain ⟨w, rfl⟩ := w
  exact he.symm.trans (dite_eq_left hi)

private def diff (x y : Bool) : ℕ := if x = y then 0 else 1

variable [Fintype V]

omit [Fintype V] in
private theorem count_at_vertex {x y : Config a} {u v : Wire f → Bool}
    (i : V) (hi : i ≠ z) (hu : Matches σ x u i) (hv : Matches σ y v i) :
    ∑ w : G.Incoming f i, diff (u w.val) (v w.val) =
      (∑ j, diff (x i j) (y i j)) + ∑ w : G.Outgoing f i, diff (u w.val) (v w.val) := by
  let d := fun j : Fin (a i) ⊕ G.Outgoing f i ↦ diff (slot x u i j) (slot y v i j)
  rw [Fintype.sum_equiv (σ i hi) _ d (fun w ↦ by rw [hu hi w, hv hi w]),
    Fintype.sum_sum_type]
  rfl

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- Two consistent assignments that agree on the source's physical index
and outgoing wires give the same physical configuration everywhere. -/
theorem eq_of_source [Finite V] [Finite E] {x y : Config a} {u v : Wire f → Bool}
    (hu : ∀ i, Matches σ x u i) (hv : ∀ i, Matches σ y v i)
    (hz : x z = y z) (ho : ∀ w, G.src f w = z → u w = v w) : x = y := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  let d := fun w ↦ diff (u w) (v w)
  let c := fun i ↦ ∑ j, diff (x i j) (y i j)
  have hc : ∑ i, c i + ∑ w, d w ≤ ∑ w, d w := by
    conv_lhs => rhs; rw [← Fintype.sum_fiberwise (G.src f) d]
    conv_rhs => rw [← Fintype.sum_fiberwise (G.dst f) d]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : i = z
    · subst i
      have hh (w : G.Outgoing f z) : d w.val = 0 := by
        simp [d, diff, ho _ w.property]
      have hzero : (∑ w : G.Outgoing f z, d w.val) = 0 := sum_eq_zero fun w _ ↦ hh w
      rw [hzero]
      simp [c, hz, diff]
    exact (count_at_vertex σ i hi (hu i) (hv i)).symm.le
  have hc0 : ∑ i, c i = 0 := by omega
  funext i j
  have hci : c i = 0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hc0 i (mem_univ i)
  have hij := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hci j (mem_univ j)
  simpa [diff] using hij

end TNLean.Network.Routing.Graph
