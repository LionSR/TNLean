/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Routing.Wires
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Universal realization of a tensor by routing indices

This file gives a sufficient criterion for a tensor network on any finite
multigraph to realize **every** array on the physical indices.
The scalar system may be any commutative semiring.

The construction uses only equality tests, zero entries and entries of
the original array. All tensors but one can be fixed in advance. Even
with circulations in the flow there is precisely one nonvanishing term
for a nonzero coefficient. To see this, fix to zero every wire on which
two solutions for the same physical data can differ.
-/

@[expose] public section

open Finset
namespace TNLean.Network.Routing.Graph

variable {V E : Type*} {G : Graph V E} {a : V → ℕ} {z : V} {f : E → ℤ}
variable (σ : G.Wiring a z f)

/-- A wire that can vary without changing a single physical bit. -/
def Free (w : Wire f) : Prop :=
  ∃ (x : Config a) (u v : Wire f → Bool),
    (∀ i, Matches σ x u i) ∧ (∀ i, Matches σ x v i) ∧ u w ≠ v w

private theorem fixed_end {i : V} {hi : i ≠ z} {w : G.Incoming f i} {j : Fin (a i)}
    (he : σ i hi w = .inl j) : ¬ Free σ w.val := by
  rintro ⟨x, u, v, hu, hv, h⟩
  apply h
  rw [hu i hi w, hv i hi w, he]
  rfl

private theorem free_both {i : V} {hi : i ≠ z} {w : G.Incoming f i} {t : G.Outgoing f i}
    (he : σ i hi w = .inr t) : Free σ w.val ↔ Free σ t.val := by
  have heq (x : Config a) (u : Wire f → Bool) (hu : ∀ j, Matches σ x u j) :
      u w.val = u t.val := by rw [hu i hi w, he]; rfl
  constructor <;> rintro ⟨x, u, v, hu, hv, h⟩ <;> refine ⟨x, u, v, hu, hv, ?_⟩ <;>
    simpa [heq x u hu, heq x v hv] using h

/-- The extra zero constraints can be applied locally at each destination. -/
def Selected (x : Config a) (u : Wire f → Bool) (i : V) : Prop :=
  Matches σ x u i ∧ ∀ w : G.Incoming f i, Free σ w.val → u w.val = false

theorem existsUnique_selected (x : Config a) :
    ∃! u, ∀ i, Selected σ x u i := by
  classical
  obtain ⟨u, hu⟩ := exists_match σ x
  let v := fun w ↦ if Free σ w then false else u w
  have hv : ∀ i, Selected σ x v i := by
    intro i
    refine ⟨?_, fun w h ↦ by simp [v, h]⟩
    intro hi w
    have e := hu i hi w
    cases he : σ i hi w with
    | inl j =>
      rw [he] at e
      exact (ite_eq_right (fixed_end σ he)).trans e
    | inr t =>
      rw [he] at e
      change u w.val = u t.val at e
      change v w.val = v t.val
      simp only [v, free_both σ he, e]
  refine ⟨v, hv, ?_⟩
  intro u' hu'
  funext w
  by_contra hn
  have h : Free σ w := ⟨x, u', v, fun i ↦ (hu' i).1, fun i ↦ (hv i).1, hn⟩
  exact hn (((hu' _).2 ⟨w, rfl⟩ h).trans ((hv _).2 ⟨w, rfl⟩ h).symm)

variable (G a f) (R : Type*)

/-- At each vertex a local tensor has exactly the physical index
and the incoming and outgoing virtual indices at the vertex. -/
abbrev Tensor (i : V) :=
  (Fin (a i) → Bool) → (G.Incoming f i → Bool) → (G.Outgoing f i → Bool) → R

/-- A tuple of local tensors, one at each vertex. -/
abbrev Tensors := (i : V) → G.Tensor a f R i

variable {G a f R} [CommSemiring R]

/-- An elementary summand of the contraction, one factor per vertex. -/
def entry (T : G.Tensors a f R) (x : Config a) (u : Wire f → Bool) (i : V) : R :=
  T i (x i) (fun w ↦ u w.val) (fun w ↦ u w.val)

/-- The single sum contracts each wire exactly once. -/
def contract [Fintype V] [Fintype E] [DecidableEq E] (T : G.Tensors a f R) (x : Config a) : R :=
  ∑ u, ∏ i, entry T x u i

open scoped Classical in
/-- Look up a coefficient at vertex `i` by its physical bits and outgoing wires. -/
noncomputable def read (A : Config a → R) (i : V)
    (p : Fin (a i) → Bool) (s : G.Outgoing f i → Bool) : R :=
  let possible := fun x : Config a ↦
    x i = p ∧ ∃ u, (∀ j, Matches σ x u j) ∧ (∀ w : G.Outgoing f i, u w.val = s w)
  if h : ∃ x, possible x then A h.choose else 0

private theorem read_source [Finite V] [Finite E] (A : Config a → R) (x : Config a)
    (u : Wire f → Bool) (hu : ∀ i, Matches σ x u i) :
    read σ A z (x z) (fun w ↦ u w.val) = A x := by
  unfold read
  dsimp only
  split
  · rename_i h
    obtain ⟨hp, v, hv, hs⟩ := h.choose_spec
    exact congrArg A (eq_of_source σ hv hu hp fun w hw ↦ hs ⟨w, hw⟩)
  · rename_i h
    exact (h ⟨x, rfl, u, hu, fun _ ↦ rfl⟩).elim

open scoped Classical in
/-- Equality and zero tests followed by a coefficient at the source. -/
noncomputable def realize (A : Config a → R) : G.Tensors a f R :=
  fun i p t s ↦
    if (∀ (hi : i ≠ z) (w : G.Incoming f i), t w = Sum.elim p s (σ i hi w)) ∧
        (∀ w : G.Incoming f i, Free σ w.val → t w = false)
    then if i = z then read σ A i p s else 1
    else 0

open scoped Classical in
private theorem entry_realize (A : Config a → R) (x : Config a) (u : Wire f → Bool) (i : V) :
    entry (realize σ A) x u i =
      if Selected σ x u i then
        if i = z then read σ A i (x i) (fun w ↦ u w.val) else 1
      else 0 := by
  unfold entry realize
  split
  · rename_i h
    exact (ite_eq_left (show Selected σ x u i from h)).symm
  · rename_i h
    exact (ite_eq_right (show ¬ Selected σ x u i from h)).symm

theorem realize_away (A B : Config a → R) (i : V) (hi : i ≠ z) :
    realize σ A i = realize σ B i := by
  funext p t s
  simp [realize, hi]

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- Every coefficient is reproduced exactly, in any commutative semiring.
If it is nonzero there is just one nonzero term in the contraction sum. -/
theorem contract_realize (A : Config a → R) : contract (realize σ A) = A := by
  classical
  funext x
  obtain ⟨u, hu, huniq⟩ := existsUnique_selected σ x
  unfold contract
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · rw [prod_eq_single_of_mem z (mem_univ _)]
    · simpa only [entry_realize, hu z, ite_true] using
        (show read σ A z (x z) (fun w ↦ u w.val) = A x from
          read_source σ A x u (fun i ↦ (hu i).1))
    · intro i _ hi
      simp [entry_realize, hu i, hi]
  · intro v _ hv
    have hn : ¬ ∀ i, Selected σ x v i := fun h ↦ hv (huniq v h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact prod_eq_zero (mem_univ i) (by simp [entry_realize, hi])

/-- **Universality from the partition bounds.** Every partition has
some part whose physical and boundary dimensions together can contain
all the coefficients. Then a source and bond dimensions can be fixed in
advance, as can every tensor except the source tensor. -/
theorem universal_of_dimensions [DecidableEq V] (G : Graph V E) (a : V → ℕ)
    (h : ∀ P : Finpartition (univ : Finset V), ∃ A ∈ P.parts,
      (∏ i, (2 : ℕ) ^ a i) ≤ (∏ i ∈ A, (2 : ℕ) ^ a i) * ∏ e, 2 ^ G.crossing A e) :
    ∃ (z : V) (f : E → ℤ) (T : (Config a → R) → G.Tensors a f R),
      (∀ e, (2 : ℕ) ^ (f e).natAbs ≤ 2 ^ G.width e) ∧
      (∀ A B i, i ≠ z → T A i = T B i) ∧ ∀ A, contract (T A) = A := by
  obtain ⟨z, f, hf⟩ := (G.exists_flow_iff_dimensions a).mpr h
  refine ⟨z, f, realize hf.wiring, ?_, realize_away hf.wiring, contract_realize hf.wiring⟩
  intro e
  have := hf.1 e
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  omega

end TNLean.Network.Routing.Graph
