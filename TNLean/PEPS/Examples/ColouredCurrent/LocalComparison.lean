/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.JointLaw

/-!
# Comparing local changes with bond prediction error

Set the two bond labels based at each affected vertex to the closed label
of the same charge. This preserves a test of the currents and gives identical
open edges for any two records with the same exterior. Counting the erased
labels costs a constant depending only on the number of affected vertices.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace TNLean.PEPS.ColouredCurrent

private theorem reset_sum_le {X D ι : Type*} [Fintype X] [Fintype D] [Fintype ι]
    [DecidableEq D] [DecidableEq ι]
    (r : X → ι → D) (hr : Function.Injective r) (S : Finset ι)
    (c : X → X) (hc : ∀ x i, i ∉ S → r (c x) i = r x i)
    (f b : X → ℝ) (hf : ∀ x, f (c x) = f x)
    (hb : ∀ x y, (∀ i ∉ S, r x i = r y i) → b (c x) = b (c y)) :
    (∑ x, ∑ y, if ∀ i ∉ S, r x i = r y i then (f x - f y) ^ 2 else 0) ≤
      4 * ((Fintype.card D : ℝ) ^ S.card) ^ 2 * ∑ x, (f x - b x) ^ 2 := by
  classical
  let P (x y : X) := ∀ i ∉ S, r x i = r y i
  let E (x : X) := (f x - b x) ^ 2
  let L (x y : X) := if P x y then E (c x) else 0
  have hp (x y) : P x y ↔ P y x :=
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm
  have hxy (x y) : (if P x y then (f x - f y) ^ 2 else 0) ≤ 2 * (L x y + L y x) := by
    simp only [L, ← hp x y]
    split_ifs with h
    · simp only [E, hf, hb x y h]
      nlinarith only [sq_nonneg (f x + f y - 2 * b (c y))]
    · simp
  let code (p : X × X) : X × (S → D) × (S → D) :=
    (c p.1, (fun i ↦ r p.1 i), fun i ↦ r p.2 i)
  let U := Finset.univ.filter fun p : X × X ↦ P p.1 p.2
  have hi : Set.InjOn code U := by
    intro p h q h' he
    have he' : ∀ i ∉ S, r p.1 i = r q.1 i := fun i hS ↦ by
      rw [← hc p.1 i hS, ← hc q.1 i hS, show c p.1 = c q.1 from congrArg Prod.fst he]
    obtain ⟨_, hx⟩ := Finset.mem_filter.mp h
    obtain ⟨_, hy⟩ := Finset.mem_filter.mp h'
    refine Prod.ext (hr (funext fun i ↦ ?_)) (hr (funext fun i ↦ ?_))
    · by_cases hS : i ∈ S
      · exact congrFun (congrArg (fun z ↦ z.2.1) he) ⟨i,hS⟩
      · exact he' i hS
    · by_cases hS : i ∈ S
      · exact congrFun (congrArg (fun z ↦ z.2.2) he) ⟨i,hS⟩
      · exact (hx i hS).symm.trans ((he' i hS).trans (hy i hS))
  have hL : (∑ x, ∑ y, L x y) ≤ ((Fintype.card D : ℝ) ^ S.card) ^ 2 * ∑ x, E x := by
    rw [← Fintype.sum_prod_type']
    change (∑ p : X × X, if P p.1 p.2 then E (c p.1) else 0) ≤ _
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_injOn (g := fun z ↦ E z.1) (t := Finset.univ)
      code hi (Finset.subset_univ _) (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ sq_nonneg _)).trans_eq ?_
    simp [Fintype.sum_prod_type, Finset.mul_sum, sq, mul_assoc]
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hxy x y).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun y x ↦ L x y)]
  change _ ≤ 4 * _ * ∑ x, E x
  linarith

variable {n : ℕ} [NeZero n]

local notation "T" => TorusVertex n n

/-- Read the two charges at each vertex. -/
def currents (z : ZeroSector n) : Bonds n (ZMod 9) :=
  (charge ∘ z.val.1, charge ∘ z.val.2)

/-- The underlying open edge set. The three extra zero-charge labels mean open. -/
def openBonds (z : ZeroSector n) : Bonds n Bool :=
  (Sum.isRight ∘ z.val.1, Sum.isRight ∘ z.val.2)

/-- The two bond labels based at a vertex. -/
def outgoing (z : ZeroSector n) (u : T) : Label × Label := (z.val.1 u, z.val.2 u)

private theorem outgoing_injective : Function.Injective (outgoing (n := n)) := by
  intro x y h
  exact Subtype.ext (Prod.ext (funext fun u ↦ congrArg Prod.fst (congrFun h u))
    (funext fun u ↦ congrArg Prod.snd (congrFun h u)))

private def close (S : Finset T) (z : ZeroSector n) : ZeroSector n :=
  ⟨(fun u ↦ if u ∈ S then Sum.inl (charge (z.val.1 u)) else z.val.1 u,
    fun u ↦ if u ∈ S then Sum.inl (charge (z.val.2 u)) else z.val.2 u), by
    have he (p : T → Label) :
        charge ∘ (fun u ↦ if u ∈ S then Sum.inl (charge (p u)) else p u) = charge ∘ p := by
      funext u
      by_cases hu : u ∈ S <;> simp [hu, charge]
    simpa only [InSector, he] using z.property⟩

open Classical in
/-- Local changes of a test of the two current fields are controlled by its
mean-square error against any predictor based on the open edges. -/
theorem local_change_le (S : Finset T) (f : Bonds n (ZMod 9) → ℝ) (b : Bonds n Bool → ℝ) :
    (∑ x : ZeroSector n, ∑ y : ZeroSector n, if ∀ u ∉ S, outgoing x u = outgoing y u
      then (f (currents x) - f (currents y)) ^ 2 else 0) ≤
      4 * ((144 : ℝ) ^ S.card) ^ 2 *
        ∑ x : ZeroSector n, (f (currents x) - b (openBonds x)) ^ 2 := by
  have hc : (Fintype.card (Label × Label) : ℝ) = 144 := by norm_num [Label, ZMod.card]
  rw [← hc]
  refine reset_sum_le outgoing outgoing_injective S (close S) ?_
    (f ∘ currents) (b ∘ openBonds) ?_ ?_
  · intro x u hu
    simp [outgoing, close, hu]
  · intro x
    apply congrArg f
    ext u <;> by_cases hu : u ∈ S <;> simp [currents, close, hu, charge]
  · intro x y h
    apply congrArg b
    ext u <;> by_cases hu : u ∈ S
    · simp [openBonds, close, hu]
    · simp [openBonds, close, hu, show x.val.1 u = y.val.1 u from congrArg Prod.fst (h u hu)]
    · simp [openBonds, close, hu]
    · simp [openBonds, close, hu, show x.val.2 u = y.val.2 u from congrArg Prod.snd (h u hu)]

end TNLean.PEPS.ColouredCurrent
