/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Slices
import TNLean.PEPS.Graph.Region.SquareLatticeConnectivity

/-!
# Record a projected branch on the same open grid

A local choice of a column of each physical tensor fixes the discarded
spins. On the record sites we additionally enforce a prescribed output.
This does not change any virtual leg. The ordinary PEPS coherent sum
then adds one such bond for each retained outcome.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

variable {B I : Type} [Fintype B] {q d m : ℕ}
  (e : B ↪ Point m) (A : Tensor (squareLatticeGraph m m) d)

open Classical in
/-- Select one physical column per retained letter and force a record
on all unused output spins. -/
noncomputable def tagged (p : Point m → Fin q → Fin d) (t : Outcome e q) :
    Tensor (squareLatticeGraph m m) q where
  bondDim := A.bondDim
  component v η a :=
    if ∀ h : v ∉ Finset.univ.map e, a = t ⟨v, h⟩ then A.component v η (p v a) else 0

theorem slice_tagged (p : Point m → Fin q → Fin d) (t s : Outcome e q)
    (x : B → Fin q) [Decidable (s = t)] :
    slice e (pepsVector (tagged e A p t)) s x =
      if s = t then pepsVector A (fun v ↦ p v (fill e s x v)) else 0 := by
  classical
  change stateCoeff (tagged e A p t) (fill e s x) =
    if s = t then stateCoeff A (fun v ↦ p v (fill e s x v)) else 0
  split
  next h =>
    subst s
    refine Finset.sum_congr rfl fun η _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
    exact ite_eq_left (fun hv ↦ fill_out e t x hv)
  next h =>
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    refine Finset.sum_eq_zero fun η _ ↦ Finset.prod_eq_zero (Finset.mem_univ v.val) ?_
    exact ite_eq_right (fun hi ↦ hv ((fill_out e s x v.property).symm.trans (hi v.property)))

variable [Fintype I]

/-- Orthogonal word records select one branch before evaluating any marginal. -/
theorem slice_coherent (p : I → Point m → Fin q → Fin d) (t : I ↪ Outcome e q)
    (c : I → ℂ) (root : Point m) (s : Outcome e q) (x : B → Fin q) :
    slice e (pepsVector (Tensor.coherentSum (fun i ↦ tagged e A (p i) (t i)) c root)) s x =
      ∑ i, if s = t i then c i * pepsVector A (fun v ↦ p i v (fill e s x v)) else 0 := by
  classical
  change stateCoeff _ (fill e s x) = _
  rw [Tensor.stateCoeff_coherentSum (squareLatticeGraph_preconnected m m)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change c i * slice e (pepsVector (tagged e A (p i) (t i))) s x = _
  rw [slice_tagged]
  split <;> simp

end TNLean.PEPS.Approximation.Projection
