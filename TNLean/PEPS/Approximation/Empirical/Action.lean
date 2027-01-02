/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Network.CoherentSum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact action of a vectorized operator on a PEPS

Pair the two virtual indices on each edge. Contract only the input
letter at each vertex. Thus the bond multiplies and the physical
alphabet is unchanged.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Empirical

open Matrix

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q D E : ℕ}

/-- Pair output and input at each vertex, with the output first. -/
def pair (x y : V → Fin q) : V → Fin (q * q) := fun v ↦ finProdFinEquiv (x v, y v)

/-- Contract the input letter of a vectorized operator against the ket. -/
noncomputable def act (A : Tensor G (q * q)) (B : Tensor G q) : Tensor G q where
  bondDim e := A.bondDim e * B.bondDim e
  component v η s := ∑ t : Fin q,
    A.component v (fun e ↦ (finProdFinEquiv.symm (η e)).1) (finProdFinEquiv (s, t)) *
    B.component v (fun e ↦ (finProdFinEquiv.symm (η e)).2) t

private def split (A : Tensor G (q * q)) (B : Tensor G q) :
    VirtualConfig (act A B) ≃ VirtualConfig A × VirtualConfig B :=
  (Equiv.piCongrRight (fun e : ManyBody.Edge G ↦
    (finProdFinEquiv (m := A.bondDim e) (n := B.bondDim e)).symm)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

theorem stateCoeff_act (A : Tensor G (q * q)) (B : Tensor G q) (x : V → Fin q) :
    stateCoeff (act A B) x = ∑ y, stateCoeff A (pair x y) * stateCoeff B y := by
  let F (η : VirtualConfig A × VirtualConfig B) (y : V → Fin q) :=
    (∏ v, A.component v (fun e ↦ η.1 e.val) (pair x y v)) *
    (∏ v, B.component v (fun e ↦ η.2 e.val) (y v))
  calc
    _ = ∑ η, ∑ y, F η y := by
      refine Fintype.sum_equiv (split A B) _ _ fun η ↦ ?_
      simp only [act, Fintype.prod_sum, Finset.prod_mul_distrib]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Fintype.sum_prod_type]
      simp only [stateCoeff, Finset.sum_mul, Finset.mul_sum, F]
      rw [Finset.sum_comm]

/-- An exact bond bound for a vector of amplitudes on the given graph. -/
def Bond (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : (V → Fin q) → ℂ) : Prop :=
  ∃ A : Tensor G q, (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ D) ∧ stateCoeff A = v

/-- A bound using a single tensor with one pair of physical letters per site. -/
def OperatorBond (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (M : Matrix (V → Fin q) (V → Fin q) ℂ) : Prop :=
  ∃ A : Tensor G (q * q), (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ D) ∧
    ∀ x y, stateCoeff A (pair x y) = M x y

theorem OperatorBond.act {M : Matrix (V → Fin q) (V → Fin q) ℂ} {v : (V → Fin q) → ℂ}
    (hM : OperatorBond G D M) (hv : Bond G E v) : Bond G (D * E) (M *ᵥ v) := by
  obtain ⟨A, hA, eA⟩ := hM
  obtain ⟨B, hB, rfl⟩ := hv
  refine ⟨Empirical.act A B, fun e ↦ ⟨Nat.mul_pos (hA e).1 (hB e).1,
    Nat.mul_le_mul (hA e).2 (hB e).2⟩, funext fun x ↦ ?_⟩
  simp only [stateCoeff_act, eA, mulVec, dotProduct]

theorem Bond.mono {v : (V → Fin q) → ℂ} (hv : Bond G D v) (h : D ≤ E) : Bond G E v := by
  obtain ⟨A, hA, rfl⟩ := hv
  exact ⟨A, fun e ↦ ⟨(hA e).1, (hA e).2.trans h⟩, rfl⟩

theorem OperatorBond.mono {M : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hM : OperatorBond G D M) (h : D ≤ E) : OperatorBond G E M := by
  obtain ⟨A, hA, ha⟩ := hM
  exact ⟨A, fun e ↦ ⟨(hA e).1, (hA e).2.trans h⟩, ha⟩

/-- Fix the second letter at every vertex. -/
theorem OperatorBond.column {M : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hM : OperatorBond G D M) (z : V → Fin q) : Bond G D (M.col z) := by
  obtain ⟨A, hA, ha⟩ := hM
  let B : Tensor G q := ⟨A.bondDim, fun v η s ↦ A.component v η (finProdFinEquiv (s, z v))⟩
  exact ⟨B, hA, funext fun x ↦ ha x z⟩

/-- Coherent addition of paired-letter tensors on a connected graph. -/
theorem OperatorBond.sum {I : Type*} [Fintype I] [Nonempty I]
    (hG : G.Connected) (c : I → ℂ) (M : I → Matrix (V → Fin q) (V → Fin q) ℂ)
    (hM : ∀ i, OperatorBond G D (M i)) :
    OperatorBond G (Fintype.card I * D) (∑ i, c i • M i) := by
  classical
  choose A hA ha using hM
  let v := Classical.choice hG.nonempty
  refine ⟨Tensor.coherentSum A c v, fun e ↦ ?_, fun x y ↦ ?_⟩
  · rw [Tensor.bondDim_coherentSum]
    refine ⟨Finset.sum_pos (fun i _ ↦ (hA i e).1) Finset.univ_nonempty, ?_⟩
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hA i e).2)
  · simp only [Tensor.stateCoeff_coherentSum hG.preconnected, ha, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]

end TNLean.PEPS.Approximation.Empirical
