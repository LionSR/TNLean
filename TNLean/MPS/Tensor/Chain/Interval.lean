/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Chain.Defs
public import QICLean.Channel.KrausMap.OrderedRectangular
import TNLean.MPS.Tensor.Chain.BlockTensor

/-!
# Nonwrapping intervals of a tensor chain

An interval retains the actual ordered tensors of the selected chain. Its transfer map is
the corresponding contiguous subproduct, with no periodic wrapping or homogeneous power.
This is the interval convention used in the inhomogeneous preparation setting of
arXiv:2307.01696.

## References

* arXiv:2307.01696, eq. (18) and paragraph "Inhomogeneous short-range correlated MPS".
-/

@[expose] public section

/-- An ordered interval depends only on the maps at its own sites.

This is a statement about QICLean's `Matrix.channelInterval` alone; it moves to QICLean
(`QICLean/Channel/KrausMap/OrderedRectangular.lean`) at the next dependency update. -/
theorem Matrix.channelInterval_congr {D : ℕ → ℕ}
    {E F : ∀ i, Matrix (Fin (D (i + 1))) (Fin (D (i + 1))) ℂ →ₗ[ℂ]
      Matrix (Fin (D i)) (Fin (D i)) ℂ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → E i = F i) :
    Matrix.channelInterval E a b hab = Matrix.channelInterval F a b hab := by
  induction hab with
  | refl => simp
  | @step b hab ih =>
    rw [Matrix.channelInterval_succ E hab, Matrix.channelInterval_succ F hab,
      ih fun i hai hib => h i hai (Nat.lt_succ_of_lt hib), h b hab (Nat.lt_succ_self b)]

namespace MPSChainTensor

/-- The actual tensors on a nonwrapping interval `[a,a+n)`. -/
def interval {α β : Type*} {N : ℕ} (A : MPSChainTensor α β N) (a n : ℕ) (h : a + n ≤ N) :
    MPSChainTensor α β n := fun i => A ⟨a + i, by omega⟩

/-- Restricting an interval again adds its starting offsets. -/
theorem interval_interval {α β : Type*} {N a n b m : ℕ} (A : MPSChainTensor α β N)
    (h : a + n ≤ N) (h' : b + m ≤ n) :
    interval (interval A a n h) b m h' = interval A (a + b) m (by omega) := by
  funext i
  dsimp [interval]
  congr 1
  apply Fin.ext
  simp [Nat.add_assoc]

/-- The interval transfer map is the ordered product selected by list drop and take. -/
theorem transferMap_interval {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {N : ℕ} (A : MPSChainTensor α β N) (a n : ℕ) (h : a + n ≤ N) :
    Kraus.mapLM (eval (interval A a n h)) =
      (((List.ofFn fun i => Kraus.mapLM (A i)).drop a).take n).prod := by
  rw [transferMap_eval]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro i hi hi'
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    rfl

/-- On a chain with a constant bond space, the transfer map of the interval `[a,a+n)` is the
ordered interval `[a,a+n)` of the site maps, extended by the identity past the chain. -/
theorem transferMap_interval_eq_channelInterval {α : Type*} [Fintype α] {D N : ℕ}
    (A : MPSChainTensor α (Fin D) N) (a n : ℕ) (h : a + n ≤ N) :
    Kraus.mapLM (eval (interval A a n h)) =
      Matrix.channelInterval (D := fun _ => D)
        (fun i => if hi : i < N then Kraus.mapLM (A ⟨i, hi⟩) else LinearMap.id)
        a (a + n) (Nat.le_add_right a n) := by
  induction n with
  | zero => simp [transferMap_eval, interval]; rfl
  | succ n ih =>
    refine Eq.trans ?_ (Matrix.channelInterval_succ (D := fun _ => D) _
      (Nat.le_add_right a n)).symm
    rw [← ih (by omega), transferMap_eval, transferMap_eval, List.ofFn_succ', List.prod_concat,
      dite_eq_left (by omega)]
    rfl

end MPSChainTensor
