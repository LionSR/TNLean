/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Permutation
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Changes of coordinates that fix the gate

A permutation fixing the gate sites pointwise commutes with it.
The identification of the remaining sites may vary with the test.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open Function

variable {T : Type} [Fintype T] [DecidableEq T] {f g : T ↪ V}
  {P : Matrix (V ⊕ V → Fin q) (V ⊕ V → Fin q) ℂ} {π : Equiv.Perm V}

theorem move_fixed (hπ : ∀ i ∈ A, π i = i)
    (hs : P ∈ supportedOperators (Qudits (V ⊕ V) q) (A.disjSum A))
    (x y : EuclideanSpace ℂ (V → Fin q)) :
    move (π.sumCongr (Equiv.refl V)) (toEuclideanLin P (pairState x y)) =
      toEuclideanLin P (pairState (move π x) y) := by
  let τ := π.sumCongr (Equiv.refl V)
  have hf : ∀ v ∉ (A.disjSum A)ᶜ, τ v = v := by
    rintro (i | i) hv
    · simp only [Finset.mem_compl, Finset.inl_mem_disjSum, not_not] at hv
      exact congrArg Sum.inl (hπ i hv)
    · rfl
  have hc := commute_of_mem_supportedOperators_of_disjoint
    (sitePermOp_mem_supportedOperators (α := Fin q) hf) hs disjoint_compl_left
  rw [← move_first, move, move, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, hc.eq]

theorem gate_matches (hπ : ∀ i ∈ A, π i = i)
    (hs : P ∈ supportedOperators (Qudits (V ⊕ V) q) (A.disjSum A))
    (hf : ∀ i, π (g i) = f i) (x y : EuclideanSpace ℂ (V → Fin q)) :
    Matches (f.trans Embedding.inl) (g.trans Embedding.inl)
      (toEuclideanLin P (pairState (move π x) y)) (toEuclideanLin P (pairState x y)) 0 := by
  let τ := π.sumCongr (Equiv.refl V)
  have he : (g.trans (Embedding.inl : V ↪ V ⊕ V)).trans τ.toEmbedding =
      f.trans Embedding.inl := by
    ext i
    exact congrArg Sum.inl (hf i)
  have h := matches_symm (matches_move τ (g.trans Embedding.inl)
    (toEuclideanLin P (pairState x y)))
  rw [he, move_fixed hπ hs] at h
  exact h

end TNLean.PEPS.TorusSeams
