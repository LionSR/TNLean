/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# An ancilla qubit on which a symmetry acts trivially

After three isometric sites have been blocked, the two bonds in the middle carry the action
`V̄ ⊗ V ⊗ V̄ ⊗ V` of the symmetry. The maximally entangled pairs on the factors `(1,2), (3,4)` and
those on the factors `(1,4), (2,3)` are both invariant, for every unitary `V`. They are linearly
independent when the bond dimension is at least two, and span a qubit with trivial action.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section "Local dimension and ancillas",
  lines 1807–1815.
-/

@[expose] public section

open scoped Kronecker
open Matrix

namespace TNLean

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unnormalized maximally entangled pairs on the factors `(1,2)` and `(3,4)`. -/
def adjacentPairs (n : Type*) [DecidableEq n] : (n × n) × (n × n) → ℂ :=
  fun p ↦ (1 : Matrix n n ℂ) p.1.1 p.1.2 * (1 : Matrix n n ℂ) p.2.1 p.2.2

/-- The unnormalized maximally entangled pairs on the factors `(1,4)` and `(2,3)`. -/
def nestedPairs (n : Type*) [DecidableEq n] : (n × n) × (n × n) → ℂ :=
  fun p ↦ (1 : Matrix n n ℂ) p.1.1 p.2.2 * (1 : Matrix n n ℂ) p.1.2 p.2.1

/-- **The ancilla qubit of three blocked isometric sites.** Both pairings are invariant under
`V̄ ⊗ V ⊗ V̄ ⊗ V` for every unitary `V`. Source: arXiv:1010.3732, lines 1807–1815. -/
theorem conj_kronecker_mulVec_pairs {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) :
    ((V.map star ⊗ₖ V) ⊗ₖ (V.map star ⊗ₖ V)) *ᵥ adjacentPairs n = adjacentPairs n ∧
      ((V.map star ⊗ₖ V) ⊗ₖ (V.map star ⊗ₖ V)) *ᵥ nestedPairs n = nestedPairs n := by
  have h (i j : n) : ∑ a, star (V i a) * V j a = (1 : Matrix n n ℂ) i j := by
    have := congrFun₂ (mem_unitaryGroup_iff.mp hV) j i
    simpa [Matrix.mul_apply, star_eq_conjTranspose, mul_comm, Matrix.one_apply, eq_comm] using this
  constructor <;> ext ⟨⟨i, j⟩, k, l⟩
  · refine Eq.trans ?_ (congrArg₂ (· * ·) (h i j) (h k l))
    simp [mulVec, dotProduct, adjacentPairs, Fintype.sum_prod_type, Matrix.one_apply,
      Finset.sum_mul_sum, mul_assoc]
  · refine Eq.trans ?_ (congrArg₂ (· * ·) (h i l)
      ((h k j).trans (by simp only [Matrix.one_apply, eq_comm])))
    have hswap : ∑ x, ∑ y, star (V i x) * V j y * (star (V k y) * V l x) =
        ∑ x, ∑ y, star (V i x) * V l x * (star (V k y) * V j y) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa [mulVec, dotProduct, nestedPairs, Fintype.sum_prod_type, Matrix.one_apply,
      Finset.sum_mul_sum, mul_assoc] using hswap

omit [Fintype n] in
/-- The two pairings span a two-dimensional space when the bond dimension is at least two. Source:
arXiv:1010.3732, lines 1807–1815. -/
theorem linearIndependent_pairs [Nontrivial n] :
    LinearIndependent ℂ ![adjacentPairs n, nestedPairs n] := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne n
  refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ⟨?_, ?_⟩
  · simpa [adjacentPairs, nestedPairs, hxy] using congrFun hst ((x, x), y, y)
  · simpa [adjacentPairs, nestedPairs, hxy] using congrFun hst ((x, y), y, x)

end TNLean
