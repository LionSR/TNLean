/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical

/-!
# Concrete tensors and BNT canonical forms

The scalar unit tensor below is an elementary normal tensor used by several MPS
constructions. `SectorBNT.Examples.halvedDecomp` presents the unequal-modulus
one-sector BNT decomposition `C ⊕ (1/2)C` with length-`N` coefficient
`1 + (1/2)^N`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

/-! ## Elementary tensors -/

/-- The bond-dimension-one tensor every letter of which is the matrix `1`. -/
def scalarUnitTensor {α : Type*} : MPTensor α (Fin 1) := fun _ => 1

/-- Every word of the scalar unit tensor evaluates to the identity matrix. -/
@[simp] theorem scalarUnitTensor_evalWord {α : Type*} (w : List α) :
    Kraus.evalWord scalarUnitTensor w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      rw [Kraus.evalWord_cons, ih]
      simp [scalarUnitTensor]

private theorem scalarUnitTensor_transferMap {α : Type*} [Fintype α] [Unique α] :
    Kraus.mapLM (scalarUnitTensor : MPTensor α (Fin 1)) = LinearMap.id := by
  apply LinearMap.ext
  intro X
  ext a b
  fin_cases a
  fin_cases b
  simp [scalarUnitTensor]

/-- The one-dimensional scalar unit tensor is normal.

Source: arXiv:1606.00608, canonical-form normal-block condition, lines 233--245. -/
theorem scalarUnitTensor_isNormalTensor {α : Type*} [Fintype α] [Unique α] :
    IsNormalTensor (scalarUnitTensor : MPTensor α (Fin 1)) :=
  isNormalTensor_of_bondDim_one_of_transferMap_eq_id
    scalarUnitTensor scalarUnitTensor_transferMap

namespace SectorBNT.Examples

variable {d D : ℕ}

/-! ## `C ⊕ (1/2)C`, unequal-modulus admissibility

`IsLeftCanonicalBNTPresentation` admits decompositions whose copies have
**unequal** moduli: the construction below has one unit-modulus copy and one
`1/2`-modulus copy, demonstrating that no common per-sector weight modulus is
required. -/

/-- The single-sector two-copy decomposition of `C` with raw weights
`(1, 1/2)`, demonstrating admissibility of unequal-modulus copies. -/
@[reducible] noncomputable def halvedDecomp (C : MPSTensor d D) :
    SectorDecomposition (Fin d) where
  basisCount := 1
  basisDim := fun _ => D
  basis := fun _ => C
  sectors :=
    { copies := fun _ => 2
      copies_pos := fun _ => Nat.succ_pos 1
      weight := fun _ q => if q = 0 then (1 : ℂ) else (1 / 2 : ℂ)
      weight_ne_zero := by
        intro _ q
        split_ifs with hq
        · exact one_ne_zero
        · norm_num }

/-- `C ⊕ (1/2)C`: a single BNT sector with two copies of raw weights `(1, 1/2)`.
The sector coefficient is `1 + (1/2)^N → 1`, not a scalar power. Demonstrates
that `IsLeftCanonicalBNTPresentation` admits unequal-modulus copies.

Paper anchor: CPSV16 eq. `II_ABasicTensors` and `decBSV`, lines 281--301,
with raw copy weights `μ_{j,q}`. -/
noncomputable example
    (C : MPSTensor d D) (hDpos : 0 < D)
    (hCIrr : Kraus.IsIrreducibleFamily C)
    (hCLeft : IsLeftCanonical C)
    (hCSelf : Tendsto (fun N : ℕ => mpvOverlap (α := Fin d) C C N) atTop (𝓝 1))
    (hCNonzero : ∃ N0 : ℕ, ∀ N > N0, mpvState C N ≠ 0) :
    IsLeftCanonicalBNTPresentation (halvedDecomp C) := by
  refine IsLeftCanonicalBNTPresentation.of_irreducible_selfOverlap Nat.one_pos (fun _ => hDpos)
    (fun _ => hCIrr) (fun _ => hCLeft) (fun _ => hCSelf) ?_
  obtain ⟨N0, hN0⟩ := hCNonzero
  exact ⟨N0, fun N hN => LinearIndependent.of_subsingleton (i := (0 : Fin 1)) (hN0 N hN)⟩

end SectorBNT.Examples
end MPSTensor
