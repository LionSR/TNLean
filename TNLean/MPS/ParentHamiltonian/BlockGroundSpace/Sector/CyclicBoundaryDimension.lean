/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.CyclicDimension

/-!
# Dimensions of cyclic boundary and local spaces

For a periodic tensor, an interval of length `R` joins sectors `u` and `u + R`.
The dimension of its boundary space is exactly the sum of the products of their
dimensions. Once the cyclic word span stabilizes this is also the dimension
of the local MPS space. The boundary-space identity itself needs no injectivity.

These are project results extending the cut argument of PGVWC07,
arXiv:quant-ph/0608197, lines 2193--2204, to periodic blocks.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open MPTensor

namespace MPSTensor

/-- On a compatible ring, the two sides of a cut have opposite cyclic degrees. -/
theorem cyclicBoundarySpace_eq_cyclicMatrixSubspace_of_dvd {D m R S : ℕ}
    (Q : ZMod m → Matrix (Fin D) (Fin D) ℂ) (hdvd : m ∣ R + S) :
    cyclicBoundarySpace Q R = cyclicMatrixSubspace Q S := by
  have hS : (S : ZMod m) = -(R : ZMod m) := eq_neg_of_add_eq_zero_right (by
    rw [← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd)
  ext X
  constructor
  · intro hX u
    simpa [hS, sub_add_cancel, sub_eq_add_neg] using hX (u - (R : ZMod m))
  · intro hX u
    simpa [hS, add_assoc] using hX (u + (R : ZMod m))

variable {α : Type*} [Fintype α] {D m q : ℕ} [NeZero m] {A : MPTensor α (Fin D)}

/-- Every local state has a representative of the appropriate cyclic degree. -/
theorem PeriodicCyclicSpanData.exists_boundary (C : PeriodicCyclicSpanData A m q)
    {R : ℕ} {ψ : NSiteSpace α R} (hψ : ψ ∈ groundSpace A R) :
    ∃ X ∈ cyclicBoundarySpace C.Q R, groundSpaceMap A R X = ψ :=
  exists_cyclicBoundary_of_mem_groundSpace A C.Q C.mul_eq_ite C.sum_eq_one R
    (fun u σ ↦ by simpa using evalWord_mem_cyclicMatrixSubspace A C.Q C.shift (List.ofFn σ) u)
    hψ

/-- Once the cyclic word span has stabilized the local dimension is exactly the
sum of the sector-pair dimensions, at every residue class of the interval length. -/
theorem PeriodicCyclicSpanData.finrank_groundSpace (C : PeriodicCyclicSpanData A m q)
    {R : ℕ} (hR : q ≤ R) :
    Module.finrank ℂ (groundSpace A R) =
      ∑ u, Module.finrank ℂ (projRange (C.Q u)) * Module.finrank ℂ (projRange (C.Q (u + R))) := by
  let f := (groundSpaceMap A R).comp (cyclicBoundarySpace C.Q R).subtype
  have hinj : Function.Injective f := by
    intro X Y h
    exact Subtype.ext (groundSpaceMap_injOn_of_adjoint_mem_wordSpan A R
      (cyclicBoundarySpace C.Q R) (fun Z hZ ↦ by
        rw [C.wordSpan_eq _ hR]
        exact (conjTranspose_mem_cyclicMatrixSubspace_iff (fun u ↦ (C.proj u).1)).mpr hZ)
      X.property Y.property h)
  have hRange : LinearMap.range f = groundSpace A R := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) fun ψ hψ ↦ ?_
    obtain ⟨X, hX, h⟩ := C.exists_boundary hψ
    exact ⟨⟨X, hX⟩, h⟩
  rw [← hRange, LinearMap.finrank_range_of_inj hinj]
  exact finrank_cyclicBoundarySpace C.proj C.ortho C.sum_eq_one R

end MPSTensor
