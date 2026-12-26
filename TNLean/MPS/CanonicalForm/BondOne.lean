/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
import QICLean.Kraus.Transfer

/-!
# Normalized tensors of bond dimension one

A tensor of bond dimension one is a list of scalars `a_i`. In the gauge `∑ᵢ |aᵢ|² = 1` its
transfer map is the identity, so it is a left-canonical normal tensor.

## Main results

* `MPSTensor.transferMap_eq_id_of_dim_one`: the transfer map is the identity.
* `MPSTensor.isNormalTensor_of_dim_one`: the tensor is normal.
* `MPSTensor.isLeftCanonical_of_dim_one`: the tensor is left-canonical.

## References

* [MSWC23] D. Malz, G. Styliaris, Z.-Y. Wei, J. I. Cirac,
  *Preparation of matrix product states with log-depth quantum circuits*,
  arXiv:2307.01696, Supplemental Material, eqs. (S2) and `eq:Ek_decomp`.
-/

public section

open Matrix MPTensor

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- A one-dimensional tensor in the gauge `∑ᵢ |aᵢ|² = 1` of arXiv:2307.01696, eq.
`eq:Ek_decomp`, has the identity as transfer map. -/
theorem transferMap_eq_id_of_dim_one (A : MPTensor α (Fin 1))
    (hA : ∑ i, star (A i 0 0) * A i 0 0 = 1) : Kraus.mapLM A = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  have hi : ∀ i, (A i * X * (A i)ᴴ) 0 0 = star (A i 0 0) * A i 0 0 * X 0 0 := fun i => by
    simp [Matrix.mul_apply, conjTranspose_apply]; ring
  rw [Kraus.transferMap_apply]
  ext a c
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rw [Matrix.sum_apply]
  simp_rw [hi]
  rw [← Finset.sum_mul, hA, one_mul, LinearMap.id_apply]

/-- A one-dimensional tensor in the gauge `∑ᵢ |aᵢ|² = 1` is a normal tensor: the blocks `A_j`
of arXiv:2307.01696, eq. (S2), may be taken one-dimensional. -/
theorem isNormalTensor_of_dim_one (A : MPTensor α (Fin 1))
    (hA : ∑ i, star (A i 0 0) * A i 0 0 = 1) : IsNormalTensor A :=
  isNormalTensor_of_bondDim_one_of_transferMap_eq_id A (transferMap_eq_id_of_dim_one A hA)

/-- A one-dimensional tensor in the gauge `∑ᵢ |aᵢ|² = 1` is left-canonical,
`∑ᵢ (Aⁱ)ᴴ Aⁱ = 1`, the first condition of canonical form II invoked in arXiv:2307.01696,
eq. (S2). -/
theorem isLeftCanonical_of_dim_one (A : MPTensor α (Fin 1))
    (hA : ∑ i, star (A i 0 0) * A i 0 0 = 1) : IsLeftCanonical A := by
  change ∑ i, (A i)ᴴ * A i = 1
  ext a c
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rw [Matrix.sum_apply]
  simpa [Matrix.mul_apply, conjTranspose_apply] using hA

end MPSTensor

end
