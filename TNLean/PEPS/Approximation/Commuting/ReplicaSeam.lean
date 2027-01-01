/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Relabel
public import QICLean.ManyBody.Sites.RegionMatrix
import QICLean.Algebra.Matrix.MatrixCyclicTracePower
import QICLean.Algebra.Hermitian.EigenvalueTracePower

/-!
# A nonzero overlap for cyclically joined replicas

Cut each copy of a vector into a region and its complement. Rotate only the first
register among the copies. The overlap with the original product is the trace of a
power of the regional state. It is nonzero even for an unnormalized nonzero vector.

For a torus cut into cylinders, the region will be a narrow strip on one side of
the cut. The rotation closes each cylinder against its neighbour.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped ComplexOrder

namespace TNLean.PEPS.CommutingTorus

variable {V α : Type*} {k : ℕ} [NeZero k]

/-- The product of `k` identical vectors on separate copies of the sites. -/
noncomputable def copies (k : ℕ) (ψ : (V → α) → ℂ) (x : Fin k × V → α) : ℂ :=
  ∏ i : Fin k, ψ (fun v ↦ x (i, v))

variable [DecidableEq V]

/-- Move just the sites in `S` to the next copy. -/
def seamCycle (k : ℕ) [NeZero k] (S : Finset V) : Equiv.Perm (Fin k × V) where
  toFun p := (if p.2 ∈ S then p.1 + 1 else p.1, p.2)
  invFun p := (if p.2 ∈ S then p.1 - 1 else p.1, p.2)
  left_inv p := by by_cases hp : p.2 ∈ S <;> simp [hp]
  right_inv p := by by_cases hp : p.2 ∈ S <;> simp [hp]

theorem seamCycle_apply (S : Finset V) (i : Fin k) (v : V) :
    seamCycle k S (i, v) = (if v ∈ S then i + 1 else i, v) := rfl

variable [Fintype V] [Fintype α] [DecidableEq α]

private def cutCopies (k : ℕ) (S : Finset V) :
    (Fin k × V → α) ≃
      (Fin k → RegionConfig (fun _ ↦ α) S) × (Fin k → ComplConfig (fun _ ↦ α) S) :=
  ((Equiv.curry (Fin k) V α).trans
    (Equiv.piCongrRight fun _ ↦ cutEquiv (fun _ ↦ α) S)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

omit [NeZero k] [Fintype V] [Fintype α] [DecidableEq α] in
private theorem cutCopies_apply (S : Finset V) (x : Fin k × V → α) (i : Fin k) :
    (cutEquiv (fun _ ↦ α) S).symm ((cutCopies k S x).1 i, (cutCopies k S x).2 i) =
      fun v ↦ x (i, v) :=
  (cutEquiv (fun _ ↦ α) S).symm_apply_apply (fun v ↦ x (i, v))

omit [Fintype V] [Fintype α] [DecidableEq α] in
private theorem cutCopies_shift (S : Finset V) (x : Fin k × V → α) (i : Fin k) :
    (cutEquiv (fun _ ↦ α) S).symm ((cutCopies k S x).1 (i + 1), (cutCopies k S x).2 i) =
      fun v ↦ x (seamCycle k S (i, v)) := by
  rw [Equiv.symm_apply_eq]
  apply Prod.ext
  · funext v
    change x (i + 1, v.val) = x (seamCycle k S (i, v.val))
    rw [seamCycle_apply, ite_eq_left v.property]
  · funext v
    change x (i, v.val) = x (seamCycle k S (i, v.val))
    rw [seamCycle_apply, ite_eq_right v.property]

/-- The replica overlap is the cyclic trace of the unnormalized reduced state. -/
theorem seamCycle_overlap (k : ℕ) [NeZero k] (S : Finset V) (ψ : (V → α) → ℂ) :
    star (sitePermOp (seamCycle k S) *ᵥ copies k ψ) ⬝ᵥ copies k ψ =
      trace (regionMatrix (β := fun _ ↦ α) (vecMulVec ψ (star ψ)) S ^ k) := by
  rw [trace_pow_eq_sum_cyclic_product, sitePermOp_mulVec, dotProduct]
  simp only [regionMatrix_apply, vecMulVec_apply, Pi.star_apply, Fintype.prod_sum]
  rw [← Fintype.sum_prod_type', ← (cutCopies k S (α := α)).sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [cutCopies_apply, cutCopies_shift, copies, Function.comp_apply,
    star_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ mul_comm _ _

private theorem trace_pow_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : trace A ≠ 0)
    (k : ℕ) [NeZero k] : trace (A ^ k) ≠ 0 := by
  rw [hA.isHermitian.trace_pow_eq_sum_eigenvalues_pow]
  intro hz
  have hs : ∑ i, hA.isHermitian.eigenvalues i ^ k = 0 := by
    simpa only [← RCLike.ofReal_pow, ← RCLike.ofReal_sum, RCLike.ofReal_eq_zero] using hz
  have hi := (sum_eq_zero_iff_of_nonneg fun i _ ↦
    pow_nonneg (hA.eigenvalues_nonneg i) k).mp hs
  apply htr
  rw [hA.isHermitian.trace_eq_sum_eigenvalues]
  exact sum_eq_zero fun i h ↦ by rw [eq_zero_of_pow_eq_zero (hi i h), RCLike.ofReal_zero]

/-- A cyclic join has strictly nonzero overlap, regardless of the Schmidt rank. -/
theorem seamCycle_overlap_ne_zero (k : ℕ) [NeZero k] (S : Finset V)
    {ψ : (V → α) → ℂ} (hψ : ψ ≠ 0) :
    star (sitePermOp (seamCycle k S) *ᵥ copies k ψ) ⬝ᵥ copies k ψ ≠ 0 := by
  rw [seamCycle_overlap]
  apply trace_pow_ne_zero
    (regionMatrix_posSemidef (fun _ ↦ α) (posSemidef_vecMulVec_self_star ψ) S)
  rw [trace_regionMatrix, trace_vecMulVec]
  exact mt dotProduct_self_star_eq_zero.mp hψ

end TNLean.PEPS.CommutingTorus
