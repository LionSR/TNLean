/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Torus.TorusSiteTensor
public import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Physical maps and pointwise products of repeated torus tensors

A uniform on-site matrix acts on the physical leg. Multiplying coefficients of
two states pairs their independent virtual indices and multiplies their bond
dimensions. Both operations act on the local tensors before a torus is chosen.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace TNLean.PEPS

variable {q p D K L : ℕ}

/-- Apply a uniform matrix to the physical leg. -/
def mappedSiteTensor (U : Matrix (Fin p) (Fin q) ℂ)
    (A : Fin D → Fin D → Fin D → Fin D → Fin q → ℂ) (t r b l : Fin D) (s : Fin p) : ℂ :=
  ∑ i, U s i * A t r b l i

variable [NeZero L] [Fact (1 < L)]

/-- Mapping the physical leg applies the same matrix at every site of the contracted state. -/
theorem stateCoeff_mappedSiteTensor (U : Matrix (Fin p) (Fin q) ℂ)
    (A : Fin D → Fin D → Fin D → Fin D → Fin q → ℂ) (σ : TorusVertex L L → Fin p) :
    stateCoeff (torusSiteTensor (mappedSiteTensor U A)) σ =
      (piKronecker (fun _ ↦ U) *ᵥ stateCoeff (torusSiteTensor A)) σ := by
  classical
  rw [stateCoeff_torusSiteTensor_eq_sum_edge, mulVec, dotProduct]
  simp_rw [mappedSiteTensor, Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [piKronecker_apply, stateCoeff_torusSiteTensor_eq_sum_edge,
    Finset.prod_mul_distrib, Finset.mul_sum]

/-- The pointwise product of two site tensors with independent virtual indices. -/
def productSiteTensor
    (A : Fin D → Fin D → Fin D → Fin D → Fin q → ℂ)
    (B : Fin K → Fin K → Fin K → Fin K → Fin q → ℂ)
    (t r b l : Fin (D * K)) (s : Fin q) : ℂ :=
  let f := (finProdFinEquiv (m := D) (n := K)).symm
  A (f t).1 (f r).1 (f b).1 (f l).1 s * B (f t).2 (f r).2 (f b).2 (f l).2 s

/-- The contraction on paired bonds factors into two independent contractions. -/
theorem stateCoeff_productSiteTensor
    (A : Fin D → Fin D → Fin D → Fin D → Fin q → ℂ)
    (B : Fin K → Fin K → Fin K → Fin K → Fin q → ℂ) (σ : TorusVertex L L → Fin q) :
    stateCoeff (torusSiteTensor (productSiteTensor A B)) σ =
      stateCoeff (torusSiteTensor A) σ * stateCoeff (torusSiteTensor B) σ := by
  classical
  let E := ManyBody.Edge (torusGraph L L)
  let join : ((E → Fin D) × (E → Fin K)) ≃ (E → Fin (D * K)) :=
    (Equiv.arrowProdEquivProdArrow E (fun _ ↦ Fin D) (fun _ ↦ Fin K)).symm.trans
      (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  have unpair (u : E → Fin D) (v : E → Fin K) (e : E) :
      finProdFinEquiv.symm (join (u, v) e) = (u e, v e) := by simp [join]
  simp only [stateCoeff_torusSiteTensor_eq_sum_edge]
  rw [← join.sum_comp, Fintype.sum_prod_type]
  simp only [productSiteTensor, unpair, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end TNLean.PEPS
