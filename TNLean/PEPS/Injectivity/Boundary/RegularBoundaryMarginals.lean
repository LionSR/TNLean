/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryEntropy
public import QICLean.Entropy.Conditional.MarginalPhaseQuantities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QICLean.Representation.Character.TensorProduct
import QICLean.Entropy.Renyi.FlatDensityEntropy

/-!
# Marginals of the regular boundary

The virtual reduced state of Schuch, Cirac and Pérez-García, arXiv:1001.3807,
Theorem 6.9, is flat on the simultaneous invariants. It becomes flat on the *whole*
remaining space when even one leg is traced out. Indeed a translation fixing one
label is the identity. Hence every partition into three nonempty groups of legs
has conditional mutual information `log |G|` in nats.

The equivalence of site sets is arbitrary throughout, so the groups need not be
intervals.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix Entropy.MarginalPhase
open scoped Kronecker ComplexOrder

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}
  {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- The uniform density on a finite register. -/
def mixed (X : Type*) [Fintype X] [DecidableEq X] : Matrix X X ℂ :=
  (Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)

section Mixed

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem mixed_posSemidef : (mixed X).PosSemidef :=
  PosSemidef.one.smul (by positivity : 0 ≤ (Fintype.card X : ℂ)⁻¹)

theorem trace_mixed [Nonempty X] : (mixed X).trace = 1 := by
  simp [mixed, trace_smul, trace_one, Fintype.card_ne_zero]

theorem mixed_prod : mixed (X × Y) = mixed X ⊗ₖ mixed Y := by
  simp [mixed, smul_kronecker, kronecker_smul, smul_smul, mul_comm]

theorem partialTraceLeft_mixed [Nonempty X] :
    partialTraceLeft (mixed (X × Y)) = mixed Y := by
  rw [mixed_prod, partialTraceLeft_kronecker, trace_mixed, one_smul]

theorem entropy_mixed [Nonempty X] :
    vonNeumannEntropy (mixed X) mixed_posSemidef.isHermitian = Real.log (Fintype.card X) := by
  apply vonNeumannEntropy_of_mul_self_eq_inv_smul mixed_posSemidef trace_mixed
  rw [mixed, Complex.ofReal_natCast, Matrix.smul_mul, Matrix.one_mul]

end Mixed

attribute [local instance] Representation.invertibleFintypeCardComplex

/-- Kernel of the normalized state, including the factor from averaging. -/
theorem density_apply (x y : Fin (n + 1) → G) :
    regularBoundaryDensity n x y =
      (Fintype.card (Fin (n + 1) → G) : ℂ)⁻¹ *
        ∑ g : G, if g • y = x then (1 : ℂ) else 0 := by
  simp only [regularBoundaryDensity, regularBoundaryProjector, Matrix.smul_apply,
    LinearMap.toMatrix'_apply, Representation.averageMap_apply_eq_sum, Pi.smul_apply,
    Finset.sum_apply, regularBoundaryRepresentation_apply, Pi.single_apply, inv_smul_eq_iff,
    invOf_eq_inv, smul_eq_mul, Fintype.card_fun, Fintype.card_fin, pow_succ,
    Nat.cast_mul, Nat.cast_pow]
  simp only [eq_comm (a := x), _root_.mul_inv_rev, mul_assoc, mul_left_comm]

/-- Two configurations agreeing anywhere can only be in the same orbit if identical. -/
theorem density_apply_of_agree {x y : Fin (n + 1) → G} (i : Fin (n + 1))
    (hi : x i = y i) : regularBoundaryDensity n x y = mixed _ x y := by
  rw [density_apply, Finset.sum_eq_single (1 : G)]
  · simp [mixed, Matrix.one_apply, eq_comm]
  · intro g _ hg
    refine ite_eq_right fun h => hg ?_
    have he := (congrFun h i).trans hi
    exact mul_right_cancel (he.trans (one_mul (y i)).symm)
  · simp

/-- Trace out any register containing a fixed label of the configuration. -/
theorem marginal_of_agree {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y]
    (e : X × Y ≃ (Fin (n + 1) → G)) (i : Fin (n + 1))
    (he : ∀ x x' y, e (x, y) i = e (x', y) i) :
    partialTraceRight ((regularBoundaryDensity n).submatrix e e) = mixed X := by
  classical
  have hm : (mixed (Fin (n + 1) → G)).submatrix e e = mixed (X × Y) := by
    ext x y
    simp [mixed, Matrix.one_apply, Fintype.card_congr e.symm]
  rw [show mixed X = partialTraceRight (mixed (X × Y)) by
    rw [mixed_prod, partialTraceRight_kronecker, trace_mixed, one_smul], ← hm]
  ext x x'
  simp only [partialTraceRight_apply, submatrix_apply]
  exact Finset.sum_congr rfl fun y _ => density_apply_of_agree i (he x x' y)

/-- Regroup the labels according to a partition of the sites. -/
def join {S : Type*} (e : S ≃ I ⊕ J) :
    (I → G) × (J → G) ≃ (S → G) :=
  (Equiv.sumArrowEquivProdArrow I J G).symm.trans
    (Equiv.arrowCongr e.symm (Equiv.refl G))

/-- Tracing out any nonempty collection of sites leaves the uniform density. -/
theorem marginal (e : Fin (n + 1) ≃ I ⊕ J) [Nonempty J] :
    partialTraceRight ((regularBoundaryDensity (G := G) n).submatrix (join e) (join e)) =
      mixed (I → G) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  apply marginal_of_agree _ (e.symm (.inr j))
  intro x y z
  simp [join]

/-- Reindex the original matrix on three registers, associated to the right. -/
def tripleEquiv (e : Fin (n + 1) ≃ I ⊕ J ⊕ K) :
    (I → G) × (J → G) × (K → G) ≃ (Fin (n + 1) → G) :=
  (Equiv.prodCongr (Equiv.refl _) (join (Equiv.refl (J ⊕ K)))).trans (join e)

/-- The boundary density in tripartite coordinates. -/
def triple (e : Fin (n + 1) ≃ I ⊕ J ⊕ K) :=
  (regularBoundaryDensity (G := G) n).submatrix (tripleEquiv e) (tripleEquiv e)

variable (e : Fin (n + 1) ≃ I ⊕ J ⊕ K)

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem triple_posSemidef : (triple (G := G) e).PosSemidef :=
  (regularBoundaryDensity_posSemidef n).submatrix _

theorem marginalAB [Nonempty K] : marginalXU (triple (G := G) e) = mixed ((I → G) × (J → G)) := by
  obtain ⟨k⟩ := ‹Nonempty K›
  apply marginal_of_agree (assocE.trans (tripleEquiv e)) (e.symm (.inr (.inr k)))
  intro x y z
  simp [tripleEquiv, join, assocE]

theorem marginalBC [Nonempty I] :
    partialTraceLeft (triple (G := G) e) = mixed ((J → G) × (K → G)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply marginal_of_agree ((Equiv.prodComm _ _).trans (tripleEquiv e)) (e.symm (.inl i))
  intro x y z
  simp [tripleEquiv, join]

/-- The conditional mutual information in nats. The middle register may even be empty. -/
theorem condMutualInfo_triple [Nonempty I] [Nonempty K] :
    condMutualInfo (triple (G := G) e) (triple_posSemidef e) = Real.log (Fintype.card G) := by
  have hr : Fintype.card I + (Fintype.card J + Fintype.card K) = n + 1 := by
    simpa using Fintype.card_congr e.symm
  have hu : marginalU (triple (G := G) e) = mixed (J → G) := by
    rw [marginalU, marginalAB, partialTraceLeft_mixed]
  unfold condMutualInfo
  have hfull := vonNeumannEntropy_submatrix_equiv (tripleEquiv (G := G) e)
    (regularBoundaryDensity n) (regularBoundaryDensity_posSemidef n).isHermitian
  rw [show vonNeumannEntropy (triple (G := G) e) _ = _ from hfull,
    vonNeumannEntropy_regularBoundaryDensity_eq_mul_log]
  simp only [marginalAB, marginalBC, hu, entropy_mixed, Fintype.card_prod, Fintype.card_fun,
    Nat.cast_mul, Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  have hr' := congrArg (Nat.cast : ℕ → ℝ) hr
  push_cast at hr'
  linear_combination hr' * Real.log (Fintype.card G)

/-- In bits the answer is `log₂ |G|`. -/
theorem condMutualInfo_bits [Nonempty I] [Nonempty K] :
    condMutualInfo (triple (G := G) e) (triple_posSemidef e) / Real.log 2 =
      Real.logb 2 (Fintype.card G) := by
  rw [condMutualInfo_triple, Real.logb]

end TNLean.PEPS.RegularBoundary
