/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicResidualGroundSpace
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundaryGram
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TNLean.Algebra.InstanceShortcuts
import QICLean.Algebra.Combinatorics.FinSumPermutation

/-!
# Three-window coordinates for correlated residual boundaries

The physical configuration is split into a blocked prefix \(u\), a blocked
common interval \(v\), and an original tail \(\tau\). The right window has rectangular
boundaries indexed by \(u\); the left window has square boundaries indexed by
\(\tau\). The full residual boundary map factors through both. The right
factorization uses \(YB^u\), while the left uses \(V^*A^\tau Y\).

Their exact mixed Gram is a sum of ordinary prefix Gram pairings on the common
interval. The original tail remains in the virtual boundary. These identities
include zero lengths and require neither injectivity nor normalization.
They supply coordinates for a supported inverse-Gram cancellation; no
projector decay or all-residue gap is asserted.

Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary,
lines 434--451; Nachtergaele, arXiv:cond-mat/9410110,
Lemma commutation (ii), lines 2442--2531.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D E L : ℕ}

/-- A surjective linear isometry of the common target preserves the error between a finite
sum of range projections and the projection onto their joint span. -/
theorem norm_sum_isometric_range_projection_sub_iSup_le
    {ι J J' : Type*} [Fintype ι] [Fintype J] [Fintype J']
    {I : ι → Type*} [∀ j, Finite (I j)]
    (U : EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J')
    (T : (j : ι) → EuclideanSpace ℂ (I j) →L[ℂ] EuclideanSpace ℂ J) :
    ‖(∑ j, (U.toContinuousLinearMap.comp (T j)).range.starProjection) -
      (⨆ j, (U.toContinuousLinearMap.comp (T j)).range).starProjection‖ ≤
      ‖(∑ j, (T j).range.starProjection) - (⨆ j, (T j).range).starProjection‖ := by
  have hRange (j : ι) : (U.toContinuousLinearMap.comp (T j)).range =
      ((T j).range).map U.toLinearEquiv.toLinearMap := by
    exact LinearMap.range_comp (T j).toLinearMap U.toLinearEquiv.toLinearMap
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hEq : ((∑ j, (U.toContinuousLinearMap.comp (T j)).range.starProjection) -
      (⨆ j, (U.toContinuousLinearMap.comp (T j)).range).starProjection) x =
      U (((∑ j, (T j).range.starProjection) -
        (⨆ j, (T j).range).starProjection) (U.symm x)) := by
    simp only [hRange, ← Submodule.map_iSup, sub_apply,
      sum_apply, Submodule.starProjection_map_apply, map_sub, map_sum]
  rw [hEq, U.norm_map]
  exact (((∑ j, (T j).range.starProjection) -
    (⨆ j, (T j).range).starProjection).le_opNorm (U.symm x)).trans_eq
      (by rw [U.symm.norm_map])

/-- Extract one rectangular matrix from a flattened Euclidean boundary family.
The flattened coordinates are ordered as column, row, then family index.
These are the Frobenius coordinates used in the residual version of
Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (ii). -/
noncomputable def rectangularBoundaryFamilyFiberₗ {S : Type*} [Fintype S] (u : S) :
    EuclideanSpace ℂ ((Fin E × Fin D) × S) →ₗ[ℂ] Matrix (Fin D) (Fin E) ℂ :=
  (LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.proj ((j, i), u)).comp
    (WithLp.linearEquiv 2 ℂ ((Fin E × Fin D) × S → ℂ)).toLinearMap

/-- Right multiplication by the blocked prefix word in each rectangular
boundary fiber. Source: the boundary-word factorization underlying
Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (ii), lines 2442--2531. -/
noncomputable def residualWindowRightVirtualMapES
    (B : MPTensor (Fin L → α) (Fin E)) (K : ℕ) :
    EuclideanSpace ℂ (Fin E × Fin D) →L[ℂ]
      EuclideanSpace ℂ ((Fin E × Fin D) × (Fin K → Fin L → α)) :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ
      ((Fin E × Fin D) × (Fin K → Fin L → α) → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun p => ((LinearMap.proj p.1.1).comp (LinearMap.proj p.1.2)).comp
      ((mulRightLinearMap (l := Fin D) ℂ (Kraus.evalWord B (List.ofFn p.2))).comp
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).symm.toLinearEquiv.toLinearMap))

/-- The right residual window with a blocked prefix spectator.
Its coefficient at \((u,v,\tau)\) is \(\operatorname{tr}(B^vV^*A^\tau X_u)\).
Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary,
lines 434--451; Nachtergaele, Lemma commutation (ii). -/
noncomputable def residualWindowRightMapES
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (K M r : ℕ) :
    EuclideanSpace ℂ ((Fin E × Fin D) × (Fin K → Fin L → α)) →L[ℂ]
      EuclideanSpace ℂ ((Fin K → Fin L → α) ×
        ((Fin M → Fin L → α) × (Fin r → α))) :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ ((Fin K → Fin L → α) ×
      ((Fin M → Fin L → α) × (Fin r → α)) → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun p => (Matrix.traceLinearMap (Fin E) ℂ ℂ).comp
      ((mulLeftLinearMap (n := Fin E) ℂ
        (Kraus.evalWord B (List.ofFn p.2.1) * Vᴴ *
          Kraus.evalWord A (List.ofFn p.2.2))).comp (rectangularBoundaryFamilyFiberₗ p.1)))

/-- The blocked left window with an original-tail spectator.
Its coefficient at \((u,v,\tau)\) is \(\operatorname{tr}(B^uB^vY_\tau)\).
Source: Nachtergaele, arXiv:cond-mat/9410110,
Lemma commutation (ii), lines 2442--2531. -/
noncomputable def residualWindowLeftMapES
    (B : MPTensor (Fin L → α) (Fin E)) (K M r : ℕ) :
    BoundaryFamilySpace (D := E) (Fin r → α) →L[ℂ]
      EuclideanSpace ℂ ((Fin K → Fin L → α) ×
        ((Fin M → Fin L → α) × (Fin r → α))) :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ ((Fin K → Fin L → α) ×
      ((Fin M → Fin L → α) × (Fin r → α)) → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun p => (Matrix.traceLinearMap (Fin E) ℂ ℂ).comp
      ((mulLeftLinearMap (n := Fin E) ℂ
        (Kraus.evalWord B (List.ofFn p.1) * Kraus.evalWord B (List.ofFn p.2.1))).comp
        ((LinearMap.proj p.2.2).comp
          (boundaryFamilyEquiv (D := E) (Fin r → α)).toLinearMap)))

/-- The full residual contraction in three consecutive configuration blocks.
Its coefficient is \(\operatorname{tr}(B^uB^vV^*A^\tau Y)\).
Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary,
lines 434--451; Nachtergaele, Lemma commutation (ii). -/
noncomputable def residualWindowMapES
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (K M r : ℕ) :
    EuclideanSpace ℂ (Fin E × Fin D) →L[ℂ]
      EuclideanSpace ℂ ((Fin K → Fin L → α) ×
        ((Fin M → Fin L → α) × (Fin r → α))) :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ ((Fin K → Fin L → α) ×
      ((Fin M → Fin L → α) × (Fin r → α)) → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun p => (Matrix.traceLinearMap (Fin E) ℂ ℂ).comp
      ((mulLeftLinearMap (n := Fin E) ℂ
        (Kraus.evalWord B (List.ofFn p.1) * Kraus.evalWord B (List.ofFn p.2.1) *
          Vᴴ * Kraus.evalWord A (List.ofFn p.2.2))).comp
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).symm.toLinearEquiv.toLinearMap))

omit [DecidableEq α] in
/-- The full residual map factors through the right window by moving the
blocked prefix word to the right of the rectangular boundary.
This is exact trace cyclicity, with no injectivity assumption.
Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (ii). -/
theorem residualWindowRightMapES_comp_rightVirtualMapES
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (K M r : ℕ) :
    (residualWindowRightMapES A B V K M r).comp
      (residualWindowRightVirtualMapES (D := D) B K) = residualWindowMapES A B V K M r := by
  ext x ⟨u, v, τ⟩
  change Matrix.trace ((Kraus.evalWord B (List.ofFn v) * Vᴴ *
    Kraus.evalWord A (List.ofFn τ)) *
      ((Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).symm x *
        Kraus.evalWord B (List.ofFn u))) =
    Matrix.trace ((Kraus.evalWord B (List.ofFn u) * Kraus.evalWord B (List.ofFn v) *
      Vᴴ * Kraus.evalWord A (List.ofFn τ)) *
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).symm x)
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
    (Kraus.evalWord B (List.ofFn v) * Vᴴ * Kraus.evalWord A (List.ofFn τ) *
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).symm x)
    (Kraus.evalWord B (List.ofFn u))

omit [DecidableEq α] in
/-- The full residual map factors through the left window with the correlated
boundary family \(V^*A^\tau Y\). The physical tail is retained in that family.
Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary,
lines 434--451; Nachtergaele, Lemma commutation (ii). -/
theorem residualWindowLeftMapES_correlatedTailFamily
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (K M r : ℕ)
    (Y : Matrix (Fin D) (Fin E) ℂ) :
    residualWindowLeftMapES B K M r
      ((boundaryFamilyEquiv (D := E) (Fin r → α)).symm
        (fun τ => Vᴴ * Kraus.evalWord A (List.ofFn τ) * Y)) =
      residualWindowMapES A B V K M r
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E) Y) := by
  ext ⟨u, v, τ⟩
  change Matrix.trace ((Kraus.evalWord B (List.ofFn u) * Kraus.evalWord B (List.ofFn v)) *
    (Vᴴ * Kraus.evalWord A (List.ofFn τ) * Y)) =
    Matrix.trace ((Kraus.evalWord B (List.ofFn u) * Kraus.evalWord B (List.ofFn v) *
      Vᴴ * Kraus.evalWord A (List.ofFn τ)) * Y)
  simp only [Matrix.mul_assoc]

omit [DecidableEq α] in
/-- Exact mixed Gram on the common blocked interval. The two middle
boundaries are \(V^*A^\tau X_u\) and \(Y_\tau B^u\), in this order.
No limiting metric or quantitative contraction is asserted.
Reconstructed for Nachtergaele, arXiv:cond-mat/9410110,
Lemma commutation (ii), lines 2442--2531. -/
theorem inner_residualWindowRightMapES_leftMapES
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (K M r : ℕ)
    (x : EuclideanSpace ℂ ((Fin E × Fin D) × (Fin K → Fin L → α)))
    (y : BoundaryFamilySpace (D := E) (Fin r → α)) :
    ⟪residualWindowRightMapES A B V K M r x, residualWindowLeftMapES B K M r y⟫_ℂ =
      ∑ u : (Fin K → Fin L → α), ∑ τ : (Fin r → α),
        ⟪Matrix.frobeniusEquivEuclidean (Fin E) (Fin E)
            (Vᴴ * Kraus.evalWord A (List.ofFn τ) * rectangularBoundaryFamilyFiberₗ u x),
          groundSpaceGram B M (Matrix.frobeniusEquivEuclidean (Fin E) (Fin E)
            (boundaryFamilyEquiv (D := E) (Fin r → α) y τ *
              Kraus.evalWord B (List.ofFn u)))⟫_ℂ := by
  simp_rw [groundSpaceGram, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  simp_rw [PiLp.inner_apply]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  refine Finset.sum_congr₂ fun τ _ v _ ↦ ?_
  change ⟪Matrix.trace ((Kraus.evalWord B (List.ofFn v) * Vᴴ *
    Kraus.evalWord A (List.ofFn τ)) * rectangularBoundaryFamilyFiberₗ u x),
    Matrix.trace ((Kraus.evalWord B (List.ofFn u) * Kraus.evalWord B (List.ofFn v)) *
      boundaryFamilyEquiv (D := E) (Fin r → α) y τ)⟫_ℂ =
    ⟪Matrix.trace (Kraus.evalWord B (List.ofFn v) *
      (Vᴴ * Kraus.evalWord A (List.ofFn τ) * rectangularBoundaryFamilyFiberₗ u x)),
      Matrix.trace (Kraus.evalWord B (List.ofFn v) *
        (boundaryFamilyEquiv (D := E) (Fin r → α) y τ * Kraus.evalWord B (List.ofFn u)))⟫_ℂ
  simpa only [Matrix.mul_assoc] using congrArg (fun z : ℂ =>
    inner ℂ (Matrix.trace (Kraus.evalWord B (List.ofFn v) * Vᴴ *
      Kraus.evalWord A (List.ofFn τ) * rectangularBoundaryFamilyFiberₗ u x)) z)
      (Matrix.trace_mul_comm (Kraus.evalWord B (List.ofFn u))
        (Kraus.evalWord B (List.ofFn v) * boundaryFamilyEquiv (D := E) (Fin r → α) y τ))

/-- Concatenate two blocked configurations, decode their physical sites,
and append the original tail. This bijection includes all zero lengths.
Source: the blocking coordinates of DCCSP17, arXiv:1708.00029,
Lemma lem:blocking-arbitrary, lines 434--451. -/
noncomputable def residualWindowConfigEquiv (L K M r : ℕ) :
    (Fin K → Fin L → α) × ((Fin M → Fin L → α) × (Fin r → α)) ≃
      (Fin ((K + M) * L + r) → α) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr ((Fin.appendEquiv K M).trans (Kraus.blockConfigEquiv α (K + M) L))
      (Equiv.refl (Fin r → α))).trans (Fin.appendEquiv ((K + M) * L) r))

omit [DecidableEq α] in
/-- The three-window full map is precisely the residual boundary map
transported by the configuration bijection. Thus the product coordinates
preserve the physical inner product.
Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary,
lines 434--451; Nachtergaele, Lemma commutation (ii). -/
theorem residualWindowMapES_eq_reindex_blockedResidualBoundaryMapES
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (K M r : ℕ) :
    residualWindowMapES A B V K M r =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (residualWindowConfigEquiv L K M r).symm).toContinuousLinearMap.comp
          (blockedResidualBoundaryMapES A L B V (K + M) r) := by
  ext x ⟨u, v, τ⟩
  change Matrix.trace ((Kraus.evalWord B (List.ofFn u) *
    Kraus.evalWord B (List.ofFn v) * Vᴴ * Kraus.evalWord A (List.ofFn τ)) *
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).symm x) =
    blockedResidualBoundaryMap A L B V (K + M) r
      ((Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).symm x)
        (Fin.append (Kraus.blockConfigEquiv α (K + M) L (Fin.append u v)) τ)
  simp [blockedResidualBoundaryMap, Function.comp_def, List.ofFn_fin_append,
    Kraus.evalWord_append]
end MPSTensor
