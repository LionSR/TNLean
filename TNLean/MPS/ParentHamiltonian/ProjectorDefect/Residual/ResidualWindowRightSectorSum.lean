/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowCoordinates
public import QICLean.Kraus.PrimitiveFixedPoint
public import TNLean.MPS.CanonicalForm.BNT.Separation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.ResidualBoundaryOverlap
import QICLean.Analysis.Projection.ProjectorSumConvergence

/-!
# Sector projections for the right residual window

The right window is a finite family of residual boundary maps, indexed by
the preceding blocked configurations. Physical reindexing preserves the
relative angles between sectors, and finite direct sums preserve the
projection-sum error bound. Thus inequivalent primitive sectors approximate
the joint right-window projection as their common blocked interval grows,
uniformly over arbitrary prefix and original-tail lengths.

The statements concern the right window and its sector sum. They assert
neither the product of the two window projections nor a finite-chain gap.
Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (i),
lines 2442--2531; DCCSP17, arXiv:1708.00029,
Lemma lem:blocking-arbitrary, lines 434--451.
-/

@[expose] public section

open MPTensor

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D E L : ℕ}
/-- Decode the blocked common interval and append its original tail.
Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary,
lines 434--451. -/
noncomputable def residualBoundaryConfigEquiv (L M r : ℕ) :
    (Fin M → Fin L → α) × (Fin r → α) ≃ (Fin (M * L + r) → α) :=
  (Equiv.prodCongr (Kraus.blockConfigEquiv α M L) (Equiv.refl (Fin r → α))).trans
    (Fin.appendEquiv (M * L) r)

omit [DecidableEq α] in
/-- The right window is a finite direct sum of the residual boundary map,
after decoding each common-interval configuration and moving the blocked prefix to the
front. This includes zero lengths.
Source: DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary,
lines 434--451; Nachtergaele, Lemma commutation (i), lines 2442--2531. -/
theorem residualWindowRightMapES_eq_fiberwise
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (K M r : ℕ) :
    residualWindowRightMapES A B V K M r =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodComm ((Fin M → Fin L → α) × (Fin r → α))
          ((Fin K → Fin L → α)))).toContinuousLinearMap.comp
        (ContinuousLinearMap.rightFiberwiseMap (S := (Fin K → Fin L → α))
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            (residualBoundaryConfigEquiv L M r).symm).toContinuousLinearMap.comp
              (blockedResidualBoundaryMapES A L B V M r))) := by
  ext x ⟨u, v, τ⟩
  change Matrix.trace ((Kraus.evalWord B (List.ofFn v) * Vᴴ *
    Kraus.evalWord A (List.ofFn τ)) * rectangularBoundaryFamilyFiberₗ u x) =
    blockedResidualBoundaryMap A L B V M r
      ((Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).symm
        (ContinuousLinearMap.rightFiber x u))
      (Fin.append (Kraus.blockConfigEquiv α M L v) τ)
  simp [blockedResidualBoundaryMap, Function.comp_def]
  rfl

omit [DecidableEq α] in
/-- Residual-sector projection-sum decay is preserved by a varying physical
configuration isometry. The residual tail can vary arbitrarily along the filter.
Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (i),
lines 2442--2531. -/
theorem tendsto_norm_isometric_residual_sector_projection_sum_sub_iSup_zero
    {ι : Type*} [Fintype ι] {dim : ι → ℕ} [∀ j, NeZero (dim j)]
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor (Fin L → α) (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    {κ : Type*} {f : Filter κ} {M r : κ → ℕ}
    {J : κ → Type*} [∀ n, Fintype (J n)]
    (U : ∀ n, EuclideanSpace ℂ (Fin (M n * L + r n) → α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (J n))
    (hM : Filter.Tendsto M f Filter.atTop) :
    let T := fun n j => (U n).toContinuousLinearMap.comp
      (blockedResidualBoundaryMapES A L (B j) (V j) (M n) (r n))
    Filter.Tendsto (fun n =>
      ‖(∑ j, (T n j).range.starProjection) -
        (⨆ j, (T n j).range).starProjection‖) f (nhds 0) := by
  dsimp only
  apply Submodule.tendsto_norm_sum_starProjection_sub_iSup_zero
  intro ε hε
  filter_upwards [hM.eventually (Filter.eventually_all.2 fun i =>
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun hij =>
      (hP i).eventually_norm_inner_blockedResidualBoundaryMapES_le_of_inequivalent
        A A (V i) (V j) (hP j) (hρ i) (hρ j) (hDistinct.forall_ne_transport i j hij) hε)] with n hn
  intro i j hij x hx y hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  change ‖inner ℂ (U n (blockedResidualBoundaryMapES A L (B i) (V i) (M n) (r n) a))
      (U n (blockedResidualBoundaryMapES A L (B j) (V j) (M n) (r n) b))‖ ≤
    ε * ‖U n (blockedResidualBoundaryMapES A L (B i) (V i) (M n) (r n) a)‖ *
      ‖U n (blockedResidualBoundaryMapES A L (B j) (V j) (M n) (r n) b)‖
  rw [(U n).inner_map_map, (U n).norm_map, (U n).norm_map]
  convert hn i j hij (r n) _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ using 1

omit [DecidableEq α] in
/-- The projection-sum error for the right window tends to zero as the common
blocked interval grows. Neither the preceding prefix nor the original tail is
bounded or required to grow. No normalization or intertwiner is supplied for
the original tensor or the sector embeddings.
Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (i),
lines 2442--2531, with the residual coordinates of DCCSP17,
Lemma lem:blocking-arbitrary, lines 434--451. -/
theorem tendsto_norm_residualWindowRight_sector_projection_sum_sub_iSup_zero
    {ι : Type*} [Fintype ι] {dim : ι → ℕ} [∀ j, NeZero (dim j)]
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor (Fin L → α) (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    {κ : Type*} {f : Filter κ} {K M r : κ → ℕ} (hM : Filter.Tendsto M f Filter.atTop) :
    Filter.Tendsto (fun n =>
      ‖(∑ j, (residualWindowRightMapES A (B j) (V j) (K n) (M n) (r n)).range.starProjection) -
        (⨆ j, (residualWindowRightMapES A (B j) (V j) (K n) (M n) (r n)).range).starProjection‖)
      f (nhds 0) := by
  classical
  let U := fun n => LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (residualBoundaryConfigEquiv (α := α) L (M n) (r n)).symm
  have hBase := tendsto_norm_isometric_residual_sector_projection_sum_sub_iSup_zero
    A B V ρ hP hρ hDistinct U hM
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hBase
  simp_rw [residualWindowRightMapES_eq_fiberwise]
  exact (norm_sum_isometric_range_projection_sub_iSup_le _ _).trans
    (ContinuousLinearMap.norm_sum_rightFiberwiseMap_range_starProjection_sub_iSup_le
      (S := (Fin (K n) → Fin L → α))
      (fun j => (U n).toContinuousLinearMap.comp
        (blockedResidualBoundaryMapES A L (B j) (V j) (M n) (r n))))

end MPSTensor
