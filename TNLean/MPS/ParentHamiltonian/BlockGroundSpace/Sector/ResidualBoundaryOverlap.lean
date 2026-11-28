/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicResidualGroundSpace
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockGroundSpaceOverlap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.DFinsupp
import QICLean.Analysis.Projection.OverlapMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecificLimits.Basic
import QICLean.Analysis.Projection.ProjectorSumConvergence
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace

/-!
# Overlaps of correlated residual boundary spaces

Fixing the original tail of a rectangular residual boundary vector gives
an ordinary blocked-prefix ground vector. Summing these fibers and applying
Cauchy--Schwarz transfers any prefix angle bound to the residual ranges with
exactly the same coefficient, uniformly in the tail length. The tail remains
correlated with its virtual boundary throughout the argument.

For primitive inequivalent prefix tensors, the resulting residual angles tend
to zero. For a finite such family, the sum of the residual-sector projections
therefore approaches the projection onto their joint span. These conclusions
hold for arbitrary tail lengths; no inverse residual Gram matrix is used.
The finite estimate requires no normalization or intertwining hypothesis.
The primitive consequences explicitly assume primitive prefix tensors with
faithful invariant matrices and pairwise gauge-phase inequivalence. No
periodic-tensor projection defect or all-residue spectral gap is asserted.

Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma disjoint,
lines 1744--1820, and Lemma commutation (i), lines 2442--2531;
the correlated residual coordinates extend the blocking calculation in
DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary, lines 434--451.

## Residual-sector projection comparison for periodic tensors

Blocking a periodic tensor by its period gives primitive cyclic sectors with
faithful invariant matrices. Periodicity excludes gauge-phase repetitions
between distinct cyclic corners. Retaining their support isometries identifies
the original ground space at every length with the sum of the correlated
rectangular residual boundary ranges.

As the blocked prefix grows, the sum of the residual-sector projections
approaches the original full ground projection. The original tail length may
vary arbitrarily. Primitive fixed points and sector separation are derived
from periodicity, rather than supplied as hypotheses. Positive virtual
dimensions are likewise derived; no ambient dimension instance is assumed.
This is a comparison between the sector projection sum and the full ground
projection, not an overlapping-window defect or an all-residue gap theorem.

Source: DCCSP17, arXiv:1708.00029, Lemma bdcf, lines 404--423,
and Lemma lem:blocking-arbitrary, lines 434--451; Nachtergaele,
arXiv:cond-mat/9410110, Lemma disjoint, lines 1744--1820, and
Lemma commutation (i), lines 2442--2531.
-/

open MPTensor

section

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D E F L : ℕ}

private noncomputable def residualConfigEquiv (N L r : ℕ) :
    (Fin N → Fin L → α) × (Fin r → α) ≃ (Fin (N * L + r) → α) :=
  (Equiv.prodCongr (Kraus.blockConfigEquiv α N L) (Equiv.refl (Fin r → α))).trans
    (Fin.appendEquiv (N * L) r)

private noncomputable def residualPrefixFiber {N r : ℕ}
    (x : EuclideanSpace ℂ (Fin (N * L + r) → α)) (τ : Fin r → α) :
    EuclideanSpace ℂ ((Fin N → Fin L → α)) :=
  WithLp.toLp 2 fun σ => x (residualConfigEquiv N L r (σ, τ))

omit [DecidableEq α] in
private theorem residualPrefixFiber_boundaryMap
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (N r : ℕ)
    (Y : Matrix (Fin D) (Fin E) ℂ) (τ : Fin r → α) :
    residualPrefixFiber (L := L)
      (blockedResidualBoundaryMapES A L B V N r
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E) Y)) τ =
      groundSpaceMapES B N (Matrix.frobeniusEquivEuclidean (Fin E) (Fin E)
        (Vᴴ * Kraus.evalWord A (List.ofFn τ) * Y)) := by
  classical
  rw [blockedResidualBoundaryMapES_frobeniusEquivEuclidean_apply,
    groundSpaceMapES_frobeniusEquivEuclidean_apply]
  ext σ
  simp [residualPrefixFiber, residualConfigEquiv, blockedResidualBoundaryMap,
    groundSpaceMap_apply, Matrix.mul_assoc, Fin.appendEquiv, Function.comp_def]

omit [DecidableEq α] in
private theorem inner_eq_sum_residualPrefixFiber {N r : ℕ}
    (x y : EuclideanSpace ℂ (Fin (N * L + r) → α)) :
    ⟪x, y⟫_ℂ = ∑ τ : (Fin r → α),
      ⟪residualPrefixFiber (L := L) x τ, residualPrefixFiber (L := L) y τ⟫_ℂ := by
  rw [PiLp.inner_apply]
  trans ∑ p : (Fin N → Fin L → α) × (Fin r → α),
    ⟪x (residualConfigEquiv N L r p), y (residualConfigEquiv N L r p)⟫_ℂ
  · symm
    exact Fintype.sum_equiv (residualConfigEquiv N L r) _ _ (fun _ => rfl)
  · simp only [Fintype.sum_prod_type, PiLp.inner_apply, residualPrefixFiber]
    exact Finset.sum_comm

omit [DecidableEq α] in
/-- The inner product of two correlated residual vectors is the sum of
prefix boundary-map inner products, with the original tail retained in each
virtual boundary. This exact identity includes zero prefix and tail lengths.
It requires no letter intertwining or normalization.
Source: the residual coordinate decomposition of DCCSP17,
arXiv:1708.00029, Lemma lem:blocking-arbitrary, lines 434--451, and
Nachtergaele, arXiv:cond-mat/9410110, Lemma disjoint, lines 1744--1820. -/
theorem inner_blockedResidualBoundaryMapES_eq_sum_groundSpaceMapES
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) (N r : ℕ)
    (Y Z : Matrix (Fin D) (Fin E) ℂ) :
    ⟪blockedResidualBoundaryMapES A L B V N r
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E) Y),
      blockedResidualBoundaryMapES A L B V N r
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E) Z)⟫_ℂ =
      ∑ τ : (Fin r → α),
        ⟪groundSpaceMapES B N (Matrix.frobeniusEquivEuclidean (Fin E) (Fin E)
            (Vᴴ * Kraus.evalWord A (List.ofFn τ) * Y)),
          groundSpaceMapES B N (Matrix.frobeniusEquivEuclidean (Fin E) (Fin E)
            (Vᴴ * Kraus.evalWord A (List.ofFn τ) * Z))⟫_ℂ := by
  classical
  simpa only [residualPrefixFiber_boundaryMap] using
    inner_eq_sum_residualPrefixFiber (L := L)
      (blockedResidualBoundaryMapES A L B V N r
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E) Y))
      (blockedResidualBoundaryMapES A L B V N r
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E) Z))

omit [DecidableEq α] in
private theorem sum_norm_sq_residualPrefixFiber {N r : ℕ}
    (x : EuclideanSpace ℂ (Fin (N * L + r) → α)) :
    ∑ τ : (Fin r → α), ‖residualPrefixFiber (L := L) x τ‖ ^ 2 = ‖x‖ ^ 2 := by
  classical
  simpa only [map_sum, ← norm_sq_eq_re_inner] using
    (congrArg (RCLike.re : ℂ →+ ℝ) (inner_eq_sum_residualPrefixFiber (L := L) x x)).symm

omit [DecidableEq α] in
private theorem norm_inner_le_of_residualPrefixFiber_bound {N r : ℕ}
    (x y : EuclideanSpace ℂ (Fin (N * L + r) → α)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ τ : (Fin r → α),
      ‖⟪residualPrefixFiber (L := L) x τ, residualPrefixFiber (L := L) y τ⟫_ℂ‖ ≤
        ε * ‖residualPrefixFiber (L := L) x τ‖ * ‖residualPrefixFiber (L := L) y τ‖) :
    ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖ := by
  classical
  rw [inner_eq_sum_residualPrefixFiber (L := L) x y]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun τ _ => h τ)).trans ?_)
  simp only [mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hε
  simpa only [sum_norm_sq_residualPrefixFiber, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun τ => ‖residualPrefixFiber (L := L) x τ‖)
      (fun τ => ‖residualPrefixFiber (L := L) y τ‖)

omit [DecidableEq α] in
private theorem residualPrefixFiber_mem_map_groundSpace
    (A : MPTensor α (Fin D)) (B : MPTensor (Fin L → α) (Fin E))
    (V : Matrix (Fin D) (Fin E) ℂ) {N r : ℕ}
    {x : EuclideanSpace ℂ (Fin (N * L + r) → α)}
    (hx : x ∈ (blockedResidualBoundaryMapES A L B V N r).range) (τ : Fin r → α) :
    residualPrefixFiber (L := L) x τ ∈ ((groundSpace B N).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) := by
  classical
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨Y, rfl⟩ := (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E)).surjective z
  change residualPrefixFiber (L := L)
    (blockedResidualBoundaryMapES A L B V N r
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin E) Y)) τ ∈ ((groundSpace B
          N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)
  rw [residualPrefixFiber_boundaryMap A B V N r Y τ, ← range_groundSpaceMapES]
  exact ⟨_, rfl⟩

omit [DecidableEq α] in
/-- A prefix-space angle bound controls the correlated residual boundary
ranges with the same coefficient, uniformly in the original tail length.
No normalization, injectivity, or letter intertwining is assumed.
Source: the fiberwise consequence of Nachtergaele,
arXiv:cond-mat/9410110, Lemma disjoint, lines 1744--1820, in the residual
coordinates of DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary. -/
theorem norm_inner_blockedResidualBoundaryMapES_le_of_prefix_bound {D₂ : ℕ}
    (A : MPTensor α (Fin D)) (C : MPTensor α (Fin D₂))
    (B : MPTensor (Fin L → α) (Fin E)) (B' : MPTensor (Fin L → α) (Fin F))
    (V : Matrix (Fin D) (Fin E) ℂ) (W : Matrix (Fin D₂) (Fin F) ℂ)
    {N r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hAngle : ∀ x ∈ ((groundSpace B N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap), ∀ y ∈
        ((groundSpace B' N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap),
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
    {x y : EuclideanSpace ℂ (Fin (N * L + r) → α)}
    (hx : x ∈ (blockedResidualBoundaryMapES A L B V N r).range)
    (hy : y ∈ (blockedResidualBoundaryMapES C L B' W N r).range) :
    ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖ := by
  classical
  apply norm_inner_le_of_residualPrefixFiber_bound x y hε
  exact fun τ => hAngle _ (residualPrefixFiber_mem_map_groundSpace A B V hx τ)
    _ (residualPrefixFiber_mem_map_groundSpace C B' W hy τ)

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D E F L : ℕ}

omit [DecidableEq α] in
/-- Inequivalent normalized primitive prefixes have asymptotically
orthogonal correlated residual ranges, uniformly over every original tail
length. The original tensors supplying the tail need no normalization.
Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma disjoint,
lines 1744--1820, followed by the exact fiberwise residual bound. -/
theorem eventually_norm_inner_blockedResidualBoundaryMapES_le_of_inequivalent
    [NeZero E] [NeZero F] {D₂ : ℕ}
    (A : MPTensor α (Fin D)) (C : MPTensor α (Fin D₂))
    {B : MPTensor (Fin L → α) (Fin E)} {B' : MPTensor (Fin L → α) (Fin F)}
    (V : Matrix (Fin D) (Fin E) ℂ) (W : Matrix (Fin D₂) (Fin F) ℂ)
    {ρ : Matrix (Fin E) (Fin E) ℂ} {σ : Matrix (Fin F) (Fin F) ℂ}
    (hB : Kraus.HasComplementaryFixedPointGap B ρ)
    (hB' : Kraus.HasComplementaryFixedPointGap B' σ)
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hDistinct : ∀ e : F = E, ¬ MPTensor.GaugePhaseEquiv (e ▸ B') B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop, ∀ r,
      ∀ x ∈ (blockedResidualBoundaryMapES A L B V N r).range,
      ∀ y ∈ (blockedResidualBoundaryMapES C L B' W N r).range,
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖ := by
  classical
  filter_upwards [hB.eventually_norm_inner_map_groundSpace_le_of_inequivalent
    hB' hρ hσ hDistinct hε] with N hN
  exact fun r x hx y hy =>
    norm_inner_blockedResidualBoundaryMapES_le_of_prefix_bound A C B B' V W hε.le hN hx hy

end Kraus.HasComplementaryFixedPointGap

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D E F L : ℕ}

omit [DecidableEq α] in
/-- For a finite inequivalent primitive prefix family, the sum of the
correlated residual-sector projections approaches the projection onto their
joint range when the prefix length tends to infinity. The tail length may
vary arbitrarily along the filter.
Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (i),
lines 2442--2531, applied to the residual overlap estimate. -/
theorem tendsto_norm_residual_sector_projection_sum_sub_iSup_zero
    {ι : Type*} [Fintype ι] {dim : ι → ℕ} [∀ j, NeZero (dim j)]
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor (Fin L → α) (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : ∀ i j, i ≠ j → ∀ e : dim j = dim i,
      ¬ GaugePhaseEquiv (e ▸ B j) (B i))
    {κ : Type*} {f : Filter κ} {N r : κ → ℕ} (hN : Filter.Tendsto N f Filter.atTop) :
    Filter.Tendsto (fun n =>
      ‖(∑ j, ((blockedResidualBoundaryMapES A L (B j) (V j) (N n) (r n)).range).starProjection) -
        (⨆ j, (blockedResidualBoundaryMapES A L (B j) (V j) (N n) (r n)).range).starProjection‖)
      f (nhds 0) := by
  classical
  apply Submodule.tendsto_norm_sum_starProjection_sub_iSup_zero
    (E := fun n => EuclideanSpace ℂ (Fin (N n * L + r n) → α))
  intro ε hε
  filter_upwards [hN.eventually (Filter.eventually_all.2 fun i =>
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun hij =>
      (hP i).eventually_norm_inner_blockedResidualBoundaryMapES_le_of_inequivalent
        A A (V i) (V j) (hP j) (hρ i) (hρ j) (hDistinct i j hij) hε)] with n hn
  exact fun i j hij => hn i j hij (r n)

end MPSTensor

end

section

open Filter
open scoped Matrix BigOperators ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D m : ℕ}

omit [DecidableEq α] in
/-- A periodic tensor admits primitive faithful inequivalent residual sectors
whose ranges give the exact original ground space at every length, including
zero. Their projection sum approaches the original ground projection for every
varying tail length. All normalization and separation data are derived.
Source: DCCSP17, arXiv:1708.00029, Lemma bdcf, lines 404--423;
Nachtergaele, arXiv:cond-mat/9410110, Lemmas disjoint and commutation (i). -/
theorem IsPeriodic.exists_residual_primitive_projection_sum
    {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    ∃ (dim : Fin m → ℕ) (hdim : ∀ j, 0 < dim j),
      let _ : ∀ j, NeZero (dim j) := by
  classical
  exact fun j => ⟨Nat.ne_of_gt (hdim j)⟩
        ∃ (B : ∀ j, MPTensor (Fin m → α) (Fin (dim j)))
          (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
          (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ),
          (∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) ∧ (∀ j, (ρ j).PosDef) ∧
          BlocksNotGaugePhaseEquiv B ∧
          (∀ j, (V j)ᴴ * V j = 1) ∧ (∑ j, V j * (V j)ᴴ) = 1 ∧
          (∀ j i, (V j)ᴴ * Kraus.block A m i = B j i * (V j)ᴴ) ∧
          (∀ N r, ((groundSpace A (N * m + r)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
            ⨆ j, (blockedResidualBoundaryMapES A m (B j) (V j) N r).range) ∧
          (∀ r : ℕ → ℕ, Tendsto (fun N =>
            ‖(∑ j, ((blockedResidualBoundaryMapES A m (B j) (V j) N (r N)).range).starProjection) -
              ((groundSpace A (N * m + r N)).map (WithLp.linearEquiv 2 ℂ
                  _).symm.toLinearMap).starProjection‖) atTop (nhds 0)) := by
    classical
    let : NeZero m := ⟨Nat.ne_of_gt hA.period_pos⟩
    obtain ⟨dim, hdim, B, P, V, ρ, hP, hρ, hDistinct, hproj, hsum,
      hShift, hiso, hV, hInt, hCoInt⟩ := hA.exists_cyclic_primitive_sector_resolution
    let : ∀ j, NeZero (dim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
    have hResolution : (∑ j, V j * (V j)ᴴ) = 1 := by simpa only [hV] using hsum
    have hGS (N r : ℕ) :=
      map_groundSpace_eq_iSup_range_blockedResidualBoundaryMapES A B V hResolution hCoInt N r
    have hSep : ∀ i j : Fin m, i ≠ j → ∀ e : dim j = dim i,
        ¬ GaugePhaseEquiv (e ▸ B j) (B i) := by
      intro i j hij e
      simpa only [eqRec_eq_cast] using hDistinct j i hij.symm e
    refine ⟨dim, hdim, B, V, ρ, hP, hρ,
      hDistinct, hiso, hResolution, hCoInt, hGS, ?_⟩
    intro r
    simpa only [hGS, id_eq] using tendsto_norm_residual_sector_projection_sum_sub_iSup_zero
      A B V ρ hP hρ hSep (N := id) (r := r) tendsto_id

end MPSTensor

end
