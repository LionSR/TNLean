/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.ObliqueChain
public import TNLean.Algebra.HasGapAboveKernel
public import Mathlib.Analysis.Matrix.Order
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Analysis.Subspace.ViableSubspace

/-!
# Uniform gaps from a cover by filtered cylinders

Consider a cover by triples of columns with disjoint centers. A center
filter need not commute with its own triple ground projector. It commutes
with every other triple projector and filter. As a result the orthogonal
projections onto the filtered ground spaces still commute. Combining
this fact with the fixed-width strip estimate gives a bound independent
of both dimensions of the torus. The microscopic defect operators need
not be Hermitian.

The theorem is a finite-volume criterion. A buffered strip kernel
may be strictly smaller than the support
used in the cover. No microscopic strip gap is assumed.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Finset

noncomputable section

namespace TNLean.PEPS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private lemma map_invariant {U : Submodule ℂ E} {F A : E →L[ℂ] E}
    (hu : Commute U.starProjection A) (hf : Commute F A)
    {x : E} (hx : x ∈ U.map F.toLinearMap) : A x ∈ U.map F.toLinearMap := by
  obtain ⟨x, hx, rfl⟩ := hx
  refine ⟨A x, Submodule.starProjection_eq_self_iff.mp ?_, ?_⟩
  · have he : U.starProjection (A x) = A (U.starProjection x) :=
      congrArg (fun B : E →L[ℂ] E ↦ B x) hu.eq
    rw [he, Submodule.starProjection_eq_self_iff.mpr hx]
  · exact congrArg (fun B : E →L[ℂ] E ↦ B x) hf.eq

private lemma map_commute (U : Submodule ℂ E) {F A B : E →L[ℂ] E}
    (ha : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (hu : Commute U.starProjection A) (hf : Commute F A)
    (hu' : Commute U.starProjection B) (hf' : Commute F B) :
    Commute (U.map F.toLinearMap).starProjection A := by
  change _ * _ = _ * _
  ext x
  let V := U.map F.toLinearMap
  change V.starProjection (A x) = A (V.starProjection x)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (map_invariant hu hf (V.starProjection_apply_mem x)) ?_
  intro w hw
  rw [← map_sub, ha]
  exact V.starProjection_inner_eq_zero _ _ (map_invariant hu' hf' hw)

private lemma map_commute_projection (U V : Submodule ℂ E) {F : E →L[ℂ] E}
    (hu : Commute U.starProjection V.starProjection) (hf : Commute F V.starProjection) :
    Commute (U.map F.toLinearMap).starProjection V.starProjection :=
  map_commute U (fun x y ↦ V.inner_starProjection_left_eq_right x y) hu hf hu hf

/-- The projections onto filtered subspaces commute if the old projections
commute and the center filters, including their adjoints, miss each other's
regions. No self-adjointness or invertibility of a filter is required. -/
theorem stripProjection_commute [CompleteSpace E] {U V : Submodule ℂ E} {F G : E →L[ℂ] E}
    (huv : Commute U.starProjection V.starProjection)
    (hfv : Commute F V.starProjection) (hgu : Commute G U.starProjection)
    (hfg : Commute F G)
    (hav : Commute (ContinuousLinearMap.adjoint F) V.starProjection)
    (hga : Commute G (ContinuousLinearMap.adjoint F)) :
    Commute (U.map F.toLinearMap).starProjection (V.map G.toLinearMap).starProjection := by
  apply map_commute_projection
  · exact (map_commute_projection V U huv.symm hgu).symm
  · exact (map_commute V (fun x y ↦ (ContinuousLinearMap.adjoint_inner_right F x y).symm)
      hfv.symm hfg.symm hav.symm hga).symm

variable {ι : Type*}

private lemma projection_union (U : ι → Submodule ℂ E) (x : E)
    (hc : ∀ i j, Commute (U i).starProjection (U j).starProjection) (s : Finset ι) :
    (∀ i, Commute (U i).starProjection (s.inf U).starProjection) ∧
    ‖x - (s.inf U).starProjection x‖ ^ 2 ≤ ∑ i ∈ s, ‖x - (U i).starProjection x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [inf_empty, Submodule.starProjection_top', sum_empty]
    exact ⟨fun _ ↦ Commute.one_right _, by change ‖x - x‖ ^ 2 ≤ 0; simp⟩
  | @insert i s hi ih =>
    rw [inf_insert, Submodule.starProjection_inf_of_commute (ih.1 i), sum_insert hi]
    refine ⟨fun j ↦ (hc j i).mul_right (ih.1 j), ?_⟩
    let P := (U i).starProjection
    let Q := (s.inf U).starProjection
    have he : x - (P * Q) x = (x - P x) + P (x - Q x) := by
      change x - P (Q x) = _
      rw [map_sub]
      abel
    have ho : ⟪x - P x, P (x - Q x)⟫_ℂ = 0 :=
      (U i).starProjection_inner_eq_zero _ _ ((U i).starProjection_apply_mem _)
    rw [he, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq]
    exact add_le_add le_rfl ((pow_le_pow_left₀ (norm_nonneg _)
      ((U i).norm_starProjection_apply_le (x - Q x)) 2).trans ih.2)

/-- Buffered cover. The kernel of each enlarged strip lies inside its
filtered support. Only the intersections have to agree. The support
conditions on center filters involve only *other* strips. -/
structure IsStripCover [CompleteSpace E] [Fintype ι] {K : ℝ} {n : ℕ} (S : ι → ObliqueStrip E K n)
    (U : ι → Submodule ℂ E) (F : ι → E →L[ℂ] E) : Prop where
  transport : ∀ i, (S i).ground ≤ (U i).map (F i).toLinearMap
  complete : (univ.inf fun i ↦ (U i).map (F i).toLinearMap) ≤ univ.inf fun i ↦ (S i).ground
  projectors : ∀ i j, Commute (U i).starProjection (U j).starProjection
  centers : ∀ i j, Commute (F i) (F j)
  separate : ∀ i j, i ≠ j → Commute (F i) (U j).starProjection
  centers_adj : ∀ i j, i ≠ j → Commute (F j) (ContinuousLinearMap.adjoint (F i))
  separate_adj : ∀ i j, i ≠ j → Commute (ContinuousLinearMap.adjoint (F i)) (U j).starProjection

namespace IsStripCover

variable [CompleteSpace E] [Fintype ι] {K : ℝ} {n l : ℕ} {S : ι → ObliqueStrip E K n}
  {U : ι → Submodule ℂ E} {F : ι → E →L[ℂ] E} (h : IsStripCover S U F)

include h

/-- The projections onto the filtered supports commute, even when the
larger strip kernels have noncommuting projections. -/
theorem commute (i j : ι) :
    Commute ((U i).map (F i).toLinearMap).starProjection
      ((U j).map (F j).toLinearMap).starProjection := by
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  exact stripProjection_commute (h.projectors i j) (h.separate i j hij)
    (h.separate j i (Ne.symm hij)) (h.centers i j) (h.separate_adj i j hij)
    (h.centers_adj i j hij)

/-- **Uniform two-dimensional estimate.** Each strip is a chain with one
closing correction. The same coefficient controls any number of such
strips, any circumference and any dimension of the common ground space. -/
theorem projection_loss_le (hl : 2 * (1 + K) ^ 2 < (l : ℝ) + 1) (x : E) :
    ‖x - (univ.inf fun i ↦ (S i).ground).starProjection x‖ ^ 2 ≤
      stripLoss K l * ∑ i, (S i).energy x := by
  let V := fun i ↦ (U i).map (F i).toLinearMap
  have he : univ.inf V = univ.inf fun i ↦ (S i).ground :=
    le_antisymm h.complete (Finset.le_inf fun i hi ↦
      (inf_le (f := fun j ↦ (S j).ground) hi).trans (h.transport i))
  rw [← he, mul_sum]
  refine (projection_union V x h.commute univ).2.trans (sum_le_sum fun i _ ↦ ?_)
  refine le_trans ?_ ((S i).projection_loss_le hl x)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Submodule.starProjection_minimal]
  exact ciInf_le (f := fun z : V i ↦ ‖x - (z : E)‖)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
    ⟨_, h.transport i ((S i).ground.starProjection_apply_mem x)⟩

end IsStripCover

/-- **Gap criterion for a filtered parent Hamiltonian.** The comparison
constant accounts for grouping boundedly many local corrections per row
pair and the multiplicity of the strip cover. A bound on this constant
and the local correction norms suffices, independently of both dimensions. -/
theorem hasGapAboveKernel_of_stripCover {d : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] {K c : ℝ} {n l : ℕ}
    {S : ι → ObliqueStrip (EuclideanSpace ℂ d) K n}
    {U : ι → Submodule ℂ (EuclideanSpace ℂ d)}
    {F : ι → EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d}
    {H : Matrix d d ℂ} (hH : H.PosSemidef) (h : IsStripCover S U F)
    (hl : 2 * (1 + K) ^ 2 < (l : ℝ) + 1) (hc : 0 < c)
    (hker : (univ.inf fun i ↦ (S i).ground) ≤ LinearMap.ker (Matrix.toEuclideanLin H))
    (hcomp : ∀ x, ∑ i, (S i).energy x ≤ c * (⟪x, Matrix.toEuclideanLin H x⟫_ℂ).re) :
    HasGapAboveKernel H (stripLoss K l * c)⁻¹ := by
  refine (Matrix.isPositive_toEuclideanLin_iff.mpr hH).forall_hasEigenvalue_iff_re_inner.mpr
    fun x hx ↦ ?_
  have hzero : (univ.inf fun i ↦ (S i).ground).starProjection x = 0 := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
    rw [sub_zero]
    exact Submodule.orthogonal_le hker hx
  have hp := stripLoss_pos hl
  have hbound := (h.projection_loss_le hl x).trans
    (mul_le_mul_of_nonneg_left (hcomp x) hp.le)
  rw [hzero, sub_zero, ← mul_assoc] at hbound
  exact (inv_mul_le_iff₀ (mul_pos hp hc)).mpr hbound

end TNLean.PEPS
