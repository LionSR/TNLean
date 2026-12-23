/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.ResidualBoundaryGram
import QICLean.Analysis.Projection.ProjectionProductDefect
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowMixedGramDecay
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowLeftSectorSum
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowRightSectorSum
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowFullSectorSum
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowCrossOverlap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace
import TNLean.MPS.CanonicalForm.BNT.Separation
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.Residual.ResidualWindowLeftGroundSpace

/-!
# Joint residual window projection decay

The same-sector supported cancellation and the different-sector overlap
estimate combine with the three sector projection-sum estimates. Thus the
product of the joint right and left projections approaches the joint full
projection.

Source: Nachtergaele, arXiv:cond-mat/9410110, commutation (i)--(ii),
lines 2442--2531 and equation (3.15), lines 1567--1574; DCCSP17,
arXiv:1708.00029, Lemma bdcf and equation Aoffdiag.
The projections here act in the exact triple configuration coordinates.
The identification with original interval projections is a separate
isometric transport.
-/

open MPTensor

section

open scoped Matrix InnerProductSpace ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D L : ℕ}

omit [DecidableEq α] in
/-- Primitive, faithful, inequivalent sectors with exact correlated-tail
Gram projections have a vanishing joint window projection defect, with
arbitrary exterior lengths. Source: Nachtergaele, arXiv:cond-mat/9410110,
commutation (i)--(ii), lines 2442--2531. The algebraic support hypotheses
are explicit; the following periodic consequence derives them. -/
theorem tendsto_norm_residualWindow_joint_projection_comp_sub_zero
    [NeZero D] {ι : Type*} [Finite ι] {dim : ι → ℕ} [∀ j, NeZero (dim j)]
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor (Fin L → α) (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    (Q : ι → ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hQ : ∀ j r, IsOrthogonalProjection (Q j r))
    (hGram : ∀ j r, (∑ τ : (Fin r → α), (Kraus.evalWord A (List.ofFn τ))ᴴ *
      (V j * (V j)ᴴ) * Kraus.evalWord A (List.ofFn τ) : Matrix (Fin D) (Fin D) ℂ) = Q j r)
    {κ : Type*} {f : Filter κ} {K M r : κ → ℕ} (hM : Filter.Tendsto M f Filter.atTop) :
    Filter.Tendsto (fun n =>
      ‖(⨆ j, (residualWindowRightMapES A (B j) (V j) (K n) (M n) (r n)).range).starProjection.comp
        (⨆ j, (residualWindowLeftMapES (B j) (K n) (M n) (r n)).range).starProjection -
        (⨆ j, (residualWindowMapES A (B j) (V j) (K n) (M n) (r n)).range).starProjection‖)
      f (nhds 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Submodule.tendsto_norm_starProjection_comp_sub_zero_of_sector_errors
    (fun n => ⨆ j, (residualWindowRightMapES A (B j) (V j) (K n) (M n) (r n)).range)
    (fun n => ⨆ j, (residualWindowLeftMapES (B j) (K n) (M n) (r n)).range)
    (fun n => ⨆ j, (residualWindowMapES A (B j) (V j) (K n) (M n) (r n)).range)
    (fun n j => (residualWindowRightMapES A (B j) (V j) (K n) (M n) (r n)).range)
    (fun n j => (residualWindowLeftMapES (B j) (K n) (M n) (r n)).range)
    (fun n j => (residualWindowMapES A (B j) (V j) (K n) (M n) (r n)).range)
    ?_ ?_ ?_ ?_ ?_
  · simpa only [norm_sub_rev] using
      tendsto_norm_residualWindowRight_sector_projection_sum_sub_iSup_zero
        A B V ρ hP hρ hDistinct hM
  · simpa only [norm_sub_rev] using
      tendsto_norm_residualWindowLeft_sector_projection_sum_sub_iSup_zero B ρ hP hρ hDistinct hM
  · exact tendsto_norm_residualWindow_sector_projection_sum_sub_iSup_zero
      A B V ρ hP hρ hDistinct hM
  · exact fun j => (hP j).residualWindow_projection_comp_sub_tendsto_zero
      (hρ j) A (V j) (Q j) (hQ j) (hGram j) hM
  · exact fun i j hij => (hP i).residualWindow_cross_projection_tendsto_zero_of_inequivalent
      A (V i) (hP j) (hρ i) (hρ j) (hDistinct.forall_ne_transport i j hij) hM
end MPSTensor

end

section

open scoped Matrix BigOperators ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D m : ℕ}

end MPSTensor

end
