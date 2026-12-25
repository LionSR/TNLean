/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Group.Units
import TNLean.MPS.Symmetry.ContinuousFamily.GaugePath
import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
import TNLean.MPS.Symmetry.Projective.ProjectivePathInvariance
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness

/-!
# The virtual class along a continuous path of normal tensors

Let `A_t` be a continuous path of normal tensors of fixed bond dimension, all symmetric under the
same on-site action. The class in `H²(G, ℂˣ)` of the virtual action at `t = 1` equals the
class at `t = 0`. No spectral gap is assumed, and the action need not be unitary.

By `MPSTensor.exists_continuous_gauge_path` the matrices of the virtual action can be chosen
continuous in `t`, for each group element separately, and
`MPSTensor.cohomologousTo_of_continuous_projectivePath` applies.

**Scope restriction (fixed bond dimension and exact tensor symmetry):** This is the first case of
the separation argument of arXiv:1010.3732, Section II.F.2, lines 1000–1063. The statement for
gapped Hamiltonians, with no tensors along the path, is `MPSTensor.cohomologousTo_of_gappedPath`;
see `docs/paper-gaps/spc11_spt_interpolation_upper_range.tex`.
-/

public section

open MPTensor
open scoped Matrix ScalarCohomology ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-- **The class is constant along a continuous path of normal tensors.** Let `A_t`, `t ∈ [0,1]`,
be a continuous path of normal tensors of fixed positive bond dimension with exact on-site symmetry
under one action `U`. Virtual representations of the symmetry on `A_0` and on
`A_1` have the same class in `H²(G, ℂˣ)`. Source: arXiv:1010.3732, Section II.F.2,
lines 1000–1063. -/
theorem cohomologousTo_of_continuous_isOnSiteSymmetric_tensorPath
    {G : Type} [Group G] (hD : 0 < D)
    (A : unitInterval → MPSTensor d D) (hA : Continuous A)
    (hN : ∀ t, Kraus.IsNormal (A t))
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hSym : ∀ t, IsOnSiteSymmetric (A t) U)
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D) ω₁)
    (hρ₀ : ∀ g i, twistedTensor (A 0) U g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A 0 i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (hρ₁ : ∀ g i, twistedTensor (A 1) U g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A 1 i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ hD)) := by
  have : NeZero D := ⟨hD.ne'⟩
  have hX (g : G) : ∃ X : unitInterval → GL (Fin D) ℂ, Continuous X ∧
      ∀ t i, twistedTensor (A t) U g i = (X t).val * A t i * (X t)⁻¹.val := by
    have hB : Continuous fun t ↦ twistedTensor (A t) U g :=
      continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const (y := U g i j)).smul ((continuous_apply j).comp hA)
    choose Y hY using fun t ↦ gaugeEquiv_twistedTensor_of_isNormal (hN t) (hSym t) g
    obtain ⟨φ, V, -, hV, h⟩ := exists_continuous_gauge_path hA hB hN fun t ↦
      ⟨1, (Y t)⁻¹, fun i ↦ by simp only [Units.val_one, one_smul, inv_inv, hY t i]⟩
    refine ⟨fun t ↦ (V t)⁻¹, hV.inv, fun t i ↦ ?_⟩
    have hφ := (gauge_phase_unique_of_isNormal (hN t) (X := (Y t)⁻¹) (Y := V t) (c := φ t)
      fun i ↦ by rw [← h t i, inv_inv, hY t i]).1
    rw [h, hφ, one_smul, inv_inv]
  choose X hXc hXi using hX
  choose ω ρ hρ hCov using fun t ↦ exists_projectiveRepresentation_of_virtual_covariance (A t)
    (hN t) U (fun g ↦ X g t) fun g i ↦ hXi g t i
  have hpath := cohomologousTo_of_continuous_projectivePath hD ρ fun g ↦
    (Units.continuous_val.comp (hXc g⁻¹)).congr fun t ↦ by rw [hρ]; rfl
  exact (cohomologousTo_of_isNormal (A 1) (hN 1) U hD (hCov 1) hρ₁).trans
    (hpath.trans (cohomologousTo_of_isNormal (A 0) (hN 0) U hD hρ₀ (hCov 0)))

end MPSTensor
