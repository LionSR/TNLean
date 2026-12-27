/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.OpenGap
import QICLean.ManyBody.Hamiltonian.Martingale.AbstractCriterion
import QICLean.Analysis.Projection.Geometry
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.WeightedPositiveKernel

/-!
# A uniform gap for the filtered coarse checks

The unfiltered checks may be disjoint even when the light cones of their
filtered versions intersect. Such a pair starts with angle zero. Adjacent
checks on one column instead use the open triple with its endpoint terms.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires.Parent

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype ι]

/-- Sum of the orthogonal excitation projectors. -/
def hamiltonian (U : ι → Submodule ℂ E) : E →ₗ[ℂ] E :=
  ∑ i, (U i)ᗮ.starProjection.toLinearMap

theorem positive (U : ι → Submodule ℂ E) : (hamiltonian U).IsPositive :=
  LinearMap.isPositive_sum _ fun i _ ↦ (U i)ᗮ.isSymmetricProjection_starProjection.isPositive

theorem kernel (U : ι → Submodule ℂ E) : LinearMap.ker (hamiltonian U) = ⨅ i, U i := by
  simp only [hamiltonian, WeightedPositiveKernel.ker_sum_eq_iInf
    (P := fun i ↦ (U i)ᗮ.starProjection.toLinearMap)
    (fun i ↦ (U i)ᗮ.isSymmetricProjection_starProjection.isPositive),
    Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]

/-- The gap above the common kernel, in quadratic form. -/
def Gap (U : ι → Submodule ℂ E) (γ : ℝ) : Prop :=
  ∀ v ∈ (⨅ i, U i)ᗮ, γ * ‖v‖ ^ 2 ≤ ∑ i, ‖(U i)ᗮ.starProjection v‖ ^ 2

theorem gap_iff (U : ι → Submodule ℂ E) (γ : ℝ) :
    Gap U γ ↔ ∀ z : ℂ, Module.End.HasEigenvalue (hamiltonian U) z → z = 0 ∨ (γ : ℂ) ≤ z := by
  rw [(positive U).forall_hasEigenvalue_iff_re_inner, kernel]
  have he (v : E) : (⟪v, hamiltonian U v⟫_ℂ).re = ∑ i, ‖(U i)ᗮ.starProjection v‖ ^ 2 := by
    rw [hamiltonian, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    change (⟪v, (U i)ᗮ.starProjection v⟫_ℂ).re = _
    rw [← (U i)ᗮ.inner_starProjection_left_eq_right,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← (U i)ᗮ.inner_starProjection_left_eq_right,
      (U i)ᗮ.starProjection_eq_self_iff.mpr ((U i)ᗮ.starProjection_apply_mem _)]
    rfl
  simp only [Gap, he]

variable {m t : ℕ} {g : ℝ} {U V : Submodule ℂ E}

/-- A common bounded patch of the circuit transports both kernels. Only
gates in the joint light cone are needed. -/
def Pair (U V : Submodule ℂ E) (m t : ℕ) (g : ℝ) : Prop :=
  ∃ (X Y : Submodule ℂ E) (T : E →L[ℂ] E),
    U = image T X ∧ V = image T Y ∧ ‖T - 1‖ ≤ 1 / (24 * m) ∧
    (Commute X.starProjection Y.starProjection ∨
      Nonempty (Triple X Y g t) ∨ Nonempty (Triple Y X g t))

omit [FiniteDimensional ℂ E] in
private theorem swap_bound {θ : ℝ} (h : Submodule.IsFriedrichsBound V U θ) :
    Submodule.IsFriedrichsBound U V θ := by
  intro x hx hx' y hy hy'
  rw [inf_comm] at hx' hy'
  have he := h y hy hy' x hx hx'
  rwa [norm_inner_symm, mul_right_comm] at he

theorem Pair.bound (h : Pair U V m t g) (hm : 0 < m) (hg : 0 < g)
    (ht : (√(1 + g / ((2 : ℝ) + 1) ^ 2))⁻¹ ^ t ≤ 1 / (16 * m)) :
    Submodule.IsFriedrichsBound U V (1 / (2 * m)) := by
  obtain ⟨X, Y, T, rfl, rfl, hT, hpair⟩ := h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (1 : ℝ) / (24 * m) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hm']
  rw [show (1 : ℝ) / (2 * m) = 4 * (1 / (16 * m)) + 6 * (1 / (24 * m)) by
    field_simp; ring]
  rcases hpair with hc | p | p
  · exact (angle_of_commute hc (by positivity)).filtered (by positivity) hT hd
  · exact ((Classical.choice p).angle hg.le ht).filtered (by positivity) hT hd
  · exact swap_bound (((Classical.choice p).angle hg.le ht).filtered (by positivity) hT hd)

variable [DecidableEq ι]

/-- A half-gap on the coarse filtered parent. For overlapping dressed
checks the only spectral input is the indicated open-triple gap. -/
theorem coarse_gap (U : ι → Submodule ℂ E) (hm : 0 < m) (hg : 0 < g)
    (ht : (√(1 + g / ((2 : ℝ) + 1) ^ 2))⁻¹ ^ t ≤ 1 / (16 * m))
    (near : ι → ι → Prop) [DecidableRel near] (hs : ∀ i j, near i j ↔ near j i)
    (hd : ∀ i, ((univ.erase i).filter (near i)).card ≤ m)
    (hfar : ∀ i j, i ≠ j → ¬ near i j →
      Commute (U i)ᗮ.starProjection.toLinearMap (U j)ᗮ.starProjection.toLinearMap)
    (hnear : ∀ i j, i ≠ j → near i j → Pair (U i) (U j) m t g) :
    Gap U (1 / 2) := by
  let P := fun i ↦ (U i)ᗮ.starProjection.toLinearMap
  have hp (i) : (P i).IsSymmetricProjection := (U i)ᗮ.isSymmetricProjection_starProjection
  apply (gap_iff _ _).mpr
  apply FrustrationFree.forall_hasEigenvalue_of_martingale_of_finiteDimensional
    (by norm_num) (positive U)
  refine ProjectionGeometry.quadraticForm_sum_projections_of_finite_overlap_anticommutator
    (by norm_num) P hp near hm hd ?_ ?_ ?_
  · intro j
    convert hd j using 2
    exact filter_congr fun i _ ↦ hs i j
  · intro i j hj hf v
    have hc : Commute (P i) (P j) := hfar i j (ne_of_mem_erase hj).symm hf
    exact add_nonneg
      ((hp i).re_inner_apply_apply_nonneg_of_commute (hp j) (LinearMap.congr_fun hc.eq) v)
      ((hp j).re_inner_apply_apply_nonneg_of_commute (hp i) (LinearMap.congr_fun hc.symm.eq) v)
  · intro i j hj hn v
    have ha := (hnear i j (ne_of_mem_erase hj).symm hn).bound hm hg ht
    rw [show -(1 - (1 / 2 : ℝ)) * (m : ℝ)⁻¹ = -(1 / (2 * m)) by ring]
    exact Submodule.re_inner_anticommutator_starProjection_orthogonal_ge_neg_of_friedrichs_bound
      _ _ (by positivity) ha v

end TNLean.MPS.AreaLaw.FilteredWires.Parent

end
