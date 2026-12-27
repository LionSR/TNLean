/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.StripGap
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The positive Hamiltonian of a cover by oblique strips

For each correction T use the positive term (1 - T)†(1 - T).
The common fixed space is precisely the kernel. A commuting cover with
separated center filters yields a uniform lower bound on every nonzero
eigenvalue, including when the interaction itself is not commuting.
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace TNLean.PEPS.ObliqueStrip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {K : ℝ} {n : ℕ} {ι : Type*} [Fintype ι]

/-- Positive term associated to one correction. -/
def penalty (T : E →L[ℂ] E) : E →ₗ[ℂ] E :=
  let D := LinearMap.id - T.toLinearMap
  (LinearMap.adjoint D).comp D

/-- Strip parent before choosing a basis. -/
def parent (S : ObliqueStrip E K n) : E →ₗ[ℂ] E :=
  penalty S.seam + ∑ j ∈ range (n + 1), penalty (S.row j)

theorem parent_positive (S : ObliqueStrip E K n) : S.parent.IsPositive :=
  (LinearMap.isPositive_adjoint_comp_self _).add
    (LinearMap.isPositive_sum _ fun _ _ ↦ LinearMap.isPositive_adjoint_comp_self _)

private lemma re_inner_penalty (T : E →L[ℂ] E) (x : E) :
    (⟪x, penalty T x⟫_ℂ).re = ‖x - T x‖ ^ 2 := by
  unfold penalty
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (x - T x)

theorem re_inner_parent (S : ObliqueStrip E K n) (x : E) :
    (⟪x, S.parent x⟫_ℂ).re = S.energy x := by
  simp only [parent, energy, LinearMap.add_apply, LinearMap.sum_apply, inner_add_right,
    inner_sum, Complex.add_re, Complex.re_sum, re_inner_penalty]

private lemma penalty_eq_zero_of_fixed {T : E →L[ℂ] E} {x : E} (hx : T x = x) :
    penalty T x = 0 := by
  let D : E →ₗ[ℂ] E := LinearMap.id - T.toLinearMap
  have he : D x = 0 := sub_eq_zero.mpr hx.symm
  change (LinearMap.adjoint D) (D x) = 0
  rw [he, map_zero]

theorem parent_eq_zero_of_mem {S : ObliqueStrip E K n} {x : E} (hx : x ∈ S.ground) :
    S.parent x = 0 := by
  have hseam : S.seam x = x := sub_eq_zero.mp hx.2
  rw [parent, LinearMap.add_apply, penalty_eq_zero_of_fixed hseam, zero_add, LinearMap.sum_apply]
  exact sum_eq_zero fun j hj ↦
    penalty_eq_zero_of_fixed (hx.1 j (Nat.le_of_lt_succ (mem_range.mp hj)))

variable {d : Type*} [Fintype d] [DecidableEq d] (S : ι → ObliqueStrip (EuclideanSpace ℂ d) K n)

/-- Sum of the positive strip interactions in the computational basis. -/
def hamiltonian : Matrix d d ℂ :=
  Matrix.toEuclideanLin.symm (∑ i, (S i).parent)

theorem hamiltonian_posSemidef : (hamiltonian S).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, hamiltonian, LinearEquiv.apply_symm_apply]
  exact LinearMap.isPositive_sum _ fun i _ ↦ (S i).parent_positive

theorem re_inner_hamiltonian (x : EuclideanSpace ℂ d) :
    (⟪x, Matrix.toEuclideanLin (hamiltonian S) x⟫_ℂ).re = ∑ i, (S i).energy x := by
  rw [hamiltonian, LinearEquiv.apply_symm_apply, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  exact sum_congr rfl fun i _ ↦ (S i).re_inner_parent x

theorem ground_le_ker :
    (univ.inf fun i ↦ (S i).ground) ≤ LinearMap.ker (Matrix.toEuclideanLin (hamiltonian S)) := by
  intro x hx
  rw [LinearMap.mem_ker, hamiltonian, LinearEquiv.apply_symm_apply, LinearMap.sum_apply]
  exact sum_eq_zero fun i hi ↦ parent_eq_zero_of_mem
    ((inf_le (f := fun i ↦ (S i).ground) hi) hx)

variable {S}
  {U : ι → Submodule ℂ (EuclideanSpace ℂ d)}
  {F : ι → EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d}

/-- **Uniform gap for the actual sum of local defect terms.**
The lower bound is independent of the number of strips, their length and
the dimension of the ground space. -/
theorem hasGapAboveKernel {l : ℕ} (h : IsStripCover S U F)
    (hl : 2 * (1 + K) ^ 2 < (l : ℝ) + 1) :
    HasGapAboveKernel (hamiltonian S) (stripLoss K l)⁻¹ := by
  simpa only [mul_one] using hasGapAboveKernel_of_stripCover (hamiltonian_posSemidef S) h hl
    zero_lt_one (ground_le_ker S) (fun x ↦ by rw [re_inner_hamiltonian, one_mul])

/-- The gap estimate also gives the reverse ground-space inclusion. -/
theorem ker_eq_ground (h : IsStripCover S U F) :
    LinearMap.ker (Matrix.toEuclideanLin (hamiltonian S)) = univ.inf fun i ↦ (S i).ground := by
  refine le_antisymm ?_ (ground_le_ker S)
  intro x hx
  obtain ⟨l, hl⟩ := exists_nat_gt (2 * (1 + K) ^ 2)
  have he := h.projection_loss_le (l := l) (by linarith) x
  rw [← re_inner_hamiltonian, LinearMap.mem_ker.mp hx, inner_zero_right,
    Complex.zero_re, mul_zero] at he
  exact Submodule.starProjection_eq_self_iff.mp
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))))).symm

end TNLean.PEPS.ObliqueStrip
