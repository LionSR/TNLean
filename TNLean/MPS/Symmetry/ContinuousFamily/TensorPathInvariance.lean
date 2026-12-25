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
import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
import TNLean.MPS.Symmetry.Projective.ProjectivePathInvariance
import TNLean.MPS.Tensor.Physical.BlockedPolar

/-!
# The virtual class along a continuous path of injective tensors

Let `A_t` be a continuous path of one-site injective tensors of fixed bond dimension, all symmetric
under the same on-site action. The class in `H²(G, ℂˣ)` of the virtual action at `t = 1` equals the
class at `t = 0`. No spectral gap is assumed, and the action need not be unitary.

The virtual action of `g` at `t` determines conjugation by a matrix `X_t(g)`, and this conjugation
depends continuously on `t`, since the coefficients of a matrix in the letters of `A_t` do. A
continuous path of conjugations has a continuous path of matrices. So the virtual representations
can be chosen continuous in `t`, for each group element separately, and
`MPSTensor.cohomologousTo_of_continuous_projectivePath` applies.

**Scope restriction (fixed bond dimension and exact tensor symmetry):** This is the first case of
the separation argument of arXiv:1010.3732, Section II.F.2, lines 1000–1063. The statement for
gapped Hamiltonians, with no tensors along the path, is `MPSTensor.cohomologousTo_of_gappedPath`;
see `docs/paper-gaps/spc11_spt_interpolation_upper_range.tex`.
-/

public section

open MPTensor
open scoped Matrix ScalarCohomology ComplexOrder

/-- **A continuous path of conjugations is conjugation by a continuous path of matrices.**
If `α_t(M) = Y_t M Y_t⁻¹` depends continuously on `t ∈ [0,1]` for each `M`, there are invertible
matrices `X_t`, continuous in `t`, with `α_t(M) X_t = X_t M`. -/
theorem Matrix.exists_continuous_conjugator_path {D : ℕ} (hD : 0 < D)
    (α : unitInterval → Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ)
    (hα : ∀ M, Continuous fun t ↦ α t M)
    (h : ∀ t, ∃ Y : GL (Fin D) ℂ, ∀ M, α t M = Y * M * (Y⁻¹ : GL (Fin D) ℂ)) :
    ∃ X : unitInterval → Matrix (Fin D) (Fin D) ℂ, Continuous X ∧ (∀ t, (X t).det ≠ 0) ∧
      ∀ t M, α t M * X t = X t * M := by
  choose Y hY using h
  let o : Fin D := ⟨0, hD⟩
  -- transport of an intertwiner at a nearby parameter to one at `t`
  let F (t : unitInterval) (W : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
    ∑ k, α t (Matrix.single k o 1) * W * Matrix.single o k 1
  have hF (t : unitInterval) (W : Matrix (Fin D) (Fin D) ℂ) :
      F t W = ((((Y t)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * W) o o •
        (Y t : Matrix (Fin D) (Fin D) ℂ) := by
    have hk (k : Fin D) : α t (Matrix.single k o 1) * W * Matrix.single o k 1 =
        (Y t : Matrix (Fin D) (Fin D) ℂ) * Matrix.single k k
          (1 * (((((Y t)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * W) o o) * 1) := by
      rw [hY, ← Matrix.single_mul_mul_single]
      simp only [Matrix.mul_assoc]
    ext i j
    simp only [F, hk, ← Matrix.mul_sum, one_mul, mul_one]
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and, mul_comm]
  let q (p : unitInterval × unitInterval) : ℂ :=
    (α p.1 (Matrix.single o o 1) * α p.2 (Matrix.single o o 1)).trace
  have hq : Continuous q :=
    (((hα _).comp continuous_fst).matrix_mul ((hα _).comp continuous_snd)).matrix_trace
  have hqY (s t : unitInterval) : q (s, t) =
      ((((Y s)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * Y t) o o *
        ((((Y t)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * Y s) o o := by
    have hE (N M : Matrix (Fin D) (Fin D) ℂ) :
        (Matrix.single o o 1 * N * Matrix.single o o 1 * M).trace = N o o * M o o := by
      rw [Matrix.single_mul_mul_single, Matrix.trace_single_mul]
      simp
    rw [← hE]
    simp only [q, hY, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (Y s : Matrix (Fin D) (Fin D) ℂ)]
    simp only [Matrix.mul_assoc]
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hq) 1 one_pos
  have hne {s t : unitInterval} (hst : dist s t < δ) :
      ((((Y s)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * Y t) o o ≠ 0 := by
    intro h0
    have h1 : dist (q (s, t)) (q (s, s)) < 1 :=
      hclose (by simpa [Prod.dist_eq, dist_comm] using hst)
    rw [hqY, hqY, h0] at h1
    simp at h1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let c (k : ℕ) (t : unitInterval) : unitInterval :=
    min t ⟨min 1 (k / (n + 1)), by positivity, min_le_left _ _⟩
  have hc (k : ℕ) : Continuous (c k) := continuous_id.min continuous_const
  have hstep (k : ℕ) (t : unitInterval) : dist (c (k + 1) t) (c k t) < δ := by
    refine lt_of_le_of_lt ?_ hn
    rw [Subtype.dist_eq, Real.dist_eq]
    have h0 (x : ℝ) : |x - x| ≤ 1 / ((n : ℝ) + 1) := by
      rw [sub_self, abs_zero]
      positivity
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h0 _) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h0 _) ?_)
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
  have key (k : ℕ) : ∃ P : unitInterval → Matrix (Fin D) (Fin D) ℂ, Continuous P ∧
      ∀ t, ∃ a : ℂ, a ≠ 0 ∧ P t = a • (Y (c k t) : Matrix (Fin D) (Fin D) ℂ) := by
    induction k with
    | zero =>
      refine ⟨fun _ ↦ Y 0, continuous_const, fun t ↦ ⟨1, one_ne_zero, ?_⟩⟩
      have : c 0 t = 0 := le_antisymm ((min_le_right _ _).trans (by simp)) bot_le
      rw [this, one_smul]
    | succ k ih =>
      obtain ⟨P, hP, hPY⟩ := ih
      refine ⟨fun t ↦ F (c (k + 1) t) (P t), ?_, fun t ↦ ?_⟩
      · exact continuous_finsetSum _ fun i _ ↦
          (((hα _).comp (hc _)).matrix_mul hP).matrix_mul continuous_const
      · obtain ⟨a, ha, hPt⟩ := hPY t
        refine ⟨_, mul_ne_zero ha (hne (hstep k t)), ?_⟩
        change F _ (P t) = _
        rw [hF, hPt, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨P, hP, hPY⟩ := key (n + 1)
  have hlast (t : unitInterval) : c (n + 1) t = t := by
    refine min_eq_left (Subtype.coe_le_coe.mp ?_)
    simpa [div_self (Nat.cast_add_one_ne_zero (R := ℝ) n)] using unitInterval.le_one t
  refine ⟨P, hP, fun t ↦ ?_, fun t M ↦ ?_⟩ <;> obtain ⟨a, ha, hPt⟩ := hPY t <;>
    rw [hPt, hlast]
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) (Y t).det_ne_zero
  · rw [hY, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (_ * M), Units.inv_mul,
      Matrix.mul_one]

namespace MPSTensor

variable {d D : ℕ}

/-- **The class is constant along a continuous path of injective tensors.** Let `A_t`, `t ∈ [0,1]`,
be a continuous path of one-site injective tensors of fixed positive bond dimension with exact
on-site symmetry under one action `U`. Virtual representations of the symmetry on `A_0` and on
`A_1` have the same class in `H²(G, ℂˣ)`. Source: arXiv:1010.3732, Section II.F.2,
lines 1000–1063. -/
theorem cohomologousTo_of_continuous_isOnSiteSymmetric_tensorPath
    {G : Type} [Group G] (hD : 0 < D)
    (A : unitInterval → MPSTensor d D) (hA : Continuous A)
    (hInj : ∀ t, Kraus.IsInjective (A t))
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
  -- the coefficients of a matrix in the letters of `A t`
  let P (t : unitInterval) := physicalMatrix (A t)
  let C (t : unitInterval) := ((P t)ᴴ * P t)⁻¹ * (P t)ᴴ
  have hP : Continuous P := continuous_pi fun i ↦ continuous_pi fun p ↦
    ((continuous_apply i).comp hA).matrix_elem p.1 p.2
  have hdet (t : unitInterval) : ((P t)ᴴ * P t).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self (P t)
      (injective_physicalMatrix_mulVec_of_isInjective (hInj t))).isUnit).ne_zero
  have hC : Continuous C := by
    have hG : Continuous fun t ↦ (P t)ᴴ * P t := hP.matrix_conjTranspose.matrix_mul hP
    refine Continuous.matrix_mul ?_ hP.matrix_conjTranspose
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hG.matrix_det.inv₀ hdet).smul hG.matrix_adjugate
  have hrec (t : unitInterval) (M : Matrix (Fin D) (Fin D) ℂ) :
      ∑ i, (∑ p, M p.1 p.2 * C t p i) • A t i = M := by
    have hCP : C t * P t = 1 := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet t).isUnit]
    ext a b
    have h := fun q ↦ congrFun (congrFun hCP q) (a, b)
    simp only [Matrix.mul_apply] at h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    refine (Finset.sum_congr rfl fun q _ ↦ congrArg _ (h q)).trans ?_
    simp [Matrix.one_apply]
  have hX (g : G) : ∃ X : unitInterval → Matrix (Fin D) (Fin D) ℂ, Continuous X ∧
      (∀ t, (X t).det ≠ 0) ∧ ∀ t i, twistedTensor (A t) U g i * X t = X t * A t i := by
    have hB : Continuous fun t ↦ twistedTensor (A t) U g :=
      continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const (y := U g i j)).smul ((continuous_apply j).comp hA)
    choose Y hY using fun t ↦ gaugeEquiv_twistedTensor_of_injective (A t) (hInj t) U (hSym t) g
    have hα (t : unitInterval) (M : Matrix (Fin D) (Fin D) ℂ) :
        ∑ i, (∑ p, M p.1 p.2 * C t p i) • twistedTensor (A t) U g i =
          Y t * M * ((Y t)⁻¹ : GL (Fin D) ℂ) := by
      conv_rhs => rw [← hrec t M]
      simp only [hY, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    obtain ⟨X, hXc, hXd, hXi⟩ := Matrix.exists_continuous_conjugator_path hD
      (fun t M ↦ ∑ i, (∑ p, M p.1 p.2 * C t p i) • twistedTensor (A t) U g i)
      (fun M ↦ continuous_finsetSum _ fun i _ ↦ (continuous_finsetSum _ fun p _ ↦
        continuous_const.mul (hC.matrix_elem p i)).smul ((continuous_apply i).comp hB))
      (fun t ↦ ⟨Y t, hα t⟩)
    refine ⟨X, hXc, hXd, fun t i ↦ ?_⟩
    rw [← hXi t (A t i), hα, ← hY t i]
  choose X hXc hXd hXi using hX
  choose ω ρ hρ hCov using fun t ↦ exists_projectiveRepresentation_of_virtual_covariance (A t)
    (hInj t) U (fun g ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (X g t) (hXd g t)) fun g i ↦
      (Units.eq_mul_inv_iff_mul_eq _).mpr (hXi g t i)
  have hpath := cohomologousTo_of_continuous_projectivePath hD ρ fun g ↦ by
    simpa only [hρ, Matrix.GeneralLinearGroup.val_mkOfDetNeZero] using hXc g⁻¹
  exact (cohomologousTo_of_isInjective (A 1) (hInj 1) U hD (hCov 1) hρ₁).trans
    (hpath.trans (cohomologousTo_of_isInjective (A 0) (hInj 0) U hD hρ₀ (hCov 0)))

end MPSTensor
