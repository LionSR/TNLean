/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Isometry.ConjugationCovariantGauge
public import TNLean.MPS.MPU.Equivalence.Equivalence
public import TNLean.MPS.MPU.Index.RepresentativeIndex
public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
import TNLean.MPS.MPU.StandardForm.StandardFormCanonicalRepresentative
import TNLean.MPS.MPU.StandardForm.SuppliedFourSpinSourceComparison
import TNLean.MPS.MPU.Symmetry.Phases.SymmetryPathCriterion
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationGatePathDeterminant
import QICLean.Analysis.Topology.KroneckerLocalSection
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.MPU.Index.GeneralIndexContinuity
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesSupplied
import TNLean.MPS.MPU.StandardForm.SourceFactorChoiceGates
import TNLean.MPS.MPU.StandardForm.VirtualGaugePath
import TNLean.MPS.MPU.Symmetry.Phases.ContinuousStandardFormPath
import TNLean.MPS.MPU.Symmetry.Phases.StandardFormPathContinuity
import TNLean.MPS.MPU.Symmetry.Phases.TimeReversalSignInvariance

/-!
# Unblocked standard-form paths and symmetry classification on the pointwise-standard-form locus

Proves `ind = log₂(r/d)` for two-site standard forms, unblocked (`k₀ = 1`) `coruvSF` and
`lem:equivalent-symmetry` on pointwise-standard-form / pointwise-simple paths, and even-rank
conjugation classification (`prop:conjsym-strict-equiv`) with the `Id` vs brickwork `CZ` bound.

**Scope restriction (pointwise-standard-form locus):** every unblocked result assumes each path
point admits a two-site standard form (or is simple); none asserts the unrestricted source claims
of `lem:equivalent-symmetry` or `prop:conjsym-strict-equiv`. See
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open Filter Topology

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D D₁ D₂ ℓ r ℓ₂ r₂ : ℕ}
  {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
  {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
  {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
  {u u₁ : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
  {v v₁ : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
  {u₂ : Matrix (Fin ℓ₂ × Fin r₂) (α × α) ℂ}
  {v₂ : Matrix (α × α) (Fin r₂ × Fin ℓ₂) ℂ}

private theorem eq_of_logb_div_eq {d r₁ r₂ : ℕ} (hd : 0 < d) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (h : Real.logb 2 ((r₁ : ℝ) / d) = Real.logb 2 ((r₂ : ℝ) / d)) :
    r₁ = r₂ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr₁' : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁
  have hr₂' : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₂
  have hdiv : (r₁ : ℝ) / d = (r₂ : ℝ) / d :=
    Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) (div_pos hr₁' hd') (div_pos hr₂' hd') h
  exact_mod_cast (div_left_inj₀ hd'.ne').mp hdiv

private theorem card_eq_of_isUnitaryBetween (hu : u.IsUnitaryBetween) :
    ℓ * r = Fintype.card α * Fintype.card α := by
  have h1 := Matrix.IsIsometry.card_le u hu.1; have h2 := Matrix.IsCoisometry.card_le u hu.2
  simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2; omega

/-! ### Exact index of a two-site standard form -/

/-- Exact index `ind (standardFormTensorOfGates u v) = log₂(r/d)` of a gate-built standard form.
Source: arXiv:1703.09188, `def:index` (lines 681--688) and `StandardForm` (lines 603--622). -/
theorem IsMPU.index_standardFormTensorOfGates [Nonempty α] [NeZero ℓ] [NeZero r]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    letI : NeZero (Fintype.card α * r) := ⟨(Nat.mul_pos Fintype.card_pos (NeZero.pos r)).ne'⟩
    (isMPU_standardFormTensorOfGates u v hu hv).index =
      Real.logb 2 ((r : ℝ) / Fintype.card α) := by
  have : NeZero (Fintype.card α * r) := ⟨(Nat.mul_pos Fintype.card_pos (NeZero.pos r)).ne'⟩
  obtain ⟨_, W₀, ⟨hCFII⟩, ⟨S⟩, hmpo⟩ :=
    exists_isMPUCanonicalFormII_twoSiteStandardFormData u v hu hv
  have hidx := hCFII.index_eq_logb_rightRank_div (by omega)
    (blockOp_one_eq_reindexPhysical W₀ ▸ (S.isMPUSimple hCFII).reindexPhysical _)
  simp only [blockOp_one_eq_reindexPhysical, rightRank_reindexPhysical, pow_one] at hidx
  rw [(isMPU_standardFormTensorOfGates u v hu hv).index_eq_canonical_representative hCFII hmpo,
    hidx, S.sourceRanks_eq.1]
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1; simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, sq]; field_simp

private theorem index_eq_of_mpo_standardForm [Nonempty α] [NeZero D] (hW : IsMPU W)
    (hℓ : 0 < ℓ) (hr : 0 < r) (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (hEq : ∀ N, 0 < N → mpo W N = mpo (standardFormTensorOfGates u v) N) :
    hW.index = Real.logb 2 ((r : ℝ) / Fintype.card α) := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩; have : NeZero r := ⟨hr.ne'⟩
  have : NeZero (Fintype.card α * r) := ⟨(Nat.mul_pos Fintype.card_pos hr).ne'⟩
  exact (IsMPU.index_eq_of_mpo_eq _ (isMPU_standardFormTensorOfGates u v hu hv)
    fun N hN ↦ hEq N (by omega)).trans (IsMPU.index_standardFormTensorOfGates u v hu hv)

/-- Exact index of a tensor with supplied two-site standard-form data
(arXiv:1703.09188, `def:index`, lines 681--688). -/
theorem TwoSiteStandardFormData.index_eq_logb (S : TwoSiteStandardFormData W u v) :
    letI : Nonempty α := S.phys_nonempty; letI : NeZero D := ⟨S.bond_pos.ne'⟩
    (TwoSiteStandardFormData.isMPU W u v S).index = Real.logb 2 ((r : ℝ) / Fintype.card α) := by
  have : Nonempty α := S.phys_nonempty; have : NeZero D := ⟨S.bond_pos.ne'⟩
  have : NeZero ℓ := ⟨S.left_pos.ne'⟩; have : NeZero r := ⟨S.right_pos.ne'⟩
  exact index_eq_of_mpo_standardForm _ S.left_pos S.right_pos S.u_unitary S.v_unitary fun N hN ↦
    S.mpo_eq_of_same_gates (standardFormTensorOfGatesData _ _ S.u_unitary S.v_unitary) N hN

private theorem nonempty_twoSiteStandardFormData_of_mpo_eq {ℓ₀ r₀ : ℕ}
    {u₀ : Matrix (Fin ℓ₀ × Fin r₀) (α × α) ℂ}
    {v₀ : Matrix (α × α) (Fin r₀ × Fin ℓ₀) ℂ}
    (S₀ : TwoSiteStandardFormData W u₀ v₀) (hℓ : 0 < ℓ) (hr : 0 < r)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (hEq : ∀ N, 0 < N → mpo W N = mpo (standardFormTensorOfGates u v) N) :
    ℓ = ℓ₀ ∧ r = r₀ ∧ Nonempty (TwoSiteStandardFormData W u v) := by
  have : Nonempty α := S₀.phys_nonempty; have : NeZero D := ⟨S₀.bond_pos.ne'⟩
  have : NeZero ℓ := ⟨hℓ.ne'⟩; have : NeZero r := ⟨hr.ne'⟩
  have hrEq : r = r₀ := eq_of_logb_div_eq Fintype.card_pos hr S₀.right_pos <|
    (index_eq_of_mpo_standardForm (TwoSiteStandardFormData.isMPU W u₀ v₀ S₀)
      hℓ hr hu hv hEq).symm.trans S₀.index_eq_logb
  have hℓEq : ℓ = ℓ₀ := Nat.eq_of_mul_eq_mul_right S₀.right_pos <| by
    rw [← hrEq, card_eq_of_isUnitaryBetween hu, ← S₀.left_mul_right, hrEq]
  subst hrEq; subst hℓEq
  obtain ⟨x, y, hux, hvy⟩ := S₀.exists_gate_gauges_of_mpo_eq
    (standardFormTensorOfGatesData u v hu hv) fun N hN ↦ hEq N (by omega)
  exact ⟨rfl, rfl, ⟨hux ▸ hvy ▸ S₀.ofGateGauges x y⟩⟩

/-! ### Unblocked `coruvSF` on pointwise-standard-form and pointwise-simple paths -/

/-- `W` admits a two-site standard form if its positive-length MPOs agree with
`standardFormTensorOfGates u v` for unitary `u, v` (arXiv:1703.09188, `SF`, 603--622). -/
def HasTwoSiteStandardForm (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)) : Prop :=
  ∃ (ℓ r : ℕ) (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ), 0 < ℓ ∧ 0 < r ∧ u.IsUnitaryBetween ∧
      v.IsUnitaryBetween ∧ ∀ N, 0 < N → mpo W N = mpo (standardFormTensorOfGates u v) N

/-- Every tensor admitting a two-site standard form is an MPU (arXiv:1703.09188, 603--622). -/
theorem HasTwoSiteStandardForm.isMPU (hW : HasTwoSiteStandardForm W) : IsMPU W := by
  obtain ⟨ℓ, r, u, v, hℓ, hr, hu, hv, hmpo⟩ := hW
  have : Nonempty α := Fintype.card_pos_iff.mp <|
    Nat.pos_of_mul_pos_right (card_eq_of_isUnitaryBetween hu ▸ Nat.mul_pos hℓ hr)
  have : NeZero ℓ := ⟨hℓ.ne'⟩; have : NeZero r := ⟨hr.ne'⟩
  exact fun N hN ↦ by rw [hmpo N (by omega)]; exact isMPU_standardFormTensorOfGates u v hu hv N hN

/-- `HasTwoSiteStandardForm` depends only on positive-length MPOs (arXiv:1703.09188, 603--622). -/
theorem HasTwoSiteStandardForm.of_mpo_eq {D' : ℕ}
    {W' : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D')}
    (hEq : ∀ N, 0 < N → mpo W' N = mpo W N) (hW : HasTwoSiteStandardForm W) :
    HasTwoSiteStandardForm W' :=
  let ⟨ℓ, r, u, v, hℓ, hr, hu, hv, hmpo⟩ := hW
  ⟨ℓ, r, u, v, hℓ, hr, hu, hv, fun N hN ↦ (hEq N hN).trans (hmpo N hN)⟩

/-- Supplied two-site standard-form data witnesses `HasTwoSiteStandardForm` (arXiv:1703.09188). -/
theorem TwoSiteStandardFormData.hasTwoSiteStandardForm (S : TwoSiteStandardFormData W u v) :
    HasTwoSiteStandardForm W := by
  have : Nonempty α := S.phys_nonempty
  have : NeZero ℓ := ⟨S.left_pos.ne'⟩; have : NeZero r := ⟨S.right_pos.ne'⟩
  exact ⟨ℓ, r, u, v, S.left_pos, S.right_pos, S.u_unitary, S.v_unitary, fun N hN ↦
    S.mpo_eq_of_same_gates (standardFormTensorOfGatesData u v S.u_unitary S.v_unitary) N hN⟩

/-- Blocking a simple MPU by 2 lies in `HasTwoSiteStandardForm` (arXiv:1703.09188, 603--622). -/
theorem IsMPUSimple.hasTwoSiteStandardForm_blockOp_two [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U) :
    HasTwoSiteStandardForm (U.blockOp 2) := by
  have : NeZero D := hU.isMPU.neZero_bond
  obtain ⟨_, _, _, _, _, _, hsame, ⟨S⟩⟩ := hU.exists_reduced_twoSiteStandardFormData
  exact S.hasTwoSiteStandardForm.of_mpo_eq fun N hN ↦
    (mpo_blockOp_eq_of_mpo_eq hsame 2 (by norm_num) N hN).symm

/-- Unblocked `coruvSF` on pointwise-standard-form paths (arXiv:1703.09188, 867--950, `k₀=1`). -/
theorem IsMPU.exists_continuous_standardForm_of_pointwise_standardForm_path [Nonempty α]
    {U : unitInterval → MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    (hU : Continuous U) (hSF : ∀ p, HasTwoSiteStandardForm (U p)) :
    ∃ (ℓ r : ℕ) (u : unitInterval → Matrix (Fin ℓ × Fin r) (α × α) ℂ)
      (v : unitInterval → Matrix (α × α) (Fin r × Fin ℓ) ℂ), 0 < ℓ ∧ 0 < r ∧
      (∀ [NeZero D], (hSF 0).isMPU.index = Real.logb 2 ((r : ℝ) / Fintype.card α)) ∧
      ℓ * r = Fintype.card α * Fintype.card α ∧ Continuous u ∧ Continuous v ∧
      (∀ p, (u p).IsUnitaryBetween) ∧ (∀ p, (v p).IsUnitaryBetween) ∧
      ∀ p, ∀ N, 0 < N → mpo (U p) N = mpo (standardFormTensorOfGates (u p) (v p)) N := by
  have hMPU p : IsMPU (U p) := (hSF p).isMPU
  have : NeZero D := (hMPU 0).neZero_bond
  obtain ⟨ℓ, r, u₀, v₀, hℓpos, hrpos, hu₀, hv₀, hmpo₀⟩ := hSF 0
  have : NeZero ℓ := ⟨hℓpos.ne'⟩; have : NeZero r := ⟨hrpos.ne'⟩
  have hℓr := card_eq_of_isUnitaryBetween hu₀
  have hind₀ := index_eq_of_mpo_standardForm (hMPU 0) hℓpos hrpos hu₀ hv₀ hmpo₀
  have hfixed p : ∃ (up : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
      (vp : Matrix (α × α) (Fin r × Fin ℓ) ℂ),
      up.IsUnitaryBetween ∧ vp.IsUnitaryBetween ∧
        ∀ N, 0 < N → mpo (U p) N = mpo (standardFormTensorOfGates up vp) N := by
    obtain ⟨ℓ', r', up, vp, hℓ'p, hr'p, hup, hvp, hmpop⟩ := hSF p
    have hr := eq_of_logb_div_eq Fintype.card_pos hr'p hrpos <|
      (index_eq_of_mpo_standardForm (hMPU p) hℓ'p hr'p hup hvp hmpop).symm.trans <|
        (IsMPU.index_const_of_continuous hU hMPU p 0).trans hind₀
    subst hr
    have hℓ := Nat.eq_of_mul_eq_mul_right hrpos
      ((card_eq_of_isUnitaryBetween hup).trans hℓr.symm)
    subst hℓ; exact ⟨up, vp, hup, hvp, hmpop⟩
  choose u v hu hv hmpo using hfixed
  let Mℓ := Matrix (Fin ℓ) (Fin ℓ) ℂ; let Mr := Matrix (Fin r) (Fin r) ℂ
  let e : α × α ≃ Fin ℓ × Fin r :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hℓr])
  let sq := Matrix.reindex (m := Fin ℓ × Fin r) (n := α × α) (α := ℂ) (Equiv.refl _) e
  have hsq_mul (A : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ) B :
      sq (A * B) = A * sq B := by ext i j; simp [sq, Matrix.mul_apply]
  have hreidx (N : ℕ) : Continuous fun q ↦ Matrix.reindex (twoSitePairConfigEquiv α N).symm
      (twoSitePairConfigEquiv α N).symm (mpo (U q) N) :=
    ((continuous_mpo N).comp hU).matrix_reindex _ _
  have hcirc (N : ℕ) [NeZero N] : Continuous fun q ↦
      twoSiteShiftedLayer (N := N) (v q) * twoSiteUnshiftedLayer (N := N) (u q) := by
    convert hreidx N using 1; funext q
    rw [hmpo q N (NeZero.pos N), mpo_standardFormTensorOfGates _ _ (hu q) (hv q)]
  obtain ⟨w, hw, hwu⟩ := Matrix.exists_continuous_lift_of_continuous_mod_localUnitary
    (fun p ↦ sq (u p))
    (fun p ↦ (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp ((hu p).reindex _ _ _))
    (fun p ε hε ↦ by
      have hW : sq ⁻¹' Metric.ball 0 ε ∈
          𝓝 (0 : Matrix (Fin ℓ × Fin r) (α × α) ℂ) :=
        (continuous_id.matrix_reindex _ _).continuousAt.preimage_mem_nhds
          (by simpa [sq] using Metric.ball_mem_nhds (0 : Matrix _ _ ℂ) hε)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp <|
        eventually_exists_gate_gauge_sub_mem u v hu hv p
          (hcirc 2).continuousAt (hcirc 3).continuousAt hW
      refine ⟨δ, hδ, fun q hq ↦ ?_⟩; obtain ⟨x, y, hxy⟩ := hball hq
      have hsub : sq (u q - ((x : Mℓ) ⊗ₖ (y : Mr)) * u p) =
          sq (u q) - ((x : Mℓ) ⊗ₖ (y : Mr)) * sq (u p) := by rw [← hsq_mul]; ext; simp [sq]
      exact ⟨x, y, by simpa [hsub] using mem_ball_zero_iff.mp (Set.mem_preimage.mp hxy)⟩)
  choose x y hxy using hwu
  let uh p := Matrix.reindex (Equiv.refl _) e.symm (w p)
  have huh p : uh p = ((x p : Mℓ) ⊗ₖ (y p : Mr)) * u p := by
    change Matrix.reindex (Equiv.refl _) e.symm (w p) = _; rw [hxy p, ← hsq_mul]; ext; simp [sq]
  let vh p := v p * (star (y p : Mr) ⊗ₖ star (x p : Mℓ))
  have huh_u p : (uh p).IsUnitaryBetween := huh p ▸
    ((Matrix.isUnitaryBetween_coe_unitaryGroup (x p)).kronecker _ _
      (Matrix.isUnitaryBetween_coe_unitaryGroup (y p))).mul _ _ (hu p)
  have hvh_u p : (vh p).IsUnitaryBetween := (hv p).mul _ _
    ((Matrix.isUnitaryBetween_star_coe_unitaryGroup (y p)).kronecker _ _
      (Matrix.isUnitaryBetween_star_coe_unitaryGroup (x p)))
  have hmpoh p N (hN : 0 < N) :
      mpo (U p) N = mpo (standardFormTensorOfGates (uh p) (vh p)) N := by
    have : NeZero N := ⟨hN.ne'⟩; rw [hmpo p N hN, huh p]
    exact mpo_standardFormTensorOfGates_eq_of_gate_gauges (u p) (v p) (hu p) (hv p) (x p) (y p) N
  have hshift (N : ℕ) [NeZero N] : Continuous fun q ↦ twoSiteShiftedLayer (N := N) (vh q) := by
    have hunsh : Continuous fun q ↦ twoSiteUnshiftedLayer (N := N) (uh q) :=
      continuous_matrix fun h j ↦ continuous_finsetProd _ fun i _ ↦
        (continuous_apply_apply (h i) (j i)).comp (hw.matrix_reindex _ _)
    convert (hreidx N).matrix_mul hunsh.matrix_conjTranspose using 1; funext q
    rw [hmpoh q N (NeZero.pos N), mpo_standardFormTensorOfGates _ _ (huh_u q) (hvh_u q) N,
      Matrix.mul_assoc, (twoSiteUnshiftedLayer_isUnitaryBetween (uh q) (huh_u q)).2,
      Matrix.mul_one]
  exact ⟨ℓ, r, uh, vh, hℓpos, hrpos, fun {_} ↦ hind₀, hℓr, hw.matrix_reindex _ _,
    continuous_iff_continuousAt.mpr fun p ↦ continuousAt_of_twoSiteShiftedLayer (fun h0 ↦ by
      have h1 := congrFun (congrFun (hvh_u p).1 (0, 0)) (0, 0); simp [h0] at h1)
      (hshift 2).continuousAt (hshift 3).continuousAt, huh_u, hvh_u, hmpoh⟩

/-- Unblocked `coruvSF` on pointwise-simple paths (arXiv:1703.09188, 867--950, `k₀ = 1`). -/
theorem IsMPU.exists_continuous_standardForm_of_pointwise_simple_path [Nonempty α]
    {U : unitInterval → MPTensor (α × α) (Fin D)}
    (hU : Continuous U) (hSimple : ∀ p, IsMPUSimple (U p)) :
    ∃ (ℓ r : ℕ) (u : unitInterval → Matrix (Fin ℓ × Fin r) (α × α) ℂ)
      (v : unitInterval → Matrix (α × α) (Fin r × Fin ℓ) ℂ), 0 < ℓ ∧ 0 < r ∧
      (∀ [NeZero D], (hSimple 0).isMPU.index = Real.logb 2 ((r : ℝ) / Fintype.card α)) ∧
      ℓ * r = Fintype.card α * Fintype.card α ∧ Continuous u ∧ Continuous v ∧
      (∀ p, (u p).IsUnitaryBetween) ∧ (∀ p, (v p).IsUnitaryBetween) ∧
      ∀ p, ∃ (D' : ℕ) (V : MPTensor (α × α) (Fin D')),
        (∀ N, 0 < N → mpo V N = mpo (U p) N) ∧
          Nonempty (TwoSiteStandardFormData (V.blockOp 2) (u p) (v p)) := by
  obtain ⟨ℓ, r, u, v, hℓ, hr, hind, hℓr, hu, hv, hu', hv', hmpo⟩ :=
    IsMPU.exists_continuous_standardForm_of_pointwise_standardForm_path
      ((MPTensor.continuous_blockOp 2).comp hU)
      (fun p ↦ (hSimple p).hasTwoSiteStandardForm_blockOp_two)
  refine ⟨ℓ, r, u, v, hℓ, hr, fun {_} ↦
    ((hSimple 0).isMPU.index_blockOp 2 (by norm_num)).symm.trans hind,
    hℓr, hu, hv, hu', hv', fun p ↦ ?_⟩
  have : NeZero D := (hSimple p).isMPU.neZero_bond
  obtain ⟨E, _, V, _, _, _, hsame, ⟨SV⟩⟩ :=
    (hSimple p).exists_reduced_twoSiteStandardFormData
  exact ⟨E, V, hsame, (nonempty_twoSiteStandardFormData_of_mpo_eq SV hℓ hr (hu' p) (hv' p)
    fun N hN ↦ (mpo_blockOp_eq_of_mpo_eq hsame 2 (by norm_num) N hN).trans (hmpo p N hN)).2.2⟩

/-! ### Unblocked symmetry path criterion on the pointwise-standard-form locus -/

/-- Continuous unitary gate paths of ranks `(ℓ, r)` joining standard forms of `W₁, W₂` through
`S`-invariant MPUs (arXiv:1703.09188, `lem:equivalent-symmetry`, lines 1369--1379). -/
abbrev HasSymmetricGatePath (S : FiniteChainOperatorSymmetry (Fin 2 → α))
    (W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁))
    (W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)) (ℓ r : ℕ) : Prop :=
  ∃ (u : unitInterval → Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : unitInterval → Matrix (α × α) (Fin r × Fin ℓ) ℂ),
    Continuous u ∧ Continuous v ∧ (∀ p, (u p).IsUnitaryBetween) ∧
    (∀ p, (v p).IsUnitaryBetween) ∧ Nonempty (TwoSiteStandardFormData W₁ (u 0) (v 0)) ∧
    Nonempty (TwoSiteStandardFormData W₂ (u 1) (v 1)) ∧
    ∀ p, IsInvariantUnderSymmetry S (standardFormTensorOfGates (u p) (v p))

/-- Strict equivalence under `S` restricted to paths in the pointwise-standard-form locus
(arXiv:1703.09188, `def:strictly-equivalent-symmetry`, lines 1345--1379). -/
def StrictlyEquivalentUnderSymmetryPointwiseStandardForm
    (S : FiniteChainOperatorSymmetry (Fin 2 → α))
    (W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁))
    (W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)) : Prop :=
  MPTensor.IsMPUCanonicalForm W₁ ∧ MPTensor.IsMPUCanonicalForm W₂ ∧
    ∃ (D' : ℕ) (ha : D₁ ≤ D') (hb : D₂ ≤ D'),
      JoinedIn {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D') |
        HasTwoSiteStandardForm W ∧ IsInvariantUnderSymmetry S W}
        (padBond W₁ D' ha) (padBond W₂ D' hb)

/-- Pointwise-standard-form strict equivalence implies unrestricted strict equivalence
(arXiv:1703.09188, lines 1345--1352). -/
theorem StrictlyEquivalentUnderSymmetryPointwiseStandardForm.toStrictlyEquivalentUnderSymmetry
    {S : FiniteChainOperatorSymmetry (Fin 2 → α)}
    (h : StrictlyEquivalentUnderSymmetryPointwiseStandardForm S W₁ W₂) :
    StrictlyEquivalentUnderSymmetry S W₁ W₂ (Equiv.refl _) :=
  let ⟨h1, h2, D', ha, hb, hJ⟩ := h
  ⟨h1, h2, D', ha, hb, hJ.mono fun _ hW ↦ ⟨hW.1.isMPU, hW.2⟩⟩

/-- Unblocked forward `lem:equivalent-symmetry` on pointwise-standard-form paths
(arXiv:1703.09188, lines 1369--1379). -/
theorem exists_gate_path_of_pointwiseStandardForm_path
    {S : FiniteChainOperatorSymmetry (Fin 2 → α)} (hpos : ∀ N ∈ S.applicable, 0 < N)
    (S₁ : TwoSiteStandardFormData W₁ u₁ v₁) (S₂ : TwoSiteStandardFormData W₂ u₂ v₂)
    {E : ℕ} {γ : unitInterval → MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin E)}
    (hγ : Continuous γ) (hSF : ∀ p, HasTwoSiteStandardForm (γ p))
    (hinvγ : ∀ p, IsInvariantUnderSymmetry S (γ p))
    (hγ₀ : ∀ N, 0 < N → mpo (γ 0) N = mpo W₁ N)
    (hγ₁ : ∀ N, 0 < N → mpo (γ 1) N = mpo W₂ N) :
    HasSymmetricGatePath S W₁ W₂ ℓ r := by
  have : Nonempty α := S₁.phys_nonempty
  obtain ⟨ℓ', r', u, v, hℓ', hr', -, -, hu, hv, hu', hv', hmpo⟩ :=
    IsMPU.exists_continuous_standardForm_of_pointwise_standardForm_path hγ hSF
  obtain ⟨rfl, rfl, hT₁⟩ := nonempty_twoSiteStandardFormData_of_mpo_eq S₁ hℓ' hr'
    (hu' 0) (hv' 0) fun N hN ↦ (hγ₀ N hN).symm.trans (hmpo 0 N hN)
  obtain ⟨-, -, hT₂⟩ := nonempty_twoSiteStandardFormData_of_mpo_eq S₂ hℓ' hr'
    (hu' 1) (hv' 1) fun N hN ↦ (hγ₁ N hN).symm.trans (hmpo 1 N hN)
  exact ⟨u, v, hu, hv, hu', hv', hT₁, hT₂, fun p ↦
    (isMPU_and_isInvariant_of_mpo_eq hpos (fun N hN ↦ (hmpo p N hN).symm)
      (hSF p).isMPU (hinvγ p)).2⟩

/-- Unblocked `lem:equivalent-symmetry` on the pointwise-standard-form locus (arXiv:1703.09188,
lines 1369--1379). -/
theorem strictlyEquivalentUnderSymmetry_pointwiseStandardForm_iff_exists_gate_path
    {S : FiniteChainOperatorSymmetry (Fin 2 → α)} (hpos : ∀ N ∈ S.applicable, 0 < N)
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ u₁ v₁)
    (S₂ : TwoSiteStandardFormData W₂ u₂ v₂) :
    StrictlyEquivalentUnderSymmetryPointwiseStandardForm S W₁ W₂ ↔
      HasSymmetricGatePath S W₁ W₂ ℓ r := by
  constructor
  · rintro ⟨-, -, _, _, _, hJ⟩
    exact exists_gate_path_of_pointwiseStandardForm_path hpos S₁ S₂ hJ.somePath.continuous
      (fun p ↦ (hJ.somePath_mem p).1) (fun p ↦ (hJ.somePath_mem p).2)
      (fun N hN ↦ by have : NeZero N := ⟨hN.ne'⟩; rw [hJ.somePath.source, mpo_padBond])
      (fun N hN ↦ by have : NeZero N := ⟨hN.ne'⟩; rw [hJ.somePath.target, mpo_padBond])
  · rintro ⟨u, v, hu, hv, hu', hv', ⟨T₁⟩, ⟨T₂⟩, hinv⟩
    have : Nonempty α := S₁.phys_nonempty
    have : NeZero ℓ := ⟨S₁.left_pos.ne'⟩; have : NeZero r := ⟨S₁.right_pos.ne'⟩
    let G p := standardFormTensorOfGates (u p) (v p)
    let SG p := standardFormTensorOfGatesData (u p) (v p) (hu' p) (hv' p)
    set D' := D₁ + Fintype.card α * r + D₂
    let SSet : Set (MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D')) :=
      {X | HasTwoSiteStandardForm X ∧ IsInvariantUnderSymmetry S X}
    have hmem {D₀} (hD : D₀ ≤ D') {X : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₀)}
        (p : unitInterval) (hX : ∀ N, 0 < N → mpo X N = mpo (G p) N) :
        padBond X D' hD ∈ SSet :=
      have hEq : ∀ N, 0 < N → mpo (padBond X D' hD) N = mpo (G p) N := fun N hN ↦ by
        have : NeZero N := ⟨hN.ne'⟩; rw [mpo_padBond, hX N hN]
      ⟨(SG p).hasTwoSiteStandardForm.of_mpo_eq hEq, (isMPU_and_isInvariant_of_mpo_eq hpos hEq
        (isMPU_standardFormTensorOfGates _ _ (hu' p) (hv' p)) (hinv p)).2⟩
    have hleg {D₀} (hD : D₀ ≤ D')
        {W a b : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₀)} (p : unitInterval)
        (hJ : JoinedIn (SameMPOSet W) a b) (hW : ∀ N, 0 < N → mpo W N = mpo (G p) N) :
        JoinedIn SSet (padBond a D' hD) (padBond b D' hD) :=
      let ⟨η, hη⟩ := hJ
      ⟨η.map (continuous_padBond D' hD),
        fun t ↦ hmem hD p fun N hN ↦ (hη t N hN).trans (hW N hN)⟩
    have hA := hleg (by omega) 0 (T₁.joinedIn_sameMPOSet_padBond (SG 0)) fun N hN ↦ by
      have : NeZero N := ⟨hN.ne'⟩; rw [mpo_padBond, T₁.mpo_eq_of_same_gates (SG 0) N hN]
    have hC := hleg (by omega) 1 ((SG 1).joinedIn_sameMPOSet_padBond T₂) fun N hN ↦ by
      have : NeZero N := ⟨hN.ne'⟩; rw [mpo_padBond]
    simp only [padBond_padBond] at hA hC
    exact ⟨hcf₁, hcf₂, D', by omega, by omega, hA.trans <| JoinedIn.trans ⟨⟨⟨fun p ↦
      padBond (G p) D' (by omega), (continuous_padBond D' (by omega)).comp
        (continuous_standardFormTensorOfGates hu hv)⟩, rfl, rfl⟩,
      fun p ↦ hmem _ p fun _ _ ↦ rfl⟩ hC⟩

/-! ### Even-rank conjugation classification on the pointwise-standard-form locus -/

/-- Case I (orthogonal) conjugation normal form (arXiv:1703.09188, `corconj`, 1105--1112). -/
abbrev IsOrthogonalNormalForm (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) : Prop :=
  u.map (starRingEnd ℂ) = u ∧ v.map (starRingEnd ℂ) = v

/-- Case II (symplectic) conjugation normal form (arXiv:1703.09188, `corconj`, 1113--1120). -/
abbrev IsSymplecticNormalForm (hℓ : Even ℓ) (hr : Even r)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) : Prop :=
  u.map (starRingEnd ℂ) = (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) * u ∧
    v.map (starRingEnd ℂ) = v * (Matrix.sourceSkewForm hr ⊗ₖ Matrix.sourceSkewForm hℓ)

section Conjugation
variable {u₂ : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
  {v₂ : Matrix (α × α) (Fin r × Fin ℓ) ℂ}

/-- **Complete even-rank conjugation classification on the pointwise-standard-form locus.**
Source: arXiv:1703.09188, Theorem `prop:conjsym-strict-equiv` (lines 1480--1546). -/
theorem exists_conjugation_pointwiseStandardForm_path_iff_same_case_and_det_eq_of_even
    (hℓ : Even ℓ) (hr : Even r)
    (S₁ : TwoSiteStandardFormData W₁ u₁ v₁) (S₂ : TwoSiteStandardFormData W₂ u₂ v₂)
    (hnf₁ : IsOrthogonalNormalForm u₁ v₁ ∨ IsSymplecticNormalForm hℓ hr u₁ v₁)
    (hnf₂ : IsOrthogonalNormalForm u₂ v₂ ∨ IsSymplecticNormalForm hℓ hr u₂ v₂)
    (e : Fin ℓ × Fin r ≃ α × α) :
    (∃ (E : ℕ) (γ : unitInterval → MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin E)),
      Continuous γ ∧ (∀ p, HasTwoSiteStandardForm (γ p)) ∧
      (∀ p, IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → α)) (γ p)) ∧
      (∀ N, 0 < N → mpo (γ 0) N = mpo W₁ N) ∧
      (∀ N, 0 < N → mpo (γ 1) N = mpo W₂ N)) ↔
      (((IsOrthogonalNormalForm u₁ v₁ ∧ IsOrthogonalNormalForm u₂ v₂) ∨
        (IsSymplecticNormalForm hℓ hr u₁ v₁ ∧ IsSymplecticNormalForm hℓ hr u₂ v₂)) ∧
        (u₁.submatrix id e).det = (u₂.submatrix id e).det ∧
        (v₁.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det =
          (v₂.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det) := by
  have : Nonempty α := S₁.phys_nonempty
  have : NeZero ℓ := ⟨S₁.left_pos.ne'⟩; have : NeZero r := ⟨S₁.right_pos.ne'⟩
  refine Iff.trans ⟨fun ⟨_, γ, hγ, hSF, hinv, hγ₀, hγ₁⟩ ↦
      exists_gate_path_of_pointwiseStandardForm_path (fun _ hN ↦ hN)
        S₁ S₂ hγ hSF hinv hγ₀ hγ₁,
    fun ⟨u, v, hu, hv, hu', hv', ⟨T₁⟩, ⟨T₂⟩, hinv⟩ ↦
      ⟨Fintype.card α * r, fun p ↦ standardFormTensorOfGates (u p) (v p),
        continuous_standardFormTensorOfGates hu hv,
        fun p ↦ (standardFormTensorOfGatesData _ _ (hu' p) (hv' p)).hasTwoSiteStandardForm, hinv,
        fun N hN ↦ (standardFormTensorOfGatesData _ _ (hu' 0) (hv' 0)).mpo_eq_of_same_gates
          T₁ N hN,
        fun N hN ↦ (standardFormTensorOfGatesData _ _ (hu' 1) (hv' 1)).mpo_eq_of_same_gates
          T₂ N hN⟩⟩
    ((exists_unblocked_conjugation_gate_path_iff_same_case_and_det_eq_of_even
      hℓ hr S₁ S₂ hnf₁ hnf₂ e).trans ?_)
  refine ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨hc.imp (fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
      (fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩), h1, h2⟩,
    fun ⟨hc, h1, h2⟩ ↦ ⟨hc.imp (fun h ↦ ⟨h.1.1, h.1.2, h.2⟩)
      (fun h ↦ ⟨h.1.1, h.1.2, h.2⟩), h1, h2⟩⟩

/-- Pointwise-standard-form obstruction from distinct gate determinants
(arXiv:1703.09188, 1480--1546). -/
theorem not_exists_conjugation_pointwiseStandardForm_path_of_ne_det
    (hℓ : Even ℓ) (hr : Even r)
    (S₁ : TwoSiteStandardFormData W₁ u₁ v₁) (S₂ : TwoSiteStandardFormData W₂ u₂ v₂)
    (hnf₁ : IsOrthogonalNormalForm u₁ v₁ ∨ IsSymplecticNormalForm hℓ hr u₁ v₁)
    (hnf₂ : IsOrthogonalNormalForm u₂ v₂ ∨ IsSymplecticNormalForm hℓ hr u₂ v₂)
    (e : Fin ℓ × Fin r ≃ α × α)
    (hne : (u₁.submatrix id e).det ≠ (u₂.submatrix id e).det ∨
      (v₁.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det ≠
        (v₂.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det)
    {E : ℕ} {γ : unitInterval → MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin E)}
    (hγ : Continuous γ)
    (hinv : ∀ p, IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → α)) (γ p))
    (hγ₀ : ∀ N, 0 < N → mpo (γ 0) N = mpo W₁ N)
    (hγ₁ : ∀ N, 0 < N → mpo (γ 1) N = mpo W₂ N) :
    ∃ p : unitInterval, (0 : ℝ) < p ∧ (p : ℝ) < 1 ∧ ¬ HasTwoSiteStandardForm (γ p) := by
  by_contra hall; push Not at hall
  have hSF p : HasTwoSiteStandardForm (γ p) := by
    rcases eq_or_ne p 0 with rfl | hp0; · exact S₁.hasTwoSiteStandardForm.of_mpo_eq hγ₀
    rcases eq_or_ne p 1 with rfl | hp1; · exact S₂.hasTwoSiteStandardForm.of_mpo_eq hγ₁
    exact hall p (lt_of_le_of_ne p.property.1 fun h ↦ hp0 (Subtype.ext h.symm))
      (lt_of_le_of_ne p.property.2 fun h ↦ hp1 (Subtype.ext h))
  obtain ⟨-, hdu, hdv⟩ :=
    (exists_conjugation_pointwiseStandardForm_path_iff_same_case_and_det_eq_of_even
      hℓ hr S₁ S₂ hnf₁ hnf₂ e).mp ⟨E, γ, hγ, hSF, hinv, hγ₀, hγ₁⟩
  exact hne.elim (· hdu) (· hdv)
end Conjugation

/-- Controlled-$Z$ gate `diag(1, 1, 1, -1)` (`mpu_symmetry_path_criterion_blocking.tex`). -/
def czGate : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p ↦ if p = (1, 1) then (-1 : ℂ) else 1

/-- The controlled-$Z$ gate is unitary, real, and of determinant `-1`. -/
theorem czGate_props :
    czGate.IsUnitaryBetween ∧ czGate.map (starRingEnd ℂ) = czGate ∧ czGate.det = -1 := by
  refine ⟨(Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr <|
      Matrix.mem_unitaryGroup_iff'.mpr <| by
        rw [Matrix.star_eq_conjTranspose, czGate, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr; funext p; split_ifs with h <;> simp [h],
    by ext p q; simp only [Matrix.map_apply, czGate, Matrix.diagonal_apply]; split_ifs <;> simp,
    by rw [czGate, Matrix.det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two,
         Fin.prod_univ_two]
       norm_num⟩

/-- **Lower bound for `Id` vs brickwork `CZ`:** every continuous conjugation-invariant path
joining `Id` and brickwork `CZ` leaves `HasTwoSiteStandardForm` at some `p ∈ (0, 1)`.
Source context: `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem not_exists_conjugation_pointwiseStandardForm_path_id_cz
    {E : ℕ} {γ : unitInterval → MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin E)}
    (hγ : Continuous γ)
    (hinv : ∀ p, IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2)) (γ p))
    (hγ₀ : ∀ N, 0 < N → mpo (γ 0) N = 1)
    (hγ₁ : ∀ N, 0 < N → mpo (γ 1) N = mpo (standardFormTensorOfGates czGate czGate) N) :
    ∃ p : unitInterval, (0 : ℝ) < p ∧ (p : ℝ) < 1 ∧ ¬ HasTwoSiteStandardForm (γ p) := by
  let idG : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
  have hid_u : idG.IsUnitaryBetween := (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr
    (one_mem _)
  have hcz_u : czGate.IsUnitaryBetween := czGate_props.1
  have hmpo_id N (hN : 0 < N) : mpo (standardFormTensorOfGates idG idG) N = 1 := by
    have : NeZero N := ⟨hN.ne'⟩
    have hcirc := mpo_standardFormTensorOfGates idG idG hid_u hid_u N
    have hu1 : twoSiteUnshiftedLayer (N := N) idG = 1 := by
      ext x y; simp [twoSiteUnshiftedLayer, idG, Matrix.one_apply, Finset.prod_boole, funext_iff]
    have hv1 : twoSiteShiftedLayer (N := N) idG = 1 := by
      ext x y; simp only [twoSiteShiftedLayer, idG, Matrix.one_apply, Finset.prod_boole,
        Finset.mem_univ, true_implies, Prod.mk.injEq]
      congr 1; exact propext ⟨fun h ↦ funext fun k ↦ Prod.ext
        (by simpa using (h (k - 1)).2) (h k).1, fun h ↦ h ▸ fun _ ↦ ⟨rfl, rfl⟩⟩
    rw [hu1, hv1, Matrix.mul_one] at hcirc
    simpa [Matrix.reindex_apply] using congrArg
      (Matrix.reindex (twoSitePairConfigEquiv (Fin 2) N) (twoSitePairConfigEquiv (Fin 2) N)) hcirc
  have hid_r : idG.map (starRingEnd ℂ) = idG := Matrix.map_one _ (map_zero _) (map_one _)
  have hcz_r : czGate.map (starRingEnd ℂ) = czGate := by
    ext p q; simp only [Matrix.map_apply, czGate, Matrix.diagonal_apply]; split_ifs <;> simp
  exact not_exists_conjugation_pointwiseStandardForm_path_of_ne_det ⟨1, rfl⟩ ⟨1, rfl⟩
    (standardFormTensorOfGatesData idG idG hid_u hid_u)
    (standardFormTensorOfGatesData czGate czGate hcz_u hcz_u)
    (Or.inl ⟨hid_r, hid_r⟩) (Or.inl ⟨hcz_r, hcz_r⟩) (Equiv.refl _) (Or.inl <| by
      change idG.det ≠ czGate.det
      rw [czGate, Matrix.det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two,
        Fin.prod_univ_two]; norm_num [idG])
    hγ hinv (fun N hN ↦ (hγ₀ N hN).trans (hmpo_id N hN).symm) hγ₁

end MPOTensor
