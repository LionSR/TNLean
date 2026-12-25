/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.AnomalyObstruction
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Kraus.MixedMap.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
import QICLean.Spectral.Eigenvalue.EigenspaceMap
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TNLean.Algebra.TracePowers

/-!
# Mixed transfer spectrum and continuous simple fixed points

When an MPO tensor `T` fixes the periodic matrix product vectors of a tensor `A`, the
positive powers of the rectangular mixed transfer operator `Kraus.mixedMapLM (actTensor T A) A`
have the same traces as those of `Kraus.mapLM A`. Equality of all power traces from degree two
onward already forces identical nonzero characteristic-polynomial root multiplicities and equal
degree-one traces (`TNLean.Algebra.TracePowers`).

In particular, invariance at all ring lengths `N ≥ 2` automatically upgrades to all positive
lengths (`FixesMPV`), and any algebraically simple fixed eigenvalue one of `Kraus.mapLM A`
transfers directly to `Kraus.mixedMapLM (actTensor T A) A`. For any convergent sequence of
finite-dimensional operators whose limit has an algebraically simple eigenvalue one, an
explicit rank-completing perturbation `(1 - M) + |w₀⟩⟨φ₀|` is invertible near the limit,
forcing normalized fixed points to converge continuously to the limiting fixed point.

Source context: arXiv:2203.12563, Section 4, lines 1361--1390; arXiv:2502.20257, line 3970.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix BigOperators

namespace TNLean.MPS.MixedTransferSpectrum

/-- Fixing the periodic matrix product vectors at all ring lengths `N ≥ 2` automatically upgrades
to all positive lengths, including `N = 1`. -/
theorem fixesMPV_of_forall_ge_two {α : Type*} [Fintype α] {D₁ D : ℕ}
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D))
    (hge : ∀ N : ℕ, 2 ≤ N →
      MPOTensor.mpo T N *ᵥ (fun τ : Fin N → α ↦ MPTensor.mpv A τ) =
        fun σ ↦ MPTensor.mpv A σ) :
    MPOTensor.GroupFamily.FixesMPV T A := by
  intro N hN
  by_cases h2 : 2 ≤ N
  · exact hge N h2
  · have hN1 : N = 1 := by omega
    subst hN1
    ext σ
    rw [congrFun (MPOTensor.mpo_mulVec_mpv T A 1) σ]
    let a : α := σ 0
    have hconst : ∀ k : ℕ, 2 ≤ k →
        Matrix.trace ((MPOTensor.actTensor T A a) ^ k) = Matrix.trace ((A a) ^ k) := by
      intro k hk
      have hvec := congrFun (hge k hk) (fun _ : Fin k ↦ a)
      rw [congrFun (MPOTensor.mpo_mulVec_mpv T A k) (fun _ : Fin k ↦ a)] at hvec
      simpa only [MPTensor.mpv, MPTensor.coeff, List.ofFn_const,
        Kraus.evalWord_replicate] using hvec
    have htr := Matrix.trace_eq_of_forall_le_trace_pow_eq
      (MPOTensor.actTensor T A a) (A a) 2 hconst
    have hσ : σ = fun _ : Fin 1 ↦ a := funext fun i ↦ by fin_cases i; rfl
    rw [hσ]
    simpa only [MPTensor.mpv, MPTensor.coeff, List.ofFn_succ, List.ofFn_zero,
      Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] using htr

/-- When `T` fixes the periodic matrix product vectors of `A`, the rectangular mixed transfer
operator `Kraus.mixedMapLM (actTensor T A) A` and the ordinary transfer operator
`Kraus.mapLM A` have identical characteristic-polynomial multiplicities at every nonzero
eigenvalue. -/
theorem mixedMapLM_actTensor_charpoly_rootMultiplicity_eq
    {α : Type*} [Fintype α] {D₁ D : ℕ} [NeZero D₁] [NeZero D]
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D))
    (hfix : MPOTensor.GroupFamily.FixesMPV T A) {z : ℂ} (hz : z ≠ 0) :
    (Kraus.mixedMapLM (MPOTensor.actTensor T A) A).charpoly.rootMultiplicity z =
      (Kraus.mapLM A).charpoly.rootMultiplicity z := by
  classical
  let b₁ := Matrix.stdBasis ℂ (Fin (D₁ * D)) (Fin D)
  let b₂ := Matrix.stdBasis ℂ (Fin D) (Fin D)
  let M₁ := LinearMap.toMatrixAlgEquiv b₁ (Kraus.mixedMapLM (MPOTensor.actTensor T A) A)
  let M₂ := LinearMap.toMatrixAlgEquiv b₂ (Kraus.mapLM A)
  have hchar₁ : (Kraus.mixedMapLM (MPOTensor.actTensor T A) A).charpoly = M₁.charpoly :=
    (LinearMap.charpoly_toMatrix _ b₁).symm
  have hchar₂ : (Kraus.mapLM A).charpoly = M₂.charpoly :=
    (LinearMap.charpoly_toMatrix _ b₂).symm
  rw [hchar₁, hchar₂]
  refine Matrix.rootMultiplicity_charpoly_eq_of_forall_le_trace_pow_eq M₁ M₂ 2 (fun k hk ↦ ?_) hz
  have htr₁ : Matrix.trace (M₁ ^ k) =
      LinearMap.trace ℂ (Matrix (Fin (D₁ * D)) (Fin D) ℂ)
        ((Kraus.mixedMapLM (MPOTensor.actTensor T A) A) ^ k) := by
    rw [← map_pow (LinearMap.toMatrixAlgEquiv b₁), LinearMap.trace_eq_matrix_trace ℂ b₁]
    rfl
  have htr₂ : Matrix.trace (M₂ ^ k) =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) ((Kraus.mapLM A) ^ k) := by
    rw [← map_pow (LinearMap.toMatrixAlgEquiv b₂), LinearMap.trace_eq_matrix_trace ℂ b₂]
    rfl
  rw [htr₁, htr₂, MPSTensor.trace_mixedMapLM_rect_pow_eq_mpvOverlap]
  have htrA : LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) ((Kraus.mapLM A) ^ k) =
      MPTensor.mpvOverlap A A k := by
    simpa only [Kraus.mixedMapLM_self] using
      MPSTensor.trace_mixedMapLM_rect_pow_eq_mpvOverlap A A k
  rw [htrA]
  simp only [MPTensor.mpvOverlap]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← congrFun (MPOTensor.mpo_mulVec_mpv T A k) σ, congrFun (hfix k (by omega)) σ]

section SimpleFixedPointContinuity

/-- For a finite-dimensional endomorphism `M` with algebraically simple eigenvalue one, any
nonzero right fixed vector `w` pairs nonvanishingly with any nonzero left fixed functional `φ`. -/
theorem simpleEigenvalue_one_pairing_ne_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (M : V →ₗ[ℂ] V) (hSimple : M.charpoly.rootMultiplicity 1 = 1)
    {w : V} (hw : w ≠ 0) (hMw : M w = w)
    {φ : V →ₗ[ℂ] ℂ} (hφ : φ ≠ 0) (hφM : φ.comp M = φ) :
    φ w ≠ 0 := by
  let T : V →ₗ[ℂ] V := LinearMap.id - M
  have hker : LinearMap.ker T = Submodule.span ℂ {w} := by
    have hle : Submodule.span ℂ {w} ≤ LinearMap.ker T := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change w - M w = 0
      rw [hMw, sub_self]
    have hker_le : LinearMap.ker T ≤ Module.End.maxGenEigenspace M 1 := by
      intro x hx
      have hMx : M x = x := (sub_eq_zero.mp (show x - M x = 0 from hx)).symm
      exact Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hMx))
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      exact (LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple M w hw hMw hSimple).symm ▸
        hker_le hx
    · have hfin := Submodule.finrank_mono hker_le
      rw [LinearMap.finrank_maxGenEigenspace_eq, hSimple] at hfin
      have hge := Submodule.finrank_mono hle
      rw [finrank_span_singleton hw] at hge ⊢
      omega
  have hrange_le : LinearMap.range T ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change φ (x - M x) = 0
    rw [map_sub, show φ (M x) = φ x from DFunLike.congr_fun hφM x, sub_self]
  have hrange_eq : LinearMap.range T = LinearMap.ker φ := by
    apply Submodule.eq_of_le_of_finrank_eq hrange_le
    have hnullT := LinearMap.finrank_range_add_finrank_ker T
    have hnullφ := LinearMap.finrank_range_add_finrank_ker φ
    have hdimKerT : Module.finrank ℂ (LinearMap.ker T) = 1 := by
      rw [hker, finrank_span_singleton hw]
    have hrangeφ : Module.finrank ℂ (LinearMap.range φ) = 1 := by
      have hne : LinearMap.range φ ≠ ⊥ := by
        intro hbot
        apply hφ
        ext x
        have hx : φ x ∈ LinearMap.range φ := ⟨x, rfl⟩
        rw [hbot, Submodule.mem_bot] at hx
        exact hx
      have hpos : 0 < Module.finrank ℂ (LinearMap.range φ) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      have hle : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
        simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
      omega
    omega
  intro hzero
  have hw_mem : w ∈ LinearMap.range T := by
    rw [hrange_eq, LinearMap.mem_ker]
    exact hzero
  obtain ⟨u, hu⟩ := hw_mem
  have hu_gen : u ∈ Module.End.maxGenEigenspace M 1 := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    have hMu : M u - u = -w := by
      have hu' : u - M u = w := hu
      calc M u - u = -(u - M u) := by abel
        _ = -w := by rw [hu']
    simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      one_smul, hMu, map_neg, hMw, sub_self, neg_zero]
  rw [← LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple M w hw hMw hSimple] at hu_gen
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_gen
  have hTcu : T (c • w) = 0 := by
    change c • w - M (c • w) = 0
    rw [map_smul, hMw, sub_self]
  exact hw (hu.symm.trans hTcu)

/-- Along a convergent sequence of finite-dimensional operators whose limit has an algebraically
simple eigenvalue one with normalized dual pair `(w₀, φ₀)` (`φ₀ w₀ = 1`), any sequence of nonzero
fixed vectors `w n` eventually satisfies `φ₀ (w n) ≠ 0`, and its normalized multiples
`(φ₀ (w n))⁻¹ • w n` converge to `w₀`. -/
theorem tendsto_normalized_fixedPoint_of_simpleEigenvalue_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (M : ℕ → V →L[ℂ] V) (M₀ : V →L[ℂ] V) (hM : Tendsto M atTop (𝓝 M₀))
    (hSimple : (M₀ : V →ₗ[ℂ] V).charpoly.rootMultiplicity 1 = 1)
    {w₀ : V} (hM₀w₀ : M₀ w₀ = w₀)
    {φ₀ : V →L[ℂ] ℂ} (hφ₀M₀ : (φ₀ : V →ₗ[ℂ] ℂ).comp (M₀ : V →ₗ[ℂ] V) = (φ₀ : V →ₗ[ℂ] ℂ))
    (hpair : φ₀ w₀ = 1)
    (w : ℕ → V) (hw_ne : ∀ n, w n ≠ 0) (hw_fix : ∀ n, M n (w n) = w n) :
    (∀ᶠ n in atTop, φ₀ (w n) ≠ 0) ∧
      Tendsto (fun n ↦ (φ₀ (w n))⁻¹ • w n) atTop (𝓝 w₀) := by
  let P : V →L[ℂ] V := φ₀.smulRight w₀
  let S : (V →L[ℂ] V) → (V →L[ℂ] V) := fun L ↦ ContinuousLinearMap.id ℂ V - L + P
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpair
    exact zero_ne_one hpair
  have hS_cont : Continuous S := (continuous_const.sub continuous_id).add continuous_const
  have hS₀_inj : Function.Injective (S M₀) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x - M₀ x + φ₀ x • w₀ = 0 := hx
    have hφx : φ₀ x = 0 := by
      have h1 := congrArg φ₀ hx'
      rw [map_add, map_sub, map_smul, map_zero, hpair, smul_eq_mul, mul_one,
        show φ₀ (M₀ x) = φ₀ x from DFunLike.congr_fun hφ₀M₀ x, sub_self, zero_add] at h1
      exact h1
    rw [hφx, zero_smul, add_zero, sub_eq_zero] at hx'
    have hMx : (M₀ : V →ₗ[ℂ] V) x = x := hx'.symm
    have hx_mem : x ∈ Module.End.maxGenEigenspace (M₀ : V →ₗ[ℂ] V) 1 :=
      Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hMx))
    rw [← LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple
      (M₀ : V →ₗ[ℂ] V) w₀ hw₀_ne hM₀w₀ hSimple] at hx_mem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_mem
    rw [map_smul, hpair, smul_eq_mul, mul_one] at hφx
    rw [hφx, zero_smul]
  have hS₀_bij : Function.Bijective (S M₀ : V →ₗ[ℂ] V) :=
    ⟨hS₀_inj, LinearMap.injective_iff_surjective.mp hS₀_inj⟩
  let e₀ : V ≃L[ℂ] V := (LinearEquiv.ofBijective (S M₀ : V →ₗ[ℂ] V) hS₀_bij).toContinuousLinearEquiv
  let u₀ : (V →L[ℂ] V)ˣ :=
    ⟨e₀.toContinuousLinearMap, e₀.symm.toContinuousLinearMap,
      by ext x; exact e₀.apply_symm_apply x,
      by ext x; exact e₀.symm_apply_apply x⟩
  have hu₀_val : (u₀ : V →L[ℂ] V) = S M₀ := rfl
  have hS_tendsto : Tendsto (fun n ↦ S (M n)) atTop (𝓝 (S M₀)) :=
    hS_cont.continuousAt.tendsto.comp hM
  have hev_unit : ∀ᶠ n in atTop, IsUnit (S (M n)) :=
    (Units.isOpen.mem_nhds ⟨u₀, hu₀_val⟩) |> hS_tendsto.eventually
  have hS_apply_w : ∀ n, S (M n) (w n) = φ₀ (w n) • w₀ := fun n ↦ by
    change w n - M n (w n) + φ₀ (w n) • w₀ = φ₀ (w n) • w₀
    rw [hw_fix n, sub_self, zero_add]
  have hS₀_w₀ : S M₀ w₀ = w₀ := by
    change w₀ - M₀ w₀ + φ₀ w₀ • w₀ = w₀
    rw [hM₀w₀, sub_self, zero_add, hpair, one_smul]
  have hinv_tendsto : Tendsto (fun n ↦ Ring.inverse (S (M n))) atTop
      (𝓝 (Ring.inverse (S M₀))) := by
    have hc : ContinuousAt Ring.inverse (S M₀) := by
      rw [← hu₀_val]
      exact NormedRing.inverse_continuousAt u₀
    exact hc.tendsto.comp hS_tendsto
  have hev_ne : ∀ᶠ n in atTop, φ₀ (w n) ≠ 0 := by
    filter_upwards [hev_unit] with n hn hzero
    obtain ⟨u, hu⟩ := hn
    have hSw0 : (u : V →L[ℂ] V) (w n) = 0 := by
      rw [hu, hS_apply_w n, hzero, zero_smul]
    have hw0 : w n = 0 := by
      calc w n = ((u⁻¹ * u : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) (w n) := by simp
        _ = ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((u : V →L[ℂ] V) (w n)) := rfl
        _ = 0 := by rw [hSw0, map_zero]
    exact hw_ne n hw0
  refine ⟨hev_ne, ?_⟩
  have hinv_w₀ : Tendsto (fun n ↦ Ring.inverse (S (M n)) w₀) atTop
      (𝓝 (Ring.inverse (S M₀) w₀)) :=
    (ContinuousLinearMap.apply ℂ V w₀).continuous.continuousAt.tendsto.comp hinv_tendsto
  have hlim_eq : Ring.inverse (S M₀) w₀ = w₀ := by
    rw [← hu₀_val, Ring.inverse_unit]
    calc ((u₀⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) w₀
        = ((u₀⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((u₀ : V →L[ℂ] V) w₀) := by rw [hu₀_val, hS₀_w₀]
      _ = ((u₀⁻¹ * u₀ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) w₀ := rfl
      _ = w₀ := by simp
  rw [hlim_eq] at hinv_w₀
  refine hinv_w₀.congr' ?_
  filter_upwards [hev_unit, hev_ne] with n hn hφn
  obtain ⟨u, hu⟩ := hn
  rw [← hu, Ring.inverse_unit]
  have h1 : (u : V →L[ℂ] V) ((φ₀ (w n))⁻¹ • w n) = w₀ := by
    rw [map_smul, hu, hS_apply_w n, smul_smul, inv_mul_cancel₀ hφn, one_smul]
  calc ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) w₀
      = ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((u : V →L[ℂ] V) ((φ₀ (w n))⁻¹ • w n)) := by rw [h1]
    _ = ((u⁻¹ * u : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((φ₀ (w n))⁻¹ • w n) := rfl
    _ = (φ₀ (w n))⁻¹ • w n := by simp

end SimpleFixedPointContinuity

end TNLean.MPS.MixedTransferSpectrum
