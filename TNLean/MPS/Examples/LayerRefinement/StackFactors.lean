/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Marked
import TNLean.MPS.FundamentalTheorem.Refinement.GridFactors
import TNLean.MPS.FundamentalTheorem.Refinement.SplitGauge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-step dynamics of the independent layers

At fixed bond any pair of completely positive factors acts on complementary
sets of layers, up to one change of basis. For unital factors the change
of basis is unitary. Commutation then reduces to a symmetry of the stack.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/
@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι]

local notation "Cfg" => (ι → Fin 4)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat
local notation "code" => layerEquiv ι 4

open LayerCut

variable [DecidableEq ι] {t : ι → ℝ}

private theorem active_sum (ht : ∀ i, t i ∈ Set.Ioo 0 1) (A : Finset ι) :
    IsUnit (∑ a, activeTensor t A a) ∧ IsUnit (∑ b, activeTensor t Aᶜ b) := by
  obtain ⟨P, Q, z, _, he⟩ := bitTensor_grid ht
  have hs : (∑ a, activeTensor t A a) * (∑ b, activeTensor t Aᶜ b) = (P : Mat) * (Q : Mat) := by
    rw [← sum_gridTensor (P : Mat) (Q : Mat) z, ← he, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (registers A) _ _ fun c ↦ bitTensor_split t A c).symm
  have hu := hs.symm ▸ (P.isUnit.mul Q.isUnit)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hu
  rwa [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det (∑ b, activeTensor t Aᶜ b)]

/-- **All ordered CP factors.** The first factor acts on a set of layers
after the change of basis \(U\). The second acts on the remaining layers
before the inverse change of basis. -/
theorem stack_factors_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {F G : End} (hF : IsCPMap F) (hG : IsCPMap G) :
    F * G = Kraus.mapLM (stack t) ↔
      ∃ (A : Finset ι) (U : Matˣ),
        (∀ X, F X = onLayers t A ((U : Mat) * X * (U : Mat)ᴴ)) ∧
        (∀ X, (U : Mat) * G X * (U : Mat)ᴴ = onLayers t Aᶜ X) := by
  constructor
  · intro hfg
    obtain ⟨m, K, hK⟩ := hF
    obtain ⟨n, H, hH⟩ := hG
    have hk : F = Kraus.mapLM K := LinearMap.ext hK
    have hh : G = Kraus.mapLM H := LinearMap.ext hH
    subst F G
    obtain ⟨P, Q, z, hz, he⟩ := bitTensor_grid ht
    have h : Kraus.mapLM K * Kraus.mapLM H =
        Kraus.mapLM (gridTensor (P : Mat) (Q : Mat) z) := by
      rw [hfg, ← he, ← Kraus.mapLM_equiv (layerEquiv ι 2).symm]
      rfl
    obtain ⟨A, W, hW, hs, hw⟩ := exists_split_encoding P Q hz K H h
    rw [← he] at hw
    obtain ⟨hl, hr⟩ := active_sum ht A
    obtain ⟨U, hL, hR⟩ := hs.exists_gauge hW (P := K) (Q := H) _ _ hl hr
      (fun a b ↦ (hw a b).trans (sum_congr rfl fun c _ ↦
        congrArg (W (a, b) c • ·) (bitTensor_split t A c)))
    refine ⟨A, U, fun X ↦ ?_, fun X ↦ ?_⟩
    · rw [hL, ← mapLM_activeTensor]
      simp only [Kraus.transferMap_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · rw [hR, ← mapLM_activeTensor]
      simp only [Kraus.transferMap_apply, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun b _ ↦ ?_
      simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left, Matrix.conjTranspose_mul,
        ← Matrix.conjTranspose_mul (U : Mat) (↑U⁻¹ : Mat), Units.mul_inv, Matrix.conjTranspose_one,
        Matrix.mul_one]
  · rintro ⟨A, U, hf, hg⟩
    rw [← onLayers_compl t A]
    exact LinearMap.ext fun X ↦ (hf (G X)).trans (congrArg (onLayers t A) (hg X))

omit [DecidableEq ι] in
/-- Every trace-preserving factorization is automatically bistochastic.
In particular no intermediate change of basis can break unitality. -/
theorem unital_factors (ht : ∀ i, t i ∈ Set.Ioo 0 1) {F G : End}
    (hF : IsChannel F) (hG : IsCPMap G) (hfg : F * G = Kraus.mapLM (stack t)) :
    F 1 = 1 ∧ G 1 = 1 := by
  classical
  obtain ⟨A, U, hf, hg⟩ := (stack_factors_iff ht hF.cp hG).mp hfg
  have hu : (U : Mat)ᴴ * (U : Mat) = 1 := by
    refine Matrix.ext_iff_trace_mul_right.mpr fun X ↦ ?_
    have he := hF.tp X
    rw [hf, (isChannel_onLayers ht A).tp, Matrix.trace_mul_cycle] at he
    rw [Matrix.one_mul, ← he]
  have hu' := mul_eq_one_comm.mp hu
  refine ⟨by rw [hf, Matrix.mul_one, hu', onLayers_one ht], ?_⟩
  have he := hg 1
  rw [onLayers_one ht] at he
  exact U.isUnit.mul_right_inj.mp (by
    rw [Matrix.mul_one]
    exact ((Matrix.isUnit_conjTranspose _).mpr U.isUnit).mul_left_inj.mp (he.trans hu'.symm))

/-- For commuting unital factors, the intermediate unitary implements
a symmetry of the whole transfer map. -/
theorem commuting_factors (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {F G : End} (hF : IsCPMap F) (hG : IsCPMap G) (hG₁ : G 1 = 1)
    (hfg : F * G = Kraus.mapLM (stack t)) (hgf : G * F = Kraus.mapLM (stack t)) :
    ∃ (A : Finset ι) (U : Mat), U * Uᴴ = 1 ∧
      (∀ X, F X = onLayers t A (U * X * Uᴴ)) ∧
      (∀ X, U * G X * Uᴴ = onLayers t Aᶜ X) ∧
      ∀ X, U * Kraus.mapLM (stack t) X * Uᴴ = Kraus.mapLM (stack t) (U * X * Uᴴ) := by
  obtain ⟨A, U, hf, hg⟩ := (stack_factors_iff ht hF hG).mp hfg
  refine ⟨A, U, ?_, hf, hg, fun X ↦ ?_⟩
  · simpa only [hG₁, Matrix.mul_one, onLayers_one ht] using hg 1
  · have hc := onLayers_compl t Aᶜ
    rw [compl_compl] at hc
    calc
      _ = (U : Mat) * G (F X) * (U : Mat)ᴴ := by rw [← hgf]; rfl
      _ = _ := by rw [hg, hf, ← hc]; rfl

end MPSTensor.ReflectionShift
