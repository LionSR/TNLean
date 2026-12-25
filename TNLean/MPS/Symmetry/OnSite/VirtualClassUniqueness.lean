/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
import TNLean.MPS.Operator.ReductionComposition
import TNLean.MPS.Tensor.Reduction.ReductionUniqueness
import TNLean.MPS.Tensor.Reduction.ReductionResidual
import TNLean.MPS.Transfer.ReductionExistence
import TNLean.MPS.Transfer.Correlation.EntanglementSpectrum

/-!
# The virtual cohomology class of a normal tensor from any covariant tensor of the same state

A tensor `C`, not necessarily normal, and a normal tensor `B` generate the same periodic states, and
an on-site symmetry acts on the bonds of both by projective representations. The two factor systems
are cohomologous.

## Main statement

* `MPSTensor.H2π_eq_of_sameMPV₂Pos`: equality of the two classes in `H²(G, ℂˣ)`.
-/

public section

open scoped Matrix ScalarCohomology
open ScalarCohomology MPTensor

namespace MPSTensor

/-- **The virtual class does not depend on the tensor.** Let `B` be normal and let `C` have the same
periodic vectors at every positive length. If an on-site symmetry `U` acts on the bonds of `C` and
of `B` by projective representations with factor systems `ω` and `ω'`, then `ω` and `ω'` are
cohomologous.

A reduction `V C^w W = B^w`, conjugated by the two actions of `g`, is again a reduction. By the
uniqueness of reductions (arXiv:1706.07329v2, Theorem 22) `V X_g C^w = c_g • X'_g V C^w` for all
long words `w`, and comparing the products `X_g X_h` and `X'_g X'_h` gives
`ω (g, h) c_{gh} = c_g c_h ω' (g, h)`. For `C = B` injective this is
`MPSTensor.cohomologousTo_of_isInjective`. -/
theorem H2π_eq_of_sameMPV₂Pos {G : Type} [Group G] {α : Type*} [Fintype α] [DecidableEq α]
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E) {C : MPTensor α (Fin E)} {B : MPTensor α (Fin D)}
    (hB : Kraus.IsNormal B) (hSame : SameMPV₂Pos C B) (U : G →* Matrix α α ℂ)
    {ω ω' : ScalarCocycle G} {ρ : ProjectiveRepresentation (D := E) ω}
    {ρ' : ProjectiveRepresentation (D := D) ω'}
    (hρ : ∀ g i, twistedTensor C U g i =
      (ρ.X g⁻¹ : Matrix (Fin E) (Fin E) ℂ) * C i *
        (((ρ.X g⁻¹)⁻¹ : GL (Fin E) ℂ) : Matrix (Fin E) (Fin E) ℂ))
    (hρ' : ∀ g i, twistedTensor B U g i =
      (ρ'.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * B i *
        (((ρ'.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ' hD)) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ hE)) := by
  have : NeZero D := ⟨hD.ne'⟩
  let X (g : G) : Matrix (Fin E) (Fin E) ℂ := ρ.X g
  let Xi (g : G) : Matrix (Fin E) (Fin E) ℂ := ((ρ.X g)⁻¹ : GL (Fin E) ℂ)
  let X' (g : G) : Matrix (Fin D) (Fin D) ℂ := ρ'.X g
  let Xi' (g : G) : Matrix (Fin D) (Fin D) ℂ := ((ρ'.X g)⁻¹ : GL (Fin D) ℂ)
  have hX (g) : Xi g * X g = 1 := Units.inv_mul (ρ.X g)
  have hX' (g) : Xi' g * X' g = 1 := Units.inv_mul (ρ'.X g)
  have hX'' (g) : X' g * Xi' g = 1 := Units.mul_inv (ρ'.X g)
  obtain ⟨V, W, hVW⟩ := exists_isReduction_of_isNormal_of_sameMPV₂Pos B C hB hSame
  -- A symmetry takes a word product to a combination of word products of the same length.
  have htw {n : ℕ} (g : G) (I : Fin n → α) : ∃ a : (Fin n → α) → ℂ,
      X g * Kraus.evalWord C (List.ofFn I) * Xi g =
        ∑ J, a J • Kraus.evalWord C (List.ofFn J) ∧
      X' g * Kraus.evalWord B (List.ofFn I) * Xi' g =
        ∑ J, a J • Kraus.evalWord B (List.ofFn J) := by
    refine ⟨fun J ↦ blockKronAction n U g⁻¹ I J, ?_, ?_⟩
    · simpa only [inv_inv, twistedTensor, Kraus.block_apply] using
        (twistedTensor_block_eq_gauge (hρ g⁻¹) n I).symm
    · simpa only [inv_inv, twistedTensor, Kraus.block_apply] using
        (twistedTensor_block_eq_gauge (hρ' g⁻¹) n I).symm
  have hred (g : G) : IsReduction C B (Xi' g * V * X g) (Xi g * W * X' g) := by
    refine IsReduction.iff_forall_evalWord.mpr fun w ↦ ?_
    obtain ⟨a, hC, hBw⟩ := htw g w.get
    rw [List.ofFn_get] at hC hBw
    calc Xi' g * V * X g * Kraus.evalWord C w * (Xi g * W * X' g)
        = Xi' g * (V * (X g * Kraus.evalWord C w * Xi g) * W) * X' g := by
          simp only [Matrix.mul_assoc]
      _ = Xi' g * (X' g * Kraus.evalWord B w * Xi' g) * X' g := by
          rw [hC, hBw]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hVW.evalWord]
      _ = (Xi' g * X' g) * Kraus.evalWord B w * (Xi' g * X' g) := by simp only [Matrix.mul_assoc]
      _ = Kraus.evalWord B w := by rw [hX', Matrix.one_mul, Matrix.mul_one]
  have hex (g : G) : ∃ z : ℂˣ, ∀ w : List α, 2 * E < w.length →
      V * X g * Kraus.evalWord C w = (z : ℂ) • (X' g * V * Kraus.evalWord C w) := by
    obtain ⟨z, hz, h⟩ := (hred g).exists_boundary_dressed_proportional hVW hB
      ((hred g).bondDim_isReductionResidualNilpotencyBound hSame)
      (hVW.bondDim_isReductionResidualNilpotencyBound hSame)
    refine ⟨Units.mk0 z hz, fun w hw ↦ ?_⟩
    have h1 := congrArg (X' g * ·) (h w hw).1
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, hX'', Matrix.one_mul, Units.val_mk0] using h1
  choose c hc using hex
  have hcc (g h : G) (w : List α) (hw : 2 * E < w.length) :
      V * X g * X h * Kraus.evalWord C w =
        (c g * c h : ℂ) • (X' g * X' h * V * Kraus.evalWord C w) := by
    obtain ⟨a, hC, -⟩ := htw h w.get
    rw [List.ofFn_get] at hC
    have hCh : X h * Kraus.evalWord C w = (X h * Kraus.evalWord C w * Xi h) * X h := by
      rw [Matrix.mul_assoc, hX, Matrix.mul_one]
    have hg : V * X g * (X h * Kraus.evalWord C w) =
        (c g : ℂ) • (X' g * V * (X h * Kraus.evalWord C w)) := by
      rw [hCh, hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ by
        rw [hc g _ (by simpa using hw), smul_comm]
    rw [Matrix.mul_assoc, hg, Matrix.mul_assoc, ← Matrix.mul_assoc V, hc h w hw, Matrix.mul_smul,
      smul_smul]
    simp only [Matrix.mul_assoc]
  refine (H2π_eq_iff_isMulCoboundary₂_div _ _).mpr ((isMulCoboundary₂_div_iff _ _).mpr
    ⟨fun g ↦ (c g)⁻¹, fun g h ↦ ?_⟩)
  obtain ⟨w, hw, hne⟩ := hVW.exists_mul_evalWord_ne_zero hB hD (2 * E + 1)
  have key : (ω (g, h) * c (g * h) : ℂ) • (X' (g * h) * (V * Kraus.evalWord C w)) =
      (c g * c h * ω' (g, h) : ℂ) • (X' (g * h) * (V * Kraus.evalWord C w)) := by
    have h1 := hcc g h w hw
    rw [Matrix.mul_assoc V, show X g * X h = _ from ρ.map_mul g h,
      show X' g * X' h = _ from ρ'.map_mul g h] at h1
    simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
    rw [show V * (ρ.X (g * h) : Matrix (Fin E) (Fin E) ℂ) * Kraus.evalWord C w = _ from
      hc (g * h) w hw, smul_smul, smul_smul] at h1
    simpa only [Matrix.mul_assoc] using h1
  have hne' : X' (g * h) * (V * Kraus.evalWord C w) ≠ 0 := fun h0 ↦ hne (by
    simpa only [← Matrix.mul_assoc, hX', Matrix.one_mul, Matrix.mul_zero] using
      congrArg (Xi' (g * h) * ·) h0)
  have hs : (ω (g, h) * c (g * h) : ℂ) = c g * c h * ω' (g, h) := smul_left_injective ℂ hne' key
  apply Units.ext
  push_cast
  field_simp
  linear_combination -hs

end MPSTensor
