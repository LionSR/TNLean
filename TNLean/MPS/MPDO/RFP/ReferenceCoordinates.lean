/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ReferenceSupport
public import QICLean.Channel.KrausMap.KrausCPTP
import TNLean.MPS.MPDO.Vertical.MatchedSectors
import QICLean.Analysis.Support.MatrixFamilySupportProjection
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Restricting recovered pairs to their supports

An ambient channel need only take the two specified inputs into the
target support. A channel extension of compression handles the rest of
the output space. This uses the single-sector case of the channel
construction for orthogonal isometries.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 3 and 4.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {α β ι κ : Type*} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

/-- Pull a channel back to isometric coordinates on source and target.
On every matrix whose image is supported in the target subspace, the
result acts by exact compression. -/
theorem exists_isChannel_in_coordinates [Nonempty κ]
    {V : Matrix α ι ℂ} {W : Matrix β κ ℂ} (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (ht : IsChannel T) :
    ∃ S : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ, IsChannel S ∧
      ∀ X Y, T (V * X * Vᴴ) = W * Y * Wᴴ → S X = Y := by
  obtain ⟨R, hr, he⟩ := exists_isChannel_of_orthogonal_isometries
    (ι := Unit) (β := κ) (n := fun _ ↦ κ) (fun _ ↦ ‹Nonempty κ›)
    (fun _ ↦ W) (fun _ ↦ hw) (by simp) (fun _ ↦ .id) (fun _ ↦ isChannel_id)
  refine ⟨_, isChannel_comp (isChannel_comp (singleKrausMap_isChannel V hv) ht) hr, ?_⟩
  intro X Y h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singleKrausMap_apply, h]
  simpa using he (fun _ ↦ Y)

omit [DecidableEq ι] in
/-- If the range of the reference product is contained in the isometry
range, the state can be restored exactly after compression. -/
theorem PosSemidef.restore_of_supportProj_mul [DecidableEq α] {ρ G : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) (hg : G.PosSemidef) (hs : hg.supportProj * ρ = ρ)
    {V : Matrix α ι ℂ} (hv : V * Vᴴ * G = G) :
    V * (Vᴴ * ρ * V) * Vᴴ = ρ := by
  obtain ⟨Y, hy⟩ := hg.exists_supportProj_eq_mul
  have he : V * Vᴴ * ρ = ρ := by
    calc
      _ = V * Vᴴ * (hg.supportProj * ρ) := by rw [hs]
      _ = ρ := by rw [hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, ← hy, hs]
  have he' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hρ.isHermitian.eq] at he'
  rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, he, Matrix.mul_assoc, he']

/-- Complete positivity transports a column-support inclusion, even
when both source and target reference matrices are singular. -/
theorem PosSemidef.supportProj_mul_of_cpMap {G X : Matrix ι ι ℂ}
    (hg : G.PosSemidef) (hx : hg.supportProj * X = X)
    {C : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hc : IsCPMap C) :
    (hc.map_posSemidef hg).supportProj * C X = C X := by
  obtain ⟨Y, hy⟩ := hg.exists_supportProj_eq_mul
  have he : G * (Y * X) = X := by rw [← Matrix.mul_assoc, ← hy, hx]
  have hC := hc.map_posSemidef hg
  obtain ⟨m, A, ha⟩ := hc
  let B (i : Fin m) := A i * CFC.sqrt G
  have hs : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G hg.nonneg
  have hGram : familyColumnGram B = C G := by
    rw [familyColumnGram_eq_sum, ha G]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [B, conjTranspose_mul, conjTranspose_cfc_sqrt, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt G) (CFC.sqrt G), hs]
  have hS : hC.supportProj =
      familySupportProj B := (PosSemidef.supportProj_congr
        (familyColumnGram_posSemidef B) _ hGram).symm
  rw [hS, ha X, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfix : familySupportProj B * (A i * CFC.sqrt G) = A i * CFC.sqrt G :=
    familySupportProj_mul B i
  have hf : familySupportProj B * (A i * X) = A i * X := by
    calc
      _ = familySupportProj B * (A i * (G * (Y * X))) := by rw [he]
      _ = A i * X := by
        rw [← hs, Matrix.mul_assoc (CFC.sqrt G), ← Matrix.mul_assoc (A i),
          ← Matrix.mul_assoc, hfix, Matrix.mul_assoc, ← Matrix.mul_assoc
            (CFC.sqrt G) (CFC.sqrt G), hs, he]
  rw [← Matrix.mul_assoc, hf]

end Matrix
