/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.OnSite.OnSiteSymmetry
import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
import TNLean.MPS.FundamentalTheorem.InjectivePhase
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# Virtual symmetry equation for symmetric MPS

If a physical symmetry `U` leaves the periodic vectors of a normal tensor `A` invariant up to a
phase at each group element and each length, then `∑ⱼ U(g)ᵢⱼ Aʲ = φ(g) X(g) Aⁱ X(g)⁻¹` for
invertible matrices `X(g)` and a character `φ`. If the vectors are preserved exactly, `φ = 1`.

On-site symmetry is also transported along a rescaling of the tensor
(`IsOnSiteSymmetric.smul`) and along a virtual gauge transformation
(`IsOnSiteSymmetric.of_gaugeEquiv`).

## References

* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, 2012, Section 6
* arXiv:2011.12127 (CPSV review), §III.A, `Papers/2011.12127/TN-Review-main.tex` lines 1084–1090
* arXiv:0802.0447 (PGWSVC 2008), Condition C1
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {G : Type*} [Monoid G] {d D : ℕ}

/-- On-site symmetry is invariant under rescaling the tensor by any scalar. -/
theorem IsOnSiteSymmetric.smul {A : MPSTensor d D} {U : G →* Matrix (Fin d) (Fin d) ℂ}
    (c : ℂ) (hA : IsOnSiteSymmetric A U) : IsOnSiteSymmetric (c • A) U := by
  intro g N σ
  have hmpv : ∀ B : MPSTensor d D, mpv (c • B) σ = c ^ N * mpv B σ := by
    intro B
    simp only [mpv, coeff]
    rw [show (c • B : MPSTensor d D) = fun i => c • B i from rfl, Kraus.evalWord_smul]
    simp [List.length_ofFn, Matrix.trace_smul]
  have htw : twistedTensor (c • A) U g = c • twistedTensor A U g := by
    funext i
    simp only [twistedTensor, Pi.smul_apply, Finset.smul_sum, smul_comm c]
  rw [htw, hmpv, hmpv, hA g N σ]

/-- On-site symmetry is invariant under a virtual gauge transformation. -/
theorem IsOnSiteSymmetric.of_gaugeEquiv {A B : MPSTensor d D}
    {U : G →* Matrix (Fin d) (Fin d) ℂ}
    (hA : IsOnSiteSymmetric A U) (hAB : GaugeEquiv A B) : IsOnSiteSymmetric B U := by
  intro g N σ
  obtain ⟨X, hX⟩ := hAB
  have hTw : GaugeEquiv (twistedTensor A U g) (twistedTensor B U g) := by
    refine ⟨X, fun i => ?_⟩
    simp only [twistedTensor, hX, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  exact ((GaugeEquiv.sameMPV ⟨X, hX⟩ N σ).symm.trans (hA g N σ)).trans (hTw.sameMPV N σ)

/-! ### The virtual symmetry equation -/

/-- **The twisted matrix product vector is the Kronecker-power image of the original.**
`ψ_{A_g}(σ) = ∑_τ (∏ₗ U(g)_{σₗ τₗ}) ψ_A(τ)`. -/
theorem mpv_twistedTensor {α : Type*} [Fintype α] [DecidableEq α] (B : MPTensor α (Fin D))
    (U : G →* Matrix α α ℂ) (g : G) {N : ℕ} (σ : Fin N → α) :
    mpv (twistedTensor B U g) σ =
      ∑ τ : Fin N → α, (∏ l, U g (σ l) (τ l)) * mpv B τ := by
  simp only [mpv, coeff, evalWord_ofFn_eq_prod, twistedTensor]
  exact Matrix.trace_prod_ofFn_sum_smul (fun l j => U g (σ l) j) (fun _ j => B j)

/-- If a normal tensor `A` is on-site symmetric under `U`, then each twisted tensor is gauge
equivalent to `A`. Source: arXiv:2011.12127, §III.A,
`Papers/2011.12127/TN-Review-main.tex` lines 1084–1090, with trivial phase. -/
theorem gaugeEquiv_twistedTensor_of_isNormal {A : MPSTensor d D} (hA : Kraus.IsNormal A)
    {U : G →* Matrix (Fin d) (Fin d) ℂ} (hSym : IsOnSiteSymmetric A U) (g : G) :
    GaugeEquiv A (twistedTensor A U g) :=
  gaugeEquiv_of_isNormal_of_sameMPV₂Pos hA fun N _ σ => (hSym g N σ).symm

/-- **Virtual symmetry equation.** If `A` is normal and its periodic vectors are invariant
under `U` up to a phase at each group element and each length, then
`∑ⱼ U(g)ᵢⱼ Aʲ = φ(g) X(g) Aⁱ X(g)⁻¹` for a character `φ` of the group and invertible
matrices `X(g)`. Source: arXiv:2011.12127, §III.A,
`Papers/2011.12127/TN-Review-main.tex` lines 1088–1090; arXiv:0802.0447, Condition C1. -/
theorem IsOnSiteSymmetricUpToPhase.exists_isOnSiteSymmetricUpToCharacter
    {G : Type*} [Group G] [NeZero D] {A : MPSTensor d D} (hA : Kraus.IsNormal A)
    {U : G →* Matrix (Fin d) (Fin d) ℂ} (hSym : IsOnSiteSymmetricUpToPhase A U) :
    ∃ φ : G →* ℂ, IsOnSiteSymmetricUpToCharacter A U φ := by
  obtain ⟨L, hL, hinj⟩ := id hA
  have hne (g : G) : ∃ N, 0 < N ∧ ∃ σ : Fin N → Fin d, mpv (twistedTensor A U g) σ ≠ 0 := by
    refine ⟨L + 1, L.succ_pos, not_forall_not.1 fun h0 ↦ ?_⟩
    refine mpv_ne_zero_of_isNBlkInjective hinj hL le_rfl (funext fun σ ↦ ?_)
    rw [← twistedTensor_one A U, ← inv_mul_cancel g, twistedTensor_mul, mpv_twistedTensor]
    exact Finset.sum_eq_zero fun τ _ ↦ by rw [not_not.1 (h0 τ), mul_zero]
  choose φ hφ X hX using fun g ↦
    exists_gaugeEquiv_smul_of_mpv_eq_smul_of_isNormal hA (fun N _ ↦ hSym g N) (hne g)
  have hφmul (g h : G) : φ (g * h) = φ g * φ h := by
    have hgh (i : Fin d) : twistedTensor A U (g * h) i = (φ g * φ h) •
        (((X h * X g : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * A i *
          (((X h * X g)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
      rw [twistedTensor_mul, funext (hX h), twistedTensor_gaugeEquiv (φ h • A) U (X h) g]
      have hs : twistedTensor (φ h • A) U g i = φ h • twistedTensor A U g i := by
        simp only [twistedTensor, Pi.smul_apply, Finset.smul_sum, smul_comm (φ h)]
      simp only [hs, hX g i, Pi.smul_apply, Matrix.GeneralLinearGroup.coe_mul, mul_inv_rev,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm (φ h)]
    obtain ⟨hc, -⟩ := gauge_phase_unique_of_isNormal hA (X := (X (g * h))⁻¹)
      (Y := (X h * X g)⁻¹) (c := (φ (g * h))⁻¹ * (φ g * φ h)) fun i ↦ by
        rw [inv_inv, inv_inv, mul_smul, ← hgh i, hX (g * h) i, Pi.smul_apply, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (hφ _), one_smul]
    exact (eq_of_inv_mul_eq_one hc)
  have hφ1 : φ 1 = 1 := mul_left_cancel₀ (hφ 1) (by rw [← hφmul, mul_one, mul_one])
  exact ⟨⟨⟨φ, hφ1⟩, hφmul⟩, fun g ↦ ⟨X g, hX g⟩⟩

end MPSTensor
