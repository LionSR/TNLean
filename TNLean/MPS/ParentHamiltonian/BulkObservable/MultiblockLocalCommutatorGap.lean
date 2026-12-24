/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableCommutator
import TNLean.MPS.ParentHamiltonian.BulkObservable.BoundaryObservableCompression
import TNLean.MPS.ParentHamiltonian.BulkObservable.LocalCommutatorLimit
import QICLean.ManyBody.Hamiltonian.Martingale.GroundExpectationGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates

/-!
# Local commutator inequalities for primitive sectors of a multiblock tensor

A centered interior observable in a distinguished primitive sector has vanishing projection onto the
full sum of sector ground spaces. Together with an eventual positive gap in finite volume, the
limits of the excitation norm and of the local commutator energy give a local commutator inequality
in that sector.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2 and Section 6, lines 2649--2675;
CPGSV21, arXiv:2011.12127, lines 2170--2172.

**Scope restriction (finite-interval sector expectations):** The inequalities concern the consistent
finite-interval expectations of normalized primitive sectors; see
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
-/

@[expose] public section

open MPTensor

open Filter
open scoped Matrix Topology ComplexOrder InnerProductSpace

namespace MPSTensor

variable {ι : Type*} [Finite ι]
    {α : Type*} [Fintype α] [DecidableEq α] {D : ι → ℕ} [∀ i, NeZero (D i)]

/-- The squared norm of the full ground projection of a sector-centered
excitation tends to zero for all bounded boundary vectors in that sector.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, lines 2649--2675. -/
theorem bulkObservable_iSup_groundSpace_projection_norm_sq_tendsto_zero
    (A : ∀ i, MPTensor α (Fin (D i)))
    (ρ : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (hP : ∀ i, Kraus.HasComplementaryFixedPointGap (A i) (ρ i)) (hρ : ∀ i, (ρ i).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    (ω : ι) {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (hcenter : observableInsertionExpectation (A ω) (ρ ω) X = 0)
    {κ : Type*} {f : Filter κ} {ℓ r : κ → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop)
    (ψ : (n : κ) → EuclideanSpace ℂ (Fin ((ℓ n + k) + r n) → α))
    (hψ : ∀ᶠ n in f, ψ n ∈ ((groundSpace (A ω) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap))
    (hbound : ∀ᶠ n in f, ‖ψ n‖ ≤ 1) :
    Tendsto (fun n =>
      ‖(⨆ i, ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap)).starProjection
        ((Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ)
          (bulkObservable X (ℓ n) (r n))) (ψ n))‖ ^ 2) f (𝓝 0) := by
  have hnorm : Tendsto (fun n =>
      ‖(⨆ i, ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap)).starProjection
        ((Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ)
          (bulkObservable X (ℓ n) (r n))) (ψ n))‖) f (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (bulkObservable_iSup_groundSpace_compression_tendsto_zero A ρ hP hρ hDistinct
        ω X hcenter hℓ hr)
    filter_upwards [hψ, hbound] with n hn hb
    have hfix := Submodule.starProjection_eq_self_iff.mpr hn
    let Y := Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ)
      (bulkObservable X (ℓ n) (r n))
    calc
      _ = ‖((⨆ i, ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap)).starProjection.comp
          (Y.comp ((groundSpace (A ω) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap).starProjection)) (ψ n)‖ := by
        simp only [ContinuousLinearMap.comp_apply, hfix, Y]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ (ψ n)
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hb
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hnorm.pow 2

/-- An eventual positive gap with the full joint ground-space kernel gives
its commutator bound in every distinguished primitive sector. The excitation
norm and the full ground-projection limits are derived from the tensors.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, lines 2649--2675. -/
theorem multiblock_commutator_gap_of_bulkObservable_energy_limit
    (A : ∀ i, MPTensor α (Fin (D i)))
    (ρ : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (hP : ∀ i, Kraus.HasComplementaryFixedPointGap (A i) (ρ i)) (hρ : ∀ i, (ρ i).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    (ω : ι) {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (hcenter : observableInsertionExpectation (A ω) (ρ ω) X = 0)
    {ℓ r : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop) (hr : Tendsto r atTop atTop)
    (H : (n : ℕ) → EuclideanSpace ℂ (Fin ((ℓ n + k) + r n) → α) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin ((ℓ n + k) + r n) → α))
    (ψ : (n : ℕ) → EuclideanSpace ℂ (Fin ((ℓ n + k) + r n) → α))
    {γ e : ℝ}
    (hPos : ∀ᶠ n in atTop, (H n).IsPositive)
    (hGap : ∀ᶠ n in atTop, ∀ μ : ℂ, Module.End.HasEigenvalue (H n) μ →
      μ = 0 ∨ (γ : ℂ) ≤ μ)
    (hKernel : ∀ᶠ n in atTop,
      LinearMap.ker (H n) = ⨆ i, ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap))
    (hGround : ∀ᶠ n in atTop, ψ n ∈ ((groundSpace (A ω) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2
        ℂ _).symm.toLinearMap))
    (hUnit : ∀ᶠ n in atTop, ‖ψ n‖ = 1)
    (hEnergy :
      let B (n : ℕ) := ((Matrix.toEuclideanCLM
        (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ))
          (bulkObservable X (ℓ n) (r n))).toLinearMap
      Tendsto (fun n =>
        (⟪((B n).adjoint.comp ((H n).comp (B n) - (B n).comp (H n))) (ψ n),
          ψ n⟫_ℂ).re) atTop (𝓝 e)) :
    γ * (observableInsertionExpectation (A ω) (ρ ω) (Xᴴ * X)).re ≤ e := by
  let B (n : ℕ) := ((Matrix.toEuclideanCLM
    (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ))
      (bulkObservable X (ℓ n) (r n))).toLinearMap
  have hGround' : ∀ᶠ n in atTop, ψ n ∈ LinearMap.ker (H n) := by
    filter_upwards [hKernel, hGround] with n hkern hg
    rw [hkern]
    exact (le_iSup (fun i => ((groundSpace (A i) ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap)) ω) hg
  have hNorm : Tendsto (fun n => ‖B n (ψ n)‖ ^ 2) atTop
      (𝓝 (observableInsertionExpectation (A ω) (ρ ω) (Xᴴ * X)).re) :=
    (hP ω).bulkObservable_groundState_norm_sq_tendsto (hρ ω) X hℓ hr ψ hGround hUnit
  have hProjection : Tendsto (fun n =>
      ‖(LinearMap.ker (H n)).starProjection (B n (ψ n))‖ ^ 2) atTop (𝓝 0) := by
    apply (bulkObservable_iSup_groundSpace_projection_norm_sq_tendsto_zero
      A ρ hP hρ hDistinct ω X hcenter hℓ hr ψ hGround
        (hUnit.mono fun _ hn => hn.le)).congr'
    filter_upwards [hKernel] with n hn
    simp only [hn, B, ContinuousLinearMap.coe_coe]
  exact FrustrationFree.commutator_gap_of_tendsto_ground_projection_zero
    H B ψ hPos hGap hGround' hNorm hProjection hEnergy

/-- A positive open interaction with the joint sector kernel and an eventual
uniform gap obeys the local commutator inequality in every primitive sector.
The energy limit follows from finite-range locality and primitive convergence.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, lines 2649--2675. -/
theorem multiblock_localCommutator_gap_of_openInteraction_gap
    (A : ∀ i, MPTensor α (Fin (D i)))
    (ρ : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (hP : ∀ i, Kraus.HasComplementaryFixedPointGap (A i) (ρ i)) (hρ : ∀ i, (ρ i).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    (ω : ι) {R k : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : h.PosSemidef)
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hR : 0 < R)
    (hcenter : observableInsertionExpectation (A ω) (ρ ω) X = 0)
    (ψ : (n : ℕ) → EuclideanSpace ℂ ((Fin ((n + (R - 1) + k) + (R - 1 + n)) → α)))
    {γ : ℝ}
    (hKernel : ∀ᶠ n in atTop,
      LinearMap.ker (Matrix.toEuclideanLin (ManyBody.Interaction.chainTranslates R
        ((n + (R - 1) + k) + (R - 1 + n)) h).hamiltonian) =
          ⨆ i, ((groundSpace (A i) ((n + (R - 1) + k) + (R - 1 + n))).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap))
    (hGap : ∀ᶠ n in atTop, ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (ManyBody.Interaction.chainTranslates R
        ((n + (R - 1) + k) + (R - 1 + n)) h).hamiltonian) z →
        z = 0 ∨ (γ : ℂ) ≤ z)
    (hGround : ∀ᶠ n in atTop,
      ψ n ∈ ((groundSpace (A ω) ((n + (R - 1) + k) + (R - 1 + n))).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap))
    (hUnit : ∀ᶠ n in atTop, ‖ψ n‖ = 1) :
    γ * (observableInsertionExpectation (A ω) (ρ ω) (Xᴴ * X)).re ≤
      (observableInsertionExpectation (A ω) (ρ ω) (localCommutatorObservable h X)).re := by
  let N (n : ℕ) := (n + (R - 1) + k) + (R - 1 + n)
  let H (n : ℕ) :=
    Matrix.toEuclideanLin (ManyBody.Interaction.chainTranslates R (N n) h).hamiltonian
  have hEnergy :=
    (hP ω).openInteraction_commutator_energy_tendsto (hρ ω) h X hR ψ hGround hUnit
  exact multiblock_commutator_gap_of_bulkObservable_energy_limit A ρ hP hρ hDistinct
    ω X hcenter (ℓ := fun n : ℕ => n + (R - 1)) (r := fun n => (R - 1) + n)
    (tendsto_add_atTop_nat (R - 1))
    (tendsto_atTop_mono (fun n => Nat.le_add_left n (R - 1)) tendsto_id)
    H ψ (Eventually.of_forall fun n => Matrix.isPositive_toEuclideanLin_iff.mpr
      (ManyBody.Interaction.posSemidef_hamiltonian_chainTranslates hh (N n)))
    hGap
    hKernel hGround hUnit hEnergy

end MPSTensor
