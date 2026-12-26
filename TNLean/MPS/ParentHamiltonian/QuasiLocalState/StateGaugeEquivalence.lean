/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableQuasiLocalState
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalFaithfulSupport
import TNLean.MPS.Transfer.Irreducible.Periodic

/-!
# Normal tensors with the same state of the infinite chain

Two normal tensors that give the same state of the infinite chain have the same bond dimension and
are related by a gauge and a phase. The ranges of the density matrices of the state are the ground
spaces of both tensors. So the parent Hamiltonians on long rings agree, and so do their unique
ground states up to a factor.

## References

* [Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*,
  arXiv:cond-mat/9410110, Sections 3 and 5](https://arxiv.org/abs/cond-mat/9410110)
-/

public section

open Matrix
open MPTensor SpinChain
open scoped ComplexOrder

namespace MPSTensor

variable {α : Type*} {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]

/-- **Normal tensors with the same state.** Let \(A\) and \(B\) be normal tensors with
\(\sum_iA^{i\dagger}A^i=1\) and \(\sum_iB^{i\dagger}B^i=1\), and let \(\rho\) and \(\tau\) be their
positive definite invariant matrices. If they give the same state of the infinite chain, then they
have the same bond dimension and are related by a gauge and a phase. -/
theorem exists_unitGaugePhaseEquiv_of_quasiLocalExpectation_eq [Fintype α] [DecidableEq α]
    [Nonempty α] {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B)
    (hATP : ∑ i, (A i)ᴴ * A i = 1) (hBTP : ∑ i, (B i)ᴴ * B i = 1)
    {ρ : Matrix (Fin D₁) (Fin D₁) ℂ} (hρ : ρ.PosDef) (hρA : Kraus.mapLM A ρ = ρ)
    {τ : Matrix (Fin D₂) (Fin D₂) ℂ} (hτ : τ.PosDef) (hτB : Kraus.mapLM B τ = τ)
    (h : quasiLocalExpectation A hATP hρ.posSemidef hρA hρ.trace_pos.ne' =
      quasiLocalExpectation B hBTP hτ.posSemidef hτB hτ.trace_pos.ne') :
    ∃ hdim : D₁ = D₂,
      UnitGaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B := by
  have hG (k : ℕ) : groundSpace A k = groundSpace B k := by
    obtain ⟨σ, -, -, hrep, hrange⟩ :=
      exists_quasiLocalExpectation_density_range_eq_map_groundSpace A hATP hρ hρA k
    obtain ⟨σ', -, -, hrep', hrange'⟩ :=
      exists_quasiLocalExpectation_density_range_eq_map_groundSpace B hBTP hτ hτB k
    have hσ : σ = σ' := Matrix.ext_iff_trace_mul_right.mpr fun Y ↦ by
      rw [← hrep 0 Y, ← hrep' 0 Y, h]
    rw [hσ, hrange'] at hrange
    exact (Submodule.map_injective_of_injective (LinearEquiv.injective _) hrange).symm
  obtain ⟨L, hL, hinj⟩ := id hA
  obtain ⟨hdim, X, ζ, -, hX⟩ :=
    exists_gaugePhaseEquiv_of_groundSpace_eq hL hinj hB (Nat.lt_succ_self L) (hG _)
  exact ⟨hdim, UnitGaugePhaseEquiv.of_norm_eq_one X
    (norm_eq_one_of_gaugePhase_cast_of_isNormalTensor
    (isNormalTensor_of_isNormal_leftCanonical A hA hATP)
    (isNormalTensor_of_isNormal_leftCanonical B hB hBTP) hdim hX) hX⟩

end MPSTensor
