/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.NonunitalWeakHopfRepresentation
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedActiveMultiplicityRealization

/-!
# Nonunital enlarged-space weak-Hopf realization of `arbitraryPhysicalMixedMPO`

By `MixedWeakHopfRealizationObstruction`, the zero-padded enlarged common MPO
`arbitraryPhysicalMixedMPO` on `ℂ^{(D₀ + D₁)² + d₀ + d₁}` cannot equal the operator tensor
of any **unital** `WeakHopfRepresentation` whenever `d₀ + d₁ > 0`.

Relaxing physical unitality to `NonunitalWeakHopfRepresentation` (`φ(1) = J * Jᴴ`), this
module specializes `WeakHopfRepresentation.isometricLift` along
`commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁`:

1. **General lifting on the enlarged mixed space:** `enlargedNonunitalWeakHopfRep` lifts any
   active-space `WeakHopfRepresentation` `W` to a `NonunitalWeakHopfRepresentation` directly
   on `Fin ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁)` whose operator tensor equals
   `arbitraryPhysicalMixedMPO` **verbatim**, whose completed nonunital average
   `E_nonunital(h_γ) + (1 - Q_2) = 1 - E_nonunital(1 - h_γ)` recovers
   `arbitraryPhysicalMixedInteraction` **verbatim** on `[0, 1]`, and whose periodic
   Hamiltonian commutes with `mpo W_enl.tensor N` with a uniform `[0, 1]` spectral gap.
2. **Unconditional fusion-data realization:** instantiating on
   `MixedActiveMultiplicityFusionData` constructs an explicit enlarged-space
   `NonunitalWeakHopfRepresentation` from fusion data alone for arbitrary `r ≥ 1` and
   arbitrary positive dependent action multiplicities `m : Fin r → ℕ` (`m unit = 1`),
   resolving the nonunital enlarged-space restriction of
   `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5, lines 1236--1320 and
  1584--1692; Appendix B, lines 2463--2466.
* `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.
-/

open scoped Matrix BigOperators ComplexOrder

open ManyBody
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPOTensor.WeakHopfRepresentation

variable {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H]
  [StarRing H] [StarModule ℂ H] {d D n : ℕ}

/-- The intrinsic matrix average of `W.toNonunital` agrees with `W.averageMatrix`. -/
theorem toNonunital_averageMatrix_eq (W : WeakHopfRepresentation H d D)
    (n : ℕ) (P : ChainOperator d n) :
    W.toNonunital.averageMatrix n P = W.averageMatrix n P := by
  let 𝓡 := Coalgebra.Repr.arbitrary ℂ W.integral
  rw [W.toNonunital.averageMatrix_eq_sum 𝓡, W.averageMatrix_eq_sum 𝓡]
  rfl

end MPOTensor.WeakHopfRepresentation

namespace MPSTensor.MPOSymmetry

section EnlargedLift

variable {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H]
  [StarRing H] [StarModule ℂ H] {d₀ d₁ D₀ D₁ χ₀ χ₁ m N : ℕ}

/-- Lift an active-space `WeakHopfRepresentation` directly to a
`NonunitalWeakHopfRepresentation` on the enlarged mixed physical space
`ℂ^{(D₀ + D₁)² + d₀ + d₁}` via `commonFixedPointInclusion`. -/
def enlargedNonunitalWeakHopfRep (d₀ d₁ D₀ D₁ : ℕ)
    (W : MPOTensor.WeakHopfRepresentation H ((D₀ + D₁) * (D₀ + D₁)) (χ₀ + χ₁)) :
    MPOTensor.NonunitalWeakHopfRepresentation H
      ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) (χ₀ + χ₁) :=
  W.isometricLift
    (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
    (commonFixedPointInclusion_isometry ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)

variable (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
  (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
  (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
  (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
  (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
  (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
  (W : MPOTensor.WeakHopfRepresentation H ((D₀ + D₁) * (D₀ + D₁)) (χ₀ + χ₁))

/-- The operator tensor of `enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W` equals
`arbitraryPhysicalMixedMPO` **verbatim**, bypassing the unital zero-padding obstruction. -/
theorem enlargedNonunitalWeakHopfRep_tensor
    (hW : W.tensor = mixedEndpointMPO (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁)
      V₀ V₁ W₀ W₁) :
    (enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W).tensor =
      arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ := by
  rw [enlargedNonunitalWeakHopfRep, W.isometricLift_tensor, hW, arbitraryPhysicalMixedMPO]

variable [NeZero D₀] [NeZero D₁]
  (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
  (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀)
    (fun _ : Fin m ↦ A₀) V₀ W₀)
  (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁)
    (fun _ : Fin m ↦ A₁) V₁ W₁)
  (hW : W.tensor = mixedEndpointMPO (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁)
    V₀ V₁ W₀ W₁)

include h₀ h₁ hW hInj₀ hInj₁ in
/-- On `[0, 1]`, the active weak-Hopf average fixes the active support projection
`1 - mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ`. -/
theorem active_averageMatrix_support_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    W.toNonunital.averageMatrix 2
        (1 - mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ) =
      1 - mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ := by
  rw [W.toNonunital.averageMatrix_sub, W.toNonunital.averageMatrix_one two_pos,
    W.toNonunital_averageMatrix_eq, MPOTensor.WeakHopfRepresentation.toNonunital_rep,
    averageMatrix_mixedEndpointInteraction
      (polarPosTensor A₀) (polarPosTensor A₁) (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁)
      V₀ V₁ W₀ W₁ W (isBiorthogonalDecomposition_polarSupportMPO h₀)
      (isBiorthogonalDecomposition_polarSupportMPO h₁) hW
      (isInjective_polarPosTensor hInj₀) (isInjective_polarPosTensor hInj₁) hγ]
  abel

include h₀ h₁ hW hInj₀ hInj₁ in
/-- **Exact ambient parent recovery directly on the enlarged physical space:**
for every `γ ∈ [0, 1]`, the completed nonunital weak-Hopf average
`E_nonunital(h_γ) + (1 - Q_2)` equals `arbitraryPhysicalMixedInteraction A₀ A₁ γ`
**verbatim**. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W).completedParentMatrix 2
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ) =
      arbitraryPhysicalMixedInteraction A₀ A₁ γ := by
  unfold arbitraryPhysicalMixedInteraction isometricInteractionExtension
  exact W.isometricLift_completedParentMatrix_eq_self
    (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
    (commonFixedPointInclusion_isometry ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁) two_pos
    (active_averageMatrix_support_eq A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ W hInj₀ hInj₁ h₀ h₁ hW hγ)

include h₀ h₁ hW hInj₀ hInj₁ in
/-- **Ambient complement of the nonunital averaged support projection:**
for every `γ ∈ [0, 1]`, `1 - E_nonunital(1 - h_γ)` recovers
`arbitraryPhysicalMixedInteraction A₀ A₁ γ` verbatim on the enlarged physical space. -/
theorem enlargedNonunitalWeakHopfRep_one_sub_averageMatrix_support_eq
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    1 - (enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W).averageMatrix 2
        (1 - arbitraryPhysicalMixedInteraction A₀ A₁ γ) =
      arbitraryPhysicalMixedInteraction A₀ A₁ γ := by
  rw [← (enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W).completedParentMatrix_one_sub two_pos,
    sub_sub_cancel]
  exact enlargedNonunitalWeakHopfRep_completedParent_eq
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ W hInj₀ hInj₁ h₀ h₁ hW hγ

include h₀ h₁ hW hInj₀ hInj₁ in
/-- The periodic Hamiltonian of the enlarged nonunital completed parent commutes with the
periodic MPO of `(enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W).tensor` at every `γ ∈ [0, 1]`
and `N ≥ 2`. -/
theorem hamiltonian_enlargedNonunitalWeakHopfRep_commute
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        ((enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W).completedParentMatrix 2
          (arbitraryPhysicalMixedInteraction A₀ A₁ γ))).hamiltonian
      (MPOTensor.mpo (enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W).tensor N) := by
  have : NeZero N := ⟨by omega⟩
  rw [enlargedNonunitalWeakHopfRep_completedParent_eq
      A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ W hInj₀ hInj₁ h₀ h₁ hW hγ,
    enlargedNonunitalWeakHopfRep_tensor A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ W hW,
    ← arbitraryPhysicalMixedWeakHopfParent_eq
      A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ W hInj₀ hInj₁ h₀ h₁ hW hγ]
  exact hamiltonian_arbitraryPhysicalMixedWeakHopfParent_commute
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ W hInj₀ hInj₁ h₀ h₁ hW hγ hN

include h₀ h₁ hW hInj₀ hInj₁ in
/-- Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`) of the enlarged nonunital completed parent
Hamiltonian at all periodic lengths `N ≥ 2`. -/
theorem exists_uniform_enlargedNonunitalWeakHopfRep_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ N : ℕ, ∀ hN : 2 ≤ N,
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        ((enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ W).completedParentMatrix 2
          (arbitraryPhysicalMixedInteraction A₀ A₁ γ))).hamiltonian
        0 δ := by
  obtain ⟨δ, hδ, hδ₁, hg⟩ := exists_uniform_arbitraryPhysicalMixed_periodic_path_gap
    A₀ A₁ hInj₀ hInj₁
  refine ⟨δ, hδ, hδ₁, fun γ N hN ↦ ?_⟩
  rw [enlargedNonunitalWeakHopfRep_completedParent_eq
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ W hInj₀ hInj₁ h₀ h₁ hW γ.property]
  exact hg γ N hN

end EnlargedLift

/-! ### Unconditional instantiation on arbitrary-multiplicity fusion data -/

namespace MixedActiveMultiplicityFusionData

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
variable (D : MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁)

/-- Constructive enlarged-space `NonunitalWeakHopfRepresentation` built directly from
arbitrary-multiplicity fusion data (`r ≥ 1`, `∀ a, 0 < m a`, `m unit = 1`). -/
def enlargedNonunitalWeakHopfRep :
    MPOTensor.NonunitalWeakHopfRepresentation (MPOTensor.PreBialgebraDual D.boundaryStar)
      ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  MPSTensor.MPOSymmetry.enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ D.weakHopfRepresentation

/-- Its operator tensor equals `arbitraryPhysicalMixedMPO` of the total block-sum endpoint
family **verbatim**. -/
theorem enlargedNonunitalWeakHopfRep_tensor :
    D.enlargedNonunitalWeakHopfRep.tensor =
      arbitraryPhysicalMixedMPO D.A₀ D.A₁
        (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
        (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
        (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁) :=
  MPSTensor.MPOSymmetry.enlargedNonunitalWeakHopfRep_tensor
    D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation D.weakHopfRepresentation_tensor

/-- Its completed nonunital average recovers `arbitraryPhysicalMixedInteraction` **verbatim**
throughout `[0, 1]`. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    D.enlargedNonunitalWeakHopfRep.completedParentMatrix 2
        (arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ) =
      arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ :=
  MPSTensor.MPOSymmetry.enlargedNonunitalWeakHopfRep_completedParent_eq
    D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation D.hInj₀ D.hInj₁
    D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ

/-- Periodic commutation of the completed nonunital parent Hamiltonian with
`mpo D.enlargedNonunitalWeakHopfRep.tensor N` at every `γ ∈ [0, 1]` and `N ≥ 2`. -/
theorem hamiltonian_enlargedNonunitalWeakHopfRep_commute_total
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (D.enlargedNonunitalWeakHopfRep.completedParentMatrix 2
          (arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ))).hamiltonian
      (MPOTensor.mpo D.enlargedNonunitalWeakHopfRep.tensor N) :=
  MPSTensor.MPOSymmetry.hamiltonian_enlargedNonunitalWeakHopfRep_commute
    D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation D.hInj₀ D.hInj₁
    D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ hN

/-- Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`) of the completed nonunital parent Hamiltonian
at every periodic length `N ≥ 2`. -/
theorem exists_uniform_enlargedNonunitalWeakHopfRep_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ N : ℕ, ∀ hN : 2 ≤ N,
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        (D.enlargedNonunitalWeakHopfRep.completedParentMatrix 2
          (arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ))).hamiltonian
        0 δ :=
  MPSTensor.MPOSymmetry.exists_uniform_enlargedNonunitalWeakHopfRep_gap
    D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation D.hInj₀ D.hInj₁
    D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor

end MixedActiveMultiplicityFusionData

end MPSTensor.MPOSymmetry
