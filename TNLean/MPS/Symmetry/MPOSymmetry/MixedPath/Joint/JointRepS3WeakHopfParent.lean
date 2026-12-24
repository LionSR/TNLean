/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfRepS3
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointNonunitalEnlargedWeakHopf
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointWeightedWeakHopfParent

/-!
# Completed, enlarged, and zero-padded weak-Hopf parent Hamiltonians on `Rep(S₃)`

Instantiates the unified weighted completed weak-Hopf parent Hamiltonian
(`JointWeightedWeakHopfParent`) and its nonunital isometric-enlargement / zero-padded spectator
extensions (`JointNonunitalEnlargedWeakHopf`) on the concrete non-invertible unequal-dimension
`Rep(S₃)` regular module (`r = s = 3`, `D = (1, 2, 1)`, `w = (1, 2, 1)`):

* `repS3Regular_completedParent_eq_and_endpoints`: exact completed parent recovery on `[0, 1]`,
  verbatim unweighted endpoints at `γ = 0, 1`, continuity, and positive semidefiniteness.
* `repS3Regular_completedParent_commute_and_groundSpace`: total and per-label `Rep(S₃)` MPO
  commutation together with the exact periodic block-MPS ground space for all `N ≥ 2`.
* `repS3Regular_completedParent_uniform_gap_and_bns`: all 15 BNS C\*-weak-Hopf axioms, sharp
  unweighted obstruction, and a uniform `[0, 1]` spectral gap `δ > 0` across all `N ≥ 2`.
* `repS3Regular_enlargedCompletedParent_eq_and_endpoints`,
  `repS3Regular_enlargedCompletedParent_commute_and_groundSpace`, and
  `repS3Regular_enlargedCompletedParent_uniform_gap_and_obstruction`: exact enlarged parent
  recovery, symmetry commutation, 3-dimensional continuous ground-space projector, uniform gap
  `0 < δ ≤ 1`, and nonunital obstruction along any physical isometry `J`.
* `repS3Regular_paddedCompletedParent_summary`: zero-padded spectator specialization on
  `Fin ((24 + e₀) + e₁)`.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker ComplexOrder
open ManyBody MPOTensor Interaction

noncomputable section

namespace MPSTensor.MPOSymmetry

section RepS3Instantiation

/-- **Exact completed weak-Hopf parent recovery and endpoint agreement on the `Rep(S₃)` regular
module** (`D = (1, 2, 1)`, `w = (1, 2, 1)`). Source: GLM23, Section 5 and Appendix B. -/
theorem repS3Regular_completedParent_eq_and_endpoints :
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      repS3RegularWeightedData.completedParent γ =
        weightedJointMixedEndpointParentInteraction repS3Weight repS3Irrep repS3Irrep γ) ∧
    repS3RegularWeightedData.completedParent 0 =
      jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 0 ∧
    repS3RegularWeightedData.completedParent 1 =
      jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 1 ∧
    Continuous repS3RegularWeightedData.completedParent ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, (repS3RegularWeightedData.completedParent γ).PosSemidef) :=
  ⟨fun _ hγ ↦ repS3RegularWeightedData.completedParent_eq hγ,
   repS3RegularWeightedData.completedParent_zero,
   repS3RegularWeightedData.completedParent_one,
   repS3RegularWeightedData.continuous_completedParent,
   fun _ hγ ↦ repS3RegularWeightedData.completedParent_posSemidef hγ⟩

/-- **Symmetry commutation and exact periodic ground space on the `Rep(S₃)` regular module:**
for every `γ ∈ [0, 1]` and `N ≥ 2`, the completed parent Hamiltonian commutes with both the total
weak-Hopf MPO and every individual `Rep(S₃)` label `a : Fin 3`, and its kernel equals the periodic
weighted block MPS ground space (coinciding verbatim with `repS3Irrep` at `γ = 0, 1`).
Source: GLM23, Section 5 and Appendix B. -/
theorem repS3Regular_completedParent_commute_and_groundSpace (γ : unitInterval) {N : ℕ}
    (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (repS3RegularWeightedData.completedParent γ)).hamiltonian
      (mpo repS3RegularWeightedData.weakHopfRepresentation.tensor N) ∧
    (∀ a : Fin 3, Commute (Interaction.translationInvariant N
        (repS3RegularWeightedData.completedParent γ)).hamiltonian
      (mpo (repS3RegularWeightedData.jointMPO a) N)) ∧
    LinearMap.ker (Matrix.toEuclideanLin (Interaction.translationInvariant N
        (repS3RegularWeightedData.completedParent γ)).hamiltonian) =
      (blockPeriodicMpvMapES
        (weightedJointMixedEndpointInterpolation repS3Weight repS3Irrep repS3Irrep γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  exact ⟨repS3RegularWeightedData.hamiltonian_completedParent_commute_total γ.property hN,
    fun a ↦ repS3RegularWeightedData.hamiltonian_completedParent_commute_label γ.property hN a,
    repS3RegularWeightedData.ker_hamiltonian_completedParent γ hN⟩

/-- **Complete unequal-bond `Rep(S₃)` regular-module realization (`D = (1, 2, 1)`):**
all 15 Böhm--Nill--Szlachányi C\*-weak-Hopf axioms hold on `repS3RegularWeightedData`, no unweighted
(`w ≡ 1`) `JointMixedFusionData` extends `repS3RegularFusionBase`, and the completed weak-Hopf
parent Hamiltonian admits a single uniform spectral gap `δ > 0` across all `γ ∈ [0, 1]` and all
`N ≥ 2`. Source: Böhm--Nill--Szlachányi, Definitions 2.1 and 3.1; GLM23, Section 5 and Appendix B.
-/
theorem repS3Regular_completedParent_uniform_gap_and_bns :
    IsBNSWeakHopfData repS3RegularWeightedData.boundaryStar
      repS3RegularWeightedData.weakHopfRepresentation.pullThrough
      repS3RegularWeightedData.weakHopfRepresentation.integral ∧
    (¬ ∃ D : JointMixedFusionData 3 3 6 6 repS3Dim repS3Dim,
      D.w = (fun _ ↦ 1) ∧ D.toJointMixedFusionBase = repS3RegularFusionBase) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        (repS3RegularWeightedData.completedParent γ)).hamiltonian 0 δ) :=
  ⟨repS3Regular_isBNSWeakHopfData,
   not_exists_jointMixedFusionData_repS3Regular,
   repS3RegularWeightedData.exists_uniform_completedParent_gap⟩

end RepS3Instantiation

universe u

section RepS3EnlargedInstantiation

variable {d_enl : ℕ}

/-- **Exact enlarged completed weak-Hopf parent recovery and unweighted endpoint agreement on the
`Rep(S₃)` regular module** (`D = (1, 2, 1)`, `w = (1, 2, 1)`) along any physical isometry `J`.
Source: GLM23, Section 5 and Appendix B. -/
theorem repS3Regular_enlargedCompletedParent_eq_and_endpoints
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim 6 6 repS3Dim repS3Dim)) ℂ)
    (hJ : Jᴴ * J = 1) :
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedParentInteraction J γ) =
        repS3RegularWeightedData.enlargedParentInteraction J γ) ∧
    (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (repS3RegularWeightedData.enlargedParentInteraction J 0) =
      isometricInteractionExtension J
        (jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 0) ∧
    (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (repS3RegularWeightedData.enlargedParentInteraction J 1) =
      isometricInteractionExtension J
        (jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 1) ∧
    Continuous (fun γ : ℝ ↦
      (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (repS3RegularWeightedData.enlargedParentInteraction J γ)) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (repS3RegularWeightedData.enlargedParentInteraction J γ)).PosSemidef) :=
  ⟨fun _ hγ ↦ repS3RegularWeightedData.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ,
   repS3RegularWeightedData.enlargedNonunitalWeakHopfRep_completedParent_zero J hJ,
   repS3RegularWeightedData.enlargedNonunitalWeakHopfRep_completedParent_one J hJ,
   repS3RegularWeightedData.continuous_enlargedCompletedParent J hJ,
   fun _ hγ ↦ repS3RegularWeightedData.enlargedCompletedParent_posSemidef J hJ hγ⟩

/-- **Enlarged symmetry commutation, exact 3-dimensional periodic ground space, and ground
projection continuity on the `Rep(S₃)` regular module** across `[0, 1]` and `N ≥ 2`. -/
theorem repS3Regular_enlargedCompletedParent_commute_and_groundSpace
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim 6 6 repS3Dim repS3Dim)) ℂ)
    (hJ : Jᴴ * J = 1) (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian
      (mpo (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).tensor N) ∧
    (∀ a : Fin 3, Commute (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian
      (mpo (repS3RegularWeightedData.enlargedJointMPO J a) N)) ∧
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian) =
      (blockPeriodicMpvMapES
        (repS3RegularWeightedData.enlargedInterpolation J γ) N).range ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian)) = 3 ∧
    Continuous (fun t : unitInterval ↦
      (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedParentInteraction J t))).hamiltonian)
        ).starProjection) := by
  have : NeZero N := ⟨by omega⟩
  let W := repS3RegularWeightedData
  exact ⟨W.hamiltonian_enlargedCompletedParent_commute_total J hJ γ.property hN,
    fun a ↦ W.hamiltonian_enlargedCompletedParent_commute_label J hJ γ.property hN a,
    W.ker_hamiltonian_enlargedCompletedParent J hJ γ hN,
    W.finrank_ker_hamiltonian_enlargedCompletedParent J hJ γ hN,
    W.continuous_ker_hamiltonian_enlargedCompletedParent_starProjection J hJ hN⟩

/-- **Enlarged unequal-bond `Rep(S₃)` regular-module uniform gap, BNS axioms, and strict
enlargement nonunital obstruction:** combines all 15 Böhm--Nill--Szlachányi C\*-weak-Hopf axioms,
nonexistence of any unweighted (`w ≡ 1`) realization on `repS3RegularFusionBase`, a uniform `[0, 1]`
periodic gap `0 < δ ≤ 1` for all `N ≥ 2`, and impossibility of any unital `WeakHopfRepresentation`
realizing the lifted operator tensor whenever `J * Jᴴ ≠ 1`. -/
theorem repS3Regular_enlargedCompletedParent_uniform_gap_and_obstruction
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim 6 6 repS3Dim repS3Dim)) ℂ)
    (hJ : Jᴴ * J = 1) :
    IsBNSWeakHopfData repS3RegularWeightedData.boundaryStar
      repS3RegularWeightedData.weakHopfRepresentation.pullThrough
      repS3RegularWeightedData.weakHopfRepresentation.integral ∧
    (¬ ∃ D : JointMixedFusionData 3 3 6 6 repS3Dim repS3Dim,
      D.w = (fun _ ↦ 1) ∧ D.toJointMixedFusionBase = repS3RegularFusionBase) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian 0 δ) ∧
    (J * Jᴴ ≠ 1 → ∀ {H' : Type u} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H']
      [StarModule ℂ H']
      (U : WeakHopfRepresentation H' d_enl
        ((∑ a, repS3RegularWeightedData.χ₀ a) + (∑ a, repS3RegularWeightedData.χ₁ a))),
      (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).tensor ≠ U.tensor) :=
  ⟨repS3Regular_isBNSWeakHopfData,
   not_exists_jointMixedFusionData_repS3Regular,
   repS3RegularWeightedData.exists_uniform_enlargedCompletedParent_gap J hJ,
   fun hProj _ _ _ _ _ _ U ↦
     repS3RegularWeightedData.enlargedNonunitalWeakHopfRep_tensor_ne_unital J hJ hProj U⟩

/-- **Zero-padded spectator instantiation on the `Rep(S₃)` regular module:** on
`Fin ((24 + e₀) + e₁)`, recovers the padded weighted parent interaction on `[0, 1]` and lifted
unweighted endpoints at `γ = 0, 1`, commutes with total and per-label `Rep(S₃)` MPOs, preserves
the exact 3-dimensional periodic ground space, carries a uniform `[0, 1]` spectral gap `0 < δ ≤ 1`,
and obstructs every unital weak-Hopf realization whenever `0 < e₀ ∨ 0 < e₁`. -/
theorem repS3Regular_paddedCompletedParent_summary (e₀ e₁ : ℕ) :
    let J := commonFixedPointInclusion (jointMixedPhysicalDim 6 6 repS3Dim repS3Dim) e₀ e₁
    let Wp := repS3RegularWeightedData.paddedNonunitalWeakHopfRep e₀ e₁
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      Wp.completedParentMatrix 2 (repS3RegularWeightedData.enlargedParentInteraction J γ) =
        repS3RegularWeightedData.enlargedParentInteraction J γ) ∧
    Wp.completedParentMatrix 2 (repS3RegularWeightedData.enlargedParentInteraction J 0) =
      isometricInteractionExtension J
        (jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 0) ∧
    Wp.completedParentMatrix 2 (repS3RegularWeightedData.enlargedParentInteraction J 1) =
      isometricInteractionExtension J
        (jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 1) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N
          (Wp.completedParentMatrix 2
            (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian
        (mpo Wp.tensor N) ∧
      ∀ a : Fin 3, Commute (translationInvariant N
          (Wp.completedParentMatrix 2
            (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian
        (mpo (repS3RegularWeightedData.enlargedJointMPO J a) N)) ∧
    (∀ (γ : unitInterval) (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
          (Wp.completedParentMatrix 2
            (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian) =
        (blockPeriodicMpvMapES
          (repS3RegularWeightedData.enlargedInterpolation J γ) N).range ∧
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
          (Wp.completedParentMatrix 2
            (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian)) =
        3) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        (Wp.completedParentMatrix 2
          (repS3RegularWeightedData.enlargedParentInteraction J γ))).hamiltonian 0 δ) ∧
    (0 < e₀ ∨ 0 < e₁ → ∀ {H' : Type u} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H']
      [StarModule ℂ H']
      (U : WeakHopfRepresentation H' ((jointMixedPhysicalDim 6 6 repS3Dim repS3Dim + e₀) + e₁)
        ((∑ a, repS3RegularWeightedData.χ₀ a) + (∑ a, repS3RegularWeightedData.χ₁ a))),
      Wp.tensor ≠ U.tensor) :=
  ⟨fun _ hγ ↦ repS3RegularWeightedData.paddedNonunitalWeakHopfRep_completedParent_eq e₀ e₁ hγ,
   repS3RegularWeightedData.paddedNonunitalWeakHopfRep_completedParent_zero e₀ e₁,
   repS3RegularWeightedData.paddedNonunitalWeakHopfRep_completedParent_one e₀ e₁,
   fun _ hγ _ hN ↦
     ⟨repS3RegularWeightedData.hamiltonian_paddedCompletedParent_commute_total e₀ e₁ hγ hN,
      fun a ↦ repS3RegularWeightedData.hamiltonian_paddedCompletedParent_commute_label
        e₀ e₁ hγ hN a⟩,
   fun γ _ hN ↦
     ⟨repS3RegularWeightedData.ker_hamiltonian_paddedCompletedParent e₀ e₁ γ hN,
      repS3RegularWeightedData.finrank_ker_hamiltonian_enlargedCompletedParent
        _ (commonFixedPointInclusion_isometry ..) γ hN⟩,
   repS3RegularWeightedData.exists_uniform_paddedCompletedParent_gap e₀ e₁,
   fun he _ _ _ _ _ _ U ↦
     repS3RegularWeightedData.paddedNonunitalWeakHopfRep_tensor_ne_unital e₀ e₁ he U⟩

end RepS3EnlargedInstantiation

end MPSTensor.MPOSymmetry
