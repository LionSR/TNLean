/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.ParentHamiltonian.Periodic.PeriodicBlockFamilyParentInteractionGap
import TNLean.MPS.ParentHamiltonian.Interaction.PrimitiveFamilyIntersection
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.ParentHamiltonian.Stationary.FaithfulParentGroundStates

/-!
# Constructed parent interactions for faithful stationary generators

A normalized tensor with a faithful stationary matrix has a finite periodic
presentation of every boundary space. The periodic family intersection
therefore constructs an exact canonical parent interaction for the original
tensor. Neither an interaction nor an eventual kernel identity is supplied.

**Scope restriction (supplied stationary generators):** The theorems in this
module take a normalized tensor and a faithful stationary matrix as input.
Constructing minimal faithful generators from an arbitrary raw GVBS
boundary-limit presentation is formalized in `BoundaryLimitNormalization`,
`MinimalAuxiliaryAlgebra`, and `GVBSMinimalGenerators`; see
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.

Source context: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2,
Section 3, lines 1394--1483, Lemma existenceinteraction, lines 2195--2230,
and Section 6, lines 2649--2675.
-/

@[expose] public section

open MPTensor

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {d D : ℕ}

/-- Faithful stationary normalized generators have, for every sufficiently large interaction
range and every volume at least that range, the boundary space as the kernel of the Hamiltonian
of the parent interaction on the open chain. No irreducibility, periodicity, or kernel identity
is supplied. Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1, Lemma
existenceinteraction, lines 2195--2230, in the supplied generating-data setting. -/
theorem exists_ker_hamiltonian_parentChainInteraction_of_leftCanonical_of_posDef_fixedPoint
    [NeZero D] (A : MPSTensor d D) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : Kraus.map A ρ = ρ) :
    ∃ R₀, 0 < R₀ ∧ ∀ R N, R₀ ≤ R → R ≤ N →
      LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) =
        ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  let _ : NeZero d := ⟨hA.physDim_ne_zero⟩
  obtain ⟨b, _hb, dim, _hdim, B, _V, m, hPeriodic, _hV, _hSum, _hOrth,
    _hInt, _hCoInt, _hCorner, hGS⟩ :=
    exists_periodic_groundSpaceDecomposition_of_leftCanonical_of_posDef_fixedPoint
      A hA hρ hFix
  obtain ⟨R₀, hR₀, hKernel⟩ := exists_ker_hamiltonian_parentChainInteraction_of_periodic_family
    (fun _ => 1) B (fun _ => one_ne_zero) m hPeriodic
  refine ⟨R₀, hR₀, fun R N hR hN => ?_⟩
  rw [hamiltonian_parentChainInteraction_eq_of_map_groundSpace_eq (hGS R) N, hKernel R N hR hN]
  exact (hGS N).symm

/-! ### The open-chain interaction Hamiltonians -/

/-- Faithful stationary normalized generators have a positive semidefinite local matrix, the
matrix of the canonical parent interaction, whose open-chain translates have the original
boundary space as kernel at every volume at least its range. Source: Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.1 and Lemma existenceinteraction, in the supplied
generating-data setting. -/
theorem exists_posSemidef_ker_hamiltonian_chainTranslates_of_leftCanonical_of_posDef_fixedPoint
    [NeZero D] (A : MPSTensor d D) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : Kraus.map A ρ = ρ) :
    ∃ R : ℕ, 0 < R ∧ ∃ h : Matrix (Cfg d R) (Cfg d R) ℂ,
      h.PosSemidef ∧ ∀ N, R ≤ N →
        LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
          ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  obtain ⟨R, hR, hKernel⟩ :=
    exists_ker_hamiltonian_parentChainInteraction_of_leftCanonical_of_posDef_fixedPoint
      A hA hρ hFix
  exact ⟨R, hR, LinearMap.toMatrix' (parentInteraction A R),
    posSemidef_toMatrix'_parentInteraction A R, fun N hN => hKernel R N le_rfl hN⟩

end MPSTensor
