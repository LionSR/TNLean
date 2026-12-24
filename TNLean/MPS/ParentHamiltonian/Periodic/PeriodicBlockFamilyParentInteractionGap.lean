/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.GaugePhaseRepresentatives
import TNLean.MPS.ParentHamiltonian.Periodic.PeriodicFamilyInteractionCriterion
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicGroundSpaceIndependence
import TNLean.MPS.ParentHamiltonian.Interaction.PrimitiveFamilyIntersection
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.JointGroundSpaceIntersection

/-!
# Canonical interactions for periodic families

A finite weighted family of normalized periodic tensors admits a canonical
parent interaction with exact joint open ground spaces at every sufficiently
large volume. Equivalent sectors can be discarded without changing any
finite ground space. The selected inequivalent family has independent middle
spaces on sufficiently large original intervals, so its individual one-step
intersection identities combine to give the joint identity.

The finite family may be empty.

**Scope restriction (tensor presentation):** The statement concerns finite
weighted families of normalized periodic tensors. The passage from a general
GVBS presentation to such a family is described in
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 4, Proposition
forintersection, Lemma existenceinteraction, Theorems 1.1--1.2, and
Section 6, lines 2649--2675.
-/

@[expose] public section

open MPTensor

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {d b : ℕ} [NeZero d] {D : Fin b → ℕ}

/-- A finite weighted family of normalized periodic tensors has, for every sufficiently large
interaction range and every volume at least that range, the joint boundary space as the kernel
of the Hamiltonian of the parent interaction on the open chain. Source: Nachtergaele,
arXiv:cond-mat/9410110, Section 4, Proposition forintersection, and Lemma existenceinteraction.
Equivalent sectors are selected internally with equality at every length. -/
theorem exists_ker_hamiltonian_parentChainInteraction_of_periodic_family
    (μ : Fin b → ℂ) (A : ∀ j, MPSTensor d (D j)) (hμ : ∀ j, μ j ≠ 0)
    (m : Fin b → ℕ) (hPeriodic : ∀ j, IsPeriodic (m j) (A j)) :
    ∃ R₀, 0 < R₀ ∧ ∀ R N, R₀ ≤ R → R ≤ N →
      LinearMap.ker (Matrix.toEuclideanLin
        (parentChainInteraction (toTensorFromBlocks μ A) R N).hamiltonian) =
        ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap) := by
  obtain ⟨g, sel, _, hDistinct, _, hJoint⟩ := exists_gaugePhase_representatives μ A hμ
  have hP := fun j => hPeriodic (sel j)
  let B := fun j => A (sel j)
  have hIndep := eventually_map_groundSpace_iSupIndep_of_isPeriodic B
    (fun j => m (sel j)) hP hDistinct
  obtain ⟨R₀, hR₀, hKernel⟩ :=
    exists_ker_hamiltonian_parentChainInteraction_of_periodic_family_independence
      (fun _ => 1) B (fun _ => one_ne_zero) (fun j => m (sel j)) hP
      (hIndep.mono fun n hn => (groundSpace_iSupIndep_iff_map_groundSpace_iSupIndep B n).mpr hn)
  refine ⟨R₀, hR₀, fun R N hR hRN => ?_⟩
  rw [hamiltonian_parentChainInteraction_eq_of_map_groundSpace_eq (hJoint R) N, hJoint N]
  exact hKernel R N hR hRN

end MPSTensor
