/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceMapContinuity
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import QICLean.ManyBody.Hamiltonian.KernelGap
import TNLean.MPS.Tensor.GroundSpace.UniqueGroundState

/-!
# The periodic ground line of an injective tensor

For an injective one-site tensor and every periodic chain of length at least
two, the ground space of the two-site parent interaction is the line spanned
by the nonzero matrix product vector.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

open scoped Topology

/-- The periodic MPS vector, viewed in the Euclidean configuration Hilbert
space, varies continuously with a continuous tensor family. -/
theorem continuous_mpvES_family
    {X : Type*} [TopologicalSpace X] {α : Type*} [Finite α] {D : ℕ}
    (A : X → MPTensor α (Fin D)) (hA : Continuous A) (N : ℕ) :
    Continuous fun x =>
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm (mpv (A x)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e := EuclideanSpace.equiv (Fin N → α) ℂ
  apply e.symm.continuous.comp
  apply continuous_pi
  intro σ
  have hTrace := (continuous_evalWord_family A hA (List.ofFn σ)).matrix_trace
  convert hTrace using 1
  ext x
  rfl

/-! ### The parent interaction on the ring -/

/-- The kernel of the Hamiltonian of the two-site parent interaction on the ring is the line
spanned by the periodic vector when the tensor is one-site injective and the chain has at
least two sites. -/
theorem ker_hamiltonian_parentRingInteraction_two_eq_span_mpv
    {α : Type*} [Fintype α] [DecidableEq α] {D N : ℕ} [NeZero D] (A : MPTensor α (Fin D))
    (hA : Kraus.IsInjective A) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin (parentRingInteraction A 2 N).hamiltonian) =
      ℂ ∙ (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm (mpv A) := by
  have : NeZero N := ⟨by omega⟩
  rw [← ManyBody.groundSpace_zero,
    groundSpace_hamiltonian_parentRingInteraction_eq_map_ker,
    ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace A (by omega : 0 < N) hN,
    chainGroundSpace_eq_mpvSubmodule hA (by norm_num : 1 < 2) hN, mpvSubmodule,
    Submodule.map_span, Set.image_singleton]
  rfl

/-- For a one-site injective tensor, zero is an eigenvalue of the Hamiltonian of the two-site
parent interaction on every ring of at least two sites: the periodic vector is a nonzero
zero-energy vector. -/
theorem groundSpace_hamiltonian_parentRingInteraction_two_ne_bot
    {α : Type*} [Fintype α] [DecidableEq α] {D N : ℕ} [NeZero D] (A : MPTensor α (Fin D))
    (hA : Kraus.IsInjective A) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.groundSpace (parentRingInteraction A 2 N).hamiltonian 0 ≠ ⊥ := by
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.groundSpace_zero, ker_hamiltonian_parentRingInteraction_two_eq_span_mpv A hA hN,
    Ne, Submodule.span_singleton_eq_bot, LinearEquiv.map_eq_zero_iff]
  exact mpv_ne_zero_of_isNBlkInjective (Kraus.isNBlkInjective_one_of_isInjective hA)
    one_pos (by omega)

end MPSTensor
