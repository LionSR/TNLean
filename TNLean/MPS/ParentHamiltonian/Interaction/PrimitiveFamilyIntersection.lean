/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.JointGroundSpaceIntersection
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicGroundSpaceIndependence
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicOpenIntersection
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
public import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
public import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
public import QICLean.Spectral.Gap.PositiveComparisonGap
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Joint intersections from support-space independence

If the middle support spaces of finitely many tensors are eventually
independent, the geometric joint-intersection criterion combines the
individual one-step intersection identities of the tensors into the joint
identity. No simultaneous word span is assumed, and the weighted direct sum
need be neither irreducible nor injective.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 4, Proposition
forintersection, Lemmas disjoint and intersectionequivalence, and
Lemma existenceinteraction in Section 5, equations (3.10)--(3.13).

It also contains the following results.

* `MPSTensor.toMatrix'_parentInteraction_eq_of_map_groundSpace_eq`,
  `MPSTensor.hamiltonian_parentChainInteraction_eq_of_map_groundSpace_eq`: canonical interactions
  determined by their local support.
* `exists_posSemidef_eq_toMatrix'_parentInteraction_of_ker_hamiltonian_parentChainInteraction`
  (in `MPSTensor`):
  the positive canonical interaction from exact open kernels.
-/

@[expose] public section

open MPTensor

section OpenInteraction

/-!
## The positive canonical interaction from exact open kernels

An exact kernel identity for the canonical range-\(R\) open Hamiltonian gives
an explicit positive local interaction with those same open kernels. The
witness is recorded as the canonical projection matrix itself. This equality
retains the literal local support when subsequent gap and state arguments
use the constructed interaction.

Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma `existenceinteraction`,
lines 2195--2230, the orthogonal-complement construction of the interaction.
-/

open scoped ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D R : ℕ}

open ManyBody.Interaction (chainTranslates) in
/-- Exact kernels of the Hamiltonians of the parent interaction on the open chain give a positive
semidefinite interaction equal to the matrix of the canonical parent interaction, with the same
kernels at every volume at least its range. Source: Nachtergaele, arXiv:cond-mat/9410110,
Lemma `existenceinteraction`, lines 2195--2230. -/
theorem exists_posSemidef_eq_toMatrix'_parentInteraction_of_ker_hamiltonian_parentChainInteraction
    (A : MPTensor α (Fin D))
    (hKernel : ∀ N, R ≤ N →
      LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) =
        ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    ∃ h : Matrix (Fin R → α) (Fin R → α) ℂ,
      h = LinearMap.toMatrix' (parentInteraction A R) ∧ h.PosSemidef ∧
      ∀ N, R ≤ N →
        LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
          ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) :=
  ⟨LinearMap.toMatrix' (parentInteraction A R), rfl, posSemidef_toMatrix'_parentInteraction A R,
    hKernel⟩

end MPSTensor

end OpenInteraction

section PrimitiveFamilyIntersection

open Filter
open scoped Matrix BigOperators ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α]

variable {ι : Type*} [Finite ι] {dim : ι → ℕ}

omit [DecidableEq α] [Fintype α] in
/-- Eventual middle-space independence and the individual eventual one-step
intersection identities imply the eventual joint intersection identity.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 4, Proposition
forintersection and Lemma intersectionequivalence. -/
theorem eventually_iSup_groundSpace_restriction_intersection_of_independent_middle [Finite α]
    (A : ∀ j, MPTensor α (Fin (dim j)))
    (hIndep : ∀ᶠ n in atTop, iSupIndep (fun j => groundSpace (A j) n))
    (hInter : ∀ j, ∀ᶠ n in atTop,
      ((⨅ b : α, (groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
        ⨅ a : α, (groundSpace (A j) (n + 1)).comap (restrictFirstₗ a)) =
        groundSpace (A j) (n + 2)) :
    ∀ᶠ n in atTop,
      ((⨅ b : α, (⨆ j, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
        ⨅ a : α, (⨆ j, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a)) =
        ⨆ j, groundSpace (A j) (n + 2) := by
  have : Fintype α := Fintype.ofFinite α
  filter_upwards [hIndep, Filter.eventually_all.mpr hInter] with n hn hStep
  exact iSup_groundSpace_eq_restriction_intersection_of_middle_independent A hn hStep

end MPSTensor

end PrimitiveFamilyIntersection

section CanonicalGroundSpaceTransport

/-!
## Canonical interactions determined by their local support

Equal local boundary spaces determine equal canonical interaction matrices
and equal open Hamiltonians. The tensors may have different bond dimensions.
Only the physical support space enters the canonical projection.

Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma `existenceinteraction`,
lines 2195--2230, the orthogonal-complement construction of the interaction.
-/

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {DA DB R : ℕ} {A : MPTensor α (Fin DA)}
    {B : MPTensor α (Fin DB)}

/-- Equal local support spaces give equal canonical interaction matrices,
also for tensors of different bond dimensions. Source: Nachtergaele,
arXiv:cond-mat/9410110, Lemma `existenceinteraction`, lines 2195--2230. -/
theorem toMatrix'_parentInteraction_eq_of_map_groundSpace_eq
    (h : ((groundSpace A R).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) = ((groundSpace B
        R).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    LinearMap.toMatrix' (parentInteraction A R) = LinearMap.toMatrix' (parentInteraction B R) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_toMatrix'_parentInteraction, toEuclideanLin_toMatrix'_parentInteraction, h]

/-- Equal local support spaces give equal Hamiltonians of the parent interaction on the open
chain at every volume, independently of the bond dimensions. Source: Nachtergaele,
arXiv:cond-mat/9410110, Lemma `existenceinteraction`, lines 2195--2230. -/
theorem hamiltonian_parentChainInteraction_eq_of_map_groundSpace_eq
    (h : ((groundSpace A R).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) = ((groundSpace B
        R).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) (N : ℕ) :
    (parentChainInteraction A R N).hamiltonian = (parentChainInteraction B R N).hamiltonian := by
  have hP : parentInteraction A R = parentInteraction B R := by
    simp only [parentInteraction, h]
  unfold parentChainInteraction
  rw [hP]

end MPSTensor

end CanonicalGroundSpaceTransport
