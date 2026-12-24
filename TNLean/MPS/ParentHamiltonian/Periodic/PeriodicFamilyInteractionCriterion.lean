/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.InstanceShortcuts
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalParentGroundStateFace
public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.ParentHamiltonian.Interaction.PrimitiveFamilyIntersection
import TNLean.MPS.ParentHamiltonian.Blocking.BlockedQuasiLocalGap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockFamilyPresentation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicOpenIntersection
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian

/-!
# Periodic-family commutator gaps and interaction criterion

A positive finite-range interaction whose eventual open-chain kernels are the
joint boundary spaces of a finite weighted periodic tensor family has one
positive commutator gap in every pure zero-energy state, for every centered
local observable and along arbitrary diverging boundary margins.

Individual normalized periodic tensors also have the one-step intersection
property on all sufficiently large original intervals. If the middle ground
spaces of a finite family are eventually independent, the geometric
joint-intersection criterion combines those identities, and contiguous
iteration gives the exact open kernels of the canonical interaction.

**Scope restriction (periodic MPS presentations):** The statements begin with
an explicit finite periodic MPS family. The passage from a general GVBS
presentation to such a family is described in
`docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex`.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 4, Proposition
forintersection, Lemma existenceinteraction, Theorems 1.1--1.2, site grouping
at lines 825--836, and Section 6, lines 2649--2675; DCCSP17,
arXiv:1708.00029, Lemma `lem:blocking-arbitrary`, lines 434--451.
-/

@[expose] public section

open MPTensor

section

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {b R : ℕ} {D : Fin b → ℕ}

/-- The eventual original joint kernel of a finite weighted periodic family
gives one positive literal commutator gap for all pure zero-energy states and
all centered original local observables. The common blocking length and the
primitive faithful inequivalent sectors are derived internally.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, lines 933--947,
and Section 6, lines 2649--2675; DCCSP17, arXiv:1708.00029,
Lemma lem:blocking-arbitrary, lines 434--451. -/
theorem exists_pos_quasiLocalCommutator_limit_gap_of_periodic_family
    (μ : Fin b → ℂ) (A : ∀ j, MPTensor α (Fin (D j))) (hμ : ∀ j, μ j ≠ 0)
    (m : Fin b → ℕ) (hPeriodic : ∀ j, IsPeriodic (m j) (A j))
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hR : 0 < R) (hh : h.PosSemidef)
    (hker : ∀ᶠ N : ℕ in atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
        ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ φ : QuasiLocalAlgebra α →L[ℂ] ℂ,
        φ ∈ parentGroundStateFace h → IsPureQuasiLocalState α φ →
        ∀ (a : ℤ) {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ),
          0 < k → φ (quasiLocalIntervalObservable α a k X) = 0 →
          ∀ {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ},
            Tendsto ℓ f atTop → Tendsto r f atTop →
          ∃ e : ℂ, Tendsto (fun n => φ
            (star (quasiLocalIntervalObservable α a k X) *
              (quasiLocalIntervalObservable α (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                  ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian) *
                quasiLocalIntervalObservable α a k X -
                quasiLocalIntervalObservable α a k X *
                  quasiLocalIntervalObservable α (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                    ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian)))) f (𝓝 e) ∧
            (γ : ℂ) * φ (star (quasiLocalIntervalObservable α a k X) *
              quasiLocalIntervalObservable α a k X) ≤ e := by
  obtain ⟨L, hL, g, E, hE, B, ρ, hP, hρ, hDistinct, hJoint⟩ :=
    exists_primitive_blockFamilyPresentation_of_isPeriodic μ A hμ m hPeriodic
  let : NeZero L := ⟨Nat.ne_of_gt hL⟩
  let : ∀ j, NeZero (E j) := fun j => ⟨Nat.ne_of_gt (hE j)⟩
  exact exists_pos_quasiLocalCommutator_limit_gap_of_blocked_primitive_family
    (toTensorFromBlocks μ A) (fun _ => 1) B
    (fun _ => one_ne_zero) ρ hP hρ hDistinct hJoint h hR hh hker

end MPSTensor

end

section

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {d b : ℕ} [NeZero d] {D : Fin b → ℕ}

/-- Eventual independence of the original middle ground spaces of a periodic
family gives, for every sufficiently large interaction range and every volume at least
that range, the joint boundary space as the kernel of the Hamiltonian of the parent
interaction on the open chain. Source: Nachtergaele,
arXiv:cond-mat/9410110, Section 4, Proposition forintersection, and
Lemma existenceinteraction. Independence remains an explicit hypothesis. -/
theorem exists_ker_hamiltonian_parentChainInteraction_of_periodic_family_independence
    (μ : Fin b → ℂ) (A : ∀ j, MPSTensor d (D j)) (hμ : ∀ j, μ j ≠ 0)
    (m : Fin b → ℕ) (hPeriodic : ∀ j, IsPeriodic (m j) (A j))
    (hIndep : ∀ᶠ n in atTop, iSupIndep (fun j => groundSpace (A j) n)) :
    ∃ R₀, 0 < R₀ ∧ ∀ R N, R₀ ≤ R → R ≤ N →
      LinearMap.ker (Matrix.toEuclideanLin
        (parentChainInteraction (toTensorFromBlocks μ A) R N).hamiltonian) =
        ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap) := by
  apply exists_ker_hamiltonian_parentChainInteraction_eq_map_groundSpace_of_eventually_intersection
  have hStep := eventually_iSup_groundSpace_restriction_intersection_of_independent_middle
    A hIndep (fun j => (hPeriodic j).exists_eventually_groundSpace_restriction_intersection.elim
      fun n₀ hn₀ => (eventually_ge_atTop n₀).mono fun n hn => hn₀ n hn)
  filter_upwards [hStep] with n hn
  simpa only [groundSpace_toTensorFromBlocks_eq_iSup μ A hμ] using hn

end MPSTensor

end
