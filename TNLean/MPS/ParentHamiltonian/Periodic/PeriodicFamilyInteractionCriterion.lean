/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.Interaction.PrimitiveFamilyIntersection
import TNLean.MPS.ParentHamiltonian.Blocking.BlockedQuasiLocalGap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockFamilyPresentation
import TNLean.MPS.CanonicalForm.BNT.Separation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace

/-!
# Periodic-family commutator gaps and interaction criterion

A positive finite-range interaction whose eventual open-chain kernels are
the joint boundary spaces of a periodic tensor or a finite weighted periodic
tensor family has one positive commutator gap in every pure zero-energy state,
for every centered local observable and along arbitrary diverging boundary
margins.

Individual normalized periodic tensors also have the one-step intersection
property on all sufficiently large original intervals. If the original
middle ground spaces of a finite family are eventually independent, the
geometric joint-intersection criterion combines those identities. Contiguous
iteration constructs a positive canonical interaction with exact open kernels
and a common infinite-volume commutator gap in every pure zero-energy state.

**Scope restriction (periodic MPS presentations):**
`MPSTensor.exists_pos_quasiLocalCommutator_limit_gap_of_periodic_family` and
`MPSTensor.IsPeriodic.exists_pos_quasiLocalCommutator_limit_gap_of_eventual_kernel`
begin with an explicit periodic tensor or finite periodic MPS family and its
eventual original open-chain kernel identity. Identifying a general periodic
GVBS presentation with these tensor data and finite support spaces remains
separate; see
`docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex`. No
finite-volume gap in other residue classes is asserted.

**Scope restriction (periodic-family independence criterion):** In `MPSTensor`,
`exists_ker_hamiltonian_parentChainInteraction_of_periodic_family_independence`,
`exists_posSemidef_ker_hamiltonian_chainTranslates_of_periodic_family_independence`,
and
`exists_positive_parent_interaction_quasiLocalCommutator_gap_of_periodic_family_independence`
explicitly assume eventual independence of the original family middle spaces.
This is a sufficient criterion, not the unrestricted periodic-family
existence theorem. Repeated equivalent sectors must first be removed by an
exact support-preserving selection before deriving this hypothesis.
The passage from general GVBS states to tensor support data also remains
separate; see `docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex`.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 4, Proposition
forintersection, Lemma existenceinteraction, Theorems 1.1--1.2, site grouping
at lines 825--836, and Section 6, lines 2649--2675; DCCSP17,
arXiv:1708.00029, Lemma `lem:blocking-arbitrary`, lines 434--451.
-/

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
    (fun _ => one_ne_zero) ρ hP hρ hDistinct.forall_ne_transport hJoint h hR hh hker

end MPSTensor

end

section

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {D m R : ℕ}

/-- One positive constant bounds the literal infinite-volume commutator energy
in every pure zero-energy state of the original periodic tensor presentation.
The primitive sectors, faithful densities, and grouped interaction are derived
inside the proof. The same constant applies along every filter for which
both margins diverge.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2,
lines 933--947, and Section 6, lines 2649--2675. -/
theorem IsPeriodic.exists_pos_quasiLocalCommutator_limit_gap_of_eventual_kernel
    {A : MPTensor α (Fin D)} (hA : IsPeriodic m A)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hR : 0 < R) (hh : h.PosSemidef)
    (hker : ∀ᶠ N : ℕ in atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
        ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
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
  let : NeZero m := ⟨Nat.ne_of_gt hA.period_pos⟩
  obtain ⟨g, _hg, dim, hdim, B, ρ, hP, hρ, hDistinct, hJoint⟩ :=
    hA.exists_inequivalent_primitive_groundStatePresentation
  let : ∀ j, NeZero (dim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
  exact exists_pos_quasiLocalCommutator_limit_gap_of_blocked_primitive_family
    A (fun _ => 1) B (fun _ => one_ne_zero) ρ hP hρ hDistinct.forall_ne_transport hJoint h hR hh
    hker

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

/-- A periodic family with eventually independent original middle spaces
admits a positive semidefinite local matrix, the matrix of the canonical parent interaction,
whose open-chain translates have the joint boundary spaces as kernels.
Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma existenceinteraction,
in the explicitly stated periodic-family independence criterion. -/
theorem exists_posSemidef_ker_hamiltonian_chainTranslates_of_periodic_family_independence
    (μ : Fin b → ℂ) (A : ∀ j, MPSTensor d (D j)) (hμ : ∀ j, μ j ≠ 0)
    (m : Fin b → ℕ) (hPeriodic : ∀ j, IsPeriodic (m j) (A j))
    (hIndep : ∀ᶠ n in atTop, iSupIndep (fun j => groundSpace (A j) n)) :
    ∃ R : ℕ, 0 < R ∧ ∃ h : Matrix (Cfg d R) (Cfg d R) ℂ,
      h.PosSemidef ∧ ∀ N : ℕ, R ≤ N →
        LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
          ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap) := by
  obtain ⟨R, hR, hKernel⟩ :=
    exists_ker_hamiltonian_parentChainInteraction_of_periodic_family_independence
      μ A hμ m hPeriodic hIndep
  exact ⟨R, hR, LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks μ A) R),
    posSemidef_toMatrix'_parentInteraction _ R, fun N hN => hKernel R N le_rfl hN⟩

/-- Eventual middle-space independence constructs one canonical interaction
and a common literal infinite-volume commutator gap for all pure zero-energy
states of a periodic family. The constant precedes all states, local
observables, filters, and interval margins. Source: Nachtergaele,
arXiv:cond-mat/9410110, Theorems 1.1--1.2 and Section 6, in the stated
periodic-family independence criterion. -/
theorem exists_positive_parent_interaction_quasiLocalCommutator_gap_of_periodic_family_independence
    (μ : Fin b → ℂ) (A : ∀ j, MPSTensor d (D j)) (hμ : ∀ j, μ j ≠ 0)
    (m : Fin b → ℕ) (hPeriodic : ∀ j, IsPeriodic (m j) (A j))
    (hIndep : ∀ᶠ n in atTop, iSupIndep (fun j => groundSpace (A j) n)) :
    ∃ R : ℕ, 0 < R ∧ ∃ h : Matrix (Cfg d R) (Cfg d R) ℂ,
      h.PosSemidef ∧
      (∀ N : ℕ, R ≤ N →
        LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
          ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap)) ∧
    ∃ γ : ℝ, 0 < γ ∧
      ∀ φ : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ,
        φ ∈ parentGroundStateFace h → IsPureQuasiLocalState (Fin d) φ →
        ∀ (a : ℤ) {k : ℕ} (X : Matrix (Cfg d k) (Cfg d k) ℂ),
          0 < k → φ (quasiLocalIntervalObservable (Fin d) a k X) = 0 →
          ∀ {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ},
            Tendsto ℓ f atTop → Tendsto r f atTop →
          ∃ e : ℂ, Tendsto (fun n => φ
            (star (quasiLocalIntervalObservable (Fin d) a k X) *
              (quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                  ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian) *
                quasiLocalIntervalObservable (Fin d) a k X -
                quasiLocalIntervalObservable (Fin d) a k X *
                  quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                    ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian)))) f (𝓝 e) ∧
            (γ : ℂ) * φ (star (quasiLocalIntervalObservable (Fin d) a k X) *
              quasiLocalIntervalObservable (Fin d) a k X) ≤ e := by
  obtain ⟨R, hR, h, hh, hKernel⟩ :=
    exists_posSemidef_ker_hamiltonian_chainTranslates_of_periodic_family_independence
      μ A hμ m hPeriodic hIndep
  have hEventual := (eventually_ge_atTop R).mono fun N hN => hKernel N hN
  obtain ⟨γ, hγ, hGap⟩ := exists_pos_quasiLocalCommutator_limit_gap_of_periodic_family
    μ A hμ m hPeriodic h hR hh hEventual
  exact ⟨R, hR, h, hh, hKernel, γ, hγ, hGap⟩

end MPSTensor

end
