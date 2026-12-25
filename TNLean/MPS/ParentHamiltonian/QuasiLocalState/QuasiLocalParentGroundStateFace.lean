/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.State.StateSpace
public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableQuasiLocalState
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalDeformation
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalParentExpectation
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace

/-!
# Zero-energy states for positive parent interactions

Consider all normalized positive norm-one state functionals whose expectation
vanishes on every translate of a fixed local interaction. This set is convex;
when the interaction is positive, it is a face of the full state space.
The constructed MPS state belongs to this set whenever the interaction
annihilates its local MPS space. In particular, a parent interaction of a
weighted block tensor annihilates the support of every normalized sector.
No translation invariance is assumed in defining the face or its constituents.

Source: Nachtergaele, arXiv:cond-mat/9410110, lines 854--887 and Theorem 1.1;
CPGSV21, arXiv:2011.12127, lines 1996--1999. These are face and membership
properties, not a classification of all states in the face.

## The generated state has zero canonical parent energy

The quasi-local state determined by stationary normalized generating data
has zero energy for the canonical projection onto the local boundary-space
complement. This holds for every range, without faithfulness, irreducibility,
primitivity, or purity.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1 and Lemma
existenceinteraction, lines 2195--2230.
-/

@[expose] public section

open MPTensor

section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
open SpinChain

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {R : ℕ}

/-- The normalized positive states of zero expectation on every translate of
one local interaction. Source: Nachtergaele, arXiv:cond-mat/9410110,
lines 854--887, the zero-energy state face. -/
def parentGroundStateFace (h : Matrix (Fin R → α) (Fin R → α) ℂ) :
    Set (QuasiLocalAlgebra α →L[ℂ] ℂ) :=
  {φ | φ ∈ quasiLocalStateSpace α ∧
    ∀ a : ℤ, φ (quasiLocalIntervalObservable α a R h) = 0}

/-- The interaction `h` has the infinite-volume gap `γ` in every pure zero-energy state `φ`. For
every observable `X` on finitely many consecutive sites with `φ X = 0`, the energies
`φ (X* [H, X])` of the Hamiltonians of the finite intervals around `X` converge when both margins
`n.1` and `n.2` tend to infinity, and the limit is at least `γ * φ (X* X)`. The double limit implies
the limit along every exhaustion with diverging margins.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, lines 933--947. -/
def HasPureCommutatorGap (h : Matrix (Fin R → α) (Fin R → α) ℂ) (γ : ℝ) : Prop :=
  ∀ φ ∈ parentGroundStateFace h, IsPureQuasiLocalState α φ →
    ∀ (a : ℤ) {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ),
      0 < k → φ (quasiLocalIntervalObservable α a k X) = 0 →
      let B := quasiLocalIntervalObservable α a k X
      let H (n : ℕ × ℕ) := quasiLocalIntervalObservable α (a - (n.1 : ℤ)) ((n.1 + k) + n.2)
        (ManyBody.Interaction.chainTranslates R ((n.1 + k) + n.2) h).hamiltonian
      ∃ e : ℂ, Filter.Tendsto (fun n ↦ φ (star B * (H n * B - B * H n)))
        (Filter.atTop ×ˢ Filter.atTop) (nhds e) ∧ (γ : ℂ) * φ (star B * B) ≤ e

/-- The zero-energy state set is convex over the real numbers.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 854--887. -/
theorem convex_parentGroundStateFace (h : Matrix (Fin R → α) (Fin R → α) ℂ) :
    Convex ℝ (parentGroundStateFace h) := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨convex_quasiLocalStateSpace hφ.1 hψ.1 ha hb hab, fun x => ?_⟩
  simp only [add_apply, smul_apply, hφ.2 x, hψ.2 x, smul_zero, zero_add]

/-- For a positive local interaction, its zero-energy state set is a face
of the full state space. No translation invariance is imposed on the states.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 860--887. -/
theorem isExtreme_parentGroundStateFace
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hpos : h.PosSemidef) :
    IsExtreme ℝ (quasiLocalStateSpace α) (parentGroundStateFace h) := by
  obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos.nonneg
  refine ⟨fun φ hφ => hφ.1, ?_⟩
  intro φ hφ ψ hψ ω hω hseg
  rw [openSegment_eq_image] at hseg
  obtain ⟨t, ht, hdecomp⟩ := hseg
  refine ⟨hφ, fun a => ?_⟩
  have hzero : ω (star (quasiLocalIntervalObservable α a R Y) *
      quasiLocalIntervalObservable α a R Y) = 0 := by
    simpa only [map_mul, map_star] using hω.2 a
  simpa only [map_mul, map_star] using
    quasiLocalState_left_apply_eq_zero_of_convex_decomposition φ ψ ω hφ hψ
      ht.1 ht.2 hdecomp (quasiLocalIntervalObservable α a R Y) hzero
/-- The constructed state has zero energy when the local interaction
annihilates its finite-interval MPS space. Primitivity is unnecessary.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1 and
local support equations (3.1)--(3.2b). -/
theorem quasiLocalExpectation_mem_parentGroundStateFace_of_map_groundSpace_le_ker
    {D : ℕ} (A : MPTensor α (Fin D)) (hTP : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (hfix : Kraus.mapLM A ρ = ρ) (htr : Matrix.trace ρ ≠ 0)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hX : ((groundSpace A R).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
        (Matrix.toEuclideanLin h)) :
    quasiLocalExpectation A hTP hρ hfix htr ∈ parentGroundStateFace h := by
  refine ⟨quasiLocalExpectation_isState A hTP hρ hfix htr, ?_⟩
  exact fun a => quasiLocalExpectation_interval_eq_zero_of_map_groundSpace_le_ker
    A hTP hρ hfix htr a h hX

/-- Each normalized sector state belongs to the zero-energy face of every
parent interaction of the weighted block tensor with nonzero coefficients.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1;
CPGSV21, arXiv:2011.12127, lines 1996--1999. -/
theorem quasiLocalExpectation_mem_parentGroundStateFace_toTensorFromBlocks
    {b : ℕ} {dim : Fin b → ℕ} (μ : Fin b → ℂ)
    (A : (j : Fin b) → MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0) (j : Fin b)
    (hTP : ∑ i, (A j i)ᴴ * A j i = 1)
    {ρ : Matrix (Fin (dim j)) (Fin (dim j)) ℂ} (hρ : ρ.PosSemidef)
    (hfix : Kraus.mapLM (A j) ρ = ρ) (htr : Matrix.trace ρ ≠ 0)
    {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hParent : IsParentInteraction (toTensorFromBlocks (μ := μ) A) R
      (Matrix.toEuclideanLin h)) :
    quasiLocalExpectation (A j) hTP hρ hfix htr ∈ parentGroundStateFace h := by
  apply quasiLocalExpectation_mem_parentGroundStateFace_of_map_groundSpace_le_ker
    (A j) hTP hρ hfix htr h
  rw [hParent.ker_eq]
  exact Submodule.map_mono (groundSpace_block_le_toTensorFromBlocks μ A (hμ j) R)

end MPSTensor

end

section

open SpinChain
open scoped Matrix ComplexOrder BigOperators
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {D : ℕ}

/-- Stationary normalized generating data define a zero-energy state of the
canonical parent interaction at every range. Source: Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.1 and Lemma existenceinteraction,
lines 2195--2230. -/
theorem quasiLocalExpectation_mem_parentGroundStateFace_canonicalParentInteraction
    (A : MPTensor α (Fin D)) (hTP : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (hFix : Kraus.mapLM A ρ = ρ) (htr : Matrix.trace ρ ≠ 0) (R : ℕ) :
    quasiLocalExpectation A hTP hρ hFix htr ∈
      parentGroundStateFace (LinearMap.toMatrix' (parentInteraction A R)) := by
  apply quasiLocalExpectation_mem_parentGroundStateFace_of_map_groundSpace_le_ker
    A hTP hρ hFix htr
  exact (isParentInteraction_toEuclideanLin_toMatrix'_parentInteraction A R).ker_eq.ge

end MPSTensor

end
