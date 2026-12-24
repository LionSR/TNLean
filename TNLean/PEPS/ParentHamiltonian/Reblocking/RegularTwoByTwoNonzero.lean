/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Torus.TorusTwoByTwoBlocking
public import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
public import TNLean.PEPS.Injectivity.Closure.TorusGClosure
import TNLean.PEPS.Injectivity.GInjective.GIsometricSupportCoordinates
import TNLean.PEPS.Injectivity.TorusSector.RegularTorusSectors

/-!
# Nonvanishing of the original fine and coarse regular PEPS

For a homogeneous regular G-isometric tensor, the native identity-closure
state is nonzero. Four-coordinate basis permutations transfer the existing
closure-sector theorem to arbitrary finite physical alphabets. Consequently
both the actual fine state and the original-tensor coarse graph state have
nonzero norm and can be normalized, without a supplied nonvanishing assumption.

Source: SCP10, arXiv:1001.3807, Theorem 5.9 and Observation 6.6,
lines 1582–1621 and 1888–1909.

## Native closures of four-coordinate regular tensors

The four-coordinate and native tensor conventions are identified explicitly.
Every native closure vector is nonzero, including every commuting closure.
Source: SCP10, arXiv:1001.3807, Theorem 5.9, lines 1582–1621.
-/

@[expose] public section

section

noncomputable section
open scoped BigOperators Matrix
namespace TNLean.PEPS

variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P]
variable {width height : ℕ} [NeZero width] [NeZero height]

/-- The physical regrouping as a full Hilbert-space unitary.
Source: SCP10, two-by-two physical grouping in lines 1888–1906. -/
def twoByTwoPhysicalRegroupingIsometry :
    EuclideanSpace ℂ (TorusVertex (width * 2) (height * 2) → P) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (TorusVertex width height → Fin 4 → P) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoByTwoPhysicalEquiv

/-- The physical regrouping merely reads the original coefficient under the
inverse physical label bijection. Source: SCP10, lines 1888–1906. -/
theorem twoByTwoPhysicalRegroupingIsometry_apply
    (ψ : EuclideanSpace ℂ (TorusVertex (width * 2) (height * 2) → P))
    (τ : TorusVertex width height → Fin 4 → P) :
    twoByTwoPhysicalRegroupingIsometry ψ τ = ψ (twoByTwoPhysicalEquiv.symm τ) := rfl

/-- The original fine PEPS, defined by its full native torus contraction.
Source: SCP10, the original state in Observation 6.6, lines 1888–1906. -/
def twoByTwoFineState
    (a : TorusVertex (width * 2) (height * 2) → (Fin 4 → G) → P → ℂ) :
    (TorusVertex (width * 2) (height * 2) → P) → ℂ :=
  fun σ => torusBondNetwork (fun v c => a v ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1

/-- The homogeneous bond-indexed regular state is nonzero for every pair of
positive periods, with an arbitrary finite physical alphabet.
Source: SCP10, Theorem 5.9, the identity closure sector. -/
theorem IsGIsometric.torusBondNetwork_one_ne_zero
    {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    (fun σ : TorusVertex width height → P =>
      torusBondNetwork (fun v c => a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1) ≠ 0 := by
  let b : G → G → G → G → P → ℂ := fun t r d l => a ![t, r, d, l]
  have hb : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap b) := by
    refine ha.of_coordinateEquiv (finFourArrowEquiv G).symm (Equiv.refl P) ?_ ?_
    · intro g x
      funext η
      simp only [Function.comp_apply, Equiv.symm_symm, regularLegRepresentation_apply,
        torusLegRep_leftRegularMatrix_apply, finFourArrowEquiv_smul]
    · intro x
      funext s
      change (∑ η : G × G × G × G, a ![η.1, η.2.1, η.2.2.1, η.2.2.2] s * x η) =
        ∑ η : Fin 4 → G, a η s * x (finFourArrowEquiv G η)
      rw [← (finFourArrowEquiv G).sum_comp]
      apply Finset.sum_congr rfl
      intro η _
      congr 2
      exact (finFourArrowEquiv G).symm_apply_apply η
  have hclosure : torusGClosure (width := width) (height := height)
      (leftRegularMatrix G) b 1 1 = fun σ : TorusVertex width height → P =>
        torusBondNetwork (fun v c => a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1 := by
    funext σ
    simp only [torusGClosure, b]
    congr 1
    · funext v
      simp [torusHorizontalClosure]
    · funext v
      simp [torusVerticalClosure]
  rw [← hclosure]
  exact hb.torusGClosure_ne_zero 1 1

/-- The actual fine state of a homogeneous regular G-isometric tensor is
nonzero before any physical regrouping or disentangling.
Source: SCP10, Observation 6.6 and the identity sector of Theorem 5.9. -/
theorem IsGIsometric.twoByTwoFineState_ne_zero
    {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    twoByTwoFineState (width := width) (height := height) (fun _ => a) ≠ 0 :=
  ha.torusBondNetwork_one_ne_zero

end TNLean.PEPS
end

end

section

noncomputable section
open scoped BigOperators Matrix
namespace TNLean.PEPS
variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P]

/-- Four-coordinate regular G-isometry gives native four-leg G-isometry by
an exact coordinate bijection. Source: SCP10, Definitions 5.1 and 6.1. -/
theorem IsGIsometric.torusLegRep_of_regularFourLeg
    {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    IsGIsometric (torusLegRep (leftRegularMatrix G))
      (siteMap (fun t r d l => a ![t, r, d, l])) := by
  refine ha.of_coordinateEquiv (finFourArrowEquiv G).symm (Equiv.refl P) ?_ ?_
  · intro g x
    funext η
    simp only [Function.comp_apply, Equiv.symm_symm, regularLegRepresentation_apply,
      torusLegRep_leftRegularMatrix_apply, finFourArrowEquiv_smul]
  · intro x
    funext s
    change (∑ η : G × G × G × G, a ![η.1, η.2.1, η.2.2.1, η.2.2.2] s * x η) =
      ∑ η : Fin 4 → G, a η s * x (finFourArrowEquiv G η)
    rw [← (finFourArrowEquiv G).sum_comp]
    apply Finset.sum_congr rfl
    intro η _
    congr 2
    exact (finFourArrowEquiv G).symm_apply_apply η

variable {width height : ℕ} [NeZero width] [NeZero height]

/-- Every actual native closure is nonzero. Commutation is needed for the
parent-ground-space interpretation, not for this nonvanishing result.
Source: SCP10, regular-isometric specialization of Theorem 5.9. -/
theorem IsGIsometric.regularFourLegClosure_ne_zero
    {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) (g h : G) :
    torusGClosure (width := width) (height := height) (leftRegularMatrix G)
      (fun t r d l => a ![t, r, d, l]) g h ≠ 0 :=
  ha.torusLegRep_of_regularFourLeg.torusGClosure_ne_zero g h

end TNLean.PEPS
end

end
