/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.Character.Delta
public import TNLean.PEPS.Injectivity.Closure.TorusGClosure
public import Mathlib.Algebra.Group.ConjFinite
import TNLean.Algebra.CharacterFourier
import TNLean.PEPS.Injectivity.TorusSector.GInjectiveTorusSectorCount
import TNLean.PEPS.Injectivity.Closure.PairConjugacyCentralizer
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The basis of topological sectors on a torus

For a conjugacy class of a finite group with representative `g`, and an irreducible character `χ`
of the centralizer `Z(g)`, the sector vector is `∑_{h ∈ Z(g)} χ(h⁻¹) ψ(g, h)`, where `ψ(g, h)` is
the state on the torus closed with `g` and `h`. For a G-injective tensor with semi-regular virtual
representation these vectors form a basis of the space spanned by all closures with commuting
elements.

## References

* arXiv:2011.12127, lines 1627–1637: "The topological sectors are then indexed by a conjugacy
  class and an irrep of its centralizer."
* arXiv:1001.3807, Theorem 5.9 and the following discussion.
-/

public section

open Representation

namespace TNLean.PEPS

variable {G : Type*} [Group G] [Fintype G]
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {width height : ℕ} [NeZero width] [NeZero height]
variable {Phys : Type*}

open Classical in
/-- The vector of the sector of `g` and of a character `χ` of the centralizer of `g`,
`∑_{h ∈ Z(g)} χ(h⁻¹) ψ(g, h)`. Source: arXiv:2011.12127, lines 1632–1635. -/
@[expose] noncomputable def torusSectorVector (U : G →* Matrix V V ℂ)
    (a : V → V → V → V → Phys → ℂ) (g : G) (χ : Subgroup.centralizer ({g} : Set G) → ℂ) :
    (TorusVertex width height → Phys) → ℂ :=
  ∑ h, χ h⁻¹ • torusGClosure U a g h

open Classical in
/-- **The closed states are Fourier sums of the sector vectors:**
`|Z(g)| ψ(g, h) = ∑_χ χ(h) ∑_{k ∈ Z(g)} χ(k⁻¹) ψ(g, k)`. -/
theorem card_smul_torusGClosure_eq_sum_torusSectorVector (U : G →* Matrix V V ℂ)
    (a : V → V → V → V → Phys → ℂ) (ha : ∀ x, siteMap a ∘ₗ torusLegRep U x = siteMap a) (g : G)
    (h : Subgroup.centralizer ({g} : Set G)) :
    (Fintype.card (Subgroup.centralizer ({g} : Set G)) : ℂ) •
        torusGClosure (width := width) (height := height) U a g h =
      ∑ χ ∈ irreducibleCharacterFinset (leftRegular ℂ (Subgroup.centralizer ({g} : Set G))),
        χ h • torusSectorVector U a g χ := by
  refine card_smul_eq_sum_character_smul_sum
    (ψ := fun k : Subgroup.centralizer ({g} : Set G) ↦ torusGClosure U a g k) (fun k x ↦ ?_) h
  have hx : (x : G) * g * (x : G)⁻¹ = g := by
    rw [Subgroup.mem_centralizer_singleton_iff.mp x.property, mul_inv_cancel_right]
  funext σ
  simpa [hx] using torusGClosure_conjugate U a ha σ x g k

open Classical in
/-- For any choice `r` of representatives of the conjugacy classes, the sector vectors span the
space of the closures with commuting elements. -/
theorem span_torusSectorVector_eq (U : G →* Matrix V V ℂ)
    (a : V → V → V → V → Phys → ℂ) (ha : ∀ x, siteMap a ∘ₗ torusLegRep U x = siteMap a)
    {r : ConjClasses G → G} (hr : ∀ C, ConjClasses.mk (r C) = C) :
    Submodule.span ℂ (Set.range fun x : (C : ConjClasses G) ×
        irreducibleCharacterFinset (leftRegular ℂ (Subgroup.centralizer ({r C} : Set G))) ↦
          torusSectorVector (width := width) (height := height) U a (r x.1) x.2.val) =
      Submodule.span ℂ (Set.range fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height) U a p.val.1 p.val.2) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨⟨C, χ⟩, rfl⟩
    refine Submodule.sum_mem _ fun h _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨(r C, h), (Subgroup.mem_centralizer_singleton_iff.mp h.property).symm⟩, rfl⟩)
  · rintro _ ⟨⟨⟨g, h⟩, hgh⟩, rfl⟩
    obtain ⟨x, hx⟩ := isConj_iff.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g)).symm)
    set C := ConjClasses.mk g
    have hk : x * h * x⁻¹ ∈ Subgroup.centralizer ({r C} : Set G) := by
      have h1 : Commute (x * g * x⁻¹) (x * h * x⁻¹) := hgh.map (MulAut.conj x).toMonoidHom
      rw [hx] at h1
      exact Subgroup.mem_centralizer_singleton_iff.mpr h1.symm
    have hψ : torusGClosure (width := width) (height := height) U a g h =
        torusGClosure U a (r C) (x * h * x⁻¹) := by
      funext σ
      rw [← hx, torusGClosure_conjugate U a ha]
    have hZ : (Fintype.card (Subgroup.centralizer ({r C} : Set G)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine (Submodule.smul_mem_iff _ hZ).mp ?_
    change _ • torusGClosure U a g h ∈ _
    rw [hψ, card_smul_torusGClosure_eq_sum_torusSectorVector U a ha (r C) ⟨_, hk⟩]
    exact Submodule.sum_mem _ fun χ hχ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨C, ⟨χ, hχ⟩⟩, rfl⟩)

open Classical in
/-- **There are as many sectors as classes of commuting pairs:** the pairs of a conjugacy class and
an irreducible character of its centralizer are equinumerous with the classes of commuting pairs
under simultaneous conjugation. -/
theorem card_sector_eq_card_commutingPairConjugacyClass {r : ConjClasses G → G}
    (hr : ∀ C, ConjClasses.mk (r C) = C) :
    Fintype.card ((C : ConjClasses G) ×
        irreducibleCharacterFinset (leftRegular ℂ (Subgroup.centralizer ({r C} : Set G)))) =
      Nat.card (CommutingPairConjugacyClass G) := by
  rw [card_commutingPairConjugacyClass_eq_sum_card_centralizer_of_representatives r hr,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Fintype.card_coe, card_irreducibleCharacterFinset_leftRegular]

open Classical in
/-- **The sector vectors are linearly independent.** Together with `span_torusSectorVector_eq` they
are a basis of the space of commuting closures, indexed by a conjugacy class and an irreducible
character of its centralizer. Source: arXiv:2011.12127, line 1637. -/
theorem IsGInjective.linearIndependent_torusSectorVector [Finite Phys]
    {U : G →* Matrix V V ℂ} {a : V → V → V → V → Phys → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    {r : ConjClasses G → G} (hr : ∀ C, ConjClasses.mk (r C) = C) :
    LinearIndependent ℂ fun x : (C : ConjClasses G) ×
        irreducibleCharacterFinset (leftRegular ℂ (Subgroup.centralizer ({r C} : Set G))) ↦
          torusSectorVector (width := width) (height := height) U a (r x.1) x.2.val := by
  rw [linearIndependent_iff_card_le_finrank_span, Set.finrank,
    span_torusSectorVector_eq U a ha.invariant hr,
    range_torusGClosure_commuting_eq_range_torusGClosureClass U a ha.invariant,
    ha.finrank_span_torusGClosureClass_commuting_of_isSemiRegular hU,
    card_sector_eq_card_commutingPairConjugacyClass hr]

end TNLean.PEPS
