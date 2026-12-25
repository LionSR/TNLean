/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.Character.Projector
public import Mathlib.Algebra.Group.ConjFinite
import QICLean.Representation.Character.Twirl
import QICLean.Representation.Character.Delta

/-!
# Fourier sums over the irreducible characters of a finite group

For a class function `ψ` on a finite group with values in a complex vector space, the vectors
`∑_k χ(k⁻¹) ψ(k)`, one for each irreducible character `χ`, determine `ψ`. In particular a finite
group has as many irreducible characters as conjugacy classes.

These sums occur in the central idempotents of the quantum double,
arXiv:2011.12127, lines 1627–1637.
-/

public section

open Module Representation

namespace TNLean.PEPS

variable {G : Type*} [Group G] [Fintype G]
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **Fourier inversion for class functions.** If `ψ(h g h⁻¹) = ψ(g)`, then
`|G| ψ(g) = ∑_χ χ(g) ∑_k χ(k⁻¹) ψ(k)`, where `χ` runs over the irreducible characters. -/
theorem card_smul_eq_sum_character_smul_sum {ψ : G → M} (hψ : ∀ g h, ψ (h * g * h⁻¹) = ψ g)
    (g : G) :
    (Fintype.card G : ℂ) • ψ g = ∑ χ ∈ irreducibleCharacterFinset (leftRegular ℂ G),
      χ g • ∑ k, χ k⁻¹ • ψ k := by
  classical
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let L : MonoidAlgebra ℂ G →ₗ[ℂ] M := (MonoidAlgebra.basis G ℂ).constr ℂ ψ
  have hL : ∀ k, L (leftRegular ℂ G k (MonoidAlgebra.single 1 1)) = ψ k := by
    intro k
    rw [show leftRegular ℂ G k (MonoidAlgebra.single 1 1) = MonoidAlgebra.basis G ℂ k by simp]
    exact (MonoidAlgebra.basis G ℂ).constr_basis ℂ ψ k
  have hone : ∀ χ ∈ irreducibleCharacterFinset (leftRegular ℂ G), χ 1 ≠ 0 := by
    intro χ hχ
    obtain ⟨S, hS, rfl⟩ := (mem_irreducibleCharacterFinset _).1 hχ
    rw [char_one]
    exact Nat.cast_ne_zero.2 (finrank_pos_of_isIrreducible S.toRepresentation).ne'
  let _ := invertibleOfNonzero hG
  have h := congrArg (fun T ↦ (Fintype.card G : ℂ) • L (T (MonoidAlgebra.single 1 1)))
    (averageMap_linHom_rep (leftRegular ℂ G) g)
  have hl : (Fintype.card G : ℂ) • L ((linHom (leftRegular ℂ G) (leftRegular ℂ G)).averageMap
      (leftRegular ℂ G g) (MonoidAlgebra.single 1 1)) = (Fintype.card G : ℂ) • ψ g := by
    have : ∀ x : G, L ((leftRegular ℂ G x ∘ₗ leftRegular ℂ G g ∘ₗ leftRegular ℂ G x⁻¹)
        (MonoidAlgebra.single 1 1)) = ψ g := fun x ↦ by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hL,
        ← mul_assoc, hψ]
    rw [averageMap_linHom_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      smul_smul, mul_invOf_self, one_smul, Finset.sum_congr rfl fun x _ ↦ this x,
      Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  refine hl.symm.trans (h.trans ?_)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, charProjector, hL,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun χ hχ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_smul]
  congr 1
  rw [Nat.card_eq_fintype_card]
  field_simp [hone χ hχ]

/-- The number of irreducible characters is the number of conjugacy classes. -/
theorem card_irreducibleCharacterFinset_leftRegular :
    (irreducibleCharacterFinset (leftRegular ℂ G)).card = Nat.card (ConjClasses G) := by
  classical
  have : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [Nat.card_eq_fintype_card]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine le_antisymm ?_ ?_
  · -- the character projectors are images of class functions under one linear map
    let Φ : (ConjClasses G → ℂ) →ₗ[ℂ] Module.End ℂ (MonoidAlgebra ℂ G) :=
      Fintype.linearCombination ℂ (leftRegular ℂ G) ∘ₗ LinearMap.funLeft ℂ ℂ ConjClasses.mk
    have hF : ∀ χ : irreducibleCharacterFinset (leftRegular ℂ G),
        ∃ f : ConjClasses G → ℂ, Φ f = charProjector (leftRegular ℂ G) χ.val := by
      intro χ
      have hχ := (mem_irreducibleCharacterFinset _).1 χ.property
      refine ⟨Quotient.lift (fun g ↦ χ.val 1 / Nat.card G * χ.val g⁻¹) fun g h hgh ↦ ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := isConj_iff.mp (show IsConj g h from hgh)
        simp only [conj_inv, apply_conj_of_mem_irreducibleCharacters _ hχ]
      · simp only [Φ, charProjector,
          Finset.smul_sum, smul_smul]
        rfl
    choose f hf using hF
    have hli : LinearIndependent ℂ (Φ ∘ f) := by
      convert linearIndependent_charProjector (leftRegular ℂ G) using 1
      exact funext hf
    simpa using hli.of_comp.fintype_card_le_finrank
  · -- the vectors of the inversion formula span the space of class functions
    have h := finrank_range_le_card (R := ℂ)
      (b := fun χ : irreducibleCharacterFinset (leftRegular ℂ G) ↦
        ∑ k, χ.val k⁻¹ • (Pi.single (ConjClasses.mk k) 1 : ConjClasses G → ℂ))
    rw [Fintype.card_coe] at h
    refine le_trans ?_ h
    have htop : Submodule.span ℂ (Set.range fun χ : irreducibleCharacterFinset (leftRegular ℂ G) ↦
        ∑ k, χ.val k⁻¹ • (Pi.single (ConjClasses.mk k) 1 : ConjClasses G → ℂ)) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun ℂ (ConjClasses G)).span_eq, Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
      have hg := card_smul_eq_sum_character_smul_sum
        (ψ := fun k : G ↦ (Pi.single (ConjClasses.mk k) 1 : ConjClasses G → ℂ))
        (fun g h ↦ by
          rw [ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩ : IsConj g _).symm]) g
      rw [Pi.basisFun_apply, SetLike.mem_coe, ← Submodule.smul_mem_iff _ hG, hg]
      exact Submodule.sum_mem _ fun χ hχ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨χ, hχ⟩, rfl⟩)
    rw [Set.finrank, htop, finrank_top, Module.finrank_pi]

end TNLean.PEPS
