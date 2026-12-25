/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.TorusSector.GInjectiveTorusSectorBasis
public import TNLean.PEPS.Injectivity.TorusSector.RegularTorusGram
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Representation.Character.TranslatedOrthogonality

/-!
# The topological sectors of a G-isometric tensor on a torus are orthogonal

For a G-isometric tensor the vectors of the topological sectors, labelled by a conjugacy class with
a representative `g` and an irreducible character of the centralizer of `g`, are orthogonal and have
the same norm up to the order of the centralizer. For a tensor that is only G-injective they are
linearly independent (`IsGInjective.linearIndependent_torusSectorVector`).

## References

* arXiv:2011.12127, line 1597: the central idempotents "provide the full set of orthogonal ground
  states or topological sectors on the torus".
* arXiv:1001.3807, Definition 6.1.
-/

public section

open Representation
open scoped ComplexOrder

/-- The character of a representation of a finite group at the inverse of an element is the complex
conjugate: the representation is unitary for an averaged scalar product. -/
theorem Representation.star_character {G W : Type*} [Group G] [Finite G] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (g : G) :
    star (ρ.character g) = ρ.character g⁻¹ := by
  classical
  have := Fintype.ofFinite G
  let b := Module.finBasis ℂ W
  let M (g : G) := LinearMap.toMatrix b b (ρ g)
  have hM (g h : G) : M (g * h) = M g * M h := by
    simp only [M, map_mul]
    exact LinearMap.toMatrix_mul b _ _
  have hM1 : M 1 = 1 := by simp only [M, map_one]; exact LinearMap.toMatrix_one b
  have htr (g : G) : ρ.character g = (M g).trace := LinearMap.trace_eq_matrix_trace ℂ b _
  let P := ∑ h, (M h).conjTranspose * M h
  have hP : P.PosDef := by
    have h1 : ∑ h, (M h).conjTranspose * M h =
        1 + ∑ h ∈ Finset.univ.erase 1, (M h).conjTranspose * M h := by
      rw [← Finset.add_sum_erase _ (fun h ↦ (M h).conjTranspose * M h) (Finset.mem_univ 1), hM1,
        Matrix.conjTranspose_one, Matrix.one_mul]
    change (∑ h, (M h).conjTranspose * M h).PosDef
    rw [h1]
    exact Matrix.PosDef.one.add_posSemidef
      (Matrix.posSemidef_sum _ fun h _ ↦ Matrix.posSemidef_conjTranspose_mul_self _)
  have hinv (g : G) : (M g).conjTranspose * P = P * M g⁻¹ := by
    simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
    simp only [Equiv.coe_mulRight, hM, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hM, mul_inv_cancel, hM1, Matrix.mul_one]
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [htr, htr, ← Matrix.trace_conjTranspose]
  calc (M g).conjTranspose.trace = ((M g).conjTranspose * P * P⁻¹).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (M g⁻¹).trace := by
        rw [hinv, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

namespace TNLean.PEPS

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {width height : ℕ} [NeZero width] [NeZero height]
variable {Phys : Type*} [Fintype Phys]

local notation "Z(" g ")" => Subgroup.centralizer ({g} : Set G)

open Classical in
/-- Orthogonality of irreducible characters, with the complex conjugate. -/
private lemma sum_star_mul_of_mem {H : Type*} [Group H] [Fintype H] {χ χ' : H → ℂ}
    (hχ : χ ∈ irreducibleCharacterFinset (leftRegular ℂ H))
    (hχ' : χ' ∈ irreducibleCharacterFinset (leftRegular ℂ H)) :
    ∑ h, star (χ h⁻¹) * χ' h⁻¹ = if χ = χ' then (Fintype.card H : ℂ) else 0 := by
  obtain ⟨S, hS, rfl⟩ := (mem_irreducibleCharacterFinset _).1 hχ
  obtain ⟨S', hS', rfl⟩ := (mem_irreducibleCharacterFinset _).1 hχ'
  have h1 := sum_character_inv_mul_character_translate S.toRepresentation S'.toRepresentation 1 1
  simp only [Representation.star_character, inv_inv]
  rw [← Equiv.sum_comp (Equiv.inv H)]
  simp only [Equiv.inv_apply, inv_inv]
  simp only [one_mul, inv_one, mul_one,
    nonempty_equiv_iff_character_eq S.toRepresentation S'.toRepresentation] at h1
  rw [h1]
  split_ifs with h
  · rw [← h, char_one, Nat.card_eq_fintype_card]
    exact div_mul_cancel₀ _
      (Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible S.toRepresentation).ne')
  · rfl

open Classical in
/-- The overlap of two sector vectors, from the overlaps of the closed states. -/
private lemma sum_star_torusSectorVector_mul (a : G → G → G → G → Phys → ℂ) (g g' : G)
    (χ : Z(g) → ℂ) (χ' : Z(g') → ℂ) :
    ∑ σ : TorusVertex width height → Phys,
        star (torusSectorVector (leftRegularMatrix G) a g χ σ) *
          torusSectorVector (leftRegularMatrix G) a g' χ' σ =
      ∑ h, ∑ h', star (χ h⁻¹) * χ' h'⁻¹ * ∑ σ : TorusVertex width height → Phys,
        star (torusGClosure (leftRegularMatrix G) a g h σ) *
          torusGClosure (leftRegularMatrix G) a g' h' σ := by
  simp only [torusSectorVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
    Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring

open Classical in
/-- **The topological sectors are orthogonal.** For a G-isometric tensor the sector vectors of
elements that are not conjugate are orthogonal, and so are those of one element and different
irreducible characters of its centralizer. The squared norm is `|Z(g)|²` times a positive constant
that does not depend on the sector. Source: arXiv:2011.12127, line 1597. -/
theorem IsGIsometric.exists_torusSectorVector_overlap {a : G → G → G → G → Phys → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) :
    (∀ g g' : G, ¬ IsConj g g' → ∀ (χ : Z(g) → ℂ) (χ' : Z(g') → ℂ),
      ∑ σ : TorusVertex width height → Phys,
        star (torusSectorVector (leftRegularMatrix G) a g χ σ) *
          torusSectorVector (leftRegularMatrix G) a g' χ' σ = 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ g : G, ∀ χ ∈ irreducibleCharacterFinset (leftRegular ℂ Z(g)),
      ∀ χ' ∈ irreducibleCharacterFinset (leftRegular ℂ Z(g)),
        ∑ σ : TorusVertex width height → Phys,
          star (torusSectorVector (leftRegularMatrix G) a g χ σ) *
            torusSectorVector (leftRegularMatrix G) a g χ' σ =
          if χ = χ' then (c * Fintype.card Z(g) ^ 2 : ℂ) else 0 := by
  obtain ⟨c, hc, h⟩ := ha.exists_torusGClosure_overlap (width := width) (height := height)
  refine ⟨fun g g' hgg χ χ' ↦ ?_, c ^ Fintype.card (TorusVertex width height) *
    (Fintype.card G : ℝ) ^ Fintype.card (TorusVertex width height), by positivity,
    fun g χ hχ χ' hχ' ↦ ?_⟩
  · rw [sum_star_torusSectorVector_mul]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
    rw [h, Finset.sum_eq_zero, mul_zero, mul_zero]
    refine fun x _ ↦ ite_eq_right fun hx ↦ hgg (isConj_iff.mpr ⟨x⁻¹, ?_⟩)
    rw [inv_inv, mul_assoc, hx.2, inv_mul_cancel_left]
  · obtain ⟨S', hS', rfl⟩ := (mem_irreducibleCharacterFinset _).1 hχ'
    rw [sum_star_torusSectorVector_mul]
    set C : ℂ := (c : ℂ) ^ Fintype.card (TorusVertex width height) *
      (Fintype.card G : ℂ) ^ Fintype.card (TorusVertex width height)
    have h1 (k : Z(g)) : ∑ k' : Z(g), star (χ k⁻¹) * S'.toRepresentation.character k'⁻¹ *
        ∑ σ : TorusVertex width height → Phys,
          star (torusGClosure (leftRegularMatrix G) a g k σ) *
            torusGClosure (leftRegularMatrix G) a g k' σ =
        C * Fintype.card Z(g) * (star (χ k⁻¹) * S'.toRepresentation.character k⁻¹) := by
      simp only [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 (x : G) : ∑ k' : Z(g), star (χ k⁻¹) * S'.toRepresentation.character k'⁻¹ *
          (C * if (k : G) * x = x * k' ∧ g * x = x * g then (1 : ℂ) else 0) =
          if x ∈ Z(g) then C * (star (χ k⁻¹) * S'.toRepresentation.character k⁻¹) else 0 := by
        by_cases hx : x ∈ Z(g)
        · have hx' : g * x = x * g := (Subgroup.mem_centralizer_singleton_iff.mp hx).symm
          rw [Finset.sum_eq_single (⟨x, hx⟩⁻¹ * k * ⟨x, hx⟩), ite_eq_left hx]
          · have h3 : S'.toRepresentation.character (⟨x, hx⟩⁻¹ * k * ⟨x, hx⟩)⁻¹ =
                S'.toRepresentation.character k⁻¹ := by
              rw [← char_conj _ k⁻¹ (⟨x, hx⟩⁻¹)]
              congr 1
              group
            rw [h3, ite_eq_left ⟨by simp [mul_assoc], hx'⟩]
            ring
          · intro k' _ hk'
            rw [ite_eq_right, mul_zero, mul_zero]
            rintro ⟨h4, -⟩
            refine hk' (Subtype.ext ?_)
            simp [mul_assoc, h4]
          · simp
        · rw [ite_eq_right hx]
          refine Finset.sum_eq_zero fun k' _ ↦ ?_
          rw [ite_eq_right, mul_zero, mul_zero]
          exact fun h4 ↦ hx (Subgroup.mem_centralizer_singleton_iff.mpr h4.2.symm)
      simp only [h2]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
      ring
    simp only [h1, ← Finset.mul_sum]
    rw [sum_star_mul_of_mem hχ hχ']
    split_ifs
    · simp only [C, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
      ring
    · rw [mul_zero]

end TNLean.PEPS
