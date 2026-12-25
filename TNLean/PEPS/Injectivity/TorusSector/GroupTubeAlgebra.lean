/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.Character.Projector
import TNLean.PEPS.Injectivity.TorusSector.CharacterFourier
public import Mathlib.Data.Matrix.Basis
import QICLean.Representation.Character.Twirl

/-!
# The quantum double algebra of a finite group and its central idempotents

A horizontal virtual symmetry operator `L_g^{⊗N}` of a `G`-injective PEPS conjugates the group
element of a vertical one that it crosses. The enlarged operators `L_g^{⊗N} ⊗ |g h g⁻¹⟩⟨h|`
multiply as the Drinfeld double of `G`. For a conjugacy class with representative `h` and an
irreducible character `χ` of the centralizer of `h`, the operators
`∑_k ∑_{g ∈ Z(h)} χ(g⁻¹) L_{k⁻¹gk}^{⊗N} ⊗ |k⁻¹hk⟩⟨k⁻¹hk|`, suitably normalized, are orthogonal
central idempotents with sum one, and they span the centre.

Here `L_g^{⊗N}` is any homomorphism `ρ` of `G` to a complex algebra `A`, and an operator with
coefficients in `A` on the span of the vectors `|h⟩` is a matrix with entries in `A`.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, lines 1597–1637.
-/

public section

open Module Representation

namespace TNLean.PEPS

variable {G : Type*} [Group G]
variable {A : Type*} [Ring A]

/-! ### The central idempotents of a group in an algebra -/

section CharacterIdempotent

variable [Fintype G] [Algebra ℂ A]

/-- The central idempotent `(χ(1)/|G|) ∑_g χ(g⁻¹) ρ(g)` of a character. -/
private noncomputable def characterIdempotent (ρ : G →* A) (χ : G → ℂ) : A :=
  (χ 1 / Nat.card G) • ∑ g, χ g⁻¹ • ρ g

private theorem lift_charProjector (ρ : G →* A) (χ : G → ℂ) (v : MonoidAlgebra ℂ G) :
    MonoidAlgebra.lift ℂ A G ρ (charProjector (leftRegular ℂ G) χ v) =
      characterIdempotent ρ χ * MonoidAlgebra.lift ℂ A G ρ v := by
  have h : ∀ g, leftRegular ℂ G g v = MonoidAlgebra.single g 1 * v := fun g => by
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
    | single x c => simp [MonoidAlgebra.single_mul_single]
  simp only [charProjector_apply, characterIdempotent, map_smul, map_sum, h, map_mul,
    MonoidAlgebra.lift_single, one_smul, smul_mul_assoc, Finset.sum_mul]

private theorem characterIdempotent_mul_self (ρ : G →* A) {χ : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters (leftRegular ℂ G)) :
    characterIdempotent ρ χ * characterIdempotent ρ χ = characterIdempotent ρ χ := by
  have h1 := lift_charProjector ρ χ 1
  rw [map_one (MonoidAlgebra.lift ℂ A G ρ), mul_one] at h1
  obtain ⟨S, hS, rfl⟩ := hχ
  nth_rw 2 [← h1]
  rw [← lift_charProjector, ← mul_apply_eq_comp, charProjector_mul_self, h1]

private theorem characterIdempotent_mul_of_ne (ρ : G →* A) {χ χ' : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters (leftRegular ℂ G))
    (hχ' : χ' ∈ irreducibleCharacters (leftRegular ℂ G)) (h : χ ≠ χ') :
    characterIdempotent ρ χ * characterIdempotent ρ χ' = 0 := by
  have h1 := lift_charProjector ρ χ' 1
  rw [map_one (MonoidAlgebra.lift ℂ A G ρ), mul_one] at h1
  obtain ⟨S, hS, rfl⟩ := hχ
  obtain ⟨S', hS', rfl⟩ := hχ'
  have h0 : charProjector (leftRegular ℂ G) S.toRepresentation.character ∘ₗ
      charProjector (leftRegular ℂ G) S'.toRepresentation.character = 0 := by
    refine linearMap_ext_on_irreducible (leftRegular ℂ G) fun T hT v hv => ?_
    rw [LinearMap.comp_apply, charProjector_apply_of_mem _ _ T hv]
    split_ifs with hs
    · rw [charProjector_apply_of_mem _ _ T hv, ite_eq_right fun h' => h (h'.symm.trans hs)]
      rfl
    · exact map_zero _
  rw [← h1, ← lift_charProjector, ← LinearMap.comp_apply, h0, LinearMap.zero_apply, map_zero]

private theorem sum_characterIdempotent (ρ : G →* A) :
    ∑ χ ∈ irreducibleCharacterFinset (leftRegular ℂ G), characterIdempotent ρ χ = 1 := by
  have h := congrArg (fun T : Module.End ℂ (MonoidAlgebra ℂ G) =>
    MonoidAlgebra.lift ℂ A G ρ (T 1)) (sum_charProjector_irreducibleCharacters (leftRegular ℂ G))
  simpa [LinearMap.sum_apply, lift_charProjector] using h

private theorem commute_characterIdempotent (ρ : G →* A) {χ : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters (leftRegular ℂ G)) (g : G) :
    ρ g * characterIdempotent ρ χ = characterIdempotent ρ χ * ρ g := by
  rw [characterIdempotent, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    ← (MulAut.conj g).toEquiv.sum_comp fun k => χ k⁻¹ • ρ k * ρ g]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  have : χ (g * k * g⁻¹)⁻¹ = χ k⁻¹ := by
    rw [conj_inv, apply_conj_of_mem_irreducibleCharacters _ hχ]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, this, mul_smul_comm,
    smul_mul_assoc, ← map_mul, inv_mul_cancel_right]

/-- An element of the span of `ρ(G)` that commutes with `ρ(G)` is a combination of the central
idempotents of the irreducible characters. -/
private theorem mem_span_characterIdempotent (ρ : G →* A) {a : A}
    (ha : a ∈ Submodule.span ℂ (Set.range ρ)) (hc : ∀ g, ρ g * a = a * ρ g) :
    ∃ c : (G → ℂ) → ℂ, a = ∑ χ ∈ irreducibleCharacterFinset (leftRegular ℂ G),
      c χ • characterIdempotent ρ χ := by
  classical
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set M := Submodule.span ℂ (characterIdempotent ρ ''
    (irreducibleCharacterFinset (leftRegular ℂ G) : Set (G → ℂ)))
  suffices h : a ∈ M by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).1 h
    refine ⟨fun χ => if hχ : χ ∈ irreducibleCharacterFinset (leftRegular ℂ G) then c ⟨χ, hχ⟩
      else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort (irreducibleCharacterFinset (leftRegular ℂ G))]
    refine Fintype.sum_congr _ _ fun χ => ?_
    simp only [dite_eq_left χ.property]
  -- the average over the group is the identity on `a` and maps the span of `ρ(G)` to `M`
  have key : ∀ b ∈ Submodule.span ℂ (Set.range ρ), ∑ k, ρ k * b * ρ k⁻¹ ∈ M := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      have h := card_smul_eq_sum_character_smul_sum (ψ := fun g => ∑ k, ρ k * ρ g * ρ k⁻¹)
        (fun g h => by
          refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => ?_
          simp only [Equiv.coe_mulRight, ← map_mul, mul_inv_rev, mul_assoc]) g
      refine (Submodule.smul_mem_iff M hG).1 (h ▸ Submodule.sum_mem _ fun χ hχ => ?_)
      have hχ' := (mem_irreducibleCharacterFinset _).1 hχ
      have h1 : χ 1 ≠ 0 := by
        obtain ⟨S, hS, rfl⟩ := hχ'
        rw [char_one]
        exact Nat.cast_ne_zero.2 (finrank_pos_of_isIrreducible S.toRepresentation).ne'
      have h2 : ∑ k, χ k⁻¹ • ∑ l, ρ l * ρ k * ρ l⁻¹ =
          ((Fintype.card G : ℂ) ^ 2 / χ 1) • characterIdempotent ρ χ := by
        have h3 : ∀ l, ρ l * characterIdempotent ρ χ * ρ l⁻¹ = characterIdempotent ρ χ :=
          fun l => by rw [commute_characterIdempotent ρ hχ', mul_assoc, ← map_mul,
            mul_inv_cancel, map_one, mul_one]
        have h4 : ∑ k, χ k⁻¹ • ρ k = ((Fintype.card G : ℂ) / χ 1) • characterIdempotent ρ χ := by
          rw [characterIdempotent, smul_smul, Nat.card_eq_fintype_card, div_mul_div_cancel₀ h1,
            div_self hG, one_smul]
        calc ∑ k, χ k⁻¹ • ∑ l, ρ l * ρ k * ρ l⁻¹
            = ∑ l, ρ l * (∑ k, χ k⁻¹ • ρ k) * ρ l⁻¹ := by
              simp only [Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
                smul_mul_assoc]
              exact Finset.sum_comm
          _ = _ := by
              simp only [h4, mul_smul_comm, smul_mul_assoc, h3, Finset.sum_const,
                Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
              congr 1
              ring
      rw [h2]
      exact M.smul_mem _ (M.smul_mem _ (Submodule.subset_span ⟨χ, hχ, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [mul_add, add_mul, Finset.sum_add_distrib] using M.add_mem hx hy
    | smul c x _ hx =>
      simpa only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum] using M.smul_mem c hx
  refine (Submodule.smul_mem_iff M hG).1 ?_
  convert key a ha using 1
  simp only [hc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, Finset.sum_const,
    Finset.card_univ, Nat.cast_smul_eq_nsmul]

end CharacterIdempotent

/-! ### The enlarged operators -/

variable [DecidableEq G]

/-- The enlarged operator `ρ(g) ⊗ |g h g⁻¹⟩⟨h|`. Source: arXiv:2011.12127, lines 1609–1611. -/
@[expose] def groupTube (ρ : G →* A) (g h : G) : Matrix G G A :=
  Matrix.single (g * h * g⁻¹) h (ρ g)

local notation "Z(" h ")" => Subgroup.centralizer ({h} : Set G)

variable [Fintype G]

/-- **Multiplication of the quantum double:** `(g, δ_h)(g', δ_{h'}) = (g g', δ_h(g'h'g'⁻¹) δ_{h'})`.
Source: arXiv:2011.12127, lines 1613–1621. -/
theorem groupTube_mul_groupTube (ρ : G →* A) (g h g' h' : G) :
    groupTube ρ g h * groupTube ρ g' h' =
      if h = g' * h' * g'⁻¹ then groupTube ρ (g * g') h' else 0 := by
  unfold groupTube
  split_ifs with hh
  · subst hh
    rw [Matrix.single_mul_single_same, map_mul]
    simp only [mul_inv_rev, mul_assoc]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hh]

omit [Fintype G] in
/-- The enlarged operators are closed under conjugation:
`(ρ(g) ⊗ |g h g⁻¹⟩⟨h|)† = ρ(g⁻¹) ⊗ |h⟩⟨g h g⁻¹|`. Source: arXiv:2011.12127, line 1595. -/
theorem conjTranspose_groupTube [StarRing A] {ρ : G →* A} (hρ : ∀ g, star (ρ g) = ρ g⁻¹)
    (g h : G) : (groupTube ρ g h).conjTranspose = groupTube ρ g⁻¹ (g * h * g⁻¹) := by
  rw [groupTube, groupTube, Matrix.conjTranspose_single, hρ]
  congr 1
  group

variable [Algebra ℂ A]

omit [Fintype G] in
/-- If the operators `ρ(g)` are linearly independent, so are the enlarged operators. They then
form a faithful representation of the quantum double, of dimension `|G|²`. -/
theorem linearIndependent_groupTube [Finite G] {ρ : G →* A} (hρ : LinearIndependent ℂ ρ) :
    LinearIndependent ℂ fun p : G × G => groupTube ρ p.1 p.2 := by
  have := Fintype.ofFinite G
  rw [Fintype.linearIndependent_iff] at hρ ⊢
  intro c hc ⟨g, h⟩
  have h1 := congrFun (congrFun hc (g * h * g⁻¹)) h
  have h2 : ∑ k, (if k * h * k⁻¹ = g * h * g⁻¹ then c (k, h) else 0) • ρ k = 0 := by
    refine Eq.trans ?_ h1
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single h]
    · simp [groupTube, Matrix.single_apply]
    · exact fun y _ hy => by simp [groupTube, hy]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  simpa using hρ _ h2 g

open Classical in
/-- **The central idempotents of the quantum double.** Source: arXiv:2011.12127, line 1630; the
factor `χ(1)/|Z(h)|²`, which the source leaves out, makes them idempotent. -/
@[expose] noncomputable def groupTubeProjector (ρ : G →* A) (h : G) (χ : Z(h) → ℂ) :
    Matrix G G A :=
  (χ 1 / (Nat.card Z(h) : ℂ) ^ 2) •
    ∑ k : G, ∑ g : Z(h), χ g⁻¹ • groupTube ρ (k⁻¹ * g * k) (k⁻¹ * h * k)

open Classical in
/-- The diagonal entries of the central idempotents. -/
private noncomputable def tubeBlock (ρ : G →* A) (h : G) (χ : Z(h) → ℂ) (x : G) : A :=
  (Nat.card Z(h) : ℂ)⁻¹ • ∑ k : G, if k⁻¹ * h * k = x then
    ρ k⁻¹ * characterIdempotent (ρ.comp Z(h).subtype) χ * ρ k else 0

private theorem groupTubeProjector_eq_diagonal (ρ : G →* A) (h : G) (χ : Z(h) → ℂ) :
    groupTubeProjector ρ h χ = Matrix.diagonal (tubeBlock ρ h χ) := by
  classical
  have h1 : ∀ (k : G) (g : Z(h)), groupTube ρ (k⁻¹ * g * k) (k⁻¹ * h * k) =
      Matrix.single (k⁻¹ * h * k) (k⁻¹ * h * k) (ρ k⁻¹ * ρ g * ρ k) := by
    intro k g
    have hg : (g : G) * h = h * g := (Subgroup.mem_centralizer_singleton_iff.1 g.property)
    rw [groupTube, map_mul, map_mul]
    congr 1
    calc k⁻¹ * g * k * (k⁻¹ * h * k) * (k⁻¹ * g * k)⁻¹ = k⁻¹ * (g * h * (g : G)⁻¹) * k := by group
      _ = _ := by rw [hg, mul_inv_cancel_right]
  ext x y
  simp only [groupTubeProjector, h1, Matrix.smul_apply, Matrix.sum_apply, Matrix.single_apply,
    Matrix.diagonal_apply, tubeBlock, characterIdempotent, MonoidHom.comp_apply,
    Subgroup.coe_subtype]
  split_ifs with hxy
  · subst hxy
    simp only [and_self, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum, smul_ite, smul_zero, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      ring
    · simp
  · rw [Finset.sum_eq_zero, smul_zero]
    refine fun k _ => Finset.sum_eq_zero fun g _ => ?_
    rw [ite_eq_right fun h => hxy (h.1.symm.trans h.2), smul_zero]

open Classical in
private theorem tubeBlock_conj (ρ : G →* A) {h : G} {χ : Z(h) → ℂ}
    (hχ : χ ∈ irreducibleCharacters (leftRegular ℂ Z(h))) (k : G) :
    tubeBlock ρ h χ (k⁻¹ * h * k) =
      ρ k⁻¹ * characterIdempotent (ρ.comp Z(h).subtype) χ * ρ k := by
  classical
  have hc := fun z => commute_characterIdempotent (ρ.comp Z(h).subtype) hχ z
  set e := characterIdempotent (ρ.comp Z(h).subtype) χ
  have h1 : ∀ l : G, (if l⁻¹ * h * l = k⁻¹ * h * k then ρ l⁻¹ * e * ρ l else 0) =
      if l * k⁻¹ ∈ Z(h) then ρ k⁻¹ * e * ρ k else 0 := by
    intro l
    have h2 : l⁻¹ * h * l = k⁻¹ * h * k ↔ l * k⁻¹ ∈ Z(h) := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      constructor <;> intro h3
      · calc l * k⁻¹ * h = l * (k⁻¹ * h * k) * k⁻¹ := by group
          _ = h * (l * k⁻¹) := by rw [← h3]; group
      · calc l⁻¹ * h * l = l⁻¹ * (h * (l * k⁻¹)) * k := by group
          _ = k⁻¹ * h * k := by rw [← h3]; group
    simp only [h2]
    split_ifs with h3
    · have h4 := hc ⟨l * k⁻¹, h3⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at h4
      calc ρ l⁻¹ * e * ρ l = ρ l⁻¹ * (e * ρ (l * k⁻¹)) * ρ k := by
            simp only [mul_assoc, ← map_mul, inv_mul_cancel, mul_one]
        _ = _ := by
            rw [← h4]
            simp only [← mul_assoc, ← map_mul, inv_mul_cancel, one_mul]
    · rfl
  rw [tubeBlock, Finset.sum_congr rfl fun l _ => h1 l,
    ← Equiv.sum_comp (Equiv.mulRight k) fun l => if l * k⁻¹ ∈ Z(h) then ρ k⁻¹ * e * ρ k else 0]
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h5 : (Finset.univ.filter fun x : G => x ∈ Z(h)).card = Nat.card Z(h) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h5, inv_mul_cancel₀ (natCard_ne_zero_complex), one_smul]

private theorem tubeBlock_eq_zero (ρ : G →* A) {h : G} (χ : Z(h) → ℂ) {x : G}
    (hx : ∀ k : G, k⁻¹ * h * k ≠ x) : tubeBlock ρ h χ x = 0 := by
  simp [tubeBlock, hx]

/-- The operators `P_{h,χ}` are idempotent. -/
theorem groupTubeProjector_mul_self (ρ : G →* A) {h : G} {χ : Z(h) → ℂ}
    (hχ : χ ∈ irreducibleCharacters (leftRegular ℂ Z(h))) :
    groupTubeProjector ρ h χ * groupTubeProjector ρ h χ = groupTubeProjector ρ h χ := by
  classical
  rw [groupTubeProjector_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hx : ∃ k : G, k⁻¹ * h * k = x
  · obtain ⟨k, rfl⟩ := hx
    rw [tubeBlock_conj ρ hχ]
    set e := characterIdempotent (ρ.comp Z(h).subtype) χ with he
    calc ρ k⁻¹ * e * ρ k * (ρ k⁻¹ * e * ρ k) = ρ k⁻¹ * e * (ρ k * ρ k⁻¹) * e * ρ k := by
          simp only [mul_assoc]
      _ = _ := by rw [← map_mul, mul_inv_cancel, map_one, mul_one, mul_assoc (ρ k⁻¹), he,
          characterIdempotent_mul_self _ hχ]
  · rw [tubeBlock_eq_zero ρ χ (not_exists.1 hx), mul_zero]

/-- The operators `P_{h,χ}` of different characters of one centralizer are orthogonal. -/
theorem groupTubeProjector_mul_of_ne (ρ : G →* A) {h : G} {χ χ' : Z(h) → ℂ}
    (hχ : χ ∈ irreducibleCharacters (leftRegular ℂ Z(h)))
    (hχ' : χ' ∈ irreducibleCharacters (leftRegular ℂ Z(h))) (hne : χ ≠ χ') :
    groupTubeProjector ρ h χ * groupTubeProjector ρ h χ' = 0 := by
  classical
  rw [groupTubeProjector_eq_diagonal, groupTubeProjector_eq_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext x
  by_cases hx : ∃ k : G, k⁻¹ * h * k = x
  · obtain ⟨k, rfl⟩ := hx
    rw [tubeBlock_conj ρ hχ, tubeBlock_conj ρ hχ']
    set e := characterIdempotent (ρ.comp Z(h).subtype) χ with he
    set e' := characterIdempotent (ρ.comp Z(h).subtype) χ' with he'
    calc ρ k⁻¹ * e * ρ k * (ρ k⁻¹ * e' * ρ k) = ρ k⁻¹ * e * (ρ k * ρ k⁻¹) * e' * ρ k := by
          simp only [mul_assoc]
      _ = 0 := by rw [← map_mul, mul_inv_cancel, map_one, mul_one, mul_assoc (ρ k⁻¹), he, he',
          characterIdempotent_mul_of_ne _ hχ hχ' hne, mul_zero, zero_mul]
  · rw [tubeBlock_eq_zero ρ χ (not_exists.1 hx), zero_mul]

/-- The operators `P_{h,χ}` of different conjugacy classes are orthogonal. -/
theorem groupTubeProjector_mul_of_not_isConj (ρ : G →* A) {h h' : G} (hh : ¬ IsConj h h')
    (χ : Z(h) → ℂ) (χ' : Z(h') → ℂ) :
    groupTubeProjector ρ h χ * groupTubeProjector ρ h' χ' = 0 := by
  classical
  rw [groupTubeProjector_eq_diagonal, groupTubeProjector_eq_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext x
  by_cases hx : ∃ k : G, k⁻¹ * h * k = x
  · rw [tubeBlock_eq_zero ρ χ' fun l hl => hh ?_, mul_zero]
    obtain ⟨k, rfl⟩ := hx
    refine isConj_iff.2 ⟨l * k⁻¹, ?_⟩
    calc l * k⁻¹ * h * (l * k⁻¹)⁻¹ = l * (k⁻¹ * h * k) * l⁻¹ := by group
      _ = h' := by rw [← hl]; group
  · rw [tubeBlock_eq_zero ρ χ (not_exists.1 hx), zero_mul]

/-- The operators `P_{h,χ}` commute with all enlarged operators. -/
theorem commute_groupTubeProjector (ρ : G →* A) {h : G} {χ : Z(h) → ℂ}
    (hχ : χ ∈ irreducibleCharacters (leftRegular ℂ Z(h))) (g y : G) :
    Commute (groupTubeProjector ρ h χ) (groupTube ρ g y) := by
  classical
  suffices h1 : tubeBlock ρ h χ (g * y * g⁻¹) * ρ g = ρ g * tubeBlock ρ h χ y by
    rw [Commute, SemiconjBy, groupTubeProjector_eq_diagonal, groupTube]
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
    split_ifs with hab
    · rw [← hab.1, ← hab.2, h1]
    · rw [mul_zero, zero_mul]
  by_cases hx : ∃ k : G, k⁻¹ * h * k = y
  · obtain ⟨k, rfl⟩ := hx
    have h2 : g * (k⁻¹ * h * k) * g⁻¹ = (k * g⁻¹)⁻¹ * h * (k * g⁻¹) := by group
    rw [h2, tubeBlock_conj ρ hχ, tubeBlock_conj ρ hχ]
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, mul_one]
    simp only [← mul_assoc, ← map_mul, mul_inv_rev, inv_inv]
  · rw [tubeBlock_eq_zero ρ χ (not_exists.1 hx), tubeBlock_eq_zero ρ χ fun k hk => hx ⟨k * g, ?_⟩,
      zero_mul, mul_zero]
    calc (k * g)⁻¹ * h * (k * g) = g⁻¹ * (k⁻¹ * h * k) * g := by group
      _ = y := by rw [hk]; group

omit [DecidableEq G] [Fintype G] in
/-- The conjugates of the chosen representative of the class of `x` meet `x`. -/
private theorem exists_conj_representative {r : ConjClasses G → G}
    (hr : ∀ C, ConjClasses.mk (r C) = C) (x : G) :
    ∃ k : G, k⁻¹ * r (ConjClasses.mk x) * k = x := by
  obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (hr (ConjClasses.mk x)))
  exact ⟨k⁻¹, by simpa using hk⟩

omit [DecidableEq G] [Fintype G] in
private theorem conj_representative_ne {r : ConjClasses G → G}
    (hr : ∀ C, ConjClasses.mk (r C) = C) {x : G} {C : ConjClasses G} (hC : C ≠ ConjClasses.mk x)
    (l : G) : l⁻¹ * r C * l ≠ x := fun hl => hC <| by
  rw [← hr C, ConjClasses.mk_eq_mk_iff_isConj]
  exact isConj_iff.2 ⟨l⁻¹, by simpa using hl⟩

open Classical in
/-- The operators `P_{h,χ}`, one conjugacy class and one irreducible character of the centralizer
at a time, sum to the identity. -/
theorem sum_groupTubeProjector [Fintype (ConjClasses G)] (ρ : G →* A) {r : ConjClasses G → G}
    (hr : ∀ C, ConjClasses.mk (r C) = C) :
    ∑ C, ∑ χ ∈ irreducibleCharacterFinset (leftRegular ℂ Z(r C)),
      groupTubeProjector ρ (r C) χ = 1 := by
  ext x y
  simp only [Matrix.sum_apply, groupTubeProjector_eq_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hxy
  · obtain ⟨k, hk⟩ := exists_conj_representative hr x
    rw [Finset.sum_eq_single (ConjClasses.mk x)]
    · have h1 : ∀ χ ∈ irreducibleCharacterFinset (leftRegular ℂ Z(r (ConjClasses.mk x))),
          tubeBlock ρ (r (ConjClasses.mk x)) χ x = ρ k⁻¹ *
            characterIdempotent (ρ.comp Z(r (ConjClasses.mk x)).subtype) χ * ρ k := by
        intro χ hχ
        have h3 := tubeBlock_conj ρ ((mem_irreducibleCharacterFinset _).1 hχ) k
        rwa [hk] at h3
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum, sum_characterIdempotent,
        mul_one, ← map_mul, inv_mul_cancel, map_one]
    · exact fun C _ hC => Finset.sum_eq_zero fun χ _ =>
        tubeBlock_eq_zero ρ χ (conj_representative_ne hr hC)
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp

open Classical in
/-- The entries of an operator in the span of the enlarged operators that commutes with them. -/
private theorem central_entries (ρ : G →* A) {z : Matrix G G A}
    (hz : z ∈ Submodule.span ℂ (Set.range fun p : G × G => groupTube ρ p.1 p.2))
    (hc : ∀ g y, Commute z (groupTube ρ g y)) :
    (∀ x y, x ≠ y → z x y = 0) ∧
      (∀ k h, z (k⁻¹ * h * k) (k⁻¹ * h * k) = ρ k⁻¹ * z h h * ρ k) ∧
      ∀ h, ∃ c : (Z(h) → ℂ) → ℂ, z h h = ∑ χ ∈ irreducibleCharacterFinset (leftRegular ℂ Z(h)),
        c χ • characterIdempotent (ρ.comp Z(h).subtype) χ := by
  have hoff : ∀ x y, x ≠ y → z x y = 0 := by
    intro x y hxy
    have h := congrFun (congrFun (hc 1 y).eq x) y
    simpa [groupTube, Matrix.mul_apply, Matrix.single_apply, hxy, hxy.symm] using h
  have hconj : ∀ g y, z (g * y * g⁻¹) (g * y * g⁻¹) * ρ g = ρ g * z y y := by
    intro g y
    have h := congrFun (congrFun (hc g y).eq (g * y * g⁻¹)) y
    simpa [groupTube, Matrix.mul_apply, Matrix.single_apply] using h
  have hmem : ∀ h, z h h ∈ Submodule.span ℂ (Set.range (ρ.comp Z(h).subtype)) := by
    intro h
    clear hc hoff hconj
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      simp only [groupTube, Matrix.single_apply]
      split_ifs with hp
      · refine Submodule.subset_span ⟨⟨p.1, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩, rfl⟩
        have h1 := hp.1
        rw [hp.2] at h1
        exact mul_inv_eq_iff_eq_mul.1 h1
      · exact Submodule.zero_mem _
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
  have hcen : ∀ h, ∀ g : Z(h), (ρ.comp Z(h).subtype) g * z h h =
      z h h * (ρ.comp Z(h).subtype) g := by
    intro h g
    have h1 := hconj g h
    have hg : (g : G) * h = h * g := Subgroup.mem_centralizer_singleton_iff.1 g.property
    rw [hg, mul_inv_cancel_right] at h1
    exact h1.symm
  refine ⟨hoff, fun k h => ?_, fun h => mem_span_characterIdempotent _ (hmem h) (hcen h)⟩
  have h1 := hconj k⁻¹ h
  rw [inv_inv] at h1
  have h2 : ρ k⁻¹ * ρ k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  generalize z (k⁻¹ * h * k) (k⁻¹ * h * k) = b at h1 ⊢
  rw [← h1, mul_assoc, h2, mul_one]

open Classical in
/-- An operator in the span of the enlarged operators that commutes with all of them is a
combination of the operators `P_{h,χ}`, with one representative `h = r C` for each class `C`. -/
theorem exists_eq_sum_groupTubeProjector [Fintype (ConjClasses G)] (ρ : G →* A)
    {r : ConjClasses G → G} (hr : ∀ C, ConjClasses.mk (r C) = C) {z : Matrix G G A}
    (hz : z ∈ Submodule.span ℂ (Set.range fun p : G × G => groupTube ρ p.1 p.2))
    (hc : ∀ g y, Commute z (groupTube ρ g y)) :
    ∃ c : (C : ConjClasses G) → (Z(r C) → ℂ) → ℂ,
      z = ∑ C, ∑ χ ∈ irreducibleCharacterFinset (leftRegular ℂ Z(r C)),
        c C χ • groupTubeProjector ρ (r C) χ := by
  obtain ⟨hoff, hconj, hent⟩ := central_entries ρ hz hc
  choose c hc' using fun C => hent (r C)
  refine ⟨c, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨k, hk⟩ := exists_conj_representative hr x
    simp only [Matrix.sum_apply, Matrix.smul_apply, groupTubeProjector_eq_diagonal,
      Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single (ConjClasses.mk x)]
    · have h2 := hconj k (r (ConjClasses.mk x))
      rw [hk] at h2
      rw [h2, hc', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      have h3 := tubeBlock_conj ρ ((mem_irreducibleCharacterFinset _).1 hχ) k
      rw [hk] at h3
      rw [h3, mul_smul_comm, smul_mul_assoc]
    · intro C _ hC
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [tubeBlock_eq_zero ρ χ (conj_representative_ne hr hC), smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp only [hoff x y hxy, Matrix.sum_apply, Matrix.smul_apply, groupTubeProjector_eq_diagonal,
      Matrix.diagonal_apply_ne _ hxy, smul_zero, Finset.sum_const_zero]

/-- The operators `P_{h,χ}` lie in the span of the enlarged operators. -/
theorem groupTubeProjector_mem_span (ρ : G →* A) (h : G) (χ : Z(h) → ℂ) :
    groupTubeProjector ρ h χ ∈
      Submodule.span ℂ (Set.range fun p : G × G => groupTube ρ p.1 p.2) :=
  Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ <| Submodule.subset_span ⟨(k⁻¹ * g * k, k⁻¹ * h * k), rfl⟩

/-- **The central idempotents are minimal.** A central element of the span of the enlarged
operators acts on `P_{h,χ}` as a scalar, so a central idempotent below `P_{h,χ}` is zero or
`P_{h,χ}`. Source: arXiv:2011.12127, lines 1597 and 1627–1630. -/
theorem eq_zero_or_eq_groupTubeProjector (ρ : G →* A) {h : G} {χ : Z(h) → ℂ}
    (hχ : χ ∈ irreducibleCharacters (leftRegular ℂ Z(h))) {z : Matrix G G A}
    (hz : z ∈ Submodule.span ℂ (Set.range fun p : G × G => groupTube ρ p.1 p.2))
    (hc : ∀ g y, Commute z (groupTube ρ g y)) (hzz : z * z = z)
    (hle : z * groupTubeProjector ρ h χ = z) :
    z = 0 ∨ z = groupTubeProjector ρ h χ := by
  classical
  obtain ⟨hoff, hconj, hent⟩ := central_entries ρ hz hc
  obtain ⟨c, hc'⟩ := hent h
  have hP := groupTubeProjector_mul_self ρ hχ
  have key : z * groupTubeProjector ρ h χ = c χ • groupTubeProjector ρ h χ := by
    have hd : z = Matrix.diagonal fun x => z x x := by
      ext x y
      by_cases hxy : x = y
      · rw [hxy, Matrix.diagonal_apply_eq]
      · rw [hoff x y hxy, Matrix.diagonal_apply_ne _ hxy]
    rw [hd, groupTubeProjector_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext x
    by_cases hx : ∃ k : G, k⁻¹ * h * k = x
    · obtain ⟨k, rfl⟩ := hx
      rw [Pi.smul_apply, tubeBlock_conj ρ hχ, hconj]
      have h1 : z h h * characterIdempotent (ρ.comp Z(h).subtype) χ =
          c χ • characterIdempotent (ρ.comp Z(h).subtype) χ := by
        rw [hc', Finset.sum_mul, Finset.sum_eq_single χ]
        · rw [smul_mul_assoc, characterIdempotent_mul_self _ hχ]
        · intro χ' hχ' hne
          rw [smul_mul_assoc, characterIdempotent_mul_of_ne _
            ((mem_irreducibleCharacterFinset _).1 hχ') hχ hne, smul_zero]
        · exact fun h' => absurd ((mem_irreducibleCharacterFinset _).2 hχ) h'
      set e := characterIdempotent (ρ.comp Z(h).subtype) χ
      calc ρ k⁻¹ * z h h * ρ k * (ρ k⁻¹ * e * ρ k) =
            ρ k⁻¹ * z h h * (ρ k * ρ k⁻¹) * e * ρ k := by simp only [mul_assoc]
        _ = c χ • (ρ k⁻¹ * e * ρ k) := by
            rw [← map_mul, mul_inv_cancel, map_one, mul_one, mul_assoc (ρ k⁻¹), h1,
              mul_smul_comm, smul_mul_assoc]
    · rw [Pi.smul_apply, tubeBlock_eq_zero ρ χ (not_exists.1 hx), mul_zero, smul_zero]
  rw [hle] at key
  have h2 : (c χ * c χ) • groupTubeProjector ρ h χ = c χ • groupTubeProjector ρ h χ := by
    rw [← key, ← hzz, key, smul_mul_smul_comm, hP]
  rw [← sub_eq_zero, ← sub_smul, ← mul_sub_one] at h2
  obtain h3 | h3 := smul_eq_zero.1 h2
  · obtain h4 | h4 := mul_eq_zero.1 h3
    · exact .inl (by rw [key, h4, zero_smul])
    · exact .inr (by rw [key, sub_eq_zero.1 h4, one_smul])
  · exact .inl (by rw [key, h3, smul_zero])

end TNLean.PEPS
