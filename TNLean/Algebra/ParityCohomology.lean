/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.ConjugateProjectiveRepresentation
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Cohomology of elementary abelian 2-groups with a conjugation parity

Let `G` be a finite group in which every element squares to one, of order `2 ^ n`, and let
`ε : G → ℤ₂` be a nontrivial homomorphism. Let the elements with `ε g ≠ 1` act on `U(1)` by complex
conjugation and the others trivially. Then

* `H²(G, U(1)) ≃ ℤ₂ ^ (n (n - 1) / 2 + 1)` (`ParityCohomology.nonempty_H2_addEquiv`),
* `H¹(G, U(1)) ≃ ℤ₂ ^ (n - 1)` (`ParityCohomology.nonempty_H1_addEquiv`).

For `n = 4` this gives `ℤ₂ ^ 7` and `ℤ₂ ^ 3`, hence 1024 pairs of classes
(`ParityCohomology.card_H2_mul_card_H1_eq`). The source obtains these groups from the Smith normal
form of the cocycle conditions.

The proof uses the squares of the antiunitary symmetries. For a two-cocycle `ω` and an odd element
`g`, the number `ω (g, g) * ω (1, 1)` is `1` or `-1` and depends only on the class of `ω`. Fix an
odd element `t` and generators `e i` of the even elements that together with `t` form a basis of
`G`. If the invariant is `1` at `t`, `t * e i` and `t * e i * e j`, then the extension of `G` by
`U(1)` with factor system `ω` contains commuting involutions above `t` and the `e i`, so it splits.
Conversely the signs of bilinear forms are cocycles, and they take every value of the invariant at
these elements. The proof needs only that the coefficient group has square roots and one element of
order two, on which the odd elements act by inversion.

This is group cohomology without tensor networks; it belongs in QICLean, next to
`QICLean/Algebra/Cohomology/ConjugateProjectiveRepresentation.lean`, and is to move there with the
next change of the pin.

Source: arXiv:2011.12127, Section III.A, `Papers/2011.12127/TN-Review-main.tex`, line 1161.
-/

public section

open groupCohomology Multiplicative

namespace ParityCohomology

section Extension

variable {G U : Type} [Group G] [CommGroup U] [MulDistribMulAction G U] {ω : G × G → U}

/-- The extension of `G` by `U` with factor system `ω`. -/
private def Ext (_ : IsMulCocycle₂ ω) : Type := U × G

private instance (hω : IsMulCocycle₂ ω) : Mul (Ext hω) :=
  ⟨fun a b => (a.1 * a.2 • b.1 * ω (a.2, b.2), a.2 * b.2)⟩

private instance (hω : IsMulCocycle₂ ω) : One (Ext hω) := ⟨((ω (1, 1))⁻¹, 1)⟩

private instance (hω : IsMulCocycle₂ ω) : Inv (Ext hω) :=
  ⟨fun a => ((ω (1, 1))⁻¹ * (ω (a.2⁻¹, a.2))⁻¹ * (a.2⁻¹ • a.1)⁻¹, a.2⁻¹)⟩

private theorem ext_mul (hω : IsMulCocycle₂ ω) (a b : Ext hω) :
    a * b = (a.1 * a.2 • b.1 * ω (a.2, b.2), a.2 * b.2) := rfl

private theorem ext_one (hω : IsMulCocycle₂ ω) : (1 : Ext hω) = ((ω (1, 1))⁻¹, 1) := rfl

private instance (hω : IsMulCocycle₂ ω) : Group (Ext hω) :=
  Group.ofLeftAxioms
    (fun a b c => Prod.ext (by
      change a.1 * a.2 • b.1 * ω (a.2, b.2) * (a.2 * b.2) • c.1 * ω (a.2 * b.2, c.2) =
        a.1 * a.2 • (b.1 * b.2 • c.1 * ω (b.2, c.2)) * ω (a.2, b.2 * c.2)
      have h := hω a.2 b.2 c.2
      simp only [smul_mul', mul_smul]
      calc _ = a.1 * a.2 • b.1 * a.2 • b.2 • c.1 * (ω (a.2 * b.2, c.2) * ω (a.2, b.2)) := by
            ac_rfl
        _ = _ := by rw [h]; ac_rfl) (mul_assoc a.2 b.2 c.2))
    (fun a => Prod.ext (by
      change (ω (1, 1))⁻¹ * (1 : G) • a.1 * ω (1, a.2) = a.1
      rw [one_smul, map_one_fst_of_isMulCocycle₂ hω a.2, mul_right_comm]
      exact inv_mul_cancel_left (ω (1, 1)) a.1 |>.symm ▸ by rw [inv_mul_cancel, one_mul])
      (one_mul a.2))
    (fun a => Prod.ext (by
      change (ω (1, 1))⁻¹ * (ω (a.2⁻¹, a.2))⁻¹ * (a.2⁻¹ • a.1)⁻¹ * a.2⁻¹ • a.1 * ω (a.2⁻¹, a.2) =
        (ω (1, 1))⁻¹
      simp [mul_assoc]) (inv_mul_cancel a.2))

/-- The projection of the extension to `G`. -/
private def proj (hω : IsMulCocycle₂ ω) : Ext hω →* G where
  toFun a := a.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A splitting of the extension makes the factor system a coboundary. -/
private theorem isMulCoboundary₂_of_section (hω : IsMulCocycle₂ ω) (s : G →* Ext hω)
    (hs : (proj hω).comp s = MonoidHom.id G) : IsMulCoboundary₂ ω := by
  have h2 (g : G) : (s g).2 = g := DFunLike.congr_fun hs g
  refine ⟨fun g => ((s g).1)⁻¹, fun g h => ?_⟩
  have h1 := congrArg Prod.fst (s.map_mul g h)
  rw [ext_mul] at h1
  simp only [h2] at h1
  simp only [h1, smul_inv']
  rw [div_inv_eq_mul, mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]
  ac_rfl

/-- The homomorphism from the group of order two given by an involution. -/
private def ofInvolution {M : Type*} [Monoid M] (a : M) (ha : a * a = 1) :
    SymmetryParity →* M where
  toFun z := if z = 1 then 1 else a
  map_one' := ite_eq_left rfl
  map_mul' x y := by
    rcases SymmetryParity.symmetryParity_cases x with rfl | rfl <;>
      rcases SymmetryParity.symmetryParity_cases y with rfl | rfl <;> simp [ha]

private theorem commute_of_sq {M : Type*} [Group M] {a b : M} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b * (a * b) = 1) : Commute a b := by
  have h := eq_inv_of_mul_eq_one_left hab
  rwa [_root_.mul_inv_rev, ← eq_inv_of_mul_eq_one_left ha, ← eq_inv_of_mul_eq_one_left hb] at h

end Extension

/-! ### The cocycles of an elementary abelian group in coordinates -/

section Coordinates

variable {G U ι : Type} [Group G] [CommGroup U] [MulDistribMulAction G U]
  (χ : G ≃* (Option ι → SymmetryParity))

/-- The element of `G` with a single nontrivial coordinate. -/
private def gen [DecidableEq ι] (i : Option ι) : G :=
  χ.symm (Pi.mulSingle i SymmetryParity.oddParity)

/-- The coordinates of an element as a vector over the field with two elements. -/
private def coord (g : G) : Option ι → ZMod 2 := fun i => toAdd (χ g i)

private theorem coord_mul (g h : G) : coord χ (g * h) = coord χ g + coord χ h := by
  ext i; simp [coord]

private theorem coord_one : coord χ 1 = 0 := by
  ext i; simp [coord]

private theorem coord_gen [DecidableEq ι] (i : Option ι) : coord χ (gen χ i) = Pi.single i 1 := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [coord, gen, SymmetryParity.oddParity]
  · simp [coord, gen, h]

private theorem gen_mul_self [DecidableEq ι] (i : Option ι) : gen χ i * gen χ i = 1 := by
  rw [gen, ← map_mul, ← Pi.mulSingle_mul, SymmetryParity.oddParity_mul_self, Pi.mulSingle_one,
    map_one]

include χ in
private theorem mul_self (g : G) : g * g = 1 := by
  apply χ.injective
  ext i
  rcases SymmetryParity.symmetryParity_cases (χ g i) with h | h <;> simp [h]

/-- The invariant of a factor system at an element of odd parity. -/
private def sq (ω : G × G → U) (g : G) : U := ω (g, g) * ω (1, 1)

/-- The action of `G` on `U`: trivial on the even elements, inversion on the odd elements. -/
private def IsParityAction (U : Type) [CommGroup U] [MulDistribMulAction G U] : Prop :=
  ∀ (g : G) (u : U), g • u = if coord χ g none = 0 then u else u⁻¹

variable {χ}

private theorem sq_eq_one_of_odd {ω : G × G → U} (hω : IsMulCocycle₂ ω)
    (hact : IsParityAction χ U) {g : G} (hg : coord χ g none ≠ 0) (hq : sq ω g = 1) (W : Ext hω)
    (hW : proj hω W = g) : W * W = 1 := by
  obtain ⟨u, k⟩ := W
  obtain rfl : k = g := hW
  refine Prod.ext ?_ (mul_self χ k)
  change u * k • u * ω (k, k) = (ω (1, 1))⁻¹
  rw [hact, ite_eq_right hg, mul_inv_cancel, one_mul]
  exact eq_inv_of_mul_eq_one_left hq

/-- A factor system whose invariant is trivial at `t`, `t e_i` and `t e_i e_j` is a coboundary. -/
private theorem isMulCoboundary₂_of_sq [Finite ι] [DecidableEq ι] {ω : G × G → U}
    (hω : IsMulCocycle₂ ω)
    (hact : IsParityAction χ U) (hroot : ∀ u : U, ∃ v, v * v = u)
    (h0 : sq ω (gen χ none) = 1) (h1 : ∀ i, sq ω (gen χ none * gen χ (some i)) = 1)
    (h2 : ∀ i j, i ≠ j → sq ω (gen χ none * (gen χ (some i) * gen χ (some j))) = 1) :
    IsMulCoboundary₂ ω := by
  have := Fintype.ofFinite ι
  have hV (i : ι) : ∃ V : Ext hω, V * V = 1 ∧ proj hω V = gen χ (some i) := by
    obtain ⟨u, hu⟩ := hroot (ω (gen χ (some i), gen χ (some i)) * ω (1, 1))⁻¹
    refine ⟨(u, gen χ (some i)), Prod.ext ?_ (gen_mul_self χ _), rfl⟩
    change u * gen χ (some i) • u * ω (gen χ (some i), gen χ (some i)) = (ω (1, 1))⁻¹
    rw [hact, ite_eq_left (by simp [coord_gen]), hu, _root_.mul_inv_rev, inv_mul_cancel_right]
  choose V hVV hVp using hV
  let T : Ext hω := (1, gen χ none)
  have hTT : T * T = 1 := sq_eq_one_of_odd hω hact (by simp [coord_gen]) h0 T rfl
  have hTV (i : ι) : Commute T (V i) := commute_of_sq hTT (hVV i) <|
    sq_eq_one_of_odd hω hact (by simp [coord_gen, coord_mul]) (h1 i) _ (by
      rw [map_mul, hVp]; rfl)
  have hVV' (i j : ι) (hij : i ≠ j) : Commute (V i) (V j) := by
    refine commute_of_sq (hVV i) (hVV j) ?_
    have h := sq_eq_one_of_odd hω hact (by simp [coord_gen, coord_mul]) (h2 i j hij)
      (T * (V i * V j)) (by rw [map_mul, map_mul, hVp, hVp]; rfl)
    rwa [((hTV i).mul_right (hTV j)).symm.mul_mul_mul_comm, hTT, one_mul] at h
  let W : Option ι → Ext hω := fun i => i.elim T V
  have hW (i) : W i * W i = 1 := by cases i <;> [exact hTT; exact hVV _]
  have hc : Pairwise fun i j => ∀ x y, Commute (ofInvolution (W i) (hW i) x)
      (ofInvolution (W j) (hW j) y) := by
    have hWW (i j) (hij : i ≠ j) : Commute (W i) (W j) := by
      rcases i with _ | i <;> rcases j with _ | j
      · exact absurd rfl hij
      · exact hTV j
      · exact (hTV i).symm
      · exact hVV' i j (fun h => hij (congrArg some h))
    intro i j hij x y
    simp only [ofInvolution, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs <;> simp [hWW i j hij]
  refine isMulCoboundary₂_of_section hω
    ((MonoidHom.noncommPiCoprod _ hc).comp χ.toMonoidHom) ?_
  have hid : (χ.toMonoidHom.comp (proj hω)).comp (MonoidHom.noncommPiCoprod _ hc) =
      MonoidHom.id _ := by
    refine MonoidHom.functions_ext' _ _ _ fun i => ?_
    refine MonoidHom.ext fun z => ?_
    rcases SymmetryParity.symmetryParity_cases z with rfl | rfl
    · simp
    · have h : proj hω (W i) = gen χ i := by cases i <;> [rfl; exact hVp _]
      simp [ofInvolution, h, gen]
  ext g
  exact χ.injective (DFunLike.congr_fun hid (χ g))

/-- The invariant of a coboundary is trivial at the odd elements. -/
private theorem sq_eq_one_of_isMulCoboundary₂ {ω : G × G → U} (hω : IsMulCoboundary₂ ω)
    (hact : IsParityAction χ U) {g : G} (hg : coord χ g none ≠ 0) : sq ω g = 1 := by
  obtain ⟨x, hx⟩ := hω
  rw [sq, ← hx, ← hx, hact, ite_eq_right hg, mul_self χ, one_smul, mul_one, div_mul_cancel,
    div_mul_eq_mul_div, div_mul_cancel, inv_mul_cancel]

/-- The invariant of a cocycle is a sign. -/
private theorem sq_mul_self {ω : G × G → U} (hω : IsMulCocycle₂ ω)
    (hact : IsParityAction χ U) {g : G} (hg : coord χ g none ≠ 0) : sq ω g * sq ω g = 1 := by
  have h := hω g g g
  rw [mul_self χ, map_one_fst_of_isMulCocycle₂ hω g, map_one_snd_of_isMulCocycle₂ hω g, hact, hact,
    ite_eq_right hg, ite_eq_right hg, ← _root_.mul_inv] at h
  refine mul_eq_one_iff_eq_inv.mpr ?_
  rw [sq, ← h, mul_comm]

section Sign

variable (χ) (sgn : SymmetryParity →* U)

/-- The sign of a bilinear form in the coordinates. -/
private def formCocycle [Fintype ι] (M : Matrix (Option ι) (Option ι) (ZMod 2)) (p : G × G) : U :=
  sgn (ofAdd (coord χ p.1 ⬝ᵥ M.mulVec (coord χ p.2)))

variable {χ}

private theorem smul_sgn (hact : IsParityAction χ U) (g : G) (z : SymmetryParity) :
    g • sgn z = sgn z := by
  rw [hact]
  split_ifs
  · rfl
  · rw [← map_inv]
    congr 1
    revert z
    decide

private theorem formCocycle_isMulCocycle₂ [Fintype ι] (hact : IsParityAction χ U)
    (M : Matrix (Option ι) (Option ι) (ZMod 2)) : IsMulCocycle₂ (formCocycle χ sgn M) := by
  intro g h k
  simp only [formCocycle, smul_sgn sgn hact, ← map_mul, ← ofAdd_add, coord_mul, add_dotProduct,
    Matrix.mulVec_add, dotProduct_add]
  congr 2
  ring

omit [MulDistribMulAction G U] in
private theorem sq_formCocycle [Fintype ι] (M : Matrix (Option ι) (Option ι) (ZMod 2))
    (g : G) :
    sq (formCocycle χ sgn M) g = sgn (ofAdd (coord χ g ⬝ᵥ M.mulVec (coord χ g))) := by
  simp [sq, formCocycle, coord_one]

/-- The bilinear form with prescribed values at `t`, `t e_i` and `t e_i e_j`. -/
private def formMatrix [LinearOrder ι] (a : Option (Sym2 ι) → ZMod 2) :
    Matrix (Option ι) (Option ι) (ZMod 2)
  | none, none => a none
  | some i, some j =>
    if i = j then a (some s(i, i)) + a none
    else if i < j then a (some s(i, j)) + a (some s(i, i)) + a (some s(j, j)) + a none else 0
  | _, _ => 0

private theorem formMatrix_add [LinearOrder ι] (a b : Option (Sym2 ι) → ZMod 2) :
    formMatrix (a + b) = formMatrix a + formMatrix b := by
  ext i j
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp only [formMatrix, Matrix.add_apply, Pi.add_apply, add_zero]
  split_ifs <;> ring

/-- The odd element at which the invariant reads off one coordinate of the class. -/
private def point [DecidableEq ι] (χ : G ≃* (Option ι → SymmetryParity)) (i j : ι) : G :=
  if i = j then gen χ none * gen χ (some i)
  else gen χ none * (gen χ (some i) * gen χ (some j))

private theorem point_odd [DecidableEq ι] (i j : ι) : coord χ (point χ i j) none ≠ 0 := by
  rw [point]
  split_ifs <;> simp [coord_mul, coord_gen]

private theorem formMatrix_none [Fintype ι] [LinearOrder ι] (a : Option (Sym2 ι) → ZMod 2) :
    coord χ (gen χ none) ⬝ᵥ (formMatrix a).mulVec (coord χ (gen χ none)) = a none := by
  simp [coord_gen, formMatrix]

private theorem formMatrix_point [Fintype ι] [LinearOrder ι] (a : Option (Sym2 ι) → ZMod 2)
    (i j : ι) : coord χ (point χ i j) ⬝ᵥ (formMatrix a).mulVec (coord χ (point χ i j)) =
      a (some s(i, j)) := by
  have h2 (z : ZMod 2) : z + z = 0 := CharTwo.add_self_eq_zero z
  rw [point]
  split_ifs with h
  · subst h
    simp only [coord_mul, coord_gen, add_dotProduct, Matrix.mulVec_add, dotProduct_add,
      single_dotProduct, Matrix.mulVec_single]
    simp [formMatrix]
    linear_combination h2 (a none)
  · simp only [coord_mul, coord_gen, add_dotProduct, Matrix.mulVec_add, dotProduct_add,
      single_dotProduct, Matrix.mulVec_single]
    rcases lt_or_gt_of_ne h with h' | h'
    · simp [formMatrix, h, h', h'.not_gt, Ne.symm h]
      linear_combination 2 * h2 (a none) + h2 (a (some s(i, i))) + h2 (a (some s(j, j)))
    · simp [formMatrix, h, h', h'.not_gt, Ne.symm h, Sym2.eq_swap (a := j)]
      linear_combination 2 * h2 (a none) + h2 (a (some s(i, i))) + h2 (a (some s(j, j)))

/-- The class with prescribed invariants. -/
private noncomputable def h2Hom [Fintype ι] [LinearOrder ι] (hact : IsParityAction χ U) :
    (Option (Sym2 ι) → ZMod 2) →+ H2 (Rep.ofMulDistribMulAction G U) :=
  AddMonoidHom.mk' (fun a => H2π (Rep.ofMulDistribMulAction G U)
    (cocyclesOfIsMulCocycle₂ (formCocycle_isMulCocycle₂ sgn hact (formMatrix a)))) (by
    intro a b
    rw [← map_add]
    congr 1
    apply Subtype.ext
    funext p
    change Additive.ofMul (formCocycle χ sgn (formMatrix (a + b)) p) =
      Additive.ofMul (formCocycle χ sgn (formMatrix a) p * formCocycle χ sgn (formMatrix b) p)
    rw [formMatrix_add, formCocycle, Matrix.add_mulVec, dotProduct_add, ofAdd_add, map_mul]
    rfl)

private theorem H2π_eq_iff_div {ω ω' : G × G → U} (hω : IsMulCocycle₂ ω)
    (hω' : IsMulCocycle₂ ω') :
    H2π (Rep.ofMulDistribMulAction G U) (cocyclesOfIsMulCocycle₂ hω) =
      H2π (Rep.ofMulDistribMulAction G U) (cocyclesOfIsMulCocycle₂ hω') ↔
      IsMulCoboundary₂ (ω / ω') := by
  rw [H2π_eq_iff]
  exact ⟨fun h => isMulCoboundary₂_of_mem_coboundaries₂ _ h,
    fun h => (coboundariesOfIsMulCoboundary₂ h).property⟩

private theorem isMulCocycle₂_div {ω ω' : G × G → U} (hω : IsMulCocycle₂ ω)
    (hω' : IsMulCocycle₂ ω') : IsMulCocycle₂ (ω / ω') := fun g h k => by
  simp only [Pi.div_apply, smul_div', div_mul_div_comm, hω g h k, hω' g h k]

omit [MulDistribMulAction G U] in
private theorem sq_div (ω ω' : G × G → U) (g : G) : sq (ω / ω') g = sq ω g / sq ω' g := by
  simp only [sq, Pi.div_apply, div_mul_div_comm]

private theorem h2Hom_bijective [Fintype ι] [LinearOrder ι] (hact : IsParityAction χ U)
    (hroot : ∀ u : U, ∃ v, v * v = u) (hinj : Function.Injective sgn)
    (hsgn : ∀ u : U, u * u = 1 → ∃ z, sgn z = u) : Function.Bijective (h2Hom sgn hact) := by
  have hnone : coord χ (gen χ none) none ≠ 0 := by simp [coord_gen]
  constructor
  · intro a b hab
    have h := (H2π_eq_iff_div (formCocycle_isMulCocycle₂ sgn hact _)
      (formCocycle_isMulCocycle₂ sgn hact _)).mp hab
    have hval {g : G} (hg : coord χ g none ≠ 0) :
        coord χ g ⬝ᵥ (formMatrix a).mulVec (coord χ g) =
          coord χ g ⬝ᵥ (formMatrix b).mulVec (coord χ g) := by
      have h1 := sq_eq_one_of_isMulCoboundary₂ h hact hg
      rw [sq_div, div_eq_one, sq_formCocycle, sq_formCocycle] at h1
      exact ofAdd.injective (hinj h1)
    ext (_ | z)
    · simpa only [formMatrix_none] using hval hnone
    · induction z with | _ i j => simpa only [formMatrix_point] using hval (point_odd (χ := χ) i j)
  · intro c
    induction c using H2_induction_on with | _ x
    set ω : G × G → U := Additive.toMul ∘ x.val with hωdef
    have hω : IsMulCocycle₂ ω := isMulCocycle₂_of_mem_cocycles₂ _ x.property
    have hz (g : G) : ∃ z, coord χ g none ≠ 0 → sgn z = sq ω g := by
      by_cases hg : coord χ g none ≠ 0
      · exact (hsgn _ (sq_mul_self hω hact hg)).imp fun _ h _ => h
      · exact ⟨1, fun h => absurd h hg⟩
    choose z hz using hz
    have hcomm (i j : ι) : point χ i j = point χ j i := by
      have hab (g h : G) : g * h = h * g := χ.injective (by rw [map_mul, map_mul, mul_comm])
      simp only [point, eq_comm (a := j)]
      split_ifs with h
      · rw [h]
      · rw [hab (gen χ (some i))]
    let a : Option (Sym2 ι) → ZMod 2 := fun o => o.elim (toAdd (z (gen χ none))) fun p =>
      p.lift ⟨fun i j => toAdd (z (point χ i j)), fun i j => by beta_reduce; rw [hcomm]⟩
    refine ⟨a, ?_⟩
    refine ((H2π_eq_iff_div (formCocycle_isMulCocycle₂ sgn hact _) hω).mpr ?_)
    have h0 : sq (formCocycle χ sgn (formMatrix a) / ω) (gen χ none) = 1 := by
      rw [sq_div, div_eq_one, sq_formCocycle, formMatrix_none]
      exact hz _ hnone
    have hp (i j) : sq (formCocycle χ sgn (formMatrix a) / ω) (point χ i j) = 1 := by
      rw [sq_div, div_eq_one, sq_formCocycle, formMatrix_point]
      exact hz _ (point_odd i j)
    refine isMulCoboundary₂_of_sq
      (isMulCocycle₂_div (formCocycle_isMulCocycle₂ sgn hact _) hω) hact hroot h0
      (fun i => by simpa [point] using hp i i) (fun i j hij => by simpa [point, hij] using hp i j)

/-! ### Degree one -/

/-- The sign character with prescribed values at the even generators. -/
private def signCocycle [Fintype ι] (a : ι → ZMod 2) (g : G) : U :=
  sgn (ofAdd (a ⬝ᵥ fun i => coord χ g (some i)))

private theorem signCocycle_isMulCocycle₁ [Fintype ι] (hact : IsParityAction χ U)
    (a : ι → ZMod 2) : IsMulCocycle₁ (signCocycle (χ := χ) sgn a) := by
  intro g h
  simp only [signCocycle, smul_sgn sgn hact, ← map_mul, ← ofAdd_add]
  rw [← dotProduct_add, add_comm, coord_mul]
  rfl

omit [MulDistribMulAction G U] in
private theorem signCocycle_gen [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) (i : ι) :
    signCocycle (χ := χ) sgn a (gen χ (some i)) = sgn (ofAdd (a i)) := by
  have h : (fun j => coord χ (gen χ (some i)) (some j)) = Pi.single i 1 := by
    ext j
    simp [coord_gen, Pi.single_apply]
  rw [signCocycle, h, dotProduct_single, mul_one]

/-- The class of a sign character. -/
private noncomputable def h1Hom [Fintype ι] (hact : IsParityAction χ U) :
    (ι → ZMod 2) →+ H1 (Rep.ofMulDistribMulAction G U) :=
  AddMonoidHom.mk' (fun a => H1π (Rep.ofMulDistribMulAction G U)
    (cocyclesOfIsMulCocycle₁ (signCocycle_isMulCocycle₁ sgn hact a))) (by
    intro a b
    rw [← map_add]
    congr 1
    apply Subtype.ext
    funext g
    change Additive.ofMul (signCocycle sgn (a + b) g) =
      Additive.ofMul (signCocycle sgn a g * signCocycle sgn b g)
    rw [signCocycle, add_dotProduct, ofAdd_add, map_mul]
    rfl)

private theorem H1π_eq_iff_div {φ φ' : G → U} (hφ : IsMulCocycle₁ φ) (hφ' : IsMulCocycle₁ φ') :
    H1π (Rep.ofMulDistribMulAction G U) (cocyclesOfIsMulCocycle₁ hφ) =
      H1π (Rep.ofMulDistribMulAction G U) (cocyclesOfIsMulCocycle₁ hφ') ↔
      IsMulCoboundary₁ (φ / φ') := by
  rw [H1π_eq_iff]
  exact ⟨fun h => isMulCoboundary₁_of_mem_coboundaries₁ _ h,
    fun h => (coboundariesOfIsMulCoboundary₁ h).property⟩

private theorem h1Hom_bijective [Fintype ι] (hact : IsParityAction χ U)
    (hroot : ∀ u : U, ∃ v, v * v = u) (hinj : Function.Injective sgn)
    (hsgn : ∀ u : U, u * u = 1 → ∃ z, sgn z = u) : Function.Bijective (h1Hom sgn hact) := by
  classical
  have heven (i : ι) (u : U) : gen χ (some i) • u = u := by
    rw [hact, ite_eq_left (by simp [coord_gen])]
  constructor
  · intro a b hab
    obtain ⟨x, hx⟩ := (H1π_eq_iff_div (signCocycle_isMulCocycle₁ sgn hact _)
      (signCocycle_isMulCocycle₁ sgn hact _)).mp hab
    ext i
    have h := hx (gen χ (some i))
    rw [heven, div_self', Pi.div_apply, signCocycle_gen, signCocycle_gen, eq_comm, div_eq_one] at h
    exact ofAdd.injective (hinj h)
  · intro c
    induction c using H1_induction_on with | _ x
    set φ : G → U := Additive.toMul ∘ x.val with hφdef
    have hφ : IsMulCocycle₁ φ := isMulCocycle₁_of_mem_cocycles₁ _ x.property
    have hz (i : ι) : ∃ z, sgn z = φ (gen χ (some i)) := hsgn _ <| by
      have h := hφ (gen χ (some i)) (gen χ (some i))
      rwa [heven, mul_self χ, map_one_of_isMulCocycle₁ hφ, eq_comm] at h
    choose z hz using hz
    refine ⟨fun i => toAdd (z i),
      (H1π_eq_iff_div (signCocycle_isMulCocycle₁ sgn hact _) hφ).mpr ?_⟩
    set θ : G → U := signCocycle sgn (fun i => toAdd (z i)) / φ with hθdef
    have hθ (g h : G) : θ (g * h) = g • θ h * θ g := by
      simp only [hθdef, Pi.div_apply, smul_div', div_mul_div_comm, hφ g h,
        signCocycle_isMulCocycle₁ sgn hact _ g h]
    obtain ⟨y, hy⟩ := hroot (θ (gen χ none))⁻¹
    refine ⟨y, fun g => ?_⟩
    have hcob (g h : G) : (g * h) • y / y = g • (h • y / y) * (g • y / y) := by
      rw [smul_div', mul_smul, div_mul_div_cancel]
    let S : Subgroup G :=
      { carrier := {g | g • y / y = θ g}
        one_mem' := by
          have h := hθ 1 1
          rw [one_mul, one_smul, eq_comm, mul_eq_left] at h
          simp [h]
        mul_mem' := fun {g h} hg hh => by
          rw [Set.mem_ofPred_eq] at hg hh ⊢
          rw [hcob, hθ, hg, hh]
        inv_mem' := fun {g} hg => by
          rwa [inv_eq_of_mul_eq_one_left (mul_self χ g)] }
    have hgen (i : Option ι) : gen χ i ∈ S := by
      rcases i with _ | i
      · change gen χ none • y / y = θ (gen χ none)
        rw [hact, ite_eq_right (by simp [coord_gen]), div_eq_mul_inv, ← _root_.mul_inv, hy, inv_inv]
      · change gen χ (some i) • y / y = θ (gen χ (some i))
        rw [heven, div_self', hθdef, Pi.div_apply, signCocycle_gen, ofAdd_toAdd, hz, div_self']
    have hmem : χ g ∈ S.comap χ.symm.toMonoidHom := by
      refine Subgroup.pi_mem_of_mulSingle_mem _ fun i => ?_
      rcases SymmetryParity.symmetryParity_cases (χ g i) with h | h <;> rw [h]
      · rw [Pi.mulSingle_one]; exact one_mem _
      · exact hgen i
    have h : χ.symm (χ g) ∈ S := hmem
    rwa [χ.symm_apply_apply] at h

end Sign

end Coordinates

/-- Coordinates of an elementary abelian 2-group in which a given parity is one coordinate. -/
private theorem exists_coordinates {G : Type} [Group G] {ε : G →* SymmetryParity} (hε : ε ≠ 1)
    (hG : ∀ g : G, g * g = 1) {n : ℕ} (hn : Nat.card G = 2 ^ n) :
    0 < n ∧ ∃ χ : G ≃* (Option (Fin (n - 1)) → SymmetryParity), ∀ g, χ g none = ε g := by
  have hcomm (g h : G) : g * h = h * g := commute_of_sq (hG g) (hG h) (hG _)
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hn]; positivity)
  obtain ⟨t, ht⟩ : ∃ t, ε t = SymmetryParity.oddParity := by
    by_contra! h
    exact hε (MonoidHom.ext fun g =>
      (SymmetryParity.symmetryParity_cases (ε g)).resolve_right (h g))
  let : CommGroup ε.ker := { mul_comm := fun a b => Subtype.ext (hcomm a b) }
  let : Module (ZMod 2) (Additive ε.ker) := AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    exact congrArg Additive.ofMul (Subtype.ext (hG x.toMul))
  let b := Module.finBasis (ZMod 2) (Additive ε.ker)
  set r := Module.finrank (ZMod 2) (Additive ε.ker)
  have hK : Nat.card ε.ker = 2 ^ r := by
    rw [Nat.card_congr (Additive.ofMul.trans b.equivFun.toEquiv)]
    simp
  have hsurj : Function.Surjective ε := fun z => by
    rcases SymmetryParity.symmetryParity_cases z with rfl | rfl
    exacts [⟨1, map_one _⟩, ⟨t, ht⟩]
  have hr : n = r + 1 := by
    have h := ε.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, hK, hn] at h
    refine Nat.pow_right_injective le_rfl ?_
    simpa [pow_succ] using h.symm
  subst hr
  refine ⟨r.succ_pos, ?_⟩
  have hs (g : G) : g * ofInvolution t (hG t) (ε g) ∈ ε.ker := by
    rw [MonoidHom.mem_ker, map_mul]
    rcases SymmetryParity.symmetryParity_cases (ε g) with h | h <;> simp [h, ofInvolution, ht]
  let p : G →* ε.ker :=
    { toFun := fun g => ⟨g * ofInvolution t (hG t) (ε g), hs g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (by
        change g * h * _ = g * _ * (h * _)
        rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc h, ← mul_assoc _ h, hcomm h]) }
  let χ : G →* (Option (Fin r) → SymmetryParity) :=
    { toFun := fun g i => i.elim (ε g) fun j => ofAdd (b.equivFun (Additive.ofMul (p g)) j)
      map_one' := by ext (_ | i) <;> simp
      map_mul' := fun g h => by ext (_ | i) <;> simp }
  have hinj : Function.Injective χ := by
    refine (injective_iff_map_eq_one χ).mpr fun g hg => ?_
    have h0 : ε g = 1 := congrFun hg none
    have h1 : b.equivFun (Additive.ofMul (p g)) = 0 := by
      ext i
      exact congrArg toAdd (congrFun hg (some i))
    have h2 : p g = 1 := b.equivFun.map_eq_zero_iff.mp h1
    simpa [p, h0] using congrArg Subtype.val h2
  have hbij : Function.Bijective χ := by
    refine Function.Injective.bijective_of_nat_card_le hinj ?_
    rw [hn]
    simp
  exact ⟨MulEquiv.ofBijective χ hbij, fun g => rfl⟩

section Circle

open ConjugateProjectiveRepresentation

private theorem neg_one_mul_self : (-1 : unitary ℂ) * -1 = 1 := by simp

private theorem circle_sign_injective :
    Function.Injective (ofInvolution (-1 : unitary ℂ) neg_one_mul_self) := by
  refine (injective_iff_map_eq_one _).mpr fun z hz => ?_
  rcases SymmetryParity.symmetryParity_cases z with rfl | rfl
  · rfl
  · have h : (-1 : ℂ) = 1 := congrArg (fun u : unitary ℂ => (u : ℂ)) hz
    norm_num at h

private theorem circle_exists_sign (u : unitary ℂ) (hu : u * u = 1) :
    ∃ z, ofInvolution (-1 : unitary ℂ) neg_one_mul_self z = u := by
  have h : (u : ℂ) * u = 1 := congrArg (fun u : unitary ℂ => (u : ℂ)) hu
  rcases mul_self_eq_one_iff.mp h with h | h
  · exact ⟨1, Subtype.ext (by simp [h])⟩
  · exact ⟨SymmetryParity.oddParity, Subtype.ext h.symm⟩

private theorem circle_exists_sqrt (u : unitary ℂ) : ∃ v, v * v = u := by
  have hu : ‖(u : ℂ)‖ = 1 := CStarRing.norm_coe_unitary u
  have h0 : (u : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have hv : Complex.exp (Complex.log u / 2) * Complex.exp (Complex.log u / 2) = u := by
    rw [← Complex.exp_add, add_halves, Complex.exp_log h0]
  have hn : ‖Complex.exp (Complex.log u / 2)‖ = 1 := by
    rw [Complex.norm_exp, Complex.div_ofNat_re, Complex.log_re, hu]
    simp
  refine ⟨⟨Complex.exp (Complex.log u / 2), Unitary.mem_iff.mpr ⟨?_, ?_⟩⟩, Subtype.ext hv⟩
  · rw [Complex.star_def, Complex.conj_mul', hn]; simp
  · rw [Complex.star_def, Complex.mul_conj', hn]; simp

variable {G : Type} [Group G]

private theorem isParityAction_circle {ι : Type} {ε : G →* SymmetryParity}
    {χ : G ≃* (Option ι → SymmetryParity)} (hχ : ∀ g, χ g none = ε g) :
    letI := parityUnitaryAction ε
    IsParityAction χ (unitary ℂ) := by
  intro g u
  change parityUnitary (ε g) u = _
  simp only [parityUnitary, coord, hχ, toAdd_eq_zero, Unitary.star_eq_inv]

/-- **The second cohomology of an elementary abelian 2-group with a conjugation parity.** Let every
element of `G` square to one, let `G` have order `2 ^ n`, and let the odd elements of a nontrivial
parity act on `U(1)` by conjugation. Then `H²(G, U(1)) ≃ ℤ₂ ^ (n (n - 1) / 2 + 1)`.
Source: arXiv:2011.12127, line 1161, for `ℤ₂ × ℤ₂ × ℤ₂ᵀ × ℤ₂ᴿ` and `ℤ₂ × ℤ₂ᵀ`. -/
theorem nonempty_H2_addEquiv {ε : G →* SymmetryParity} (hε : ε ≠ 1) (hG : ∀ g : G, g * g = 1)
    {n : ℕ} (hn : Nat.card G = 2 ^ n) :
    Nonempty (H2 (parityUnitaryCoefficientRepresentation ε) ≃+
      (Fin (n * (n - 1) / 2 + 1) → ZMod 2)) := by
  obtain ⟨hn0, χ, hχ⟩ := exists_coordinates hε hG hn
  let := parityUnitaryAction ε
  have hc : Fintype.card (Option (Sym2 (Fin (n - 1)))) = n * (n - 1) / 2 + 1 := by
    rw [Fintype.card_option, Sym2.card, Fintype.card_fin, Nat.sub_add_cancel hn0,
      Nat.choose_two_right]
  exact ⟨(AddEquiv.ofBijective _ (h2Hom_bijective _ (isParityAction_circle hχ) circle_exists_sqrt
    circle_sign_injective circle_exists_sign)).symm.trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFinOfCardEq hc).symm).toAddEquiv⟩

/-- **The first cohomology of an elementary abelian 2-group with a conjugation parity.** Under the
assumptions of `nonempty_H2_addEquiv`, `H¹(G, U(1)) ≃ ℤ₂ ^ (n - 1)`.
Source: arXiv:2011.12127, line 1161. -/
theorem nonempty_H1_addEquiv {ε : G →* SymmetryParity} (hε : ε ≠ 1) (hG : ∀ g : G, g * g = 1)
    {n : ℕ} (hn : Nat.card G = 2 ^ n) :
    Nonempty (H1 (parityUnitaryCoefficientRepresentation ε) ≃+ (Fin (n - 1) → ZMod 2)) := by
  obtain ⟨-, χ, hχ⟩ := exists_coordinates hε hG hn
  let := parityUnitaryAction ε
  exact ⟨(AddEquiv.ofBijective _ (h1Hom_bijective _ (isParityAction_circle hχ) circle_exists_sqrt
    circle_sign_injective circle_exists_sign)).symm⟩

/-- **The 1024 pairs of classes.** Let `G` have order 16 and let every element square to one. Let
`t` and `r` be the parities of time reversal and reflection, with `t` and `t * r` nontrivial. Then
there are 1024 pairs of a class in `H²`, twisted by `t * r`, and a class in `H¹`, twisted by `t`.
Source: arXiv:2011.12127, line 1161, where `G = ℤ₂ × ℤ₂ × ℤ₂ᵀ × ℤ₂ᴿ`. -/
theorem card_H2_mul_card_H1_eq (hG : ∀ g : G, g * g = 1) (hn : Nat.card G = 16)
    {t r : G →* SymmetryParity} (ht : t ≠ 1) (htr : t * r ≠ 1) :
    Nat.card (H2 (parityUnitaryCoefficientRepresentation (t * r))) *
      Nat.card (H1 (parityUnitaryCoefficientRepresentation t)) = 1024 := by
  obtain ⟨e⟩ := nonempty_H2_addEquiv htr hG (n := 4) hn
  obtain ⟨f⟩ := nonempty_H1_addEquiv ht hG (n := 4) hn
  rw [Nat.card_congr e.toEquiv, Nat.card_congr f.toEquiv]
  simp

end Circle

end ParityCohomology
