/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.DualHomotopy.TorusDualRectangle
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.Group.End

/-!
# Locally flat transports, finite presentation, and empty-support normal form

This module develops the semantic and algebraic classification of generated
restricted-support homotopies on finite labelled torus dual paths:

1. **Locally flat transports:** reversible fibre transports agreeing on the two
   sides of every allowed square classify `TorusDualHomotopy R` exactly, via the
   universal path-class transport, at arbitrary torus periods.
2. **Finite native presentation:** for positive torus periods, encoding each
   positive east or north step as a free generator in `FreeGroup (X ⊕ X)` and
   imposing fixed native comb root-route relators together with the allowed
   square relators gives a finite presentation with `2 * |X|` generators and at
   most `2 * |X|` relators.
3. **Presentation completeness:** normalizing any locally flat transport along
   the fixed root routes produces a homomorphism from this finitely presented
   group to the permutation group of the origin fibre, proving exact equivalence
   between supported homotopy and equality in the presentation.
4. **Empty-support normal form:** when no square moves are permitted, computable
   signed native letter lists and free-group reduction give a Boolean decision
   procedure for `TorusDualHomotopy ∅`.

Source: restricted generated-move interpretation of SCP10, arXiv:1001.3807v3,
Lemma 6.14, local source lines 2199–2214.

**Scope restriction (positive torus periods for finite presentation):**
`TorusDualFlatTransport` classifies `TorusDualHomotopy` at arbitrary torus
periods; the finite native presentation (`torusDualPresentationRelators`,
`torusDualHomotopy_iff_presentation_word_eq`) and empty-support reduced-word
decider require `0 < width` and `0 < height` (including periods one and two,
where labelled steps remain distinct). See
`docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

@[expose] public section

namespace TNLean.PEPS

section FlatTransport

variable {width height : ℕ}
local notation "X" => TorusVertex width height
local instance flatTransportQuiver : Quiver X := torusDualQuiver width height

/-- Reversible fibre transports, flat on each square allowed by the swept
support. All conditions are local and independent of the compared paths.
Semantic classification for the restricted reading of SCP10, Lemma 6.14. -/
structure TorusDualFlatTransport (R : Set X) (Y : X → Type*) where
  step : {a b : X} → TorusDualStep a b → Y a → Y b
  reverse_step : ∀ {a b : X} (e : TorusDualStep a b) (z : Y a),
    step e.reverse (step e z) = z
  square : ∀ (x : ZMod width) (y : ZMod height), (x + 1, y + 1) ∈ R →
    ∀ z : Y (x, y),
      step (.north (x + 1) y) (step (.east x y) z) =
        step (.east x (y + 1)) (step (.north x y) z)

/-- Compose a locally flat transport along an actual labelled dual path.
Semantic classification for SCP10, Lemma 6.14. -/
def TorusDualFlatTransport.eval {R : Set X} {Y : X → Type*}
    (F : TorusDualFlatTransport R Y) {a : X} :
    {b : X} → TorusDualPath a b → Y a → Y b
  | _, .nil => id
  | _, .cons p e => fun z => F.step e (F.eval p z)

private theorem eval_comp {R : Set X} {Y : X → Type*}
    (F : TorusDualFlatTransport R Y) {a b c : X}
    (p : TorusDualPath a b) (q : TorusDualPath b c) (z : Y a) :
    F.eval (p.comp q) z = F.eval q (F.eval p z) := by
  induction q with
  | nil => rfl
  | cons q e ih => simp only [Quiver.Path.comp_cons, TorusDualFlatTransport.eval, ih]

private theorem eval_reverse_apply {R : Set X} {Y : X → Type*}
    (F : TorusDualFlatTransport R Y) {a b : X}
    (p : TorusDualPath a b) (z : Y a) : F.eval p.reverse (F.eval p z) = z := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    simp only [Quiver.Path.reverse, eval_comp, Quiver.Hom.toPath,
      TorusDualFlatTransport.eval, id_eq]
    change F.eval p.reverse (F.step e.reverse (F.step e (F.eval p z))) = z
    rw [F.reverse_step, ih]

private theorem eval_apply_reverse {R : Set X} {Y : X → Type*}
    (F : TorusDualFlatTransport R Y) {a b : X}
    (p : TorusDualPath a b) (z : Y b) : F.eval p (F.eval p.reverse z) = z := by
  simpa only [Quiver.Path.reverse_reverse] using eval_reverse_apply F p.reverse z

/-- Every generated supported homotopy preserves every locally flat transport.
The transport is constrained only by reversal and allowed elementary squares.
Semantic classification for the restricted reading of SCP10, Lemma 6.14. -/
theorem TorusDualHomotopy.flatTransport_eval_eq {R : Set X} {a b : X}
    {p q : TorusDualPath a b} (h : TorusDualHomotopy R p q)
    {Y : X → Type*} (F : TorusDualFlatTransport R Y) (z : Y a) :
    F.eval p z = F.eval q z := by
  induction h with
  | refl p => rfl
  | symm h ih => exact (ih z).symm
  | trans h k ih ik => exact (ih z).trans (ik z)
  | comp h k ih ik => simp only [eval_comp, ih, ik]
  | @reverse a b p q h ih =>
    have hinj : Function.Injective (F.eval q) :=
      (show Function.LeftInverse (F.eval q.reverse) (F.eval q) from
        fun w => eval_reverse_apply F q w).injective
    apply hinj
    calc
      F.eval q (F.eval p.reverse z) = F.eval p (F.eval p.reverse z) := (ih _).symm
      _ = z := eval_apply_reverse F p z
      _ = F.eval q (F.eval q.reverse z) := (eval_apply_reverse F q z).symm
  | backtrack e => exact F.reverse_step e z
  | square x y hxy => exact F.square x y hxy z

private def pathClassSetoid (R : Set X) (a b : X) : Setoid (TorusDualPath a b) where
  r := TorusDualHomotopy R
  iseqv := ⟨fun p => .refl p, fun h => .symm h, fun h k => .trans h k⟩

private abbrev PathClass (R : Set X) (a b : X) := Quotient (pathClassSetoid R a b)

private def appendClass {R : Set X} {a b c : X} (e : TorusDualStep b c) :
    PathClass R a b → PathClass R a c :=
  Quotient.lift (fun p => Quotient.mk _ (p.cons e))
    (fun _ _ h => Quotient.sound (h.comp (.refl (Quiver.Hom.toPath e))))

private def classTransport (R : Set X) (a : X) :
    TorusDualFlatTransport R (PathClass R a) where
  step := appendClass
  reverse_step := by
    intro b c e z
    induction z using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      exact (TorusDualHomotopy.refl p).comp (.backtrack e)
  square := by
    intro x y hxy z
    induction z using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      exact (TorusDualHomotopy.refl p).comp (.square x y hxy)

private theorem classTransport_eval (R : Set X) {a b c : X}
    (p : TorusDualPath b c) (r : TorusDualPath a b) :
    (classTransport R a).eval p (Quotient.mk _ r) = Quotient.mk _ (r.comp p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    simp only [TorusDualFlatTransport.eval, ih]
    rfl

/-- Positive restricted-support completeness: equality under every reversible
transport flat on the allowed squares is equivalent to generated homotopy.
The quantified fibres live in the base universe `Type`, whereas the transport
structure and its homotopy-invariance theorem are universe-polymorphic. No
period size assumptions are needed. Semantic refinement of SCP10, Lemma 6.14. -/
theorem torusDualHomotopy_iff_flatTransport {R : Set X} {a b : X}
    (p q : TorusDualPath a b) :
    TorusDualHomotopy R p q ↔
      ∀ (Y : X → Type) (F : TorusDualFlatTransport R Y) (z : Y a),
        F.eval p z = F.eval q z := by
  constructor
  · intro h Y F z
    exact h.flatTransport_eval_eq F z
  · intro h
    have he := h (PathClass R a) (classTransport R a) (Quotient.mk _ .nil)
    rw [classTransport_eval, classTransport_eval, Quiver.Path.nil_comp,
      Quiver.Path.nil_comp] at he
    exact Quotient.exact he

end FlatTransport

section PathPresentation

variable {width height : ℕ}
local notation "X" => TorusVertex width height
local instance presentationQuiver : Quiver X := torusDualQuiver width height

/-- The free letter of a labelled native step: east and north use the two
copies of the native vertex set, and reverse steps use inverse letters. -/
def torusDualStepWord {a b : X} : TorusDualStep a b → FreeGroup (X ⊕ X)
  | .east x y => FreeGroup.of (Sum.inl (x, y))
  | .west x y => (FreeGroup.of (Sum.inl (x, y)))⁻¹
  | .north x y => FreeGroup.of (Sum.inr (x, y))
  | .south x y => (FreeGroup.of (Sum.inr (x, y)))⁻¹

private theorem stepWord_reverse {a b : X} (e : TorusDualStep a b) :
    torusDualStepWord e.reverse = (torusDualStepWord e)⁻¹ := by
  cases e <;> simp [TorusDualStep.reverse, torusDualStepWord]

/-- The reverse-ordered free word of a finite labelled native dual path. -/
def torusDualPathWord {a : X} : {b : X} → TorusDualPath a b → FreeGroup (X ⊕ X)
  | _, .nil => 1
  | _, .cons p e => torusDualStepWord e * torusDualPathWord p

private theorem pathWord_comp {a b c : X} (p : TorusDualPath a b) (q : TorusDualPath b c) :
    torusDualPathWord (p.comp q) = torusDualPathWord q * torusDualPathWord p := by
  induction q with
  | nil => simp [torusDualPathWord]
  | cons q e ih => simp only [Quiver.Path.comp_cons, torusDualPathWord, ih, mul_assoc]

private theorem pathWord_reverse {a b : X} (p : TorusDualPath a b) :
    torusDualPathWord p.reverse = (torusDualPathWord p)⁻¹ := by
  induction p with
  | nil => simp only [Quiver.Path.reverse, torusDualPathWord, inv_one]
  | cons p e ih =>
    simp only [Quiver.Path.reverse, pathWord_comp, Quiver.Hom.toPath,
      torusDualPathWord, ih, mul_inv_rev, mul_one]
    change (torusDualPathWord p)⁻¹ * torusDualStepWord e.reverse = _
    rw [stepWord_reverse]

variable [NeZero width] [NeZero height]

/-- A fixed actual path from the origin to each native vertex, obtained from
the integer-coordinate comb. The origin is assigned the constant path. -/
noncomputable def torusDualRootRoute (v : X) : TorusDualPath ((0, 0) : X) v := by
  by_cases hv : v = (0, 0)
  · subst v
    exact .nil
  · simpa only [torusRectCoord_eq, zero_add, ZMod.natCast_zmod_val] using
      torusRectComb (0 : ZMod width) (0 : ZMod height) v.1.val v.2.val

/-- The fixed origin route is the constant labelled path. -/
theorem torusDualRootRoute_zero :
    torusDualRootRoute ((0, 0) : X) = .nil := by
  simp [torusDualRootRoute]

/-- The local face relator at its lower-left dual vertex compares the two
positive east-north and north-east paths. Its primal support is one step
east and north from this native base vertex. -/
def torusDualFaceWord (v : X) : FreeGroup (X ⊕ X) :=
  torusDualPathWord (torusDualEastNorth v.1 v.2) *
    (torusDualPathWord (torusDualNorthEast v.1 v.2))⁻¹

/-- The finite defining relators: all fixed root-route words and the local
face words at exactly the allowed primal square-move supports. -/
noncomputable def torusDualPresentationRelators (R : Finset X) :
    Finset (FreeGroup (X ⊕ X)) :=
  (Finset.univ.image fun v : X => torusDualPathWord (torusDualRootRoute v)) ∪
    (Finset.univ.filter fun v : X => (v.1 + 1, v.2 + 1) ∈ R).image torusDualFaceWord

/-- The presentation has at most twice as many defining relators as native
vertices. The generator type likewise consists of two copies of the vertices. -/
theorem card_torusDualPresentationRelators_le (R : Finset X) :
    (torusDualPresentationRelators R).card ≤ 2 * Fintype.card X := by
  unfold torusDualPresentationRelators
  calc
    _ ≤ (Finset.univ.image fun v : X => torusDualPathWord (torusDualRootRoute v)).card +
        ((Finset.univ.filter fun v : X => (v.1 + 1, v.2 + 1) ∈ R).image
          torusDualFaceWord).card := Finset.card_union_le _ _
    _ ≤ Fintype.card X + Fintype.card X := by
      exact Nat.add_le_add (by simpa only [Finset.card_univ] using
        (Finset.card_image_le (s := Finset.univ)
          (f := fun v : X => torusDualPathWord (torusDualRootRoute v))))
        (Finset.card_image_le.trans (by simpa only [Finset.card_univ] using
          (Finset.card_le_card (Finset.filter_subset
            (fun v : X => (v.1 + 1, v.2 + 1) ∈ R) Finset.univ))))
    _ = 2 * Fintype.card X := by omega

/-- Every generated supported homotopy preserves the image of the actual
native word in the finite presentation defined by the allowed squares.
No word equality is assumed. Source: SCP10, Lemma 6.14, generated moves. -/
theorem TorusDualHomotopy.presentation_word_eq {R : Finset X} {a b : X}
    {p q : TorusDualPath a b} (h : TorusDualHomotopy (R : Set X) p q) :
    PresentedGroup.mk (torusDualPresentationRelators R : Set (FreeGroup (X ⊕ X)))
        (torusDualPathWord p) =
      PresentedGroup.mk (torusDualPresentationRelators R : Set (FreeGroup (X ⊕ X)))
        (torusDualPathWord q) := by
  induction h with
  | refl p => rfl
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik
  | comp h k ih ik => simp only [pathWord_comp, map_mul, ih, ik]
  | reverse h ih => simp only [pathWord_reverse, map_inv, ih]
  | backtrack e =>
    simp only [torusDualPathWord, stepWord_reverse, map_one,
      mul_one, inv_mul_cancel]
  | square x y hxy =>
    apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
    change _ ∈ torusDualPresentationRelators R
    have hm : torusDualFaceWord (x, y) ∈ torusDualPresentationRelators R := by
      unfold torusDualPresentationRelators
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)
    exact hm

end PathPresentation

section PresentationCompleteness

universe u
variable {width height : ℕ}
local notation "X" => TorusVertex width height
local notation "FT" => TorusDualFlatTransport (width := width) (height := height)
local instance presentationCompleteQuiver : Quiver X := torusDualQuiver width height
variable {R : Set (TorusVertex width height)} {Y : TorusVertex width height → Type u}

private def stepEquiv (F : FT R Y) {a b : X}
    (e : TorusDualStep a b) : Y a ≃ Y b where
  toFun := F.step e
  invFun := F.step e.reverse
  left_inv := F.reverse_step e
  right_inv := by
    intro z
    simpa only [TorusDualStep.reverse_reverse] using F.reverse_step e.reverse z

private def pathEquiv (F : FT R Y) {a : X} :
    {b : X} → TorusDualPath a b → Y a ≃ Y b
  | _, .nil => Equiv.refl _
  | _, .cons p e => (pathEquiv F p).trans (stepEquiv F e)

private theorem pathEquiv_apply (F : FT R Y)
    {a b : X} (p : TorusDualPath a b) (z : Y a) : pathEquiv F p z = F.eval p z := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change F.step e (pathEquiv F p z) = F.step e (F.eval p z)
    rw [ih]

variable [NeZero width] [NeZero height]

private noncomputable def rootEquiv (F : FT R Y) (v : X) : Y (0, 0) ≃ Y v :=
  pathEquiv F (torusDualRootRoute v)

private theorem rootEquiv_apply (F : FT R Y) (v : X) (z : Y (0, 0)) :
    rootEquiv F v z = F.eval (torusDualRootRoute v) z := pathEquiv_apply F _ z

private theorem rootEquiv_zero (F : FT R Y) :
    rootEquiv F ((0, 0) : X) = Equiv.refl _ := by
  simp only [rootEquiv, torusDualRootRoute_zero, pathEquiv]

private noncomputable def normalizedStep (F : FT R Y) {a b : X}
    (e : TorusDualStep a b) : Equiv.Perm (Y (0, 0)) :=
  ((rootEquiv F a).trans (stepEquiv F e)).trans (rootEquiv F b).symm

private theorem normalizedStep_apply (F : FT R Y) {a b : X}
    (e : TorusDualStep a b) (z : Y (0, 0)) :
    normalizedStep F e z = (rootEquiv F b).symm (F.step e (rootEquiv F a z)) := rfl

private theorem normalizedStep_reverse (F : FT R Y) {a b : X}
    (e : TorusDualStep a b) : normalizedStep F e.reverse = (normalizedStep F e)⁻¹ := by
  ext z
  rfl

private noncomputable def transportGenerators (F : FT R Y) :
    X ⊕ X → Equiv.Perm (Y (0, 0))
  | .inl (x, y) => normalizedStep F (.east x y)
  | .inr (x, y) => normalizedStep F (.north x y)

private theorem lift_step (F : FT R Y) {a b : X}
    (e : TorusDualStep a b) :
    FreeGroup.lift (transportGenerators F) (torusDualStepWord e) = normalizedStep F e := by
  cases e with
  | east x y => simp only [torusDualStepWord, FreeGroup.lift_apply_of, transportGenerators]
  | north x y => simp only [torusDualStepWord, FreeGroup.lift_apply_of, transportGenerators]
  | west x y =>
    simpa only [torusDualStepWord, map_inv, FreeGroup.lift_apply_of, transportGenerators,
      TorusDualStep.reverse] using (normalizedStep_reverse F (.east x y)).symm
  | south x y =>
    simpa only [torusDualStepWord, map_inv, FreeGroup.lift_apply_of, transportGenerators,
      TorusDualStep.reverse] using (normalizedStep_reverse F (.north x y)).symm

private theorem lift_word_apply (F : FT R Y) {a b : X}
    (p : TorusDualPath a b) (z : Y (0, 0)) :
    FreeGroup.lift (transportGenerators F) (torusDualPathWord p) z =
      (rootEquiv F b).symm (F.eval p (rootEquiv F a z)) := by
  induction p with
  | nil =>
    simp only [torusDualPathWord, map_one, Equiv.Perm.one_apply,
      TorusDualFlatTransport.eval, id_eq, Equiv.symm_apply_apply]
  | cons p e ih =>
    simp only [torusDualPathWord, map_mul, Equiv.Perm.mul_apply, lift_step,
      normalizedStep_apply, ih, Equiv.apply_symm_apply, TorusDualFlatTransport.eval]

private theorem lift_root_route (F : FT R Y) (v : X) :
    FreeGroup.lift (transportGenerators F) (torusDualPathWord (torusDualRootRoute v)) = 1 := by
  ext z
  rw [lift_word_apply, rootEquiv_zero]
  change (rootEquiv F v).symm (F.eval (torusDualRootRoute v) z) = z
  rw [← rootEquiv_apply]
  exact (rootEquiv F v).symm_apply_apply z

private theorem lift_face (F : FT R Y) (v : X)
    (hv : (v.1 + 1, v.2 + 1) ∈ R) :
    FreeGroup.lift (transportGenerators F) (torusDualFaceWord v) = 1 := by
  have h : FreeGroup.lift (transportGenerators F)
      (torusDualPathWord (torusDualEastNorth v.1 v.2)) =
      FreeGroup.lift (transportGenerators F)
        (torusDualPathWord (torusDualNorthEast v.1 v.2)) := by
    ext z
    rw [lift_word_apply, lift_word_apply]
    congr 1
    exact (TorusDualHomotopy.square v.1 v.2 hv).flatTransport_eval_eq F _
  simp only [torusDualFaceWord, map_mul, map_inv, h, mul_inv_cancel]

private theorem lift_relators (S : Finset X) (F : FT (S : Set X) Y) :
    ∀ r ∈ (torusDualPresentationRelators S : Set (FreeGroup (X ⊕ X))),
      FreeGroup.lift (transportGenerators F) r = 1 := by
  intro r hr
  change r ∈ torusDualPresentationRelators S at hr
  unfold torusDualPresentationRelators at hr
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact lift_root_route F v
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
    exact lift_face F v (Finset.mem_filter.mp hv).2

/-- Exact classification of finite native parallel paths by one explicit
finite presentation. Its generators are the two native positive steps at
each vertex, and its relators are the allowed squares and fixed root routes.
This does not assert a terminating normal-form algorithm or a finite-group
test family. Source: restricted generated homotopies in SCP10, Lemma 6.14. -/
theorem torusDualHomotopy_iff_presentation_word_eq (S : Finset X) {a b : X}
    (p q : TorusDualPath a b) :
    TorusDualHomotopy (S : Set X) p q ↔
      PresentedGroup.mk (torusDualPresentationRelators S : Set (FreeGroup (X ⊕ X)))
          (torusDualPathWord p) =
        PresentedGroup.mk (torusDualPresentationRelators S : Set (FreeGroup (X ⊕ X)))
          (torusDualPathWord q) := by
  constructor
  · exact fun h => h.presentation_word_eq
  · intro h
    apply (torusDualHomotopy_iff_flatTransport p q).mpr
    intro Z F z
    let f := PresentedGroup.toGroup (lift_relators S F)
    have hf := congrArg f h
    change FreeGroup.lift (transportGenerators F) (torusDualPathWord p) =
      FreeGroup.lift (transportGenerators F) (torusDualPathWord q) at hf
    have hz := congrArg (fun e : Equiv.Perm (Z (0, 0)) => e ((rootEquiv F a).symm z)) hf
    rw [lift_word_apply, lift_word_apply] at hz
    simp only [Equiv.apply_symm_apply] at hz
    exact (rootEquiv F b).symm.injective hz

end PresentationCompleteness

section EmptySupportNormalForm

variable {width height : ℕ}
local notation "X" => TorusVertex width height
local instance emptySupportQuiver : Quiver X := torusDualQuiver width height

/-- A signed native edge letter, retaining its positive edge's actual base vertex. -/
def torusDualStepLetter {a b : X} : TorusDualStep a b → (X ⊕ X) × Bool
  | .east x y => (Sum.inl (x, y), true)
  | .west x y => (Sum.inl (x, y), false)
  | .north x y => (Sum.inr (x, y), true)
  | .south x y => (Sum.inr (x, y), false)

/-- The finite list of signed native letters in reverse traversal order. -/
def torusDualPathLetters {a : X} :
    {b : X} → TorusDualPath a b → List ((X ⊕ X) × Bool)
  | _, .nil => []
  | _, .cons p e => torusDualStepLetter e :: torusDualPathLetters p

/-- Cancel adjacent inverse native edge letters by free reduction in the free group. -/
def torusDualReducedWord {a b : X} (p : TorusDualPath a b) :
    List ((X ⊕ X) × Bool) :=
  FreeGroup.reduce (torusDualPathLetters p)

/-- A Boolean algorithm comparing finite native reduced words. Its homotopy
interpretation below requires positive periods and empty square support. -/
def torusDualEmptyHomotopyDecision {a b : X} (p q : TorusDualPath a b) : Bool :=
  decide (torusDualReducedWord p = torusDualReducedWord q)

private theorem stepLetter_word {a b : X} (e : TorusDualStep a b) :
    FreeGroup.mk [torusDualStepLetter e] = torusDualStepWord e := by
  cases e <;> simp [torusDualStepLetter, torusDualStepWord, FreeGroup.of,
    FreeGroup.inv_mk, FreeGroup.invRev]

/-- Interpreting the computable native letter list gives the actual free-group path word. -/
theorem torusDualPathLetters_word {a b : X} (p : TorusDualPath a b) :
    FreeGroup.mk (torusDualPathLetters p) = torusDualPathWord p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change FreeGroup.mk ([torusDualStepLetter e] ++ torusDualPathLetters p) =
      torusDualStepWord e * torusDualPathWord p
    rw [← FreeGroup.mul_mk, stepLetter_word, ih]

private theorem reducedWord_eq_toWord {a b : X} (p : TorusDualPath a b) :
    torusDualReducedWord p = (torusDualPathWord p).toWord := by
  change (FreeGroup.mk (torusDualPathLetters p)).toWord = _
  rw [torusDualPathLetters_word]

private def freeWordTransport :
    TorusDualFlatTransport (∅ : Set (TorusVertex width height))
      (fun _ => FreeGroup (X ⊕ X)) where
  step e z := torusDualStepWord e * z
  reverse_step e z := by
    rw [stepWord_reverse, ← mul_assoc, inv_mul_cancel, one_mul]
  square _ _ h := False.elim h

private theorem freeWordTransport_eval {a b : X}
    (p : TorusDualPath a b) (z : FreeGroup (X ⊕ X)) :
    freeWordTransport.eval p z = torusDualPathWord p * z := by
  induction p with
  | nil => exact (one_mul z).symm
  | cons p e ih =>
    change torusDualStepWord e * freeWordTransport.eval p z =
      (torusDualStepWord e * torusDualPathWord p) * z
    rw [ih, mul_assoc]

variable [NeZero width] [NeZero height]

/-- Equal reduced native edge words imply generated homotopy for any allowed
square support. The finite-presentation criterion supplies completeness. -/
theorem torusDualHomotopy_of_reducedWord_eq (R : Finset X) {a b : X}
    (p q : TorusDualPath a b) (h : torusDualReducedWord p = torusDualReducedWord q) :
    TorusDualHomotopy (R : Set X) p q := by
  have hw : torusDualPathWord p = torusDualPathWord q := by
    apply FreeGroup.toWord_injective
    simpa only [reducedWord_eq_toWord] using h
  apply (torusDualHomotopy_iff_presentation_word_eq R p q).mpr
  exact congrArg
    (PresentedGroup.mk (torusDualPresentationRelators R : Set (FreeGroup (X ⊕ X)))) hw

/-- With no allowed square supports, finite native parallel paths are
generated-homotopic exactly when their actual reduced edge words agree.
No word equality or homotopy witness is supplied in either direction. -/
theorem torusDualHomotopy_empty_iff_reducedWord_eq {a b : X}
    (p q : TorusDualPath a b) :
    TorusDualHomotopy (∅ : Set X) p q ↔
      torusDualReducedWord p = torusDualReducedWord q := by
  constructor
  · intro h
    have ht := h.flatTransport_eval_eq freeWordTransport (1 : FreeGroup (X ⊕ X))
    have hw : torusDualPathWord p = torusDualPathWord q := by
      simpa only [freeWordTransport_eval, mul_one] using ht
    simp only [reducedWord_eq_toWord, hw]
  · intro h
    simpa only [Finset.coe_empty] using torusDualHomotopy_of_reducedWord_eq ∅ p q h

/-- The finite-list Boolean procedure decides actual empty-support homotopy
on a native torus with positive periods, including periods one and two. -/
theorem torusDualEmptyHomotopyDecision_eq_true {a b : X}
    (p q : TorusDualPath a b) :
    torusDualEmptyHomotopyDecision p q = true ↔
      TorusDualHomotopy (∅ : Set X) p q := by
  simp only [torusDualEmptyHomotopyDecision, decide_eq_true_eq]
  exact (torusDualHomotopy_empty_iff_reducedWord_eq p q).symm

end EmptySupportNormalForm

end TNLean.PEPS
