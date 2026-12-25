/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.DualHomotopy.TorusDualPresentation
public import TNLean.PEPS.Graph.DualHomotopy.TorusDualWinding
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
import TNLean.PEPS.Graph.DualHomotopy.TorusDualHomotopyAvoidance

/-!
# Face-generator elimination, proper-support normal forms, and homotopy decision

This module constructs a computable Boolean decision procedure for generated
restricted-support homotopy on positive-period native tori (including periods
one and two):

1. **Elementary face-generator elimination:** solving the four-edge face word
   at a dual base vertex `v` for its west or south edge defines free-group
   substitutions that preserve every representation flat on that face, kill the
   face relator when the transverse period exceeds one, and fix every face not
   incident to the removed generator.
2. **Finite elimination for proper support:** ranking allowed face bases from
   an excluded face by shifted coordinate sum constructs a finite sequence of
   at most `|X|` allowed face substitutions killing every allowed face relator.
3. **Proper-support normal form:** any certified elimination sequence classifies
   all parallel paths by equality of their transformed free-group reduced words.
4. **Computed face plans:** a computable certificate checks the length, support,
   and vanishing-relator conditions; a greedy coordinate-rank candidate is tried
   first, falling back to a depth-bounded search guaranteed to succeed by the
   finite geometric existence theorem.
5. **Executable homotopy decider:** full support compares lifted integer
   displacements; proper support compares reduced images under the computed face
   plan. The fallback search may be exponential; no complexity bound or
   endpoint-only physical density claim is asserted.

Source: generated-move interpretation of SCP10, arXiv:1001.3807v3, Lemma 6.14,
local source lines 2199–2214.

**Scope restriction (positive torus periods):**
Finite face-generator elimination, proper-support normal forms, computed face
plans, and `torusDualHomotopyDecision` apply to positive torus periods
`0 < width` and `0 < height` (including periods one and two); zero periods are
excluded, and no complexity bound is asserted for the fallback search. See
`docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

@[expose] public section

namespace TNLean.PEPS

section FaceGeneratorElimination

variable {width height : ℕ}
local notation "X" => TorusVertex width height
local notation "FG" => FreeGroup (X ⊕ X)

/-- The free generator of the step to the east from `v`. -/
def eastLetter (v : X) : FG := FreeGroup.of (Sum.inl v)

/-- The free generator of the step to the north from `v`. -/
def northLetter (v : X) : FG := FreeGroup.of (Sum.inr v)

/-- The generator of the west side of the face at `v`, expressed by the other three sides. -/
def westReplacement (v : X) : FG :=
  (eastLetter (v.1, v.2 + 1))⁻¹ * northLetter (v.1 + 1, v.2) * eastLetter v

/-- The generator of the south side of the face at `v`, expressed by the other three sides. -/
def southReplacement (v : X) : FG :=
  (northLetter (v.1 + 1, v.2))⁻¹ * eastLetter (v.1, v.2 + 1) * northLetter v

/-- Replace the west edge generator of the actual dual face based at `v`
by the other three sides. All other native generators remain fixed. -/
def torusDualWestFaceElimination (v : X) : FG →* FG :=
  FreeGroup.lift fun a => if a = Sum.inr v then westReplacement v else FreeGroup.of a

/-- Replace the south edge generator of the actual dual face based at `v`
by the other three sides. All other native generators remain fixed. -/
def torusDualSouthFaceElimination (v : X) : FG →* FG :=
  FreeGroup.lift fun a => if a = Sum.inl v then southReplacement v else FreeGroup.of a

/-- Compose a finite list of native face substitutions. A `true` tag selects
the west edge and a `false` tag the south edge; the tail acts after the head. -/
def torusDualFaceEliminationSequence : List (X × Bool) → (FG →* FG)
  | [] => MonoidHom.id _
  | (v, b) :: l => (torusDualFaceEliminationSequence l).comp
      (if b then torusDualWestFaceElimination v else torusDualSouthFaceElimination v)

private theorem faceWord_eq (v : X) :
    torusDualFaceWord v =
      northLetter (v.1 + 1, v.2) * eastLetter v *
        (northLetter v)⁻¹ * (eastLetter (v.1, v.2 + 1))⁻¹ := by
  simp [torusDualFaceWord, torusDualPathWord, torusDualEastNorth,
    torusDualNorthEast, torusDualStepWord, eastLetter, northLetter, mul_assoc]

private theorem right_ne [Fact (1 < width)] (v : X) : (v.1 + 1, v.2) ≠ v := by
  intro h
  have h1 : (1 : ZMod width) = 0 := by
    simpa only [add_eq_left] using congrArg Prod.fst h
  exact one_ne_zero h1

private theorem up_ne [Fact (1 < height)] (v : X) : (v.1, v.2 + 1) ≠ v := by
  intro h
  have h1 : (1 : ZMod height) = 0 := by
    simpa only [add_eq_left] using congrArg Prod.snd h
  exact one_ne_zero h1

/-- West-edge substitution kills the actual face relator when the horizontal
period exceeds one, so its two north-edge generators are distinct. -/
theorem torusDualWestFaceElimination_face
    [NeZero width] [NeZero height]
    [Fact (1 < width)] (v : X) :
    torusDualWestFaceElimination v (torusDualFaceWord v) = 1 := by
  rw [faceWord_eq]
  simp [torusDualWestFaceElimination, eastLetter, northLetter,
    right_ne v, westReplacement, mul_assoc]

/-- South-edge substitution kills the actual face relator when the vertical
period exceeds one, so its two east-edge generators are distinct. -/
theorem torusDualSouthFaceElimination_face
    [NeZero width] [NeZero height]
    [Fact (1 < height)] (v : X) :
    torusDualSouthFaceElimination v (torusDualFaceWord v) = 1 := by
  rw [faceWord_eq]
  simp [torusDualSouthFaceElimination, eastLetter, northLetter,
    up_ne v, southReplacement, mul_assoc]

/-- Every other face not using the removed west generator is fixed.
The two excluded bases are precisely this face and its west neighbour. -/
theorem torusDualWestFaceElimination_face_eq
    [NeZero width] [NeZero height]
    (v w : X)
    (hw : w ≠ v) (hwr : (w.1 + 1, w.2) ≠ v) :
    torusDualWestFaceElimination v (torusDualFaceWord w) = torusDualFaceWord w := by
  simp [faceWord_eq, torusDualWestFaceElimination, eastLetter, northLetter, hw, hwr]

/-- Every other face not using the removed south generator is fixed.
The two excluded bases are precisely this face and its south neighbour. -/
theorem torusDualSouthFaceElimination_face_eq
    [NeZero width] [NeZero height]
    (v w : X)
    (hw : w ≠ v) (hwu : (w.1, w.2 + 1) ≠ v) :
    torusDualSouthFaceElimination v (torusDualFaceWord w) = torusDualFaceWord w := by
  simp [faceWord_eq, torusDualSouthFaceElimination, eastLetter, northLetter, hw, hwu]

variable {H : Type*} [Group H]

private theorem flat_face_equation
    [NeZero width] [NeZero height]
    (φ : FG →* H) (v : X)
    (h : φ (torusDualFaceWord v) = 1) :
    φ (northLetter (v.1 + 1, v.2)) * φ (eastLetter v) =
      φ (eastLetter (v.1, v.2 + 1)) * φ (northLetter v) := by
  rw [faceWord_eq, map_mul, map_mul, map_mul, map_inv, map_inv] at h
  have he := congrArg
    (fun z => z * φ (eastLetter (v.1, v.2 + 1)) * φ (northLetter v)) h
  simpa [mul_assoc] using he

/-- A representation flat on the selected native face is unchanged by its
west-edge substitution. No commutativity or finite-group hypothesis is used. -/
theorem torusDualWestFaceElimination_preserves_flatRepresentation
    [NeZero width] [NeZero height]
    (φ : FG →* H) (v : X) (h : φ (torusDualFaceWord v) = 1) :
    φ.comp (torusDualWestFaceElimination v) = φ := by
  have he := flat_face_equation φ v h
  have hp : φ (westReplacement v) = φ (northLetter v) := by
    simp only [westReplacement, map_mul, map_inv]
    calc
      (φ (eastLetter (v.1, v.2 + 1)))⁻¹ *
          φ (northLetter (v.1 + 1, v.2)) * φ (eastLetter v) =
        (φ (eastLetter (v.1, v.2 + 1)))⁻¹ *
          (φ (northLetter (v.1 + 1, v.2)) * φ (eastLetter v)) := mul_assoc _ _ _
      _ = (φ (eastLetter (v.1, v.2 + 1)))⁻¹ *
          (φ (eastLetter (v.1, v.2 + 1)) * φ (northLetter v)) := by rw [he]
      _ = φ (northLetter v) := by simp
  apply FreeGroup.ext_hom
  intro a
  by_cases ha : a = Sum.inr v
  · subst a
    simpa only [MonoidHom.comp_apply, torusDualWestFaceElimination,
      FreeGroup.lift_apply_of, ite_true, northLetter] using hp
  · simp [MonoidHom.comp_apply, torusDualWestFaceElimination, ha]

/-- A representation flat on the selected native face is unchanged by its
south-edge substitution. No commutativity or finite-group hypothesis is used. -/
theorem torusDualSouthFaceElimination_preserves_flatRepresentation
    [NeZero width] [NeZero height]
    (φ : FG →* H) (v : X) (h : φ (torusDualFaceWord v) = 1) :
    φ.comp (torusDualSouthFaceElimination v) = φ := by
  have he := flat_face_equation φ v h
  have hp : φ (southReplacement v) = φ (eastLetter v) := by
    simp only [southReplacement, map_mul, map_inv]
    calc
      (φ (northLetter (v.1 + 1, v.2)))⁻¹ *
          φ (eastLetter (v.1, v.2 + 1)) * φ (northLetter v) =
        (φ (northLetter (v.1 + 1, v.2)))⁻¹ *
          (φ (eastLetter (v.1, v.2 + 1)) * φ (northLetter v)) := mul_assoc _ _ _
      _ = (φ (northLetter (v.1 + 1, v.2)))⁻¹ *
          (φ (northLetter (v.1 + 1, v.2)) * φ (eastLetter v)) := by rw [he]
      _ = φ (eastLetter v) := by simp
  apply FreeGroup.ext_hom
  intro a
  by_cases ha : a = Sum.inl v
  · subst a
    simpa only [MonoidHom.comp_apply, torusDualSouthFaceElimination,
      FreeGroup.lift_apply_of, ite_true, eastLetter] using hp
  · simp [MonoidHom.comp_apply, torusDualSouthFaceElimination, ha]

/-- Any finite composition of selected face substitutions preserves every
representation flat on those original native faces. No order is assumed. -/
theorem torusDualFaceEliminationSequence_preserves_flatRepresentation
    [NeZero width] [NeZero height]
    (φ : FG →* H) (l : List (X × Bool))
    (h : ∀ d ∈ l, φ (torusDualFaceWord d.1) = 1) :
    φ.comp (torusDualFaceEliminationSequence l) = φ := by
  revert h
  induction l with
  | nil =>
    intro _
    rfl
  | cons d l ih =>
    intro h
    obtain ⟨v, b⟩ := d
    have hh : φ (torusDualFaceWord v) = 1 := h (v, b) (by simp)
    have ht := ih (fun d hd => h d (by simp only [List.mem_cons]; exact Or.inr hd))
    have hs : φ.comp
        (if b then torusDualWestFaceElimination v else torusDualSouthFaceElimination v) =
          φ := by
      cases b
      · exact torusDualSouthFaceElimination_preserves_flatRepresentation φ v hh
      · exact torusDualWestFaceElimination_preserves_flatRepresentation φ v hh
    apply MonoidHom.ext
    intro z
    have ht' := congrArg (fun f : FG →* H => f
      ((if b then torusDualWestFaceElimination v else torusDualSouthFaceElimination v) z)) ht
    have hs' := congrArg (fun f : FG →* H => f z) hs
    exact ht'.trans hs'

end FaceGeneratorElimination

section FiniteFaceElimination

variable {width height : ℕ}
local notation "X" => TorusVertex width height

private def faceRank (o v : X) : ℕ :=
  (v.1 - o.1).val + (v.2 - o.2).val

private theorem faceRank_eq_zero (o v : X) : faceRank o v = 0 ↔ v = o := by
  simp [faceRank, Nat.add_eq_zero_iff, ZMod.val_eq_zero, sub_eq_zero, Prod.ext_iff]

variable [NeZero width] [NeZero height]

private theorem val_pred {n : ℕ} [NeZero n] (z : ZMod n) (hz : 0 < z.val) :
    (z - 1).val = z.val - 1 := by
  let : Fact (1 < n) := ⟨by have := ZMod.val_lt z; omega⟩
  rw [ZMod.val_sub (a := z) (b := 1) (by rw [ZMod.val_one n]; omega),
    ZMod.val_one n]

omit [NeZero height] in
private theorem rank_west (o v : X) (hx : 0 < (v.1 - o.1).val) :
    faceRank o (v.1 - 1, v.2) < faceRank o v := by
  have he : v.1 - 1 - o.1 = (v.1 - o.1) - 1 := by abel
  dsimp [faceRank]
  rw [he, val_pred _ hx]
  omega

omit [NeZero width] in
private theorem rank_south (o v : X) (hy : 0 < (v.2 - o.2).val) :
    faceRank o (v.1, v.2 - 1) < faceRank o v := by
  have he : v.2 - 1 - o.2 = (v.2 - o.2) - 1 := by abel
  dsimp [faceRank]
  rw [he, val_pred _ hy]
  omega

private theorem exists_elimination_list (o : X) (S : Finset X) (ho : o ∉ S) :
    ∃ l : List (X × Bool), l.length = S.card ∧
      (∀ d ∈ l, d.1 ∈ S) ∧
      ∀ v ∈ S, torusDualFaceEliminationSequence l (torusDualFaceWord v) = 1 := by
  classical
  revert ho
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro ho
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S (faceRank o) hS
      have ho' : o ∉ S.erase v := fun h => ho (Finset.mem_of_mem_erase h)
      obtain ⟨l, hlen, hl, hkill⟩ := ih (S.erase v) (Finset.erase_ssubset hv) ho'
      have hvne : v ≠ o := fun h => ho (h ▸ hv)
      have hpos : 0 < faceRank o v :=
        Nat.pos_of_ne_zero fun h => hvne ((faceRank_eq_zero o v).mp h)
      have hlength (b : Bool) : ((v, b) :: l).length = S.card := by
        simp only [List.length_cons, hlen, Finset.card_erase_of_mem hv]
        have := Finset.card_pos.mpr hS
        omega
      have hmembers (b : Bool) : ∀ d ∈ (v, b) :: l, d.1 ∈ S := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hv
        · exact Finset.mem_of_mem_erase (hl d hd)
      by_cases hx : (v.1 - o.1).val = 0
      · have hy : 0 < (v.2 - o.2).val := by
          dsimp [faceRank] at hpos
          omega
        let : Fact (1 < height) := ⟨by have := ZMod.val_lt (v.2 - o.2); omega⟩
        refine ⟨(v, false) :: l, hlength false, hmembers false, ?_⟩
        intro w hw
        change torusDualFaceEliminationSequence l
          (torusDualSouthFaceElimination v (torusDualFaceWord w)) = 1
        by_cases hwv : w = v
        · subst w
          rw [torusDualSouthFaceElimination_face, map_one]
        · have hwu : (w.1, w.2 + 1) ≠ v := by
            intro he
            have hfst := congrArg Prod.fst he
            have hsnd := congrArg Prod.snd he
            have hp : w = (v.1, v.2 - 1) :=
              Prod.ext hfst (eq_sub_iff_add_eq.mpr hsnd)
            have hr := rank_south o v hy
            have hm := hmin w hw
            rw [← hp] at hr
            omega
          rw [torusDualSouthFaceElimination_face_eq v w hwv hwu]
          exact hkill w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
      · have hx' : 0 < (v.1 - o.1).val := Nat.pos_of_ne_zero hx
        let : Fact (1 < width) := ⟨by have := ZMod.val_lt (v.1 - o.1); omega⟩
        refine ⟨(v, true) :: l, hlength true, hmembers true, ?_⟩
        intro w hw
        change torusDualFaceEliminationSequence l
          (torusDualWestFaceElimination v (torusDualFaceWord w)) = 1
        by_cases hwv : w = v
        · subst w
          rw [torusDualWestFaceElimination_face, map_one]
        · have hwr : (w.1 + 1, w.2) ≠ v := by
            intro he
            have hfst := congrArg Prod.fst he
            have hsnd := congrArg Prod.snd he
            have hp : w = (v.1 - 1, v.2) :=
              Prod.ext (eq_sub_iff_add_eq.mpr hfst) hsnd
            have hr := rank_west o v hx'
            have hm := hmin w hw
            rw [← hp] at hr
            omega
          rw [torusDualWestFaceElimination_face_eq v w hwv hwr]
          exact hkill w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    · have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨[], rfl, by simp, by simp⟩

/-- Every proper allowed primal square support has a finite sequence of actual
native face substitutions that kills all its face relators. Every selected
face is allowed, and the sequence has at most one entry per native vertex.
No face order, substitution, or relation-triviality witness is supplied. -/
theorem exists_torusDualFaceEliminationSequence (R : Finset X)
    (hR : R ≠ Finset.univ) :
    ∃ l : List (X × Bool), l.length ≤ Fintype.card X ∧
      (∀ d ∈ l, (d.1.1 + 1, d.1.2 + 1) ∈ R) ∧
      ∀ v : X, (v.1 + 1, v.2 + 1) ∈ R →
        torusDualFaceEliminationSequence l (torusDualFaceWord v) = 1 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : X, c ∉ R :=
    not_forall.mp fun h => hR (Finset.eq_univ_iff_forall.mpr h)
  let S : Finset X := Finset.univ.filter fun v : X => (v.1 + 1, v.2 + 1) ∈ R
  let o : X := (c.1 - 1, c.2 - 1)
  have ho : o ∉ S := by
    intro h
    have hm := (Finset.mem_filter.mp h).2
    exact hc (by simpa only [o, sub_add_cancel] using hm)
  obtain ⟨l, hlen, hl, hkill⟩ := exists_elimination_list o S ho
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [hlen]
    exact Finset.card_le_univ _
  · intro d hd
    exact (Finset.mem_filter.mp (hl d hd)).2
  · intro v hv
    exact hkill v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

end FiniteFaceElimination

section ProperSupportNormalForm

variable {width height : ℕ}
local notation "X" => TorusVertex width height
local notation "FG" => FreeGroup (X ⊕ X)
local instance properSupportQuiver : Quiver X := torusDualQuiver width height

private def eliminatedTransport (R : Finset X) (Φ : FG →* FG)
    (hΦ : ∀ v : X, (v.1 + 1, v.2 + 1) ∈ R → Φ (torusDualFaceWord v) = 1) :
    TorusDualFlatTransport (width := width) (height := height) (R : Set X)
      (fun _ => FG) where
  step e z := Φ (torusDualStepWord e) * z
  reverse_step e z := by
    cases e <;>
      simp [TorusDualStep.reverse, torusDualStepWord, map_inv]
  square x y hxy z := by
    have hr := hΦ (x, y) hxy
    rw [torusDualFaceWord, map_mul, map_inv] at hr
    have he := congrArg (fun g : FG => g * z) (mul_inv_eq_one.mp hr)
    simpa only [torusDualEastNorth, torusDualNorthEast, torusDualPathWord,
      torusDualStepWord, map_mul, map_one, mul_one, mul_assoc] using he

private theorem eliminatedTransport_eval [NeZero width] [NeZero height]
    (R : Finset X) (Φ : FG →* FG)
    (hΦ : ∀ v : X, (v.1 + 1, v.2 + 1) ∈ R → Φ (torusDualFaceWord v) = 1)
    {a b : X} (p : TorusDualPath a b) (z : FG) :
    (eliminatedTransport R Φ hΦ).eval p z = Φ (torusDualPathWord p) * z := by
  induction p with
  | nil => simp only [TorusDualFlatTransport.eval, torusDualPathWord, map_one, one_mul, id_eq]
  | cons p e ih =>
    change Φ (torusDualStepWord e) * (eliminatedTransport R Φ hΦ).eval p z =
      Φ (torusDualStepWord e * torusDualPathWord p) * z
    rw [ih, map_mul, mul_assoc]

variable [NeZero width] [NeZero height]

private theorem presentation_face_one (R : Finset X) (v : X)
    (hv : (v.1 + 1, v.2 + 1) ∈ R) :
    PresentedGroup.mk (torusDualPresentationRelators R : Set FG) (torusDualFaceWord v) = 1 := by
  apply PresentedGroup.one_of_mem
  change torusDualFaceWord v ∈ torusDualPresentationRelators R
  unfold torusDualPresentationRelators
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)

/-- Any finite sequence of allowed native face substitutions killing all allowed
face relators classifies parallel paths by their transformed free-group words.
The hypotheses are local finite certificate conditions, independent of the paths. -/
theorem torusDualHomotopy_iff_faceElimination_word_eq (R : Finset X) (l : List (X × Bool))
    (hm : ∀ d ∈ l, (d.1.1 + 1, d.1.2 + 1) ∈ R)
    (hf : ∀ v : X, (v.1 + 1, v.2 + 1) ∈ R →
      torusDualFaceEliminationSequence l (torusDualFaceWord v) = 1)
    {a b : X} (p q : TorusDualPath a b) :
    TorusDualHomotopy (R : Set X) p q ↔
      torusDualFaceEliminationSequence l (torusDualPathWord p) =
        torusDualFaceEliminationSequence l (torusDualPathWord q) := by
  constructor
  · intro h
    have he := h.flatTransport_eval_eq
      (eliminatedTransport R (torusDualFaceEliminationSequence l) hf) (1 : FG)
    simpa only [eliminatedTransport_eval, mul_one] using he
  · intro h
    let π := PresentedGroup.mk (torusDualPresentationRelators R : Set FG)
    have hπ := torusDualFaceEliminationSequence_preserves_flatRepresentation π l
      (fun d hd => presentation_face_one R d.1 (hm d hd))
    have hp := congrArg (fun f : FG →* PresentedGroup
      (torusDualPresentationRelators R : Set FG) => f (torusDualPathWord p)) hπ
    have hq := congrArg (fun f : FG →* PresentedGroup
      (torusDualPresentationRelators R : Set FG) => f (torusDualPathWord q)) hπ
    have he := congrArg π h
    apply (torusDualHomotopy_iff_presentation_word_eq R p q).mpr
    exact hp.symm.trans (he.trans hq)

/-- Every proper allowed primal square support admits a finite geometric
reduced-word classification of all parallel native paths. The actual face
substitution sequence is constructed from the support, uses only its faces,
and has length at most the number of native vertices. -/
theorem exists_torusDualProperSupportNormalForm (R : Finset X)
    (hR : R ≠ Finset.univ) :
    ∃ l : List (X × Bool), l.length ≤ Fintype.card X ∧
      (∀ d ∈ l, (d.1.1 + 1, d.1.2 + 1) ∈ R) ∧
      ∀ {a b : X} (p q : TorusDualPath a b),
        TorusDualHomotopy (R : Set X) p q ↔
          (torusDualFaceEliminationSequence l (torusDualPathWord p)).toWord =
            (torusDualFaceEliminationSequence l (torusDualPathWord q)).toWord := by
  obtain ⟨l, hlen, hm, hf⟩ := exists_torusDualFaceEliminationSequence R hR
  refine ⟨l, hlen, hm, ?_⟩
  intro a b p q
  exact (torusDualHomotopy_iff_faceElimination_word_eq R l hm hf p q).trans
    FreeGroup.toWord_inj.symm

end ProperSupportNormalForm

section ComputedFacePlan

variable {width height : ℕ}
local notation "X" => TorusVertex width height
local notation "A" => X × Bool
local notation "FG" => FreeGroup (X ⊕ X)

/-- The boundary word of the face at `v` in the free group of the steps. -/
def computedFaceWord (v : X) : FG :=
  FreeGroup.of (Sum.inr (v.1 + 1, v.2)) * FreeGroup.of (Sum.inl v) *
    (FreeGroup.of (Sum.inr v))⁻¹ * (FreeGroup.of (Sum.inl (v.1, v.2 + 1)))⁻¹

private theorem computedFaceWord_eq [NeZero width] [NeZero height] (v : X) :
    computedFaceWord v = torusDualFaceWord v := by
  simp [computedFaceWord, torusDualFaceWord, torusDualPathWord, torusDualEastNorth,
    torusDualNorthEast, torusDualStepWord, mul_assoc]

variable [NeZero width] [NeZero height]

/-- The vertices of the torus in increasing order. -/
def nativeVertices : List X :=
  Finset.univ.sort (fun v w => v ≤ w)

/-- The two elementary face moves at each vertex of the torus. -/
def nativeAtoms : List A :=
  nativeVertices.flatMap fun v => [(v, false), (v, true)]

private theorem mem_nativeAtoms (d : A) : d ∈ (nativeAtoms : List A) := by
  obtain ⟨v, b⟩ := d
  unfold nativeAtoms
  apply List.mem_flatMap.mpr
  refine ⟨v, ?_, ?_⟩
  · simp [nativeVertices]
  · cases b <;> simp

/-- A computable local certificate for a finite native face-elimination plan.
It checks the length, allowed supports, and reduced images of all face words.
The checked conditions do not mention compared paths or homotopy. -/
def torusDualFacePlanCheck (R : Finset X) (l : List A) : Bool :=
  decide (l.length ≤ Fintype.card X ∧
    (∀ d ∈ l, (d.1.1 + 1, d.1.2 + 1) ∈ R) ∧
    ∀ v : X, (v.1 + 1, v.2 + 1) ∈ R →
      (torusDualFaceEliminationSequence l (computedFaceWord v)).toWord = [])

/-- The certificate verifies exactly the finite geometric conditions used
by the native face-elimination word classifier. -/
theorem torusDualFacePlanCheck_eq_true (R : Finset X) (l : List A) :
    torusDualFacePlanCheck R l = true ↔
      l.length ≤ Fintype.card X ∧
      (∀ d ∈ l, (d.1.1 + 1, d.1.2 + 1) ∈ R) ∧
      ∀ v : X, (v.1 + 1, v.2 + 1) ∈ R →
        torusDualFaceEliminationSequence l (torusDualFaceWord v) = 1 := by
  simp only [torusDualFacePlanCheck, decide_eq_true_eq, computedFaceWord_eq,
    FreeGroup.toWord_eq_nil_iff]

/-- An exhaustive search for a sequence of at most `n` further face moves that passes the check. -/
def facePlanSearch (R : Finset X) : ℕ → List A → Option (List A)
  | 0, acc => if torusDualFacePlanCheck R acc = true then some acc else none
  | n + 1, acc =>
    if torusDualFacePlanCheck R acc = true then some acc
    else nativeAtoms.findSome? fun d => facePlanSearch R n (acc ++ [d])

private theorem search_sound (R : Finset X) (fuel : ℕ) (acc result : List A)
    (h : facePlanSearch R fuel acc = some result) :
    torusDualFacePlanCheck R result = true := by
  revert h
  induction fuel generalizing acc result with
  | zero =>
    intro h
    by_cases hc : torusDualFacePlanCheck R acc = true
    · rw [facePlanSearch, ite_eq_left hc] at h
      exact (Option.some.inj h) ▸ hc
    · rw [facePlanSearch, ite_eq_right hc] at h
      cases h
  | succ fuel ih =>
    intro h
    by_cases hc : torusDualFacePlanCheck R acc = true
    · rw [facePlanSearch, ite_eq_left hc] at h
      exact (Option.some.inj h) ▸ hc
    · rw [facePlanSearch, ite_eq_right hc] at h
      obtain ⟨d, _, hd⟩ := List.exists_of_findSome?_eq_some h
      exact ih (acc ++ [d]) result hd

private theorem search_none (R : Finset X) (fuel : ℕ) (acc : List A)
    (h : facePlanSearch R fuel acc = none) :
    ∀ suffix : List A, suffix.length ≤ fuel →
      torusDualFacePlanCheck R (acc ++ suffix) ≠ true := by
  revert h
  induction fuel generalizing acc with
  | zero =>
    intro h suffix hlen hgood
    have hs : suffix = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst suffix
    have hc : torusDualFacePlanCheck R acc = true := by simpa using hgood
    rw [facePlanSearch, ite_eq_left hc] at h
    cases h
  | succ fuel ih =>
    intro h suffix hlen hgood
    by_cases hc : torusDualFacePlanCheck R acc = true
    · rw [facePlanSearch, ite_eq_left hc] at h
      cases h
    · rw [facePlanSearch, ite_eq_right hc] at h
      have hall := List.findSome?_eq_none_iff.mp h
      cases suffix with
      | nil => exact hc (by simpa using hgood)
      | cons d tail =>
        have hrec := hall d (mem_nativeAtoms d)
        have hlen' : tail.length ≤ fuel := by
          simp only [List.length_cons] at hlen
          omega
        apply ih (acc ++ [d]) hrec tail hlen'
        simpa only [List.append_assoc, List.singleton_append] using hgood

/-- A sequence of face moves ordered by the distance from a face outside the region. -/
def greedyFacePlan (R : Finset X) : List A :=
  let vertices := (nativeVertices : List X)
  let root := (vertices.find? fun v => decide ((v.1 + 1, v.2 + 1) ∉ R)).getD (0, 0)
  let allowed := vertices.filter fun v => decide ((v.1 + 1, v.2 + 1) ∈ R)
  let rank := fun v : X => (v.1 - root.1).val + (v.2 - root.2).val
  let ordered := allowed.mergeSort fun v w => decide (rank v ≤ rank w)
  ordered.map fun v => (v, decide (0 < (v.1 - root.1).val))

/-- Compute a native elimination plan. A checked greedy plan is preferred;
otherwise bounded search is used. Full support returns the empty plan and
is handled separately by the displacement branch of the general decider. -/
def torusDualComputedFacePlan (R : Finset X) : List A :=
  if R = Finset.univ then []
  else
    let candidate := greedyFacePlan R
    if torusDualFacePlanCheck R candidate = true then candidate
    else (facePlanSearch R (Fintype.card X) []).getD []

/-- For every proper support, the computed plan is a valid finite native
elimination certificate. Geometric existence within the finite bound proves
that the fallback search cannot return `none`. -/
theorem torusDualComputedFacePlan_spec (R : Finset X) (hR : R ≠ Finset.univ) :
    (torusDualComputedFacePlan R).length ≤ Fintype.card X ∧
      (∀ d ∈ torusDualComputedFacePlan R, (d.1.1 + 1, d.1.2 + 1) ∈ R) ∧
      ∀ v : X, (v.1 + 1, v.2 + 1) ∈ R →
        torusDualFaceEliminationSequence (torusDualComputedFacePlan R)
          (torusDualFaceWord v) = 1 := by
  by_cases hg : torusDualFacePlanCheck R (greedyFacePlan R) = true
  · simpa only [torusDualComputedFacePlan, ite_eq_right hR, ite_eq_left hg] using
      (torusDualFacePlanCheck_eq_true R (greedyFacePlan R)).mp hg
  · obtain ⟨witness, hlen, hm, hf⟩ := exists_torusDualFaceEliminationSequence R hR
    have hw : torusDualFacePlanCheck R witness = true :=
      (torusDualFacePlanCheck_eq_true R witness).mpr ⟨hlen, hm, hf⟩
    cases hs : facePlanSearch R (Fintype.card X) [] with
    | none =>
      have hbad := search_none R (Fintype.card X) [] hs witness hlen
      exact False.elim (hbad (by simpa using hw))
    | some l =>
      have hl := search_sound R (Fintype.card X) [] l hs
      simpa only [torusDualComputedFacePlan, ite_eq_right hR, ite_eq_right hg, hs,
        Option.getD_some] using (torusDualFacePlanCheck_eq_true R l).mp hl

end ComputedFacePlan

section HomotopyDecision

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "X" => TorusVertex width height
local instance homotopyDecisionQuiver : Quiver X := torusDualQuiver width height

/-- Decide generated homotopy for any finite allowed square support on a
positive-period native torus. The definition computes only finite support
checks, displacement sums, face substitutions, and free-word reductions. -/
def torusDualHomotopyDecision (R : Finset X) {a b : X}
    (p q : TorusDualPath a b) : Bool :=
  if R = Finset.univ then
    decide (torusDualPathDisplacement p = torusDualPathDisplacement q)
  else
    let Φ := torusDualFaceEliminationSequence (torusDualComputedFacePlan R)
    decide ((Φ (FreeGroup.mk (torusDualPathLetters p))).toWord =
      (Φ (FreeGroup.mk (torusDualPathLetters q))).toWord)

/-- The computable Boolean procedure decides the actual relation generated
by backtracks and allowed native square moves, for every finite support.
The paths have common endpoints; winding and missing-face obstructions
are retained by the computed invariant. -/
theorem torusDualHomotopyDecision_eq_true (R : Finset X) {a b : X}
    (p q : TorusDualPath a b) :
    torusDualHomotopyDecision R p q = true ↔ TorusDualHomotopy (R : Set X) p q := by
  by_cases hR : R = Finset.univ
  · subst R
    rw [torusDualHomotopyDecision, ite_eq_left rfl]
    simp only [decide_eq_true_eq, Finset.coe_univ]
    exact (torusDualHomotopy_univ_iff_displacement_eq p q).symm
  · obtain ⟨_, hm, hf⟩ := torusDualComputedFacePlan_spec R hR
    simp only [torusDualHomotopyDecision, ite_eq_right hR, decide_eq_true_eq,
      torusDualPathLetters_word]
    exact ((torusDualHomotopy_iff_faceElimination_word_eq R
      (torusDualComputedFacePlan R) hm hf p q).trans FreeGroup.toWord_inj.symm).symm

end HomotopyDecision

end TNLean.PEPS
