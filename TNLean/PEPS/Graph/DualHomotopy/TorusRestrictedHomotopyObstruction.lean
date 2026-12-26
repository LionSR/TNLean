/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.DualHomotopy.TorusDualWinding
import TNLean.PEPS.Graph.DualHomotopy.TorusDualHomotopyAvoidance

/-!
# Nonabelian obstructions and uniform displacement criterion for restricted dual homotopy

When square moves must exclude a primal vertex `c`, a nonabelian seam word
based at `c` (valued in any coefficient group) is preserved by every generated
supported homotopy. The dual square loop surrounding `c` has zero lifted
integer displacement, yet its seam word is the commutator of the two seam
generators. Choosing noncommuting transpositions in `Equiv.Perm (Fin 3)` proves
that this square cannot be contracted without sweeping `c`, at arbitrary torus
periods.

Consequently, lifted integer displacement classifies all pairs of finite
labelled dual paths with common endpoints under `R`-supported homotopy if and
only if `R = Set.univ`.

Source: mathematical limitation of a restricted-support reading of SCP10,
arXiv:1001.3807v3, Lemma 6.14, local source lines 2199–2214. Seam words here
are homotopy invariants valued in an arbitrary coefficient group, not physical
flux insertions or an assertion about physical reduced density.
See `docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

@[expose] public section

namespace TNLean.PEPS

variable {width height : ℕ} {G : Type*} [Group G]
local notation "X" => TorusVertex width height
local instance restrictedObstructionQuiver : Quiver X := torusDualQuiver width height

/-- The group element of a step of the dual lattice: `u` and `v` on the two seams through `c`, and
one elsewhere. -/
def basedSeamStep (c : X) (u v : G) {a b : X} : TorusDualStep a b → G
  | .east x _ => if x + 1 = c.1 then u else 1
  | .west x _ => (if x + 1 = c.1 then u else 1)⁻¹
  | .north _ y => if y + 1 = c.2 then v else 1
  | .south _ y => (if y + 1 = c.2 then v else 1)⁻¹

private theorem basedSeamStep_reverse (c : X) (u v : G) {a b : X}
    (e : TorusDualStep a b) :
    basedSeamStep c u v e.reverse = (basedSeamStep c u v e)⁻¹ := by
  cases e <;> simp [TorusDualStep.reverse, basedSeamStep]

/-- Ordered nonabelian seam transport with its two seams based at a specified
primal support vertex. East and north seam crossings contribute `u` and `v`,
and west and south crossings their inverses. The group is an arbitrary test
group, independent of physical flux insertions.
Mathematical obstruction for the restricted reading of SCP10, Lemma 6.14. -/
def torusDualSeamWordAt (c : X) (u v : G) {a : X} : {b : X} → TorusDualPath a b → G
  | _, .nil => 1
  | _, .cons p e => torusDualSeamWordAt c u v p * basedSeamStep c u v e

private theorem basedSeamWord_comp (c : X) (u v : G) {a b z : X}
    (p : TorusDualPath a b) (q : TorusDualPath b z) :
    torusDualSeamWordAt c u v (p.comp q) =
      torusDualSeamWordAt c u v p * torusDualSeamWordAt c u v q := by
  induction q with
  | nil => simp [torusDualSeamWordAt]
  | cons q e ih =>
    simp only [Quiver.Path.comp_cons, torusDualSeamWordAt, ih, mul_assoc]

private theorem basedSeamWord_reverse (c : X) (u v : G) {a b : X}
    (p : TorusDualPath a b) :
    torusDualSeamWordAt c u v p.reverse = (torusDualSeamWordAt c u v p)⁻¹ := by
  induction p with
  | nil => simp only [Quiver.Path.reverse, torusDualSeamWordAt, inv_one]
  | cons p e ih =>
    simp only [Quiver.Path.reverse, basedSeamWord_comp, Quiver.Hom.toPath,
      torusDualSeamWordAt, ih, mul_inv_rev, one_mul]
    change basedSeamStep c u v e.reverse * (torusDualSeamWordAt c u v p)⁻¹ =
      (basedSeamStep c u v e)⁻¹ * (torusDualSeamWordAt c u v p)⁻¹
    rw [basedSeamStep_reverse]

/-- Every generated homotopy supported away from a specified primal vertex
preserves the nonabelian seam word based at that vertex.
Mathematical obstruction for the restricted reading of SCP10, Lemma 6.14. -/
theorem TorusDualHomotopy.seamWordAt_eq_of_not_mem
    {R : Set X} {a b : X} {p q : TorusDualPath a b}
    (h : TorusDualHomotopy R p q) (c : X) (hc : c ∉ R) (u v : G) :
    torusDualSeamWordAt c u v p = torusDualSeamWordAt c u v q := by
  induction h with
  | refl p => rfl
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik
  | comp h k ih ik => simp only [basedSeamWord_comp, ih, ik]
  | reverse h ih => simp only [basedSeamWord_reverse, ih]
  | backtrack e =>
    simp only [torusDualSeamWordAt, basedSeamStep_reverse, one_mul, mul_inv_cancel]
  | square x y hxy =>
    by_cases hx : x + 1 = c.1
    · by_cases hy : y + 1 = c.2
      · have h0 : c ∈ R := by simpa only [hx, hy] using hxy
        exact (hc h0).elim
      · simp only [torusDualEastNorth, torusDualNorthEast, torusDualSeamWordAt,
          basedSeamStep, hx, hy, ite_true, ite_false, one_mul, mul_one]
    · simp only [torusDualEastNorth, torusDualNorthEast, torusDualSeamWordAt,
        basedSeamStep, hx, ite_false, one_mul, mul_one]

/-- Ordered seam transport in an arbitrary coefficient group with seams based
at the primal origin `(0, 0)`. East and north seam crossings contribute `u` and
`v`, west and south their inverses. This retains nonabelian information beyond
lifted displacement.
Mathematical obstruction for the restricted reading of SCP10, Lemma 6.14. -/
def torusDualSeamWord (u v : G) {a b : X} (p : TorusDualPath a b) : G :=
  torusDualSeamWordAt (0, 0) u v p

/-- A generated homotopy whose allowed square supports exclude the origin
preserves every nonabelian seam word. No equality of transports is assumed.
Mathematical obstruction for the restricted reading of SCP10, Lemma 6.14. -/
theorem TorusDualHomotopy.seamWord_eq_of_origin_not_mem
    {R : Set X} {a b : X} {p q : TorusDualPath a b}
    (h : TorusDualHomotopy R p q) (hR : (0, 0) ∉ R) (u v : G) :
    torusDualSeamWord u v p = torusDualSeamWord u v q :=
  h.seamWordAt_eq_of_not_mem (0, 0) hR u v

/-- Every labelled dual square has zero lifted integer displacement, at all periods. -/
@[simp]
theorem torusDualSquareLoop_displacement_zero (x : ZMod width) (y : ZMod height) :
    torusDualPathDisplacement (torusDualSquareLoop x y) = (0, 0) := by
  ext <;> simp [torusDualSquareLoop, TorusDualStep.displacement]

/-- A square surrounding a forbidden origin has zero displacement but cannot
be contracted by square moves supported away from that origin. A noncommuting
pair in any coefficient group supplies the nonabelian obstruction. No torus
period size assumption is required.
Mathematical limitation of the restricted interpretation of SCP10, Lemma 6.14. -/
theorem torusDualSquareLoop_obstructs_restricted_completeness
    (u v : G) (huv : u * v ≠ v * u) :
    let p := torusDualSquareLoop (-1 : ZMod width) (-1 : ZMod height)
    torusDualPathDisplacement p = 0 ∧
      ¬ TorusDualHomotopy {w : X | w ≠ (0, 0)} p .nil := by
  constructor
  · ext <;> simp [torusDualSquareLoop, TorusDualStep.displacement]
  · intro h
    have hs := h.seamWord_eq_of_origin_not_mem (by simp) u v
    have hc : u * v * u⁻¹ * v⁻¹ = 1 := by
      simpa only [torusDualSeamWord, torusDualSquareLoop, torusDualSeamWordAt,
        basedSeamStep, neg_add_cancel, ite_true, one_mul] using hs
    apply huv
    calc
      u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by simp [mul_assoc]
      _ = v * u := by rw [hc, one_mul]

/-- The square surrounding any excluded primal support vertex cannot be
contracted by supported square and backtrack moves. The noncommuting test
permutations are constructed internally, with no physical-group hypothesis. -/
theorem torusDualSquareLoop_not_homotopic_of_support_excludes
    (R : Set X) (c : X) (hc : c ∉ R) :
    ¬ TorusDualHomotopy R (torusDualSquareLoop (c.1 - 1) (c.2 - 1)) .nil := by
  intro h
  let u := Equiv.swap (0 : Fin 3) 1
  let v := Equiv.swap (1 : Fin 3) 2
  have huv : u * v ≠ v * u := by decide
  have hs := h.seamWordAt_eq_of_not_mem c hc u v
  have hcomm : u * v * u⁻¹ * v⁻¹ = 1 := by
    simpa only [torusDualSquareLoop, torusDualSeamWordAt, basedSeamStep,
      sub_add_cancel, ite_true, one_mul] using hs
  apply huv
  calc
    u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by simp [mul_assoc]
    _ = v * u := by rw [hcomm, one_mul]

/-- The restricted contraction avoiding the origin is impossible on every
labelled torus. The noncommuting test pair is constructed internally from two
transpositions on three elements, independent of any physical flux group. -/
theorem torusDualSquareLoop_not_homotopic_avoiding_origin :
    ¬ TorusDualHomotopy {w : X | w ≠ (0, 0)}
      (torusDualSquareLoop (-1 : ZMod width) (-1 : ZMod height)) .nil := by
  have h : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 := by decide
  exact (torusDualSquareLoop_obstructs_restricted_completeness _ _ h).2

/-- Lifted displacement classifies every pair of paths with the same
endpoints under supported homotopy if and only if every primal square-move
support is allowed. This is a uniform criterion over all finite labelled
paths, not a decision procedure for individual restricted homotopies.
Mathematical limitation of the restricted reading of SCP10, Lemma 6.14. -/
theorem torusDualHomotopy_displacement_complete_iff_support_univ (R : Set X) :
    (∀ {a b : X} (p q : TorusDualPath a b),
      torusDualPathDisplacement p = torusDualPathDisplacement q →
        TorusDualHomotopy R p q) ↔ R = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro c
    by_contra hc
    have hd : torusDualPathDisplacement (torusDualSquareLoop (c.1 - 1) (c.2 - 1)) =
        torusDualPathDisplacement (.nil : TorusDualPath (c.1 - 1, c.2 - 1)
          (c.1 - 1, c.2 - 1)) := by
      simp
    exact torusDualSquareLoop_not_homotopic_of_support_excludes R c hc (h _ _ hd)
  · intro h a b p q hd
    rw [h]
    exact (torusDualHomotopy_univ_iff_displacement_eq p q).mpr hd

end TNLean.PEPS
