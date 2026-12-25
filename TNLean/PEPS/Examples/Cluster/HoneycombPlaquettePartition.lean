/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.Cluster.HoneycombHexFace
public import TNLean.PEPS.Graph.Torus.TorusRectangleRegion
import TNLean.PEPS.Injectivity.Region.UnionClosure

/-!
# General hexagonal-plaquette blocking of the honeycomb cluster PEPS

The honeycomb cluster PEPS of arXiv:2011.12127 (Section IV, line 1445) is not injective
site-by-site or under two-site blocking (`not_isVertexInjective_honeycombClusterPEPS`),
because each site tensor maps an eight-dimensional virtual space into a qubit. Blocking over
six-site hexagonal plaquettes restores injectivity.

Building on the graph-generic `HexFace` injectivity of `HoneycombHexFace`, this module proves the
general brick-wall torus results algebraically:

1. **General brick-wall honeycomb face (`honeycombFace`):** on any brick-wall honeycomb torus
   with even `width ≥ 4` and even `height ≥ 4`, every even-parity anchor `s` defines a valid
   `HexFace (honeycombGraph width height)`, whose region equals `torusArcRectangle s 3 2`.
2. **Characterization and construction of torus partitions:** on an even-sided torus with
   `4 ≤ width` and `4 ≤ height`, the sites admit a partition into disjoint hexagonal faces if
   and only if `6 ∣ width` (equivalently `width = 6 * m`, `height = 2 * n` with `1 ≤ m`,
   `2 ≤ n`). On every such torus the cells indexed by `TorusVertex (2 * m) n` partition the
   sites bijectively (`honeycombPlaquetteSiteEquiv`) and every cell is injective.
3. **Parity-aligned rectangular bricks (`regionBlockedTensorInjective_honeycombBrick`):**
   every contiguous `(2 * a + 3) × (2 * b + 2)` brick anchored at an even-parity site is a
   finite union of overlapping hexagonal faces, hence `RegionBlockedTensorInjective` by
   `regionInjectivityUnionClosure_of_overlap`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*, Section IV, lines 1445--1452
- `docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators

namespace TNLean.PEPS

/-! ### Part 1: General brick-wall honeycomb hexagonal face -/

section HoneycombGeneralFace

variable (width height : ℕ) [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- The six counterclockwise vertices of the brick-wall hexagonal face anchored at `s`. -/
def honeycombFaceVertex (s : TorusVertex width height) : Fin 6 → TorusVertex width height
  | 0 => (s.1, s.2)
  | 1 => (s.1 + 1, s.2)
  | 2 => (s.1 + 2, s.2)
  | 3 => (s.1 + 2, s.2 + 1)
  | 4 => (s.1 + 1, s.2 + 1)
  | 5 => (s.1, s.2 + 1)

/-- The six exterior neighbours of the brick-wall hexagonal face anchored at `s`, in the same
cyclic order as `honeycombFaceVertex`. -/
def honeycombFaceExterior (s : TorusVertex width height) : Fin 6 → TorusVertex width height
  | 0 => (s.1 - 1, s.2)
  | 1 => (s.1 + 1, s.2 - 1)
  | 2 => (s.1 + 3, s.2)
  | 3 => (s.1 + 3, s.2 + 1)
  | 4 => (s.1 + 1, s.2 + 2)
  | 5 => (s.1 - 1, s.2 + 1)

/-- The six-site region of the brick-wall hexagonal face anchored at `s`. -/
def honeycombFaceRegion (s : TorusVertex width height) : Finset (TorusVertex width height) :=
  Finset.univ.image (honeycombFaceVertex width height s)

private lemma zmod_add_one_val_mod_two {N : ℕ} [NeZero N] [Fact (1 < N)] [Fact (Even N)]
    (a : ZMod N) : (a + 1).val % 2 = 1 - a.val % 2 := by
  have hdvd : 2 ∣ N := even_iff_two_dvd.mp (Fact.out : Even N)
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ hdvd]
  omega

omit [NeZero height] [Fact (1 < height)] in
private lemma honeycombUp_add_x [Fact (Even width)] (x : ZMod width) (y : ZMod height) :
    honeycombUp width height (x + 1, y) ↔ ¬ honeycombUp width height (x, y) := by
  have hx := zmod_add_one_val_mod_two x
  unfold honeycombUp
  dsimp only
  omega

omit [NeZero height] [Fact (1 < height)] in
private lemma honeycombUp_add_two_x [Fact (Even width)] (x : ZMod width) (y : ZMod height) :
    honeycombUp width height (x + 2, y) ↔ honeycombUp width height (x, y) := by
  rw [show x + 2 = (x + 1) + 1 by ring, honeycombUp_add_x, honeycombUp_add_x, not_not]

/-- The horizontal and vertical steps from the anchor of a face to its six vertices. -/
private def faceVertexStep : Fin 6 → ℤ × ℤ :=
  ![(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1)]

/-- The horizontal and vertical steps from the anchor of a face to its six exterior neighbours. -/
private def faceExteriorStep : Fin 6 → ℤ × ℤ :=
  ![(-1, 0), (1, -1), (3, 0), (3, 1), (1, 2), (-1, 1)]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
private lemma honeycombFaceVertex_eq_step (s : TorusVertex width height) (i : Fin 6) :
    honeycombFaceVertex width height s i =
      (s.1 + ((faceVertexStep i).1 : ZMod width), s.2 + ((faceVertexStep i).2 : ZMod height)) := by
  fin_cases i <;> simp [honeycombFaceVertex, faceVertexStep]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
private lemma honeycombFaceExterior_eq_step (s : TorusVertex width height) (i : Fin 6) :
    honeycombFaceExterior width height s i =
      (s.1 + ((faceExteriorStep i).1 : ZMod width),
        s.2 + ((faceExteriorStep i).2 : ZMod height)) := by
  fin_cases i <;> simp [honeycombFaceExterior, faceExteriorStep, sub_eq_add_neg]

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
/-- Two integer steps from one vertex with the same endpoint agree if they differ by less than
the side lengths of the torus. -/
private lemma step_eq_of_add_eq (hw : 4 ≤ width) (hh : 4 ≤ height) (s : TorusVertex width height)
    {p q : ℤ × ℤ} (h₁ : |p.1 - q.1| < 4) (h₂ : |p.2 - q.2| < 4)
    (h : (s.1 + (p.1 : ZMod width), s.2 + (p.2 : ZMod height)) =
      (s.1 + (q.1 : ZMod width), s.2 + (q.2 : ZMod height))) : p = q := by
  have aux {N : ℕ} (hN : 4 ≤ N) {a b : ℤ} (hab : |a - b| < 4) (he : (a : ZMod N) = b) : a = b :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp he.symm) (by omega))
  exact Prod.ext (aux hw h₁ (add_left_cancel (Prod.ext_iff.mp h).1))
    (aux hh h₂ (add_left_cancel (Prod.ext_iff.mp h).2))

/-- On a brick-wall torus with even `width ≥ 4` and even `height ≥ 4`, any even-parity anchor
`s` defines a `HexFace` of `honeycombGraph width height`. -/
def honeycombFace [Fact (Even width)] [Fact (Even height)]
    (hw : 4 ≤ width) (hh : 4 ≤ height)
    (s : TorusVertex width height) (hs : honeycombUp width height s) :
    HexFace (honeycombGraph width height) where
  vertex := honeycombFaceVertex width height s
  exterior := honeycombFaceExterior width height s
  vertex_injective i j h := by
    have hbound : ∀ i j, |(faceVertexStep i).1 - (faceVertexStep j).1| < 4 ∧
        |(faceVertexStep i).2 - (faceVertexStep j).2| < 4 := by decide
    have hinj : ∀ i j, faceVertexStep i = faceVertexStep j → i = j := by decide
    rw [honeycombFaceVertex_eq_step, honeycombFaceVertex_eq_step] at h
    exact hinj i j (step_eq_of_add_eq width height hw hh s (hbound i j).1 (hbound i j).2 h)
  exterior_ne_vertex i j h := by
    have hbound : ∀ i j, |(faceExteriorStep i).1 - (faceVertexStep j).1| < 4 ∧
        |(faceExteriorStep i).2 - (faceVertexStep j).2| < 4 := by decide
    have hne : ∀ i j, faceExteriorStep i ≠ faceVertexStep j := by decide
    rw [honeycombFaceExterior_eq_step, honeycombFaceVertex_eq_step] at h
    exact hne i j (step_eq_of_add_eq width height hw hh s (hbound i j).1 (hbound i j).2 h)
  adj_iff := by
    have : Fact (2 < width) := ⟨by omega⟩
    have hup0 : honeycombUp width height (s.1, s.2) := hs
    have hup1 : ¬ honeycombUp width height (s.1 + 1, s.2) := by
      rw [honeycombUp_add_x]; exact not_not.2 hup0
    have hup2 : honeycombUp width height (s.1 + 2, s.2) :=
      (honeycombUp_add_two_x width height s.1 s.2).2 hup0
    have hup3 : ¬ honeycombUp width height (s.1 + 2, s.2 + 1) := by
      rw [honeycombUp_add_one]; exact not_not.2 hup2
    have hup4 : honeycombUp width height (s.1 + 1, s.2 + 1) := by
      rw [honeycombUp_add_one]; exact hup1
    have hup5 : ¬ honeycombUp width height (s.1, s.2 + 1) := by
      rw [honeycombUp_add_one]; exact not_not.2 hup0
    intro i w
    rw [← SimpleGraph.mem_neighborFinset, honeycombGraph_neighborFinset]
    fin_cases i
    · change w ∈ _ ↔ w = honeycombFaceVertex width height s 5 ∨
        w = honeycombFaceVertex width height s 1 ∨ w = honeycombFaceExterior width height s 0
      simp only [honeycombFaceVertex, honeycombFaceExterior, honeycombVertical, hup0, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    · change w ∈ _ ↔ w = honeycombFaceVertex width height s 0 ∨
        w = honeycombFaceVertex width height s 2 ∨ w = honeycombFaceExterior width height s 1
      simp only [honeycombFaceVertex, honeycombFaceExterior, honeycombVertical, hup1, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton]
      have h12 : (s.1 + 1 + 1, s.2) = (s.1 + 2, s.2) := by ext <;> [ring; rfl]
      have h10 : (s.1 + 1 - 1, s.2) = (s.1, s.2) := by ext <;> [ring; rfl]
      rw [h12, h10]
      tauto
    · change w ∈ _ ↔ w = honeycombFaceVertex width height s 1 ∨
        w = honeycombFaceVertex width height s 3 ∨ w = honeycombFaceExterior width height s 2
      simp only [honeycombFaceVertex, honeycombFaceExterior, honeycombVertical, hup2, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton]
      have h23 : (s.1 + 2 + 1, s.2) = (s.1 + 3, s.2) := by ext <;> [ring; rfl]
      have h21 : (s.1 + 2 - 1, s.2) = (s.1 + 1, s.2) := by ext <;> [ring; rfl]
      rw [h23, h21]
      tauto
    · change w ∈ _ ↔ w = honeycombFaceVertex width height s 2 ∨
        w = honeycombFaceVertex width height s 4 ∨ w = honeycombFaceExterior width height s 3
      simp only [honeycombFaceVertex, honeycombFaceExterior, honeycombVertical, hup3, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton]
      have h34 : (s.1 + 2 + 1, s.2 + 1) = (s.1 + 3, s.2 + 1) := by ext <;> [ring; rfl]
      have h32 : (s.1 + 2 - 1, s.2 + 1) = (s.1 + 1, s.2 + 1) := by ext <;> [ring; rfl]
      have h3d : (s.1 + 2, s.2 + 1 - 1) = (s.1 + 2, s.2) := by ext <;> [rfl; ring]
      rw [h34, h32, h3d]
      tauto
    · change w ∈ _ ↔ w = honeycombFaceVertex width height s 3 ∨
        w = honeycombFaceVertex width height s 5 ∨ w = honeycombFaceExterior width height s 4
      simp only [honeycombFaceVertex, honeycombFaceExterior, honeycombVertical, hup4, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton]
      have h43 : (s.1 + 1 + 1, s.2 + 1) = (s.1 + 2, s.2 + 1) := by ext <;> [ring; rfl]
      have h45 : (s.1 + 1 - 1, s.2 + 1) = (s.1, s.2 + 1) := by ext <;> [ring; rfl]
      have h4u : (s.1 + 1, s.2 + 1 + 1) = (s.1 + 1, s.2 + 2) := by ext <;> [rfl; ring]
      rw [h43, h45, h4u]
    · change w ∈ _ ↔ w = honeycombFaceVertex width height s 4 ∨
        w = honeycombFaceVertex width height s 0 ∨ w = honeycombFaceExterior width height s 5
      simp only [honeycombFaceVertex, honeycombFaceExterior, honeycombVertical, hup5, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton]
      have h5d : (s.1, s.2 + 1 - 1) = (s.1, s.2) := by ext <;> [rfl; ring]
      rw [h5d]
      tauto

/-- The region of `honeycombFace` equals `honeycombFaceRegion`. -/
@[simp] theorem honeycombFace_region [Fact (Even width)] [Fact (Even height)]
    (hw : 4 ≤ width) (hh : 4 ≤ height)
    (s : TorusVertex width height) (hs : honeycombUp width height s) :
    (honeycombFace width height hw hh s hs).region = honeycombFaceRegion width height s := rfl

omit [Fact (1 < width)] [Fact (1 < height)] in
/-- The six-site hexagonal face region is the `3 × 2` cyclic rectangle `torusArcRectangle s 3 2`. -/
theorem honeycombFaceRegion_eq_torusArcRectangle (hw : 3 ≤ width) (hh : 2 ≤ height)
    (s : TorusVertex width height) :
    honeycombFaceRegion width height s = torusArcRectangle s 3 2 := by
  ext ⟨x, y⟩
  simp only [honeycombFaceRegion, Finset.mem_image, Finset.mem_univ, true_and,
    mem_torusArcRectangle]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp only [honeycombFaceVertex, Prod.mk.injEq] at hi <;>
      rcases hi with ⟨rfl, rfl⟩
    · simp
    · rw [show s.1 + 1 - s.1 = (1 : ℕ) by ring, ZMod.val_natCast_of_lt (by omega), sub_self,
        ZMod.val_zero]
      omega
    · rw [show s.1 + 2 - s.1 = (2 : ℕ) by ring, ZMod.val_natCast_of_lt (by omega), sub_self,
        ZMod.val_zero]
      omega
    · rw [show s.1 + 2 - s.1 = (2 : ℕ) by ring, show s.2 + 1 - s.2 = (1 : ℕ) by ring,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [show s.1 + 1 - s.1 = (1 : ℕ) by ring, show s.2 + 1 - s.2 = (1 : ℕ) by ring,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [sub_self, ZMod.val_zero, show s.2 + 1 - s.2 = (1 : ℕ) by ring,
        ZMod.val_natCast_of_lt (by omega)]
      omega
  · rintro ⟨hx, hy⟩
    have hx' : x = s.1 + ((x - s.1).val : ZMod width) := by
      rw [ZMod.natCast_zmod_val]; ring
    have hy' : y = s.2 + ((y - s.2).val : ZMod height) := by
      rw [ZMod.natCast_zmod_val]; ring
    interval_cases hxv : (x - s.1).val <;> interval_cases hyv : (y - s.2).val
    · exact ⟨0, by simp [honeycombFaceVertex, hx', hy']⟩
    · exact ⟨5, by simp [honeycombFaceVertex, hx', hy']⟩
    · exact ⟨1, by simp [honeycombFaceVertex, hx', hy']⟩
    · exact ⟨4, by simp [honeycombFaceVertex, hx', hy']⟩
    · exact ⟨2, by simp [honeycombFaceVertex, hx', hy']⟩
    · exact ⟨3, by simp [honeycombFaceVertex, hx', hy']⟩

/-- Column Gram matrix `I / 64` for every hexagonal face on a general even brick-wall torus.
Source: arXiv:2011.12127, Section IV, line 1445. -/
theorem openRegionCoefficientMatrix_honeycombFace_columnGram
    [Fact (Even width)] [Fact (Even height)]
    (hw : 4 ≤ width) (hh : 4 ≤ height)
    (s : TorusVertex width height) (hs : honeycombUp width height s)
    (b c : RegionBoundaryConfig (honeycombClusterPEPS width height)
      (honeycombFaceRegion width height s)) :
    ∑ σ, star (openRegionCoefficientMatrix (honeycombClusterPEPS width height)
        (honeycombFaceRegion width height s) σ b) *
      openRegionCoefficientMatrix (honeycombClusterPEPS width height)
        (honeycombFaceRegion width height s) σ c =
      (2 : ℂ)⁻¹ ^ 6 * (if b = c then 1 else 0) :=
  (honeycombFace width height hw hh s hs).openRegionCoefficientMatrix_columnGram b c

/-- Open-region injectivity of every hexagonal face on a general even brick-wall torus.
Source: arXiv:2011.12127, Section IV, line 1445. -/
theorem openRegionMap_honeycombFace_injective [Fact (Even width)] [Fact (Even height)]
    (hw : 4 ≤ width) (hh : 4 ≤ height)
    (s : TorusVertex width height) (hs : honeycombUp width height s) :
    Function.Injective (openRegionMap (honeycombClusterPEPS width height)
      (honeycombFaceRegion width height s)) :=
  (honeycombFace width height hw hh s hs).openRegionMap_injective

/-- Blocked-region tensor injectivity of every hexagonal face on a general even brick-wall torus.
Source: arXiv:2011.12127, Section IV, line 1445. -/
theorem regionBlockedTensorInjective_honeycombFace [Fact (Even width)] [Fact (Even height)]
    (hw : 4 ≤ width) (hh : 4 ≤ height)
    (s : TorusVertex width height) (hs : honeycombUp width height s) :
    RegionBlockedTensorInjective (honeycombClusterPEPS width height)
      (honeycombFaceRegion width height s) :=
  (honeycombFace width height hw hh s hs).regionBlockedTensorInjective

end HoneycombGeneralFace

/-! ### Part 2: General compatible torus partition and dimension characterization -/

section HoneycombTorusPartition

/-- Anchor site of plaquette cell `c = (a, b)` on the `(6 * m) × (2 * n)` brick-wall torus:
columns step by `3` and odd cell columns are shifted vertically by `1`. -/
def honeycombPlaquetteAnchor (m n : ℕ) (c : TorusVertex (2 * m) n) :
    TorusVertex (6 * m) (2 * n) :=
  (((3 * c.1.val : ℕ) : ZMod (6 * m)), ((2 * c.2.val + c.1.val % 2 : ℕ) : ZMod (2 * n)))

/-- Every plaquette anchor on the `(6 * m) × (2 * n)` torus has even coordinate sum. -/
theorem honeycombUp_honeycombPlaquetteAnchor {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (c : TorusVertex (2 * m) n) :
    letI : NeZero (6 * m) := ⟨by omega⟩
    letI : NeZero (2 * n) := ⟨by omega⟩
    letI : Fact (1 < 6 * m) := ⟨by omega⟩
    letI : Fact (1 < 2 * n) := ⟨by omega⟩
    honeycombUp (6 * m) (2 * n) (honeycombPlaquetteAnchor m n c) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have : Fact (1 < 6 * m) := ⟨by omega⟩
  have : Fact (1 < 2 * n) := ⟨by omega⟩
  have hc1 : c.1.val < 2 * m := c.1.val_lt
  have hc2 : c.2.val < n := c.2.val_lt
  unfold honeycombUp honeycombPlaquetteAnchor
  dsimp only
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
  omega

/-- Map a `(cell, local face index)` pair to its torus site on the `(6 * m) × (2 * n)` torus. -/
def honeycombPlaquetteSite (m n : ℕ) [NeZero (6 * m)] [NeZero (2 * n)]
    [Fact (1 < 6 * m)] [Fact (1 < 2 * n)]
    (p : TorusVertex (2 * m) n × Fin 6) : TorusVertex (6 * m) (2 * n) :=
  honeycombFaceVertex (6 * m) (2 * n) (honeycombPlaquetteAnchor m n p.1) p.2

/-- The six-site region of plaquette cell `c` on the `(6 * m) × (2 * n)` torus. -/
def honeycombPlaquetteRegion (m n : ℕ) [NeZero (6 * m)] [NeZero (2 * n)]
    [Fact (1 < 6 * m)] [Fact (1 < 2 * n)]
    (c : TorusVertex (2 * m) n) : Finset (TorusVertex (6 * m) (2 * n)) :=
  honeycombFaceRegion (6 * m) (2 * n) (honeycombPlaquetteAnchor m n c)

/-- The position in a hexagon of the site with coordinates `dx` and `dy` in its brick. -/
def brickLocalIndex (dx dy : ℕ) : Fin 6 :=
  match dx, dy with
  | 0, 0 => 0
  | 1, 0 => 1
  | 2, 0 => 2
  | 2, 1 => 3
  | 1, 1 => 4
  | _, _ => 5

/-- The hexagon that contains a site of the brick lattice, and the position of the site in it. -/
def honeycombPlaquetteSiteInv (m n : ℕ) (v : TorusVertex (6 * m) (2 * n)) :
    TorusVertex (2 * m) n × Fin 6 :=
  let a : ℕ := v.1.val / 3
  let dx : ℕ := v.1.val % 3
  let y' : ZMod (2 * n) := v.2 - ((a % 2 : ℕ) : ZMod (2 * n))
  let b : ℕ := y'.val / 2
  let dy : ℕ := y'.val % 2
  (((a : ZMod (2 * m)), (b : ZMod n)), brickLocalIndex dx dy)

/-- **Constructive hexagonal-plaquette partition of every compatible brick-wall torus.**
For every `m ≥ 1` and `n ≥ 2`, the `2 * m * n` six-site hexagonal plaquettes indexed by
`TorusVertex (2 * m) n` partition `TorusVertex (6 * m) (2 * n)` bijectively.
Source: arXiv:2011.12127, Section IV, line 1445;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
def honeycombPlaquetteSiteEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    letI : NeZero (6 * m) := ⟨by omega⟩
    letI : NeZero (2 * n) := ⟨by omega⟩
    letI : Fact (1 < 6 * m) := ⟨by omega⟩
    letI : Fact (1 < 2 * n) := ⟨by omega⟩
    (TorusVertex (2 * m) n × Fin 6) ≃ TorusVertex (6 * m) (2 * n) :=
  letI : NeZero (2 * m) := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (6 * m) := ⟨by omega⟩
  letI : NeZero (2 * n) := ⟨by omega⟩
  letI : Fact (1 < 6 * m) := ⟨by omega⟩
  letI : Fact (1 < 2 * n) := ⟨by omega⟩
  { toFun := honeycombPlaquetteSite m n
    invFun := honeycombPlaquetteSiteInv m n
    left_inv := by
      rintro ⟨⟨a, b⟩, i⟩
      have ha : a.val < 2 * m := a.val_lt
      have hb : b.val < n := b.val_lt
      have hstep (dx dy : ℕ) (hdx : dx < 3) (hdy : dy < 2) :
          honeycombPlaquetteSiteInv m n
            (((3 * a.val : ℕ) : ZMod (6 * m)) + (dx : ZMod (6 * m)),
             ((2 * b.val + a.val % 2 : ℕ) : ZMod (2 * n)) + (dy : ZMod (2 * n))) =
            ((a, b), brickLocalIndex dx dy) := by
        unfold honeycombPlaquetteSiteInv
        have hx : (((3 * a.val : ℕ) : ZMod (6 * m)) + (dx : ZMod (6 * m))).val =
            3 * a.val + dx := by
          rw [show ((3 * a.val : ℕ) : ZMod (6 * m)) + (dx : ZMod (6 * m)) =
            ((3 * a.val + dx : ℕ) : ZMod (6 * m)) by push_cast; ring,
            ZMod.val_natCast_of_lt (by omega)]
        have hdiv : (3 * a.val + dx) / 3 = a.val := by omega
        have hmod : (3 * a.val + dx) % 3 = dx := by omega
        have hy : ((2 * b.val + a.val % 2 : ℕ) : ZMod (2 * n)) + (dy : ZMod (2 * n)) -
            ((a.val % 2 : ℕ) : ZMod (2 * n)) = ((2 * b.val + dy : ℕ) : ZMod (2 * n)) := by
          push_cast; ring
        have hyVal : (((2 * b.val + dy : ℕ) : ZMod (2 * n))).val = 2 * b.val + dy :=
          ZMod.val_natCast_of_lt (by omega)
        have hdiv2 : (2 * b.val + dy) / 2 = b.val := by omega
        have hmod2 : (2 * b.val + dy) % 2 = dy := by omega
        simp only [hx, hdiv, hmod, hy, hyVal, hdiv2, hmod2, ZMod.natCast_zmod_val]
      fin_cases i
      · simpa [honeycombPlaquetteSite, honeycombPlaquetteAnchor, honeycombFaceVertex,
          brickLocalIndex] using hstep 0 0 (by omega) (by omega)
      · simpa [honeycombPlaquetteSite, honeycombPlaquetteAnchor, honeycombFaceVertex,
          brickLocalIndex] using hstep 1 0 (by omega) (by omega)
      · simpa [honeycombPlaquetteSite, honeycombPlaquetteAnchor, honeycombFaceVertex,
          brickLocalIndex] using hstep 2 0 (by omega) (by omega)
      · simpa [honeycombPlaquetteSite, honeycombPlaquetteAnchor, honeycombFaceVertex,
          brickLocalIndex] using hstep 2 1 (by omega) (by omega)
      · simpa [honeycombPlaquetteSite, honeycombPlaquetteAnchor, honeycombFaceVertex,
          brickLocalIndex] using hstep 1 1 (by omega) (by omega)
      · simpa [honeycombPlaquetteSite, honeycombPlaquetteAnchor, honeycombFaceVertex,
          brickLocalIndex] using hstep 0 1 (by omega) (by omega)
    right_inv := by
      rintro ⟨x, y⟩
      dsimp only [honeycombPlaquetteSite, honeycombPlaquetteSiteInv]
      set a : ℕ := x.val / 3
      set dx : ℕ := x.val % 3
      set y' : ZMod (2 * n) := y - ((a % 2 : ℕ) : ZMod (2 * n))
      set b : ℕ := y'.val / 2
      set dy : ℕ := y'.val % 2
      have hxlt : x.val < 6 * m := x.val_lt
      have hylt : y'.val < 2 * n := y'.val_lt
      have ha_lt : a < 2 * m := by omega
      have hb_lt : b < n := by omega
      have hdx_lt : dx < 3 := by omega
      have hdy_lt : dy < 2 := by omega
      have haval : ((a : ZMod (2 * m))).val = a := ZMod.val_natCast_of_lt ha_lt
      have hbval : ((b : ZMod n)).val = b := ZMod.val_natCast_of_lt hb_lt
      have hx_eq : ((3 * a + dx : ℕ) : ZMod (6 * m)) = x := by
        rw [show 3 * a + dx = x.val by omega, ZMod.natCast_zmod_val]
      have hy_eq : ((2 * b + a % 2 + dy : ℕ) : ZMod (2 * n)) = y := by
        have h1 : ((2 * b + dy : ℕ) : ZMod (2 * n)) = y' := by
          rw [show 2 * b + dy = y'.val by omega, ZMod.natCast_zmod_val]
        calc ((2 * b + a % 2 + dy : ℕ) : ZMod (2 * n))
            = ((2 * b + dy : ℕ) : ZMod (2 * n)) + ((a % 2 : ℕ) : ZMod (2 * n)) := by
              push_cast; ring
          _ = y' + ((a % 2 : ℕ) : ZMod (2 * n)) := by rw [h1]
          _ = y := sub_add_cancel _ _
      interval_cases dx <;> interval_cases dy <;>
        simp only [brickLocalIndex, honeycombFaceVertex, honeycombPlaquetteAnchor, haval, hbval] <;>
        apply Prod.ext
      all_goals first
        | exact Eq.trans (by push_cast; ring) hx_eq
        | exact Eq.trans (by push_cast; ring) hy_eq }

/-- **General injective hexagonal-plaquette partition on every `(6 * m) × (2 * n)` torus.**
For all `m ≥ 1` and `n ≥ 2`, the plaquette cells partition the torus bijectively and every cell
has both an injective open-region map and an injective blocked-region tensor family.
Source: arXiv:2011.12127, Section IV, line 1445;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
theorem honeycombPlaquette_injective_partition {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    letI : NeZero (6 * m) := ⟨by omega⟩
    letI : NeZero (2 * n) := ⟨by omega⟩
    letI : Fact (1 < 6 * m) := ⟨by omega⟩
    letI : Fact (1 < 2 * n) := ⟨by omega⟩
    Function.Bijective (honeycombPlaquetteSite m n) ∧
      ∀ c : TorusVertex (2 * m) n,
        Function.Injective (openRegionMap (honeycombClusterPEPS (6 * m) (2 * n))
          (honeycombPlaquetteRegion m n c)) ∧
        RegionBlockedTensorInjective (honeycombClusterPEPS (6 * m) (2 * n))
          (honeycombPlaquetteRegion m n c) := by
  let : NeZero (6 * m) := ⟨by omega⟩
  let : NeZero (2 * n) := ⟨by omega⟩
  let : Fact (1 < 6 * m) := ⟨by omega⟩
  let : Fact (1 < 2 * n) := ⟨by omega⟩
  have : Fact (Even (6 * m)) := ⟨⟨3 * m, by omega⟩⟩
  have : Fact (Even (2 * n)) := ⟨⟨n, by omega⟩⟩
  refine ⟨(honeycombPlaquetteSiteEquiv hm hn).bijective, fun c => ?_⟩
  have hup := honeycombUp_honeycombPlaquetteAnchor hm hn c
  exact ⟨openRegionMap_honeycombFace_injective (6 * m) (2 * n) (by omega) (by omega) _ hup,
    regionBlockedTensorInjective_honeycombFace (6 * m) (2 * n) (by omega) (by omega) _ hup⟩

/-- **Exact characterization of torus dimensions admitting a hexagonal-plaquette partition.**
On an even-sided torus with `4 ≤ width` and `4 ≤ height`, the sites admit a partition into
disjoint brick-wall hexagonal faces anchored at even-parity sites if and only if `6 ∣ width`.
Source: `docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
theorem exists_honeycombFacePartition_iff {width height : ℕ}
    [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)]
    [Fact (Even width)] [Fact (Even height)]
    (hw : 4 ≤ width) (hh : 4 ≤ height) :
    (∃ F : Finset (TorusVertex width height),
      (∀ s ∈ F, honeycombUp width height s) ∧
      (F : Set (TorusVertex width height)).PairwiseDisjoint
        (honeycombFaceRegion width height) ∧
      F.biUnion (honeycombFaceRegion width height) = Finset.univ) ↔
    6 ∣ width := by
  constructor
  · rintro ⟨F, _, hdisj, hcov⟩
    let row0 : Finset (TorusVertex width height) := Finset.univ.filter fun v => v.2 = 0
    have hrow0_card : row0.card = width := by
      have heq : row0 = Finset.univ.image (fun x : ZMod width => (x, (0 : ZMod height))) := by
        ext ⟨x, y⟩
        simp [row0, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, ZMod.card]
    have hrow0_biUnion : row0 =
        F.biUnion (fun s => honeycombFaceRegion width height s ∩ row0) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hv
        have hv' : v ∈ F.biUnion (honeycombFaceRegion width height) := by
          rw [hcov]; exact Finset.mem_univ v
        rw [Finset.mem_biUnion] at hv'
        obtain ⟨s, hs, hvs⟩ := hv'
        exact ⟨s, hs, hvs, hv⟩
      · rintro ⟨_, _, _, hv⟩
        exact hv
    have hdisj_row : (F : Set (TorusVertex width height)).PairwiseDisjoint
        (fun s => honeycombFaceRegion width height s ∩ row0) := by
      intro s hs t ht hst
      exact (hdisj hs ht hst).mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard_sum : width = ∑ s ∈ F, (honeycombFaceRegion width height s ∩ row0).card :=
      calc width = row0.card := hrow0_card.symm
        _ = (F.biUnion (fun s => honeycombFaceRegion width height s ∩ row0)).card :=
          congrArg Finset.card hrow0_biUnion
        _ = ∑ s ∈ F, (honeycombFaceRegion width height s ∩ row0).card :=
          Finset.card_biUnion hdisj_row
    have h3_dvd_piece (s : TorusVertex width height) :
        3 ∣ (honeycombFaceRegion width height s ∩ row0).card := by
      rw [honeycombFaceRegion_eq_torusArcRectangle width height (by omega) (by omega)]
      by_cases hy : (0 - s.2).val < 2
      · have hinter : torusArcRectangle s 3 2 ∩ row0 =
            Finset.univ.image
              (fun i : Fin 3 => (s.1 + (i.val : ZMod width), (0 : ZMod height))) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_inter, mem_torusArcRectangle, row0, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, _⟩, rfl⟩
            refine ⟨⟨(x - s.1).val, hx⟩, ?_, rfl⟩
            simp
          · rintro ⟨i, rfl, rfl⟩
            refine ⟨⟨?_, hy⟩, rfl⟩
            rw [show s.1 + (i.val : ZMod width) - s.1 = (i.val : ZMod width) by ring,
              ZMod.val_natCast_of_lt (by omega)]
            exact i.isLt
        have hinj : Function.Injective
            (fun i : Fin 3 => (s.1 + (i.val : ZMod width), (0 : ZMod height))) := by
          intro i j h
          have hx : (i.val : ZMod width) = (j.val : ZMod width) := by
            have := (Prod.mk.inj h).1
            linear_combination this
          have hval := congrArg ZMod.val hx
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          exact Fin.ext hval
        rw [hinter, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · have hempty : torusArcRectangle s 3 2 ∩ row0 = ∅ := by
          ext ⟨x, y⟩
          simp only [Finset.mem_inter, mem_torusArcRectangle, row0, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hy'⟩, rfl⟩
          exact hy hy'
        rw [hempty, Finset.card_empty]
        exact dvd_zero 3
    have h3 : 3 ∣ width := by
      rw [hcard_sum]
      exact Finset.dvd_sum fun s _ => h3_dvd_piece s
    have h2 : 2 ∣ width := even_iff_two_dvd.mp (Fact.out : Even width)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3
  · rintro ⟨m, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n, height = 2 * n := by
      obtain ⟨k, hk⟩ := (Fact.out : Even height)
      exact ⟨k, by omega⟩
    have hm : 1 ≤ m := by omega
    have hn : 2 ≤ n := by omega
    have : NeZero (2 * m) := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    let hequiv := honeycombPlaquetteSiteEquiv hm hn
    refine ⟨Finset.univ.image (honeycombPlaquetteAnchor m n), ?_, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨c, _, rfl⟩ := hs
      exact honeycombUp_honeycombPlaquetteAnchor hm hn c
    · intro s hs t ht hst
      rw [Finset.mem_coe, Finset.mem_image] at hs ht
      obtain ⟨c₁, _, rfl⟩ := hs
      obtain ⟨c₂, _, rfl⟩ := ht
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [honeycombFaceRegion, Finset.mem_image] at hv₁ hv₂
      obtain ⟨i₁, _, hv₁⟩ := hv₁
      obtain ⟨i₂, _, hv₂⟩ := hv₂
      have heq : hequiv (c₁, i₁) = hequiv (c₂, i₂) := hv₁.trans hv₂.symm
      have hc : c₁ = c₂ := congrArg Prod.fst (hequiv.injective heq)
      exact hst (congrArg _ hc)
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      obtain ⟨⟨c, i⟩, hv⟩ := hequiv.surjective v
      exact ⟨honeycombPlaquetteAnchor m n c, ⟨c, rfl⟩,
        by rw [honeycombFaceRegion, Finset.mem_image]; exact ⟨i, Finset.mem_univ i, hv⟩⟩

/-! ### Part 3: Parity-aligned rectangular brick injectivity via union closure -/

private lemma zmod_add_even_val_mod_two {N : ℕ} [NeZero N] [Fact (Even N)]
    (x : ZMod N) (i : ℕ) : (x + ((2 * i : ℕ) : ZMod N)).val % 2 = x.val % 2 := by
  have hdvd : 2 ∣ N := even_iff_two_dvd.mp (Fact.out : Even N)
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
  have h2i : (2 * i % N) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ hdvd]; omega
  omega

private lemma honeycombUp_add_even_shift {width height : ℕ}
    [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)]
    [Fact (Even width)] [Fact (Even height)]
    (s : TorusVertex width height) (hs : honeycombUp width height s) (i j : ℕ) :
    honeycombUp width height (s.1 + ((2 * i : ℕ) : ZMod width),
      s.2 + ((2 * j : ℕ) : ZMod height)) := by
  have hx := zmod_add_even_val_mod_two s.1 i
  have hy := zmod_add_even_val_mod_two s.2 j
  unfold honeycombUp at hs ⊢
  dsimp only at hs ⊢
  omega

/-- Every parity-aligned `(2 * a + 3) × (2 * b + 2)` brick anchored at `s` is the union of
`(a + 1) * (b + 1)` overlapping hexagonal faces. -/
theorem torusArcRectangle_eq_biUnion_honeycombFace {width height : ℕ}
    [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)]
    (s : TorusVertex width height) (a b : ℕ)
    (ha : 2 * a + 3 ≤ width) (hb : 2 * b + 2 ≤ height) :
    torusArcRectangle s (2 * a + 3) (2 * b + 2) =
      (Finset.univ : Finset (Fin (a + 1) × Fin (b + 1))).biUnion fun p =>
        honeycombFaceRegion width height
          (s.1 + ((2 * p.1.val : ℕ) : ZMod width), s.2 + ((2 * p.2.val : ℕ) : ZMod height)) := by
  ext ⟨x, y⟩
  simp only [mem_torusArcRectangle, Finset.mem_biUnion, Finset.mem_univ, true_and,
    honeycombFaceRegion_eq_torusArcRectangle width height (by omega) (by omega)]
  constructor
  · rintro ⟨hx, hy⟩
    let k : ℕ := (x - s.1).val
    let l : ℕ := (y - s.2).val
    let i : ℕ := min (k / 2) a
    let j : ℕ := l / 2
    have hi : i < a + 1 := by omega
    have hj : j < b + 1 := by omega
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, ?_⟩
    · have hdiff : x - (s.1 + ((2 * i : ℕ) : ZMod width)) = ((k - 2 * i : ℕ) : ZMod width) := by
        have hk : ((k : ℕ) : ZMod width) = x - s.1 := ZMod.natCast_zmod_val _
        have hle : 2 * i ≤ k := by omega
        rw [Nat.cast_sub hle, hk]; ring
      rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
      omega
    · have hdiff : y - (s.2 + ((2 * j : ℕ) : ZMod height)) = ((l - 2 * j : ℕ) : ZMod height) := by
        have hl : ((l : ℕ) : ZMod height) = y - s.2 := ZMod.natCast_zmod_val _
        have hle : 2 * j ≤ l := by omega
        rw [Nat.cast_sub hle, hl]; ring
      rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
      omega
  · rintro ⟨⟨i, j⟩, hx, hy⟩
    dsimp only at hx hy
    have hx' : x - s.1 = ((2 * i.val + (x - (s.1 + ((2 * i.val : ℕ) : ZMod width))).val : ℕ) :
        ZMod width) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    have hy' : y - s.2 = ((2 * j.val + (y - (s.2 + ((2 * j.val : ℕ) : ZMod height))).val : ℕ) :
        ZMod height) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    have hi : i.val ≤ a := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ b := Nat.lt_succ_iff.mp j.isLt
    rw [hx', ZMod.val_natCast_of_lt (by omega), hy', ZMod.val_natCast_of_lt (by omega)]
    omega

/-- **Injectivity of every parity-aligned rectangular brick of `honeycombClusterPEPS`.**
Every `(2 * a + 3) × (2 * b + 2)` contiguous brick anchored at an even-parity site is a union of
overlapping injective hexagonal faces, hence blocked-region injective by
`regionInjectivityUnionClosure_of_overlap`.
Source: arXiv:2011.12127, Section IV, line 1445;
`docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex`. -/
theorem regionBlockedTensorInjective_honeycombBrick {width height : ℕ}
    [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)]
    [Fact (Even width)] [Fact (Even height)]
    (hw : 4 ≤ width) (hh : 4 ≤ height)
    (s : TorusVertex width height) (hs : honeycombUp width height s)
    (a b : ℕ) (ha : 2 * a + 3 ≤ width) (hb : 2 * b + 2 ≤ height) :
    RegionBlockedTensorInjective (honeycombClusterPEPS width height)
      (torusArcRectangle s (2 * a + 3) (2 * b + 2)) := by
  rw [torusArcRectangle_eq_biUnion_honeycombFace s a b ha hb]
  have hU := regionInjectivityUnionClosure_of_overlap (honeycombClusterPEPS width height)
    (fun _ => by simp [honeycombClusterPEPS])
  exact hU.biUnion_injective
    (s := (Finset.univ : Finset (Fin (a + 1) × Fin (b + 1))))
    Finset.univ_nonempty
    (fun p => honeycombFaceRegion width height
      (s.1 + ((2 * p.1.val : ℕ) : ZMod width), s.2 + ((2 * p.2.val : ℕ) : ZMod height)))
    (fun p _ => regionBlockedTensorInjective_honeycombFace width height hw hh _
      (honeycombUp_add_even_shift s hs p.1.val p.2.val))

end HoneycombTorusPartition

end TNLean.PEPS
