/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Graph.Walk.SquareDualHomotopy
import TNLean.PEPS.Graph.Cell.IntegerCellBoundaryContour
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Open-square simply connected avoidance and uncrossed complement connectivity

On the finite open square lattice `ManyBody.squareLatticeGraph m n`, a finite vertex region `F`
with a one-site interior margin (`IsSquareInteriorMargin F`) embeds into `ℤ × ℤ` so that its
safe exterior collar `integerExteriorCollarGraph` lies inside `Finset.univ \ F`. When its
closed-cell realization `squareRegionRealization F` is simply connected, connectivity of the
safe exterior collar yields connectivity of `(squareLatticeGraph m n).induce (Finset.univ \ F)`.

Applied to the dual plaquette lattice `SquarePlaquette W H` and the four-corner forbidden
plaquettes `squareIncidentDualPlaquettes R` of a bulk region `R` (`IsSquareBulkRegion R`), this
produces simple avoiding detours (`exists_squareDualPath_avoiding_of_isSimplyConnected`), proves
that deleting every primal edge crossed by a simple avoiding dual path preserves connectivity of
the induced complement graph on `Finset.univ \ R` (`connected_squareDualUncrossedGraph_compl`),
and builds the extended open-square simple graph `squareExtendedGraph W H` with dangling
perimeter legs and its complement-boundary decomposition.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807v3, Definition 6.13,
Lemma 6.14, and Theorem 6.9 exterior geometry, local source lines 1935–1990 and 2166–2214.
-/

noncomputable section

namespace TNLean.PEPS

open ManyBody (Edge SquareLatticeVertex squareLatticeGraph squareLatticeRightEdge
  squareLatticeUpEdge squareLatticeGraph_adj_right squareLatticeGraph_adj_up
  squareLatticeRightEdge_isHorizontal squareLatticeUpEdge_isVertical
  squareLatticeEdge_not_horizontal_and_vertical IsRegionIncidentEdge)

section RealizationAndComplement

/-- Embed finite square-lattice coordinates into `ℤ × ℤ`. -/
def squareToInt {m n : ℕ} (v : SquareLatticeVertex m n) : ℤ × ℤ :=
  ((v.1.val : ℤ), (v.2.val : ℤ))

/-- Coordinate embedding `squareToInt` is injective. -/
theorem squareToInt_injective {m n : ℕ} :
    Function.Injective (squareToInt (m := m) (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (Int.ofNat.inj (congrArg Prod.fst h)))
    (Fin.ext (Int.ofNat.inj (congrArg Prod.snd h)))

/-- Closed unit-square realization of a finite square-lattice vertex set in `ℝ × ℝ`.
Source: SCP10, §6.3, lines 1935–1957. -/
def squareRegionRealization {m n : ℕ} (F : Finset (SquareLatticeVertex m n)) : Set (ℝ × ℝ) :=
  integerClosedCellUnion (F.image squareToInt)

/-- A finite vertex set `F` on the `m × n` square lattice stays at least one step away from all
four boundary sides, ensuring its entire exterior collar lies inside the lattice. -/
def IsSquareInteriorMargin {m n : ℕ} (F : Finset (SquareLatticeVertex m n)) : Prop :=
  ∀ v ∈ F, 0 < v.1.val ∧ v.1.val + 1 < m ∧ 0 < v.2.val ∧ v.2.val + 1 < n

/-- A bulk physical region on the open `(W + 1) × (H + 1)` square lattice stays at least two
primal steps from the outer perimeter, so both the region and its four-corner dual plaquette
neighborhood have an interior margin. Source: SCP10, lines 2166–2168. -/
def IsSquareBulkRegion {W H : ℕ} (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) : Prop :=
  ∀ v ∈ R, 1 < v.1.val ∧ v.1.val + 1 < W ∧ 1 < v.2.val ∧ v.2.val + 1 < H

/-- Interior dual plaquettes of the open `(W + 1) × (H + 1)` square lattice that have at least
one physical corner in `R`. Source: SCP10, Definition 6.13, lines 2181–2197. -/
def squareIncidentDualPlaquettes {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) : Finset (SquarePlaquette W H) :=
  Finset.univ.filter fun q =>
    (q.1.castSucc, q.2.castSucc) ∈ R ∨ (q.1.succ, q.2.castSucc) ∈ R ∨
    (q.1.castSucc, q.2.succ) ∈ R ∨ (q.1.succ, q.2.succ) ∈ R

/-- Every bulk region has a one-site interior margin on the primal lattice. -/
theorem isSquareInteriorMargin_of_isSquareBulkRegion {W H : ℕ}
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))} (hR : IsSquareBulkRegion R) :
    IsSquareInteriorMargin R := fun v hv => by
  obtain ⟨h1, h2, h3, h4⟩ := hR v hv; exact ⟨by omega, by omega, by omega, by omega⟩

/-- The four-corner dual plaquette neighborhood of a bulk region has an interior margin
on the dual plaquette lattice `SquarePlaquette W H`. -/
theorem isSquareInteriorMargin_squareIncidentDualPlaquettes {W H : ℕ}
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))} (hR : IsSquareBulkRegion R) :
    IsSquareInteriorMargin (squareIncidentDualPlaquettes R) := fun q hq => by
  simp only [squareIncidentDualPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  rcases hq with h | h | h | h <;> (
    obtain ⟨h1, h2, h3, h4⟩ := hR _ h
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 h4
    exact ⟨by omega, by omega, by omega, by omega⟩)

/-- Any nonempty finite open rectangular square-lattice graph is connected. -/
theorem connected_squareLatticeGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (squareLatticeGraph m n).Connected := by
  have hrow : ∀ (x : ℕ) (hx : x < m),
      (squareLatticeGraph m n).Reachable (⟨0, hm⟩, ⟨0, hn⟩) (⟨x, hx⟩, ⟨0, hn⟩) := by
    intro x; induction x with
    | zero => intro _; exact .rfl
    | succ x ih =>
      intro hx
      exact (ih (by omega)).trans
        (squareLatticeGraph_adj_right ⟨x, by omega⟩ ⟨0, hn⟩ hx).reachable
  have hcol : ∀ (x : Fin m) (y : ℕ) (hy : y < n),
      (squareLatticeGraph m n).Reachable (x, ⟨0, hn⟩) (x, ⟨y, hy⟩) := by
    intro x y; induction y with
    | zero => intro _; exact .rfl
    | succ y ih =>
      intro hy
      exact (ih (by omega)).trans (squareLatticeGraph_adj_up x ⟨y, by omega⟩ hy).reachable
  refine { preconnected := fun u v => ?_, nonempty := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩ }
  exact ((hrow u.1.val u.1.isLt).trans (hcol u.1 u.2.val u.2.isLt)).symm.trans
    ((hrow v.1.val v.1.isLt).trans (hcol v.1 v.2.val v.2.isLt))

private theorem walk_reaches_crossing {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) (F : Finset V) {u v : V} (p : Γ.Walk u v) (hu : u ∉ F) (hv : v ∈ F) :
    ∃ w : {x // x ∈ Finset.univ \ F},
      (Γ.induce ((Finset.univ \ F : Finset V) : Set V)).Reachable
        ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩ w ∧
      ∃ r : {x // x ∈ F}, Γ.Adj r.val w.val := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons u z v h p ih =>
    by_cases hz : z ∈ F
    · exact ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩, .rfl,
        ⟨⟨z, hz⟩, h.symm⟩⟩
    · obtain ⟨w, hw, r, hr⟩ := ih hz hv
      exact ⟨w, (SimpleGraph.Adj.reachable
        (G := Γ.induce ((Finset.univ \ F : Finset V) : Set V))
        (u := ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩)
        (v := ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩) h).trans hw, r, hr⟩

private theorem squareBand_bounds {m n : ℕ} {F : Finset (SquareLatticeVertex m n)}
    (hF : IsSquareInteriorMargin F) (q : integerExteriorBand (F.image squareToInt)) :
    0 ≤ q.val.1 ∧ q.val.1 < m ∧ 0 ≤ q.val.2 ∧ q.val.2 < n := by
  obtain ⟨a, ha, h1, h2⟩ := q.property.2
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_, _, _, _⟩ := hF v hv
  rw [abs_le] at h1 h2; dsimp only [squareToInt] at h1 h2; omega

private def squareBandToCompl {m n : ℕ} {F : Finset (SquareLatticeVertex m n)}
    (hF : IsSquareInteriorMargin F) (q : integerExteriorBand (F.image squareToInt)) :
    {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F} :=
  let hb := squareBand_bounds hF q
  ⟨(⟨q.val.1.toNat, by omega⟩, ⟨q.val.2.toNat, by omega⟩), by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => q.property.1 ?_⟩
    have hq : squareToInt (m := m) (n := n)
        (⟨q.val.1.toNat, by omega⟩, ⟨q.val.2.toNat, by omega⟩) = q.val := by
      apply Prod.ext <;> simp [squareToInt] <;> omega
    exact hq ▸ Finset.mem_image_of_mem squareToInt hmem⟩

private theorem squareBandToCompl_hom {m n : ℕ} {F : Finset (SquareLatticeVertex m n)}
    (hF : IsSquareInteriorMargin F) {q r : integerExteriorBand (F.image squareToInt)}
    (hqr : (integerExteriorCollarGraph (F.image squareToInt)).Adj q r) :
    ((squareLatticeGraph m n).induce
      ((Finset.univ \ F : Finset (SquareLatticeVertex m n)) : Set (SquareLatticeVertex m n))).Adj
      (squareBandToCompl hF q) (squareBandToCompl hF r) := by
  have hbq := squareBand_bounds hF q; have hbr := squareBand_bounds hF r
  have hq1 : (q.val.1.toNat : ℤ) = q.val.1 := Int.toNat_of_nonneg hbq.1
  have hq2 : (q.val.2.toNat : ℤ) = q.val.2 := Int.toNat_of_nonneg hbq.2.2.1
  have hr1 : (r.val.1.toNat : ℤ) = r.val.1 := Int.toNat_of_nonneg hbr.1
  have hr2 : (r.val.2.toNat : ℤ) = r.val.2 := Int.toNat_of_nonneg hbr.2.2.1
  obtain ⟨_, d, hd, he⟩ := (SimpleGraph.addCayley_adj' _ q.val r.val).mp hqr.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl
  · left
    rcases he with he | he <;>
      (have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he;
        dsimp only [Prod.fst_add, Prod.snd_add] at h1 h2)
    · exact ⟨Fin.ext (by change q.val.2.toNat = r.val.2.toNat; omega),
        Or.inl (by change q.val.1.toNat + 1 = r.val.1.toNat; omega)⟩
    · exact ⟨Fin.ext (by change q.val.2.toNat = r.val.2.toNat; omega),
        Or.inr (by change r.val.1.toNat + 1 = q.val.1.toNat; omega)⟩
  · right
    rcases he with he | he <;>
      (have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he;
        dsimp only [Prod.fst_add, Prod.snd_add] at h1 h2)
    · exact ⟨Fin.ext (by change q.val.1.toNat = r.val.1.toNat; omega),
        Or.inl (by change q.val.2.toNat + 1 = r.val.2.toNat; omega)⟩
    · exact ⟨Fin.ext (by change q.val.1.toNat = r.val.1.toNat; omega),
        Or.inr (by change r.val.2.toNat + 1 = q.val.2.toNat; omega)⟩

private theorem adj_mem_squareBand {m n : ℕ} {F : Finset (SquareLatticeVertex m n)}
    {w : {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F}}
    {r : {v : SquareLatticeVertex m n // v ∈ F}}
    (hrw : (squareLatticeGraph m n).Adj r.val w.val) :
    squareToInt w.val ∈ integerExteriorBand (F.image squareToInt) := by
  refine ⟨fun hmem => ?_, squareToInt r.val, Finset.mem_image_of_mem squareToInt r.property, ?_⟩
  · obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_sdiff.mp w.property).2 (squareToInt_injective hvw ▸ hv)
  · rcases hrw with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩ <;>
      (try have hy' : r.val.2.val = w.val.2.val := congrArg Fin.val hy) <;>
      (try have hx' : r.val.1.val = w.val.1.val := congrArg Fin.val hx) <;>
      (constructor <;> rw [abs_le] <;> dsimp [squareToInt] <;> omega)

/-- **Open-square complement connectivity:** if a finite set `F` of vertices on the open `m × n`
square lattice has a one-site interior margin and simply connected closed-cell realization, then
the induced complement graph on `Finset.univ \ F` is connected.
Source: SCP10, Theorem 6.9 and Lemma 6.14, lines 1935–1990 and 2199–2214. -/
theorem squareLatticeGraph_compl_connected_of_isSimplyConnected {m n : ℕ}
    (F : Finset (SquareLatticeVertex m n)) (hF : IsSquareInteriorMargin F)
    (hSC : IsSimplyConnected (squareRegionRealization F)) :
    ((squareLatticeGraph m n).induce
      ((Finset.univ \ F : Finset (SquareLatticeVertex m n)) :
        Set (SquareLatticeVertex m n))).Connected := by
  have hcollar := integerExteriorCollarGraph_connected_of_isSimplyConnected
    (F.image squareToInt) hSC
  obtain ⟨_, hx⟩ := hSC.nonempty
  obtain ⟨_, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨ha, _⟩ := Set.mem_iUnion.mp hx
  obtain ⟨r₀, hr₀, _⟩ := Finset.mem_image.mp ha
  obtain ⟨_, _, _, _⟩ := hF r₀ hr₀
  have hamb := connected_squareLatticeGraph (m := m) (n := n) (by omega) (by omega)
  let φ : integerExteriorCollarGraph (F.image squareToInt) →g
      (squareLatticeGraph m n).induce
        ((Finset.univ \ F : Finset (SquareLatticeVertex m n)) : Set (SquareLatticeVertex m n)) :=
    ⟨squareBandToCompl hF, fun h => squareBandToCompl_hom hF h⟩
  obtain ⟨q₀⟩ := hcollar.nonempty
  refine { preconnected := ?_, nonempty := ⟨φ q₀⟩ }
  intro u v
  obtain ⟨pu⟩ := hamb.preconnected u.val r₀; obtain ⟨pv⟩ := hamb.preconnected v.val r₀
  obtain ⟨w₁, huw, _, hr₁⟩ := walk_reaches_crossing (squareLatticeGraph m n) F pu
    (Finset.mem_sdiff.mp u.property).2 hr₀
  obtain ⟨w₂, hvw, _, hr₂⟩ := walk_reaches_crossing (squareLatticeGraph m n) F pv
    (Finset.mem_sdiff.mp v.property).2 hr₀
  let q₁ : integerExteriorBand (F.image squareToInt) :=
    ⟨squareToInt w₁.val, adj_mem_squareBand hr₁⟩
  let q₂ : integerExteriorBand (F.image squareToInt) :=
    ⟨squareToInt w₂.val, adj_mem_squareBand hr₂⟩
  have hq₁ : φ q₁ = w₁ := Subtype.ext (Prod.ext (Fin.ext (by simp [φ, squareBandToCompl,
    q₁, squareToInt])) (Fin.ext (by simp [φ, squareBandToCompl, q₁, squareToInt])))
  have hq₂ : φ q₂ = w₂ := Subtype.ext (Prod.ext (Fin.ext (by simp [φ, squareBandToCompl,
    q₂, squareToInt])) (Fin.ext (by simp [φ, squareBandToCompl, q₂, squareToInt])))
  have h12 := (hcollar.preconnected q₁ q₂).map φ
  rw [hq₁, hq₂] at h12
  exact huw.trans (h12.trans hvw.symm)

end RealizationAndComplement

section DualWalkAvoidance

variable {W H : ℕ}
local instance : Quiver (SquarePlaquette W H) := squareDualQuiver W H

private def squareDualStepWalk {a b : SquarePlaquette W H} :
    SquareDualStep W H a b → (squareLatticeGraph W H).Walk a b
  | .east x hx y => .cons (squareLatticeGraph_adj_right ⟨x, by omega⟩ y hx) .nil
  | .west x hx y => .cons (squareLatticeGraph_adj_right ⟨x, by omega⟩ y hx).symm .nil
  | .north x y hy => .cons (squareLatticeGraph_adj_up x ⟨y, by omega⟩ hy) .nil
  | .south x y hy => .cons (squareLatticeGraph_adj_up x ⟨y, by omega⟩ hy).symm .nil

/-- Record the sequence of plaquettes visited by an open-square dual path as a walk in
`squareLatticeGraph W H`. Source: SCP10, Definition 6.13 and Lemma 6.14. -/
def squareDualPathGraphWalk {a : SquarePlaquette W H} :
    {b : SquarePlaquette W H} → SquareDualPath a b → (squareLatticeGraph W H).Walk a b
  | _, .nil => .nil
  | _, .cons p e => (squareDualPathGraphWalk p).append (squareDualStepWalk e)

private theorem squareDualPathGraphWalk_comp {a b c : SquarePlaquette W H}
    (p : SquareDualPath a b) (q : SquareDualPath b c) :
    squareDualPathGraphWalk (p.comp q) =
      (squareDualPathGraphWalk p).append (squareDualPathGraphWalk q) := by
  induction q with
  | nil => simp [squareDualPathGraphWalk]
  | cons q e ih =>
    simp only [Quiver.Path.comp_cons, squareDualPathGraphWalk, ih, SimpleGraph.Walk.append_assoc]

private theorem squareDualPathGraphWalk_cons_support {a b c : SquarePlaquette W H}
    (p : SquareDualPath a b) (e : SquareDualStep W H b c) :
    (squareDualPathGraphWalk (p.cons e)).support =
      (squareDualPathGraphWalk p).support ++ [c] := by
  cases e <;> simp [squareDualPathGraphWalk, squareDualStepWalk, SimpleGraph.Walk.support_append]

private theorem exists_squareDualStep {a b : SquarePlaquette W H}
    (h : (squareLatticeGraph W H).Adj a b) :
    ∃ e : SquareDualStep W H a b, squareDualStepWalk e = .cons h .nil := by
  rcases a with ⟨⟨x, hx⟩, y⟩; rcases b with ⟨⟨u, hu⟩, v⟩
  rcases h with ⟨hy, hstep | hstep⟩ | ⟨hx', hstep | hstep⟩
  · cases hy; cases (Fin.ext hstep : (⟨x + 1, hstep ▸ hu⟩ : Fin W) = ⟨u, hu⟩)
    exact ⟨.east x (hstep ▸ hu) y, rfl⟩
  · cases hy; cases (Fin.ext hstep : (⟨u + 1, hstep ▸ hx⟩ : Fin W) = ⟨x, hx⟩)
    exact ⟨.west u (hstep ▸ hx) y, rfl⟩
  · cases hx'; rcases y with ⟨y, hy⟩; rcases v with ⟨v, hv⟩
    cases (Fin.ext hstep : (⟨y + 1, hstep ▸ hv⟩ : Fin H) = ⟨v, hv⟩)
    exact ⟨.north ⟨x, hx⟩ y (hstep ▸ hv), rfl⟩
  · cases hx'; rcases y with ⟨y, hy⟩; rcases v with ⟨v, hv⟩
    cases (Fin.ext hstep : (⟨v + 1, hstep ▸ hy⟩ : Fin H) = ⟨y, hy⟩)
    exact ⟨.south ⟨x, hx⟩ v (hstep ▸ hy), rfl⟩

/-- Every walk on the dual plaquette graph `squareLatticeGraph W H` lifts to an oriented
open-square dual path with the exact same underlying walk. -/
theorem exists_squareDualPath_of_walk {a b : SquarePlaquette W H}
    (w : (squareLatticeGraph W H).Walk a b) :
    ∃ p : SquareDualPath a b, squareDualPathGraphWalk p = w := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | cons h w ih =>
    obtain ⟨e, he⟩ := exists_squareDualStep h; obtain ⟨q, hq⟩ := ih
    refine ⟨(Quiver.Hom.toPath e).comp q, ?_⟩
    rw [squareDualPathGraphWalk_comp, hq]
    change (squareDualStepWalk e).append w = .cons h w
    rw [he]; rfl

/-- Any open-square dual path avoiding `F` can be shortened to a simple (`IsPath`) dual path
with the same endpoints that still avoids `F`. -/
theorem exists_squareDualPath_simple_of_avoids {F : Finset (SquarePlaquette W H)}
    {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (hp : ∀ v ∈ (squareDualPathGraphWalk p).support, v ∉ F) :
    ∃ q : SquareDualPath a b,
      (squareDualPathGraphWalk q).IsPath ∧
        ∀ v ∈ (squareDualPathGraphWalk q).support, v ∉ F := by
  classical
  let w := (squareDualPathGraphWalk p).toPath
  obtain ⟨q, hq⟩ := exists_squareDualPath_of_walk w.val
  exact ⟨q, hq ▸ w.property, fun v hv =>
    hp v (SimpleGraph.Walk.support_toPath_subset_support _ (hq ▸ hv))⟩

/-- **Open-square simply connected avoiding detour:** if a forbidden plaquette set `F` has an
interior margin and simply connected closed-cell realization, then any two plaquettes `a, b ∉ F`
are connected by a simple open-square dual path avoiding `F`.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2199–2214. -/
theorem exists_squareDualPath_avoiding_of_isSimplyConnected
    (F : Finset (SquarePlaquette W H)) (hF : IsSquareInteriorMargin F)
    (hSC : IsSimplyConnected (squareRegionRealization F))
    {a b : SquarePlaquette W H} (ha : a ∉ F) (hb : b ∉ F) :
    ∃ q : SquareDualPath a b,
      (squareDualPathGraphWalk q).IsPath ∧
        ∀ v ∈ (squareDualPathGraphWalk q).support, v ∉ F := by
  classical
  have hconn := squareLatticeGraph_compl_connected_of_isSimplyConnected F hF hSC
  obtain ⟨r⟩ := hconn.preconnected
    ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
    ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩
  let f : (squareLatticeGraph W H).induce
      ((Finset.univ \ F : Finset (SquarePlaquette W H)) : Set (SquarePlaquette W H)) →g
      squareLatticeGraph W H := ⟨Subtype.val, fun h => h⟩
  let w := (r.map f).toPath
  obtain ⟨q, hq⟩ := exists_squareDualPath_of_walk w.val
  refine ⟨q, hq ▸ w.property, fun v hv => ?_⟩
  have hv' := SimpleGraph.Walk.support_toPath_subset_support _ (hq ▸ hv)
  rw [SimpleGraph.Walk.support_map] at hv'
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv'
  exact (Finset.mem_sdiff.mp u.property).2

end DualWalkAvoidance

section CrossedEdgesAndUncrossedGraph

variable {W H : ℕ}
local instance : Quiver (SquarePlaquette W H) := squareDualQuiver W H

/-- The single primal edge of `squareLatticeGraph (W + 1) (H + 1)` crossed by an open-square
dual step. Source: SCP10, Definition 6.13, lines 2181–2197. -/
def squareDualStepCrossedEdge {a b : SquarePlaquette W H} :
    SquareDualStep W H a b → Edge (squareLatticeGraph (W + 1) (H + 1))
  | .east x hx y => squareLatticeUpEdge (x + 1) y.val (by omega) (by omega)
  | .west x hx y => squareLatticeUpEdge (x + 1) y.val (by omega) (by omega)
  | .north x y hy => squareLatticeRightEdge x.val (y + 1) (by omega) (by omega)
  | .south x y hy => squareLatticeRightEdge x.val (y + 1) (by omega) (by omega)

/-- The finite set of primal edges crossed at least once by an open-square dual path. -/
def squareDualPathCrossedEdges {a : SquarePlaquette W H} :
    {b : SquarePlaquette W H} → SquareDualPath a b →
      Finset (Edge (squareLatticeGraph (W + 1) (H + 1)))
  | _, .nil => ∅
  | _, .cons p e => insert (squareDualStepCrossedEdge e) (squareDualPathCrossedEdges p)

/-- The primal subgraph obtained from `squareLatticeGraph (W + 1) (H + 1)` by deleting every
edge crossed by an open-square dual path `p`. -/
def squareDualUncrossedGraph {a b : SquarePlaquette W H} (p : SquareDualPath a b) :
    SimpleGraph (SquareLatticeVertex (W + 1) (H + 1)) where
  Adj v w := ∃ h : (squareLatticeGraph (W + 1) (H + 1)).Adj v w,
    ManyBody.Edge.ofAdj h ∉ squareDualPathCrossedEdges p
  symm := ⟨fun _ _ ⟨h, hnot⟩ =>
    ⟨h.symm, by rwa [ManyBody.Edge.ofAdj_eq_ofAdj h.symm h (Or.inr ⟨rfl, rfl⟩)]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => (squareLatticeGraph (W + 1) (H + 1)).loopless.irrefl _ h⟩

/-- The uncrossed graph is a spanning subgraph of the open square lattice. -/
theorem squareDualUncrossedGraph_le {a b : SquarePlaquette W H} (p : SquareDualPath a b) :
    squareDualUncrossedGraph p ≤ squareLatticeGraph (W + 1) (H + 1) := fun _ _ ⟨h, _⟩ => h

/-- Uncrossed primal bonds have zero signed crossing count along an open-square dual path. -/
theorem squareDualPathCrossings_eq_zero_of_not_mem_crossedEdges
    {a b : SquarePlaquette W H} (p : SquareDualPath a b) :
    (∀ e : SquareHorizBond W H,
      squareLatticeRightEdge e.1.val e.2.val (by omega) e.2.isLt ∉ squareDualPathCrossedEdges p →
        (squareDualPathCrossings p).1 e = 0) ∧
    (∀ e : SquareVertBond W H,
      squareLatticeUpEdge e.1.val e.2.val e.1.isLt (by omega) ∉ squareDualPathCrossedEdges p →
        (squareDualPathCrossings p).2 e = 0) := by
  induction p with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons p f ih =>
    constructor
    · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hnot
      rw [squareDualPathCrossedEdges, Finset.mem_insert, not_or] at hnot
      change (squareDualPathCrossings p).1 _ + f.crossings.1 _ = 0
      rw [ih.1 (⟨u, hu⟩, ⟨v, hv⟩) hnot.2, zero_add]
      cases f with
      | east _ _ _ | west _ _ _ => rfl
      | north x y hy | south x y hy =>
        have hne : ((⟨u, hu⟩, ⟨v, hv⟩) : SquareHorizBond W H) ≠
            (x, ⟨y + 1, by omega⟩) := fun h => hnot.1 (by cases h; rfl)
        simp [SquareDualStep.crossings, squarePointMass, hne]
    · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hnot
      rw [squareDualPathCrossedEdges, Finset.mem_insert, not_or] at hnot
      change (squareDualPathCrossings p).2 _ + f.crossings.2 _ = 0
      rw [ih.2 (⟨u, hu⟩, ⟨v, hv⟩) hnot.2, zero_add]
      cases f with
      | north _ _ _ | south _ _ _ => rfl
      | east x hx y | west x hx y =>
        have hne : ((⟨u, hu⟩, ⟨v, hv⟩) : SquareVertBond W H) ≠
            (⟨x + 1, by omega⟩, y) := fun h => hnot.1 (by cases h; rfl)
        simp [SquareDualStep.crossings, squarePointMass, hne]

private theorem corners_outside_of_not_mem {R : Finset (SquareLatticeVertex (W + 1) (H + 1))}
    {q : SquarePlaquette W H} (hq : q ∉ squareIncidentDualPlaquettes R) :
    (q.1.castSucc, q.2.castSucc) ∉ R ∧ (q.1.succ, q.2.castSucc) ∉ R ∧
      (q.1.castSucc, q.2.succ) ∉ R ∧ (q.1.succ, q.2.succ) ∉ R := by
  simpa only [squareIncidentDualPlaquettes, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or] using hq

/-- A dual path avoiding `squareIncidentDualPlaquettes R` crosses no primal edge incident to `R`. -/
theorem not_mem_squareDualPathCrossedEdges_of_incident_of_avoids
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))}
    {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (hp : ∀ q ∈ (squareDualPathGraphWalk p).support, q ∉ squareIncidentDualPlaquettes R)
    {e : Edge (squareLatticeGraph (W + 1) (H + 1))} (he : IsRegionIncidentEdge R e) :
    e ∉ squareDualPathCrossedEdges p := by
  induction p with
  | nil => simp [squareDualPathCrossedEdges]
  | @cons b c p f ih =>
    have hp' : ∀ q ∈ (squareDualPathGraphWalk p).support,
        q ∉ squareIncidentDualPlaquettes R := fun q hq =>
      hp q (by rw [squareDualPathGraphWalk_cons_support]; exact List.mem_append_left _ hq)
    rw [squareDualPathCrossedEdges, Finset.mem_insert, not_or]
    refine ⟨?_, ih hp'⟩
    rintro rfl
    have hb := corners_outside_of_not_mem (hp' b (squareDualPathGraphWalk p).end_mem_support)
    have hc := corners_outside_of_not_mem (hp c (by
      rw [squareDualPathGraphWalk_cons_support]; simp))
    cases f with
    | east x hx y =>
      rcases he with h1 | h2
      · exact hc.1 (by convert h1 using 1; ext <;> rfl)
      · exact hc.2.2.1 (by convert h2 using 1; ext <;> rfl)
    | west x hx y =>
      rcases he with h1 | h2
      · exact hb.1 (by convert h1 using 1; ext <;> rfl)
      · exact hb.2.2.1 (by convert h2 using 1; ext <;> rfl)
    | north x y hy =>
      rcases he with h1 | h2
      · exact hc.1 (by convert h1 using 1; ext <;> rfl)
      · exact hc.2.1 (by convert h2 using 1; ext <;> rfl)
    | south x y hy =>
      rcases he with h1 | h2
      · exact hb.1 (by convert h1 using 1; ext <;> rfl)
      · exact hb.2.1 (by convert h2 using 1; ext <;> rfl)

/-- A dual path avoiding `squareIncidentDualPlaquettes R` has zero signed crossing count on every
horizontal and vertical bond incident to `R`. Source: SCP10, Lemma 6.14. -/
theorem squareDualPathCrossings_eq_zero_on_incident_of_avoids
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))}
    {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (hp : ∀ q ∈ (squareDualPathGraphWalk p).support, q ∉ squareIncidentDualPlaquettes R) :
    (∀ e : SquareHorizBond W H, ((e.1.castSucc, e.2) ∈ R ∨ (e.1.succ, e.2) ∈ R) →
      (squareDualPathCrossings p).1 e = 0) ∧
    (∀ e : SquareVertBond W H, ((e.1, e.2.castSucc) ∈ R ∨ (e.1, e.2.succ) ∈ R) →
      (squareDualPathCrossings p).2 e = 0) := by
  have hzero := squareDualPathCrossings_eq_zero_of_not_mem_crossedEdges p
  refine ⟨fun e he => hzero.1 e ?_, fun e he => hzero.2 e ?_⟩
  · exact not_mem_squareDualPathCrossedEdges_of_incident_of_avoids p hp
      (he.elim (fun h => Or.inl (by convert h using 1; ext <;> rfl))
        (fun h => Or.inr (by convert h using 1; ext <;> rfl)))
  · exact not_mem_squareDualPathCrossedEdges_of_incident_of_avoids p hp
      (he.elim (fun h => Or.inl (by convert h using 1; ext <;> rfl))
        (fun h => Or.inr (by convert h using 1; ext <;> rfl)))

private theorem upEdge_ne_rightEdge {x₁ y₁ x₂ y₂ : ℕ} {hx₁ : x₁ < W + 1}
    {hy₁ : y₁ + 1 < H + 1} {hx₂ : x₂ + 1 < W + 1} {hy₂ : y₂ < H + 1} :
    squareLatticeUpEdge x₁ y₁ hx₁ hy₁ ≠
      squareLatticeRightEdge x₂ y₂ hx₂ hy₂ := fun h =>
  squareLatticeEdge_not_horizontal_and_vertical _
    ⟨h ▸ squareLatticeRightEdge_isHorizontal hx₂ hy₂,
     squareLatticeUpEdge_isVertical hx₁ hy₁⟩

private theorem step_crossedEdge_ne_plaquette_edges
    {s t : SquarePlaquette W H} (f : SquareDualStep W H s t)
    (c : SquarePlaquette W H) (hcs : c ≠ s) (hct : c ≠ t) :
    squareDualStepCrossedEdge f ≠ squareLatticeRightEdge c.1.val c.2.val (by omega) (by omega) ∧
    squareDualStepCrossedEdge f ≠
      squareLatticeRightEdge c.1.val (c.2.val + 1) (by omega) (by omega) ∧
    squareDualStepCrossedEdge f ≠ squareLatticeUpEdge c.1.val c.2.val (by omega) (by omega) ∧
    squareDualStepCrossedEdge f ≠
      squareLatticeUpEdge (c.1.val + 1) c.2.val (by omega) (by omega) := by
  cases f with
  | east x hx y =>
    refine ⟨upEdge_ne_rightEdge, upEdge_ne_rightEdge, fun h => ?_, fun h => ?_⟩
    · exact hct (Prod.ext (Fin.ext (congrArg (fun e => e.val.1.1.val) h).symm)
        (Fin.ext (congrArg (fun e => e.val.1.2.val) h).symm))
    · have h1 : x + 1 = c.1.val + 1 := congrArg (fun e => e.val.1.1.val) h
      have h2 : y.val = c.2.val := congrArg (fun e => e.val.1.2.val) h
      exact hcs (Prod.ext (Fin.ext (by change c.1.val = x; omega)) (Fin.ext h2.symm))
  | west x hx y =>
    refine ⟨upEdge_ne_rightEdge, upEdge_ne_rightEdge, fun h => ?_, fun h => ?_⟩
    · exact hcs (Prod.ext (Fin.ext (congrArg (fun e => e.val.1.1.val) h).symm)
        (Fin.ext (congrArg (fun e => e.val.1.2.val) h).symm))
    · have h1 : x + 1 = c.1.val + 1 := congrArg (fun e => e.val.1.1.val) h
      have h2 : y.val = c.2.val := congrArg (fun e => e.val.1.2.val) h
      exact hct (Prod.ext (Fin.ext (by change c.1.val = x; omega)) (Fin.ext h2.symm))
  | north x y hy =>
    refine ⟨fun h => ?_, fun h => ?_, upEdge_ne_rightEdge.symm, upEdge_ne_rightEdge.symm⟩
    · exact hct (Prod.ext (Fin.ext (congrArg (fun e => e.val.1.1.val) h).symm)
        (Fin.ext (congrArg (fun e => e.val.1.2.val) h).symm))
    · have h1 : x.val = c.1.val := congrArg (fun e => e.val.1.1.val) h
      have h2 : y + 1 = c.2.val + 1 := congrArg (fun e => e.val.1.2.val) h
      exact hcs (Prod.ext (Fin.ext h1.symm) (Fin.ext (by change c.2.val = y; omega)))
  | south x y hy =>
    refine ⟨fun h => ?_, fun h => ?_, upEdge_ne_rightEdge.symm, upEdge_ne_rightEdge.symm⟩
    · exact hcs (Prod.ext (Fin.ext (congrArg (fun e => e.val.1.1.val) h).symm)
        (Fin.ext (congrArg (fun e => e.val.1.2.val) h).symm))
    · have h1 : x.val = c.1.val := congrArg (fun e => e.val.1.1.val) h
      have h2 : y + 1 = c.2.val + 1 := congrArg (fun e => e.val.1.2.val) h
      exact hct (Prod.ext (Fin.ext h1.symm) (Fin.ext (by change c.2.val = y; omega)))

private theorem plaquette_edges_not_mem_crossedEdges {a b : SquarePlaquette W H}
    (p : SquareDualPath a b) (c : SquarePlaquette W H)
    (hc : c ∉ (squareDualPathGraphWalk p).support) :
    squareLatticeRightEdge c.1.val c.2.val (by omega) (by omega) ∉ squareDualPathCrossedEdges p ∧
    squareLatticeRightEdge c.1.val (c.2.val + 1) (by omega) (by omega) ∉
      squareDualPathCrossedEdges p ∧
    squareLatticeUpEdge c.1.val c.2.val (by omega) (by omega) ∉ squareDualPathCrossedEdges p ∧
    squareLatticeUpEdge (c.1.val + 1) c.2.val (by omega) (by omega) ∉
      squareDualPathCrossedEdges p := by
  induction p with
  | nil => simp [squareDualPathCrossedEdges]
  | @cons s t p f ih =>
    rw [squareDualPathGraphWalk_cons_support, List.mem_append, List.mem_singleton, not_or] at hc
    have hne := step_crossedEdge_ne_plaquette_edges f c
      (fun h => hc.1 (h ▸ (squareDualPathGraphWalk p).end_mem_support)) hc.2
    have hih := ih hc.1
    simp only [squareDualPathCrossedEdges, Finset.mem_insert, not_or]
    exact ⟨⟨hne.1.symm, hih.1⟩, ⟨hne.2.1.symm, hih.2.1⟩,
      ⟨hne.2.2.1.symm, hih.2.2.1⟩, ⟨hne.2.2.2.symm, hih.2.2.2⟩⟩

private theorem not_isBridge_of_four_cycle {α : Type*} {G : SimpleGraph α}
    {v₁ v₂ v₃ v₄ : α} (h14 : G.Adj v₁ v₄) (h43 : G.Adj v₄ v₃) (h32 : G.Adj v₃ v₂)
    (hne1 : s(v₁, v₄) ≠ s(v₁, v₂)) (hne2 : s(v₄, v₃) ≠ s(v₁, v₂))
    (hne3 : s(v₃, v₂) ≠ s(v₁, v₂)) : ¬ G.IsBridge s(v₁, v₂) := by
  rw [SimpleGraph.isBridge_iff, not_not]
  exact ((SimpleGraph.deleteEdges_adj.mpr ⟨h14, hne1⟩).reachable.trans
    (SimpleGraph.deleteEdges_adj.mpr ⟨h43, hne2⟩).reachable).trans
    (SimpleGraph.deleteEdges_adj.mpr ⟨h32, hne3⟩).reachable

private theorem uncrossed_cons_eq_deleteEdges
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))}
    {a b c : SquarePlaquette W H} (p : SquareDualPath a b) (e : SquareDualStep W H b c)
    (u v : {x : SquareLatticeVertex (W + 1) (H + 1) // x ∈ Finset.univ \ R})
    (hu : u.val = (squareDualStepCrossedEdge e).val.1)
    (hv : v.val = (squareDualStepCrossedEdge e).val.2) :
    (squareDualUncrossedGraph (p.cons e)).induce
        ((Finset.univ \ R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
          Set (SquareLatticeVertex (W + 1) (H + 1))) =
      ((squareDualUncrossedGraph p).induce
        ((Finset.univ \ R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
          Set (SquareLatticeVertex (W + 1) (H + 1)))).deleteEdges {s(u, v)} := by
  ext x y
  simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    squareDualUncrossedGraph, squareDualPathCrossedEdges, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h, hne, hnot⟩
    refine ⟨⟨h, hnot⟩, fun hs => hne ?_⟩
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ManyBody.Edge.ofAdj_eq_of_endpoints h _ (Or.inl ⟨hu, hv⟩)
    · exact ManyBody.Edge.ofAdj_eq_of_endpoints h _ (Or.inr ⟨hv, hu⟩)
  · rintro ⟨⟨h, hnot⟩, hs⟩
    refine ⟨h, fun heq => hs ?_, hnot⟩
    rw [Sym2.eq_iff]
    rcases ManyBody.Edge.ofAdj_endpoints h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext (h1.symm.trans (heq ▸ hu.symm)),
        Subtype.ext (h2.symm.trans (heq ▸ hv.symm))⟩
    · exact Or.inr ⟨Subtype.ext (h2.symm.trans (heq ▸ hv.symm)),
        Subtype.ext (h1.symm.trans (heq ▸ hu.symm))⟩

private theorem uncrossed_adj_of_edge {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (e : Edge (squareLatticeGraph (W + 1) (H + 1))) (he : e ∉ squareDualPathCrossedEdges p)
    {u v : SquareLatticeVertex (W + 1) (H + 1)} (hu : u = e.val.1) (hv : v = e.val.2) :
    (squareDualUncrossedGraph p).Adj u v := by
  have hadj : (squareLatticeGraph (W + 1) (H + 1)).Adj u v := hu.symm ▸ hv.symm ▸ e.property.2
  refine ⟨hadj, ?_⟩
  rwa [ManyBody.Edge.ofAdj_eq_of_endpoints hadj e (Or.inl ⟨hu, hv⟩)]

/-- **Uncrossed complement connectivity:** deleting every primal edge crossed by a simple
open-square dual path avoiding `squareIncidentDualPlaquettes R` preserves connectivity of
the induced complement graph on `Finset.univ \ R`. Source: SCP10, Lemma 6.14. -/
theorem connected_squareDualUncrossedGraph_compl
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))}
    (hS : ((squareLatticeGraph (W + 1) (H + 1)).induce
      ((Finset.univ \ R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
        Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected)
    {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (hpath : (squareDualPathGraphWalk p).IsPath)
    (havoids : ∀ q ∈ (squareDualPathGraphWalk p).support,
      q ∉ squareIncidentDualPlaquettes R) :
    ((squareDualUncrossedGraph p).induce
      ((Finset.univ \ R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
        Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected := by
  induction p with
  | nil =>
    have heq : (squareDualUncrossedGraph (.nil : SquareDualPath a a)) =
        squareLatticeGraph (W + 1) (H + 1) := by
      ext u v; simp [squareDualUncrossedGraph, squareDualPathCrossedEdges]
    simpa only [heq] using hS
  | @cons b c p e ih =>
    have hsup := squareDualPathGraphWalk_cons_support p e
    have hnodup : ((squareDualPathGraphWalk p).support ++ [c]).Nodup := hsup ▸ hpath.support_nodup
    have hconn := ih (SimpleGraph.Walk.IsPath.mk' (List.nodup_append.mp hnodup).1)
      (fun q hq => havoids q (by rw [hsup]; exact List.mem_append_left _ hq))
    have hcnot : c ∉ (squareDualPathGraphWalk p).support := fun hmem =>
      (List.nodup_append.mp hnodup).2.2 c hmem c (List.mem_singleton.mpr rfl) rfl
    obtain ⟨hc00, hc10, hc01, hc11⟩ :=
      corners_outside_of_not_mem (havoids c (by rw [hsup]; simp))
    obtain ⟨hbot, htop, hleft, hright⟩ := plaquette_edges_not_mem_crossedEdges p c hcnot
    let S : Finset (SquareLatticeVertex (W + 1) (H + 1)) := Finset.univ \ R
    let c00 : {x // x ∈ S} := ⟨(c.1.castSucc, c.2.castSucc),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc00⟩⟩
    let c10 : {x // x ∈ S} := ⟨(c.1.succ, c.2.castSucc),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc10⟩⟩
    let c01 : {x // x ∈ S} := ⟨(c.1.castSucc, c.2.succ),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc01⟩⟩
    let c11 : {x // x ∈ S} := ⟨(c.1.succ, c.2.succ),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc11⟩⟩
    let Gp := (squareDualUncrossedGraph p).induce (S : Set _)
    have hadj_bot : Gp.Adj c00 c10 := uncrossed_adj_of_edge p _ hbot rfl rfl
    have hadj_top : Gp.Adj c01 c11 := uncrossed_adj_of_edge p _ htop rfl rfl
    have hadj_left : Gp.Adj c00 c01 := uncrossed_adj_of_edge p _ hleft rfl rfl
    have hadj_right : Gp.Adj c10 c11 := uncrossed_adj_of_edge p _ hright rfl rfl
    cases e with
    | east x hx y =>
      rw [uncrossed_cons_eq_deleteEdges p (.east x hx y) c00 c01 rfl rfl]
      exact hconn.preconnected.connected_deleteEdges_of_not_isBridge
        (not_isBridge_of_four_cycle hadj_bot hadj_right hadj_top.symm
          (by simp [Subtype.ext_iff, c00, c10, c01])
          (by simp [Subtype.ext_iff, c00, c10, c01, c11])
          (by simp [Subtype.ext_iff, c00, c01, c11]))
    | west x hx y =>
      rw [uncrossed_cons_eq_deleteEdges p (.west x hx y) c10 c11 rfl rfl]
      exact hconn.preconnected.connected_deleteEdges_of_not_isBridge
        (not_isBridge_of_four_cycle hadj_bot.symm hadj_left hadj_top
          (by simp [Subtype.ext_iff, c00, c10, c11])
          (by simp [Subtype.ext_iff, c00, c10, c01, c11])
          (by simp [Subtype.ext_iff, c10, c01, c11]))
    | north x y hy =>
      rw [uncrossed_cons_eq_deleteEdges p (.north x y hy) c00 c10 rfl rfl]
      exact hconn.preconnected.connected_deleteEdges_of_not_isBridge
        (not_isBridge_of_four_cycle hadj_left hadj_top hadj_right.symm
          (by simp [Subtype.ext_iff, c00, c10, c01])
          (by simp [Subtype.ext_iff, c00, c10, c01, c11])
          (by simp [Subtype.ext_iff, c00, c10, c11]))
    | south x y hy =>
      rw [uncrossed_cons_eq_deleteEdges p (.south x y hy) c01 c11 rfl rfl]
      exact hconn.preconnected.connected_deleteEdges_of_not_isBridge
        (not_isBridge_of_four_cycle hadj_left.symm hadj_bot hadj_right
          (by simp [Subtype.ext_iff, c00, c01, c11])
          (by simp [Subtype.ext_iff, c00, c10, c01, c11])
          (by simp [Subtype.ext_iff, c10, c01, c11]))

end CrossedEdgesAndUncrossedGraph

section ExtendedOpenSquareGraph

/-- Dangling perimeter virtual legs of the open `(W + 1) × (H + 1)` square lattice.
Source: SCP10, arXiv:1001.3807v3, lines 2166–2214. -/
inductive SquarePerimeterLeg (W H : ℕ) : Type
  | left (y : Fin (H + 1)) | right (y : Fin (H + 1))
  | top (x : Fin (W + 1))  | bottom (x : Fin (W + 1))
  deriving DecidableEq

instance instFintypeSquarePerimeterLeg (W H : ℕ) : Fintype (SquarePerimeterLeg W H) :=
  Fintype.ofEquiv ((Fin (H + 1) ⊕ Fin (H + 1)) ⊕ (Fin (W + 1) ⊕ Fin (W + 1)))
    { toFun := fun | .inl (.inl y) => .left y | .inl (.inr y) => .right y
                   | .inr (.inl x) => .top x  | .inr (.inr x) => .bottom x
      invFun := fun | .left y => .inl (.inl y) | .right y => .inl (.inr y)
                    | .top x => .inr (.inl x)  | .bottom x => .inr (.inr x)
      left_inv := fun s => by rcases s with (y | y) | (x | x) <;> rfl
      right_inv := fun ℓ => by cases ℓ <;> rfl }

/-- Physical perimeter site attached to each dangling perimeter virtual leg. -/
def squarePerimeterSite {W H : ℕ} :
    SquarePerimeterLeg W H → SquareLatticeVertex (W + 1) (H + 1)
  | .left y => (0, y) | .right y => (Fin.last W, y)
  | .top x => (x, Fin.last H) | .bottom x => (x, 0)

/-- Extended open-square vertices: physical sites together with dangling perimeter legs. -/
abbrev SquareExtendedVertex (W H : ℕ) :=
  SquareLatticeVertex (W + 1) (H + 1) ⊕ SquarePerimeterLeg W H

private def squareExtendedKey {W H : ℕ} :
    SquareExtendedVertex W H → Lex (ℕ × Lex (ℕ × ℕ))
  | .inl (x, y) => toLex (0, toLex (x.val, y.val))
  | .inr (.left y) => toLex (1, toLex (0, y.val))
  | .inr (.right y) => toLex (1, toLex (1, y.val))
  | .inr (.top x) => toLex (1, toLex (2, x.val))
  | .inr (.bottom x) => toLex (1, toLex (3, x.val))

private theorem squareExtendedKey_injective {W H : ℕ} :
    Function.Injective (squareExtendedKey (W := W) (H := H)) := by
  rintro (⟨x₁, y₁⟩ | ℓ₁) (⟨x₂, y₂⟩ | ℓ₂) h
  · simp only [squareExtendedKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact congrArg Sum.inl (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
  · cases ℓ₂ <;> simp [squareExtendedKey] at h
  · cases ℓ₁ <;> simp [squareExtendedKey] at h
  · cases ℓ₁ <;> cases ℓ₂ <;>
      simp only [squareExtendedKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h <;>
      try omega
    all_goals exact congrArg Sum.inr (by congr 1; exact Fin.ext h.2.2)

/-- Linear order on `SquareExtendedVertex W H` extending the physical lexicographic order and
sharing `instDecidableEqSum`. -/
instance instLinearOrderSquareExtendedVertex (W H : ℕ) :
    LinearOrder (SquareExtendedVertex W H) :=
  let src := LinearOrder.lift' (squareExtendedKey (W := W) (H := H)) squareExtendedKey_injective
  @Function.Injective.linearOrder _ _ _ src.toLE src.toLT src.toMax src.toMin src.toOrd
    instDecidableEqSum src.toDecidableLE src.toDecidableLT
    (squareExtendedKey (W := W) (H := H)) squareExtendedKey_injective
    (le := Iff.rfl) (lt := Iff.rfl)
    (min := fun a b => by
      change squareExtendedKey (if squareExtendedKey a ≤ squareExtendedKey b then a else b) = _
      rw [min_def]; split_ifs <;> rfl)
    (max := fun a b => by
      change squareExtendedKey (if squareExtendedKey a ≤ squareExtendedKey b then b else a) = _
      rw [max_def]; split_ifs <;> rfl)
    (compare := fun _ _ => rfl)

private theorem extended_inl_lt_inl_iff {W H : ℕ} (u v : SquareLatticeVertex (W + 1) (H + 1)) :
    (Sum.inl u : SquareExtendedVertex W H) < Sum.inl v ↔
      @LT.lt (SquareLatticeVertex (W + 1) (H + 1))
        (ManyBody.instLinearOrderSquareLatticeVertex (W + 1) (H + 1)).toLT u v := by
  change squareExtendedKey (.inl u) < squareExtendedKey (.inl v) ↔ toLex u < toLex v
  simp only [squareExtendedKey, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or,
    Fin.lt_def, Fin.ext_iff]

private theorem extended_inl_lt_inr {W H : ℕ} (u : SquareLatticeVertex (W + 1) (H + 1))
    (ℓ : SquarePerimeterLeg W H) : (Sum.inl u : SquareExtendedVertex W H) < Sum.inr ℓ := by
  change squareExtendedKey (.inl u) < squareExtendedKey (.inr ℓ)
  cases ℓ <;> exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl Nat.zero_lt_one)

/-- Extended open-square simple graph: internal bonds plus one dangling edge per perimeter leg. -/
def squareExtendedGraph (W H : ℕ) : SimpleGraph (SquareExtendedVertex W H) where
  Adj
    | .inl u, .inl v => (squareLatticeGraph (W + 1) (H + 1)).Adj u v
    | .inl u, .inr ℓ | .inr ℓ, .inl u => u = squarePerimeterSite ℓ
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u | ℓ) (v | ℓ') h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (u | ℓ) h
    · exact (squareLatticeGraph _ _).loopless.irrefl u h
    · exact h⟩

instance instDecidableRelSquareExtendedGraphAdj (W H : ℕ) :
    DecidableRel (squareExtendedGraph W H).Adj := by
  rintro (u | ℓ) (v | ℓ') <;> dsimp [squareExtendedGraph] <;> infer_instance

/-- All `(W + 1) × (H + 1)` physical sites inside `SquareExtendedVertex W H`. -/
def squareExtendedPhysRegion (W H : ℕ) : Finset (SquareExtendedVertex W H) :=
  Finset.univ.image Sum.inl

/-- Bijection between physical vertices in `squareExtendedPhysRegion W H` and lattice vertices. -/
def squareExtendedPhysVertexEquiv (W H : ℕ) :
    {v : SquareExtendedVertex W H // v ∈ squareExtendedPhysRegion W H} ≃
      SquareLatticeVertex (W + 1) (H + 1) where
  toFun | ⟨.inl x, _⟩ => x | ⟨.inr _, hv⟩ => absurd hv (by simp [squareExtendedPhysRegion])
  invFun x := ⟨.inl x, Finset.mem_image_of_mem Sum.inl (Finset.mem_univ x)⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, hv⟩ => absurd hv (by simp [squareExtendedPhysRegion])
  right_inv _ := rfl

/-- Internal square-lattice edge embedded into `squareExtendedGraph W H`. -/
def squareExtendedInternalEdge {W H : ℕ} (e : Edge (squareLatticeGraph (W + 1) (H + 1))) :
    Edge (squareExtendedGraph W H) :=
  ⟨(.inl e.val.1, .inl e.val.2), (extended_inl_lt_inl_iff e.val.1 e.val.2).mpr e.property.1,
      e.property.2⟩

/-- Dangling perimeter edge attached to a perimeter leg in `squareExtendedGraph W H`. -/
def squareExtendedPerimeterEdge {W H : ℕ} (ℓ : SquarePerimeterLeg W H) :
    Edge (squareExtendedGraph W H) :=
  ⟨(.inl (squarePerimeterSite ℓ), .inr ℓ), extended_inl_lt_inr _ ℓ, rfl⟩

/-- Edges of `squareExtendedGraph W H` partition into internal and perimeter edges. -/
def squareExtendedEdgeEquiv (W H : ℕ) :
    Edge (squareExtendedGraph W H) ≃
      Edge (squareLatticeGraph (W + 1) (H + 1)) ⊕ SquarePerimeterLeg W H where
  toFun
    | ⟨(.inl u, .inl v), hlt, hadj⟩ =>
      .inl ⟨(u, v), (extended_inl_lt_inl_iff u v).mp hlt, hadj⟩
    | ⟨(.inl _, .inr ℓ), _, _⟩ => .inr ℓ
    | ⟨(.inr ℓ, .inl u), hlt, _⟩ => absurd hlt (not_lt.mpr (extended_inl_lt_inr u ℓ).le)
    | ⟨(.inr _, .inr _), _, hadj⟩ => False.elim hadj
  invFun | .inl e => squareExtendedInternalEdge e | .inr ℓ => squareExtendedPerimeterEdge ℓ
  left_inv
    | ⟨(.inl _, .inl _), _, _⟩ => rfl
    | ⟨(.inl _, .inr _), _, hadj⟩ => by cases hadj; rfl
    | ⟨(.inr ℓ, .inl u), hlt, _⟩ => absurd hlt (not_lt.mpr (extended_inl_lt_inr u ℓ).le)
    | ⟨(.inr _, .inr _), _, hadj⟩ => False.elim hadj
  right_inv e := by rcases e with e | ℓ <;> rfl

/-- Boundary edges of `squareExtendedPhysRegion W H` correspond bijectively to perimeter legs. -/
def squareExtendedPhysBoundaryEquiv (W H : ℕ) :
    {f : Edge (squareExtendedGraph W H) //
      ManyBody.IsRegionBoundaryEdge (squareExtendedPhysRegion W H) f} ≃
        SquarePerimeterLeg W H where
  toFun
    | ⟨⟨(.inl _, .inr ℓ), _, _⟩, _⟩ => ℓ
    | ⟨⟨(.inl _, .inl _), _, _⟩, hf⟩ =>
      absurd hf (by simp [ManyBody.IsRegionBoundaryEdge, squareExtendedPhysRegion])
    | ⟨⟨(.inr ℓ, .inl u), hlt, _⟩, _⟩ =>
      absurd hlt (not_lt.mpr (extended_inl_lt_inr u ℓ).le)
    | ⟨⟨(.inr _, .inr _), _, hadj⟩, _⟩ => False.elim hadj
  invFun ℓ := ⟨squareExtendedPerimeterEdge ℓ, Or.inl ⟨by
    simp [squareExtendedPerimeterEdge, squareExtendedPhysRegion],
    by simp [squareExtendedPerimeterEdge, squareExtendedPhysRegion]⟩⟩
  left_inv
    | ⟨⟨(.inl _, .inr _), _, hadj⟩, _⟩ => by cases hadj; rfl
    | ⟨⟨(.inl _, .inl _), _, _⟩, hf⟩ =>
      absurd hf (by simp [ManyBody.IsRegionBoundaryEdge, squareExtendedPhysRegion])
    | ⟨⟨(.inr ℓ, .inl u), hlt, _⟩, _⟩ =>
      absurd hlt (not_lt.mpr (extended_inl_lt_inr u ℓ).le)
    | ⟨⟨(.inr _, .inr _), _, hadj⟩, _⟩ => False.elim hadj
  right_inv _ := rfl

/-- Every edge of `squareExtendedGraph W H` is incident to `squareExtendedPhysRegion W H`. -/
theorem squareExtendedGraph_edge_incident_phys {W H : ℕ} (e : Edge (squareExtendedGraph W H)) :
    ManyBody.IsRegionIncidentEdge (squareExtendedPhysRegion W H) e := by
  obtain ⟨f | ℓ, rfl⟩ := (squareExtendedEdgeEquiv W H).symm.surjective e <;>
    exact Or.inl (by simp only [squareExtendedPhysRegion, squareExtendedEdgeEquiv,
      squareExtendedInternalEdge, squareExtendedPerimeterEdge, Equiv.symm_mk, Equiv.coe_fn_mk,
      Finset.mem_image, Finset.mem_univ, Sum.inl.injEq, true_and, exists_eq])

/-- A region with interior margin contains no perimeter site. -/
theorem squareExtendedGraph_no_perim_of_margin {W H : ℕ}
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))} (hR : IsSquareInteriorMargin R)
    (ℓ : SquarePerimeterLeg W H) : squarePerimeterSite ℓ ∉ R := fun hm => by
  obtain ⟨h1, h2, h3, h4⟩ := hR _ hm
  cases ℓ <;> simp [squarePerimeterSite, Fin.last] at h1 h2 h3 h4

/-- `R.image Sum.inl` and `(Finset.univ \ R).image Sum.inl` are disjoint. -/
theorem squareExtendedGraph_disjoint_compl {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
    Disjoint (R.image (Sum.inl : SquareLatticeVertex (W + 1) (H + 1) → SquareExtendedVertex W H))
      ((Finset.univ \ R).image Sum.inl) :=
  Finset.disjoint_left.mpr fun _ hvR hvS => by
    obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hvR
    obtain ⟨y, hyS, hxy⟩ := Finset.mem_image.mp hvS
    exact (Finset.mem_sdiff.mp hyS).2 (Sum.inl.inj hxy ▸ hxR)

/-- `R.image Sum.inl ∪ (Finset.univ \ R).image Sum.inl` equals `squareExtendedPhysRegion W H`. -/
theorem squareExtendedGraph_union_compl {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) :
    R.image (Sum.inl : SquareLatticeVertex (W + 1) (H + 1) → SquareExtendedVertex W H) ∪
      (Finset.univ \ R).image Sum.inl = squareExtendedPhysRegion W H := by
  ext (x | ℓ) <;> simp [squareExtendedPhysRegion, em]

/-- Every boundary edge of `(Finset.univ \ R).image Sum.inl` is either a boundary edge of
`R.image Sum.inl` or a dangling perimeter edge. -/
theorem squareExtendedGraph_boundary_compl_cases {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) (f : Edge (squareExtendedGraph W H))
    (hf : ManyBody.IsRegionBoundaryEdge ((Finset.univ \ R).image Sum.inl) f) :
    ManyBody.IsRegionBoundaryEdge (R.image Sum.inl) f ∨
      ∃ ℓ : SquarePerimeterLeg W H, f = squareExtendedPerimeterEdge ℓ := by
  obtain ⟨e | ℓ, rfl⟩ := (squareExtendedEdgeEquiv W H).symm.surjective f
  · left; change ManyBody.IsRegionBoundaryEdge (R.image Sum.inl) (squareExtendedInternalEdge e)
    change ManyBody.IsRegionBoundaryEdge
      ((Finset.univ \ R).image Sum.inl) (squareExtendedInternalEdge e) at hf
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [squareExtendedInternalEdge, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq_right, not_not] at h1 h2
    · exact Or.inr ⟨by simpa [squareExtendedInternalEdge],
        by simpa [squareExtendedInternalEdge]⟩
    · exact Or.inl ⟨by simpa [squareExtendedInternalEdge],
        by simpa [squareExtendedInternalEdge]⟩
  · exact Or.inr ⟨ℓ, rfl⟩

/-- Joining edges between `R.image Sum.inl` and `(Finset.univ \ R).image Sum.inl` coincide with
the boundary edges of `R.image Sum.inl` whenever `R` has interior margin. -/
theorem squareExtendedGraph_joining_iff {W H : ℕ}
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))} (hR : IsSquareInteriorMargin R)
    (e : Edge (squareExtendedGraph W H)) :
    let rE : Finset (SquareExtendedVertex W H) := R.image Sum.inl
    let sE : Finset (SquareExtendedVertex W H) := (Finset.univ \ R).image Sum.inl
    ((e.val.1 ∈ rE ∪ sE ∧ e.val.2 ∈ rE ∪ sE) ∧
      ¬ (e.val.1 ∈ rE ∧ e.val.2 ∈ rE) ∧ ¬ (e.val.1 ∈ sE ∧ e.val.2 ∈ sE)) ↔
    ManyBody.IsRegionBoundaryEdge rE e := by
  intro rE sE; constructor
  · rintro ⟨⟨h1, h2⟩, hnr, hns⟩
    rcases Finset.mem_union.mp h1 with h1r | h1s
    · exact Or.inl ⟨h1r, fun h2r => hnr ⟨h1r, h2r⟩⟩
    · rcases Finset.mem_union.mp h2 with h2r | h2s
      · exact Or.inr ⟨fun h1r => Finset.disjoint_left.mp (squareExtendedGraph_disjoint_compl R)
          h1r h1s, h2r⟩
      · exact (hns ⟨h1s, h2s⟩).elim
  · intro h; obtain ⟨f | ℓ, rfl⟩ := (squareExtendedEdgeEquiv W H).symm.surjective e
    · refine ⟨by rw [squareExtendedGraph_union_compl]; simp [squareExtendedEdgeEquiv,
          squareExtendedInternalEdge, squareExtendedPhysRegion], ?_, ?_⟩
      · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        exacts [fun h' => h2 h'.2, fun h' => h1 h'.1]
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        exacts [fun h' => Finset.disjoint_left.mp (squareExtendedGraph_disjoint_compl R) h1 h'.1,
          fun h' => Finset.disjoint_left.mp (squareExtendedGraph_disjoint_compl R) h2 h'.2]
    · exfalso; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · obtain ⟨x, hxR, hx⟩ := Finset.mem_image.mp h1
        exact squareExtendedGraph_no_perim_of_margin hR ℓ (Sum.inl.inj hx ▸ hxR)
      · simp [rE, squareExtendedEdgeEquiv, squareExtendedPerimeterEdge] at h2

/-- Boundary edges of `(Finset.univ \ R).image Sum.inl` decompose into boundary edges of
`R.image Sum.inl` and dangling perimeter legs whenever `R` has interior margin. -/
def squareExtendedComplBoundaryEquiv {W H : ℕ}
    {R : Finset (SquareLatticeVertex (W + 1) (H + 1))} (hR : IsSquareInteriorMargin R) :
    {f : Edge (squareExtendedGraph W H) //
      ManyBody.IsRegionBoundaryEdge ((Finset.univ \ R).image Sum.inl) f} ≃
      {f : Edge (squareExtendedGraph W H) //
        ManyBody.IsRegionBoundaryEdge (R.image Sum.inl) f} ⊕ SquarePerimeterLeg W H where
  toFun f :=
    if hRb : ManyBody.IsRegionBoundaryEdge (R.image Sum.inl) f.val then .inl ⟨f.val, hRb⟩
    else .inr (squareExtendedPhysBoundaryEquiv W H ⟨f.val, by
      obtain ⟨ℓ, he⟩ := (squareExtendedGraph_boundary_compl_cases R f.val f.property).resolve_left
          hRb
      exact he ▸ ((squareExtendedPhysBoundaryEquiv W H).symm ℓ).property⟩)
  invFun
    | .inl f => ⟨f.val, by
        obtain ⟨⟨h1, h2⟩, _, _⟩ := (squareExtendedGraph_joining_iff hR f.val).mpr f.property
        rcases f.property with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · exact Or.inr ⟨fun hs1 => Finset.disjoint_left.mp (squareExtendedGraph_disjoint_compl R)
            hr1 hs1, (Finset.mem_union.mp h2).resolve_left hr2⟩
        · exact Or.inl ⟨(Finset.mem_union.mp h1).resolve_left hr1, fun hs2 =>
            Finset.disjoint_left.mp (squareExtendedGraph_disjoint_compl R) hr2 hs2⟩⟩
    | .inr ℓ => ⟨squareExtendedPerimeterEdge ℓ, Or.inl ⟨by
        simp [squareExtendedPerimeterEdge, squareExtendedGraph_no_perim_of_margin hR ℓ],
        by simp [squareExtendedPerimeterEdge]⟩⟩
  left_inv := fun ⟨f, hf⟩ => by
    by_cases hRb : ManyBody.IsRegionBoundaryEdge (R.image Sum.inl) f
    · simp [hRb]
    · simp only [hRb, ↓reduceDIte]
      obtain ⟨ℓ, rfl⟩ := (squareExtendedGraph_boundary_compl_cases R f hf).resolve_left hRb
      exact Subtype.ext (by simp [squareExtendedPhysBoundaryEquiv, squareExtendedPerimeterEdge])
  right_inv
    | .inl f => by simp [f.property]
    | .inr ℓ => by
      have hnot : ¬ ManyBody.IsRegionBoundaryEdge (R.image Sum.inl)
          (squareExtendedPerimeterEdge ℓ) := by
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · obtain ⟨x, hxR, hx⟩ := Finset.mem_image.mp h1
          exact squareExtendedGraph_no_perim_of_margin hR ℓ (Sum.inl.inj hx ▸ hxR)
        · simp [squareExtendedPerimeterEdge] at h2
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inr ((squareExtendedPhysBoundaryEquiv W H).right_inv ℓ)

/-- Lift a connected induced subgraph of `SquareLatticeVertex (W + 1) (H + 1)` into
`SquareExtendedVertex W H` along `Sum.inl`. -/
theorem squareExtendedGraph_connected_image_inl {W H : ℕ}
    {Γ₀ : SimpleGraph (SquareLatticeVertex (W + 1) (H + 1))}
    {Δ : SimpleGraph (SquareExtendedVertex W H)}
    (hmap : ∀ u v, Γ₀.Adj u v → Δ.Adj (.inl u) (.inl v))
    {S : Finset (SquareLatticeVertex (W + 1) (H + 1))}
    (hS : (Γ₀.induce (S : Set (SquareLatticeVertex (W + 1) (H + 1)))).Connected) :
    (Δ.induce ((S.image Sum.inl : Finset (SquareExtendedVertex W H)) : Set _)).Connected := by
  refine hS.map
    ⟨fun v => ⟨.inl v.val, Finset.mem_image_of_mem Sum.inl v.property⟩, fun h => hmap _ _ h⟩ ?_
  rintro ⟨x | ℓ, hv⟩
  · exact ⟨⟨x, by simpa using hv⟩, rfl⟩
  · simp at hv

/-- Uncrossed subgraph of `squareDualUncrossedGraph q` lifted onto `SquareExtendedVertex W H`. -/
def squareExtendedUncrossedGraph {W H : ℕ} {a b : SquarePlaquette W H}
    (q : SquareDualPath a b) : SimpleGraph (SquareExtendedVertex W H) where
  Adj | .inl u, .inl v => (squareDualUncrossedGraph q).Adj u v | _, _ => False
  symm := ⟨by rintro (u | ℓ) (v | ℓ') h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (u | ℓ) h
    · exact (squareDualUncrossedGraph q).loopless.irrefl u h
    · exact h⟩

/-- Every uncrossed edge of `squareExtendedUncrossedGraph q` is an edge of `squareExtendedGraph`. -/
theorem squareExtendedUncrossedGraph_le {W H : ℕ} {a b : SquarePlaquette W H}
    (q : SquareDualPath a b) : squareExtendedUncrossedGraph q ≤ squareExtendedGraph W H := by
  rintro (u | ℓ) (v | ℓ') h
  · exact squareDualUncrossedGraph_le q h
  all_goals exact h.elim

end ExtendedOpenSquareGraph

end TNLean.PEPS
