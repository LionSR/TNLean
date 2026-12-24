/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Dist
public import TNLean.PEPS.Approximation.Local.SeparatedPieces
public import TNLean.PEPS.Approximation.Local.SparseRecords

/-!
# Separate the pieces of a sparse test by physical tile cuts

Exclude shifts close to a tested coordinate and shifts whose register row meets a site.
For a surviving shift every site is data, and sites of different tiles have graph
distance at least the prescribed separation. The number of exceptions is independent
of the diameter of the test or of the square.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m k n : ℕ} [NeZero m]

/-- Signed offsets of magnitude strictly smaller than `n` in the cyclic shift coordinate. -/
def cutOffsets (m n : ℕ) : Finset (ZMod m) :=
  ((Finset.range n).image (Nat.cast : ℕ → ZMod m)) ∪
    ((Finset.range n).image (fun i : ℕ ↦ -(i : ZMod m)))

/-- The cut offsets together with the first `k + 1` offsets. -/
def rowOffsets (m k n : ℕ) : Finset (ZMod m) :=
  cutOffsets m n ∪ (Finset.range (k + 1)).image Nat.cast

/-- A shift is excluded when a site approaches a cut or meets a possible register row. -/
def sparseExclusions (m k n : ℕ) (R : Finset (SquareLatticeVertex L L)) : Finset (ZMod m) :=
  sparseBadShifts R (cutOffsets m n) (rowOffsets m k n)

/-- A test costs at most `4n+k+1` exceptional shifts per site, including register rows. -/
theorem card_sparseExclusions_le (R : Finset (SquareLatticeVertex L L)) (m k n : ℕ) :
    (sparseExclusions m k n R).card ≤ R.card * (4 * n + k + 1) := by
  have h : (cutOffsets m n).card ≤ 2 * n := by
    apply (Finset.card_union_le ..).trans
    simpa [two_mul] using Nat.add_le_add
      (Finset.card_image_le (s := Finset.range n) (f := (Nat.cast : ℕ → ZMod m)))
      (Finset.card_image_le (s := Finset.range n) (f := fun i : ℕ ↦ -(i : ZMod m)))
  have hrow : (rowOffsets m k n).card ≤ (cutOffsets m n).card + (k + 1) := by
    apply (Finset.card_union_le ..).trans
    exact Nat.add_le_add_left (Finset.card_image_le.trans_eq (Finset.card_range _)) _
  apply (card_sparseBadShifts_le R (cutOffsets m n) (rowOffsets m k n)).trans
  exact Nat.mul_le_mul_left _ (by omega)

omit [NeZero m] in
private theorem zero_mem_cutOffsets (hn : 0 < n) : (0 : ZMod m) ∈ cutOffsets m n :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, Nat.cast_zero⟩)

/-- All surviving tested sites belong to their own tile's data, outside markers and register. -/
theorem mem_dataSites_of_sparse_good (hL : 3 * m ≤ L) (hk : k < m) (hn : 0 < n)
    {R : Finset (SquareLatticeVertex L L)} {t : ZMod m} (ht : t ∉ sparseExclusions m k n R)
    {v} (hv : v ∈ R) : v ∈ dataSites hk t (locate hL t v.1) (locate hL t v.2) := by
  obtain ⟨hx,hy⟩ := sparse_avoids_bands ht hv
  have noCol : (v.1.val : ZMod m) ≠ t := fun h ↦ hx (by
    rw [h, sub_self]; exact zero_mem_cutOffsets hn)
  have noRow : (v.2.val : ZMod m) ≠ t := fun h ↦ hy (by
    rw [h, sub_self]; exact Finset.mem_union_left _ (zero_mem_cutOffsets hn))
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_inter.mpr ⟨(mem_tile_iff hL ..).mpr ⟨rfl,rfl⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, noCol, noRow⟩⟩, ?_⟩
  intro hreg
  obtain ⟨_, b, hb, he, _⟩ := register_residues hk hreg
  apply hy (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b + 1,
    Finset.mem_range.mpr (by omega), by rw [he]; abel⟩))

private theorem owner_eq_of_short_gap (hL : 3 * m ≤ L) {a b : Fin L} {t : ZMod m}
    (ha : (a.val : ZMod m) - t ∉ cutOffsets m n) (hb : (b.val : ZMod m) - t ∉ cutOffsets m n)
    (hg : Nat.dist a.val b.val < n) : locate hL t a = locate hL t b := by
  wlog hab : a.val ≤ b.val generalizing a b
  · exact (this hb ha (Nat.dist_comm .. ▸ hg) (by omega)).symm
  apply locate_eq_of_avoids_interval (w := b.val - a.val + 1) hL t (x := a.val)
    (by omega) (by omega)
  intro c hc hc' he
  apply ha
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c - a.val, Finset.mem_range.mpr ?_, ?_⟩)
  · unfold Nat.dist at hg; omega
  · rw [Nat.cast_sub hc, ← he]; abel

private theorem coordinates_le_walk {a b : SquareLatticeVertex L L}
    (p : (squareLatticeGraph L L).Walk a b) :
    Nat.dist a.1.val b.1.val ≤ p.length ∧ Nat.dist a.2.val b.2.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : Nat.dist a.1.val b.1.val ≤ 1 ∧ Nat.dist a.2.val b.2.val ≤ 1 := by
      rcases hab with ⟨hy,hx | hx⟩ | ⟨hx,hy | hy⟩ <;> simp only [hx, hy, Nat.dist] <;> omega
    have hx := Nat.dist.triangle_inequality a.1.val b.1.val c.1.val
    have hy := Nat.dist.triangle_inequality a.2.val b.2.val c.2.val
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- For a surviving shift, sites assigned to different tiles are separated in the
nearest-neighbor graph of the original open square. -/
theorem separation_le_edist_of_different_tiles (hL : 3 * m ≤ L)
    {R : Finset (SquareLatticeVertex L L)} {t : ZMod m} (ht : t ∉ sparseExclusions m k n R)
    {v u} (hv : v ∈ R) (hu : u ∈ R)
    (hne : (locate hL t v.1, locate hL t v.2) ≠ (locate hL t u.1, locate hL t u.2)) :
    (n : ℕ∞) ≤ (squareLatticeGraph L L).edist v u := by
  obtain ⟨vx, vy⟩ := sparse_avoids_bands ht hv
  obtain ⟨ux, uy⟩ := sparse_avoids_bands ht hu
  apply le_iInf
  intro p
  apply ENat.natCast_le_natCast.mpr
  by_contra! h
  obtain ⟨hx, hy⟩ := coordinates_le_walk p
  exact hne (Prod.ext (owner_eq_of_short_gap hL vx ux (hx.trans_lt h))
    (owner_eq_of_short_gap hL (fun h ↦ vy (Finset.mem_union_left _ h))
      (fun h ↦ uy (Finset.mem_union_left _ h)) (hy.trans_lt h)))

/-- The index of the tile that contains `v` for the shift `t`. -/
def tileIndex (hL : 3 * m ≤ L) (t : ZMod m) (v : SquareLatticeVertex L L) :=
  (locate hL t v.1, locate hL t v.2)

/-- The part of the region `R` in the tile of `v`. -/
def pieceAt (hL : 3 * m ≤ L) (t : ZMod m) (R : Finset (SquareLatticeVertex L L))
    (v : SquareLatticeVertex L L) := R.filter (fun u ↦ tileIndex hL t u = tileIndex hL t v)

/-- The nonempty intersections of the actual tested sites with the shifted tiles. -/
def sparseTilePieces (hL : 3 * m ≤ L) (t : ZMod m) (R : Finset (SquareLatticeVertex L L)) :
    Finset (Finset (SquareLatticeVertex L L)) := R.image (pieceAt hL t R)

/-- The nonempty tile pieces partition precisely the original test. -/
theorem sparseTilePieces_partition (hL : 3 * m ≤ L) (t : ZMod m)
    (R : Finset (SquareLatticeVertex L L)) :
    let P := sparseTilePieces hL t R
    P.biUnion id = R ∧ (∀ S ∈ P, S.Nonempty) ∧
      (P : Set (Finset (SquareLatticeVertex L L))).PairwiseDisjoint id := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hS
      exact (Finset.mem_filter.mp hvS).1
    · intro hv
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hv, Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  · intro S hS
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨v, Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  · intro S hS U hU hne
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
    apply Finset.disjoint_left.mpr
    intro v hvs hvu
    have eq := (Finset.mem_filter.mp hvs).2.symm.trans (Finset.mem_filter.mp hvu).2
    exact hne (by unfold pieceAt; rw [eq])

/-- Every two distinct nonempty pieces of a surviving shift satisfy the distance
hypothesis of the disconnected-support clustering estimate. -/
theorem sparseTilePieces_separated (hL : 3 * m ≤ L) {R : Finset (SquareLatticeVertex L L)}
    {t : ZMod m} (ht : t ∉ sparseExclusions m k n R) :
    ∀ S ∈ sparseTilePieces hL t R, ∀ U ∈ sparseTilePieces hL t R, S ≠ U →
      ∀ x ∈ S, ∀ y ∈ U, (n : ℕ∞) ≤ (squareLatticeGraph L L).edist x y := by
  intro S hS U hU hne x hx y hy
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨hx, hxs⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hyu⟩ := Finset.mem_filter.mp hy
  apply separation_le_edist_of_different_tiles hL ht hx hy
  intro h
  change tileIndex hL t x = tileIndex hL t y at h
  exact hne (by unfold pieceAt; rw [hxs.symm.trans (h.trans hyu)])

/-- On every shift surviving the physical exclusion test, the target marginal is close
to the product of its own tile marginals. One pair of clustering constants works for
all finite squares, tested sets, shifts and separation scales. -/
theorem exists_good_shift_tile_product (r : ℕ) (J Δ : ℝ) (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ (L q : ℕ) (hq : 0 < q) {I : Type} [Fintype I] {T : I → Finset (SquareLatticeVertex L L)}
      (Φ : Interaction (Qudits (SquareLatticeVertex L L) q) T), (∀ i, (Φ.term i).IsHermitian) →
      (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r) →
      SquareInteractionStrengthLE Φ J → ∀ {E : ℝ}, IsGapped Φ.hamiltonian E Δ →
      ∀ (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)), ‖Ω‖ = 1 →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ (m : ℕ) [NeZero m] (hL : 3 * m ≤ L) (R : Finset (SquareLatticeVertex L L))
        (k n : ℕ) (t : ZMod m), 1 ≤ n → t ∉ sparseExclusions m k n R →
      let P := sparseTilePieces hL t R
      Matrix.traceNorm (regionState Ω (P.biUnion id) - productOfMarginals hq Ω P) ≤
        (q : ℝ) ^ (2 * R.card) * (2 * C * R.card * Real.exp (-κ * n)) := by
  obtain ⟨C, κ, hC, hκ, h⟩ := exists_open_square_separated_product r J Δ hJ hΔ
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro L q hq I _ T Φ hHerm hdiam hJ E hgap Ω hΩ hline m _ hL R k n t hn ht
  obtain ⟨hR, hne, hdis⟩ := sparseTilePieces_partition hL t R
  have he := h L q hq Φ hHerm hdiam hJ hgap Ω hΩ hline (sparseTilePieces hL t R)
    hne hdis n hn (sparseTilePieces_separated hL ht)
  dsimp only at he ⊢
  exact he.trans_eq (by rw [hR])

end TNLean.PEPS.Approximation.ShiftedTiling
