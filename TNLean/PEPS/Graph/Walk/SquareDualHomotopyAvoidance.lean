/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Graph.Cell.IntegerCellNoHoles
import TNLean.PEPS.Graph.Walk.SquareDualHomotopy

/-!
# Open-square avoiding detours and zero-crossing connectivity

This module establishes the open-square analogue of `TorusDualHomotopyAvoidance`
directly on the finite open `(W + 1) × (H + 1)` square lattice (without periodic
wraparound or torus embedding):

1. **Connected complement of a strictly interior simply connected region:** if a finite
   subset `F` of the `m × n` square lattice lies strictly away from all four outer
   sides and its closed-cell union `squareCellRealization F` is simply connected, then
   every exterior vertex connects to the outer perimeter frame via the plane complement
   `integerCellComplement_connected_of_isSimplyConnected`, so the induced complement
   graph on `Finset.univ \ F` is connected.
2. **Simple avoiding open-square dual detours:** taking a simple walk in the dual
   complement graph decodes to a simple (`Nodup`-support) open-square dual path
   `q : SquareDualPath a b` avoiding `F`, unconditionally homotopic across
   `squareInteriorVertices W H` to every original same-endpoint path `p`. Taking
   `F = squareIncidentDualPlaquettes R` yields a simple detour whose signed crossing
   counts vanish on every horizontal and vertical bond incident to `R`.
3. **Simple-path zero-crossing connectivity:** by induction on path length, removing
   the edges crossed by any simple dual path avoiding `squareIncidentDualPlaquettes R`
   preserves connectivity of the complementary primal lattice `Finset.univ \ R`: each
   newly crossed edge is bypassed around the other three uncrossed sides of the newly
   reached plaquette.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807v3, Definition 6.13
and Lemma 6.14, local source lines 2166–2214.
-/

noncomputable section
open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj
  squareLatticeGraph_adj_right squareLatticeGraph_adj_up)

namespace TNLean.PEPS

section DualWalkAvoidance

/-- Planar union of closed unit squares centered at a finite subset of the open
`m × n` square lattice. Source: planar cell geometry for SCP10, Lemma 6.14. -/
def squareCellRealization {m n : ℕ} (A : Finset (SquareLatticeVertex m n)) :
    Set (ℝ × ℝ) :=
  integerClosedCellUnion (A.image fun v => ((v.1.1 : ℤ), (v.2.1 : ℤ)))

private def squareDualStepWalk {W H : ℕ} {a b : SquarePlaquette W H} :
    SquareDualStep W H a b → (squareLatticeGraph W H).Walk a b
  | .east x hx y => .cons (squareLatticeGraph_adj_right ⟨x, by omega⟩ y hx) .nil
  | .west x hx y => .cons (squareLatticeGraph_adj_right ⟨x, by omega⟩ y hx).symm .nil
  | .north x y hy => .cons (squareLatticeGraph_adj_up x ⟨y, by omega⟩ hy) .nil
  | .south x y hy => .cons (squareLatticeGraph_adj_up x ⟨y, by omega⟩ hy).symm .nil

section WalkDecoding

variable {W H : ℕ}
local instance : Quiver (SquarePlaquette W H) := squareDualQuiver W H

/-- Record the visited interior plaquettes of an open-square dual path as a walk in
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
    simp only [Quiver.Path.comp_cons, squareDualPathGraphWalk, ih,
      SimpleGraph.Walk.append_assoc]

private theorem exists_squareDualStep {a b : SquarePlaquette W H}
    (h : (squareLatticeGraph W H).Adj a b) :
    ∃ e : SquareDualStep W H a b, squareDualStepWalk e = .cons h .nil := by
  rcases a with ⟨⟨ax, hax⟩, ⟨ay, hay⟩⟩
  rcases b with ⟨⟨bx, hbx⟩, ⟨by_, hby⟩⟩
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · cases hy
    dsimp only at hx
    subst hx
    exact ⟨.east ax hbx ⟨ay, hay⟩, rfl⟩
  · cases hy
    dsimp only at hx
    subst hx
    exact ⟨.west bx hax ⟨ay, hay⟩, rfl⟩
  · cases hx
    dsimp only at hy
    subst hy
    exact ⟨.north ⟨ax, hax⟩ ay hby, rfl⟩
  · cases hx
    dsimp only at hy
    subst hy
    exact ⟨.south ⟨ax, hax⟩ by_ hay, rfl⟩

private theorem exists_squareDualPath_of_walk {a b : SquarePlaquette W H}
    (w : (squareLatticeGraph W H).Walk a b) :
    ∃ q : SquareDualPath a b, squareDualPathGraphWalk q = w := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | cons h p ih =>
    obtain ⟨e, he⟩ := exists_squareDualStep h
    obtain ⟨q, hq⟩ := ih
    refine ⟨(Quiver.Hom.toPath e).comp q, ?_⟩
    rw [squareDualPathGraphWalk_comp, hq]
    change (squareDualStepWalk e).append p = .cons h p
    rw [he]
    rfl

private theorem cons_support_eq {a b c : SquarePlaquette W H}
    (q : SquareDualPath a b) (e : SquareDualStep W H b c) :
    (squareDualPathGraphWalk (q.cons e)).support =
      (squareDualPathGraphWalk q).support ++ [c] := by
  change ((squareDualPathGraphWalk q).append (squareDualStepWalk e)).support = _
  rw [SimpleGraph.Walk.support_append]
  have htail : (squareDualStepWalk e).support.tail = [c] := by cases e <;> rfl
  rw [htail]

end WalkDecoding

private theorem squareCompl_row_reachable {m n : ℕ} (F : Finset (SquareLatticeVertex m n))
    (y : Fin n) (hy : ∀ x : Fin m, (x, y) ∉ F) (x : ℕ) (hx : x < m) :
    ((squareLatticeGraph m n).induce ((Finset.univ \ F : Finset _) : Set _)).Reachable
      ⟨(⟨x, hx⟩, y), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy _⟩⟩
      ⟨(⟨0, by omega⟩, y), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy _⟩⟩ := by
  induction x with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hadj : ((squareLatticeGraph m n).induce ((Finset.univ \ F : Finset _) : Set _)).Adj
        ⟨(⟨k + 1, hx⟩, y), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy _⟩⟩
        ⟨(⟨k, by omega⟩, y), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy _⟩⟩ :=
      (squareLatticeGraph_adj_right ⟨k, by omega⟩ y hx).symm
    exact hadj.reachable.trans (ih (by omega))

private theorem squareCompl_col_reachable {m n : ℕ} (F : Finset (SquareLatticeVertex m n))
    (x : Fin m) (hx : ∀ y : Fin n, (x, y) ∉ F) (y : ℕ) (hy : y < n) :
    ((squareLatticeGraph m n).induce ((Finset.univ \ F : Finset _) : Set _)).Reachable
      ⟨(x, ⟨y, hy⟩), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx _⟩⟩
      ⟨(x, ⟨0, by omega⟩), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx _⟩⟩ := by
  induction y with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hadj : ((squareLatticeGraph m n).induce ((Finset.univ \ F : Finset _) : Set _)).Adj
        ⟨(x, ⟨k + 1, hy⟩), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx _⟩⟩
        ⟨(x, ⟨k, by omega⟩), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx _⟩⟩ :=
      (squareLatticeGraph_adj_up x ⟨k, by omega⟩ hy).symm
    exact hadj.reachable.trans (ih (by omega))

private theorem squareCompl_frame_reachable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (F : Finset (SquareLatticeVertex m n))
    (hInt : ∀ v ∈ F, 0 < v.1.1 ∧ v.1.1 + 1 < m ∧ 0 < v.2.1 ∧ v.2.1 + 1 < n)
    (v : {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F})
    (hfr : v.1.1.1 = 0 ∨ v.1.1.1 + 1 = m ∨ v.1.2.1 = 0 ∨ v.1.2.1 + 1 = n) :
    ((squareLatticeGraph m n).induce ((Finset.univ \ F : Finset _) : Set _)).Reachable v
      ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        obtain ⟨h1, _, _, _⟩ := hInt _ h; simp at h1⟩⟩ := by
  have hcol0 : ∀ y : Fin n, (⟨0, hm⟩, y) ∉ F := fun y h => by
    obtain ⟨h1, _, _, _⟩ := hInt _ h; simp at h1
  have hrow0 : ∀ x : Fin m, (x, ⟨0, hn⟩) ∉ F := fun x h => by
    obtain ⟨_, _, h3, _⟩ := hInt _ h; simp at h3
  rcases v with ⟨⟨⟨vx, hvx⟩, ⟨vy, hvy⟩⟩, hv⟩
  dsimp only at hfr
  rcases hfr with hx0 | hx1 | hy0 | hy1
  · subst hx0
    exact squareCompl_col_reachable F ⟨0, hm⟩ hcol0 vy hvy
  · have hcol1 : ∀ y : Fin n, (⟨vx, hvx⟩, y) ∉ F := fun y h => by
      obtain ⟨_, h2, _, _⟩ := hInt _ h; dsimp only at h2; omega
    exact (squareCompl_col_reachable F ⟨vx, hvx⟩ hcol1 vy hvy).trans
      (squareCompl_row_reachable F ⟨0, hn⟩ hrow0 vx hvx)
  · subst hy0
    exact squareCompl_row_reachable F ⟨0, hn⟩ hrow0 vx hvx
  · have hrow1 : ∀ x : Fin m, (x, ⟨vy, hvy⟩) ∉ F := fun x h => by
      obtain ⟨_, _, _, h4⟩ := hInt _ h; dsimp only at h4; omega
    exact (squareCompl_row_reachable F ⟨vy, hvy⟩ hrow1 vx hvx).trans
      (squareCompl_col_reachable F ⟨0, hm⟩ hcol0 vy hvy)

private theorem squareCompl_reach_frame_of_intWalk {m n : ℕ}
    (F : Finset (SquareLatticeVertex m n))
    {z₁ z₂ : {z : ℤ × ℤ // z ∉ F.image fun v => ((v.1.1 : ℤ), (v.2.1 : ℤ))}}
    (w : ((SimpleGraph.addCayley {(1, 0), (0, 1)}).induce
      {z : ℤ × ℤ | z ∉ F.image fun v => ((v.1.1 : ℤ), (v.2.1 : ℤ))}).Walk z₁ z₂)
    (h1 : 0 ≤ z₁.1.1 ∧ z₁.1.1 < m ∧ 0 ≤ z₁.1.2 ∧ z₁.1.2 < n)
    (h2 : ¬ (0 ≤ z₂.1.1 ∧ z₂.1.1 < m ∧ 0 ≤ z₂.1.2 ∧ z₂.1.2 < n)) :
    let v₁ : {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F} :=
      ⟨(⟨z₁.1.1.toNat, by omega⟩, ⟨z₁.1.2.toNat, by omega⟩),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => z₁.2 (Finset.mem_image.mpr
          ⟨_, hF, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩)⟩⟩
    ∃ u : {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F},
      (u.1.1.1 = 0 ∨ u.1.1.1 + 1 = m ∨ u.1.2.1 = 0 ∨ u.1.2.1 + 1 = n) ∧
      ((squareLatticeGraph m n).induce
        ((Finset.univ \ F : Finset _) : Set _)).Reachable v₁ u := by
  induction w with
  | nil => exact absurd h1 h2
  | @cons a b c hadj p ih =>
    dsimp only
    let va : {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F} :=
      ⟨(⟨a.1.1.toNat, by omega⟩, ⟨a.1.2.toNat, by omega⟩),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => a.2 (Finset.mem_image.mpr
          ⟨_, hF, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩)⟩⟩
    by_cases hfr : va.1.1.1 = 0 ∨ va.1.1.1 + 1 = m ∨ va.1.2.1 = 0 ∨ va.1.2.1 + 1 = n
    · exact ⟨va, hfr, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨_, d, hd, he⟩ := (SimpleGraph.addCayley_adj' _ a.1 b.1).mp hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      have hb : 0 ≤ b.1.1 ∧ b.1.1 < m ∧ 0 ≤ b.1.2 ∧ b.1.2 < n := by
        rcases hd with rfl | rfl <;> rcases he with he | he
        all_goals
          have hx := congrArg Prod.fst he
          have hy := congrArg Prod.snd he
          simp only [Prod.fst_add, Prod.snd_add] at hx hy
          dsimp only [va] at hfr
          omega
      obtain ⟨u, hfr_u, hreach⟩ := ih hb h2
      have hstep : ((squareLatticeGraph m n).induce ((Finset.univ \ F : Finset _) : Set _)).Adj
          va ⟨(⟨b.1.1.toNat, by omega⟩, ⟨b.1.2.toNat, by omega⟩),
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => b.2 (Finset.mem_image.mpr
              ⟨_, hF, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩)⟩⟩ := by
        rcases hd with rfl | rfl <;> rcases he with he | he
        all_goals
          have hx := congrArg Prod.fst he
          have hy := congrArg Prod.snd he
          simp only [Prod.fst_add, Prod.snd_add] at hx hy
          change ManyBody.squareLatticeHorizontalNeighbor _ _ ∨
            ManyBody.squareLatticeVerticalNeighbor _ _
          simp only [va, Function.Embedding.subtype_apply,
            ManyBody.squareLatticeHorizontalNeighbor, ManyBody.squareLatticeVerticalNeighbor,
            Fin.ext_iff]
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
        · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
      exact ⟨u, hfr_u, hstep.reachable.trans hreach⟩

/-- **Connected complement of a strictly interior simply connected region on the open
square lattice:** if `F` lies strictly away from all four outer sides of the `m × n`
grid and its closed-cell realization is simply connected, then the induced complement
graph on `Finset.univ \ F` is connected. Source: planar exterior geometry for SCP10,
Lemma 6.14, lines 2166–2214. -/
theorem squareLatticeGraph_compl_connected_of_isSimplyConnected {m n : ℕ}
    (F : Finset (SquareLatticeVertex m n))
    (hInt : ∀ v ∈ F, 0 < v.1.1 ∧ v.1.1 + 1 < m ∧ 0 < v.2.1 ∧ v.2.1 + 1 < n)
    (hSC : IsSimplyConnected (squareCellRealization F)) :
    ((squareLatticeGraph m n).induce ((Finset.univ \ F : Finset _) : Set _)).Connected := by
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hSC.nonempty
    obtain ⟨a, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨ha, _⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v, hv, _⟩ := Finset.mem_image.mp ha
    exact ⟨v, hv⟩
  obtain ⟨v₀, hv₀⟩ := hFne
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hInt v₀ hv₀
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  let A := F.image fun v => ((v.1.1 : ℤ), (v.2.1 : ℤ))
  have hconnZ := integerCellComplement_connected_of_isSimplyConnected A hSC
  let o : {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F} :=
    ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨h1, _, _, _⟩ := hInt _ h; simp at h1⟩⟩
  have hneg : ((-1 : ℤ), (0 : ℤ)) ∉ A := by
    intro h
    obtain ⟨v, _, he⟩ := Finset.mem_image.mp h
    have hx := congrArg Prod.fst he
    dsimp only at hx
    omega
  refine { nonempty := ⟨o⟩, preconnected := fun v w => ?_ }
  have reach_o (u : {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F}) :
      ((squareLatticeGraph m n).induce ((Finset.univ \ F : Finset _) : Set _)).Reachable u o := by
    have huA : ((u.1.1.1 : ℤ), (u.1.2.1 : ℤ)) ∉ A := by
      intro h
      obtain ⟨v', hv', he⟩ := Finset.mem_image.mp h
      have hvEq : v' = u.1 := Prod.ext (Fin.ext (by
        have := congrArg Prod.fst he; dsimp only at this; omega))
        (Fin.ext (by have := congrArg Prod.snd he; dsimp only at this; omega))
      exact (Finset.mem_sdiff.mp u.2).2 (hvEq ▸ hv')
    obtain ⟨walk⟩ := hconnZ.preconnected
      ⟨((u.1.1.1 : ℤ), (u.1.2.1 : ℤ)), huA⟩ ⟨(-1, 0), hneg⟩
    obtain ⟨f, hfr, hrf⟩ := squareCompl_reach_frame_of_intWalk F walk
      ⟨Int.natCast_nonneg _, Nat.cast_lt.mpr u.1.1.2,
        Int.natCast_nonneg _, Nat.cast_lt.mpr u.1.2.2⟩ (by simp)
    have h1 : (((u.1.1.1 : ℤ), (u.1.2.1 : ℤ)).1).toNat = u.1.1.1 := Int.toNat_natCast _
    have h2 : (((u.1.1.1 : ℤ), (u.1.2.1 : ℤ)).2).toNat = u.1.2.1 := Int.toNat_natCast _
    have huEq : (⟨(⟨(((u.1.1.1 : ℤ), (u.1.2.1 : ℤ)).1).toNat, by omega⟩,
        ⟨(((u.1.1.1 : ℤ), (u.1.2.1 : ℤ)).2).toNat, by omega⟩),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => huA (Finset.mem_image.mpr
          ⟨_, hF, Prod.ext (by simp) (by simp)⟩)⟩⟩ :
        {v : SquareLatticeVertex m n // v ∈ Finset.univ \ F}) = u :=
      Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
    rw [huEq] at hrf
    exact hrf.trans (squareCompl_frame_reachable hm hn F hInt f hfr)
  exact (reach_o v).trans (reach_o w).symm

/-- Interior plaquettes of the open `(W + 1) × (H + 1)` square lattice having at least
one physical corner in `R`. Source: SCP10, Definition 6.13. -/
def squareIncidentDualPlaquettes {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) : Finset (SquarePlaquette W H) :=
  Finset.univ.filter fun q =>
    (q.1.castSucc, q.2.castSucc) ∈ R ∨ (q.1.succ, q.2.castSucc) ∈ R ∨
      (q.1.castSucc, q.2.succ) ∈ R ∨ (q.1.succ, q.2.succ) ∈ R

private theorem square_corners_outside {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) {q : SquarePlaquette W H}
    (hq : q ∉ squareIncidentDualPlaquettes R) :
    (q.1.castSucc, q.2.castSucc) ∉ R ∧ (q.1.succ, q.2.castSucc) ∉ R ∧
      (q.1.castSucc, q.2.succ) ∉ R ∧ (q.1.succ, q.2.succ) ∉ R := by
  simpa only [squareIncidentDualPlaquettes, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or] using hq

private theorem square_step_crossings_zero {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) {a b : SquarePlaquette W H}
    (e : SquareDualStep W H a b)
    (ha : a ∉ squareIncidentDualPlaquettes R) (hb : b ∉ squareIncidentDualPlaquettes R) :
    (∀ f : SquareHorizBond W H,
      ((f.1.castSucc, f.2) ∈ R ∨ (f.1.succ, f.2) ∈ R) → e.crossings.1 f = 0) ∧
    (∀ f : SquareVertBond W H,
      ((f.1, f.2.castSucc) ∈ R ∨ (f.1, f.2.succ) ∈ R) → e.crossings.2 f = 0) := by
  have ca := square_corners_outside R ha
  have cb := square_corners_outside R hb
  cases e with
  | east x hx y =>
    refine ⟨fun _ _ => rfl, fun f hf => ?_⟩
    have hne : f ≠ (⟨x + 1, by omega⟩, y) := by rintro rfl; exact hf.elim ca.2.1 ca.2.2.2
    simp [SquareDualStep.crossings, squarePointMass, hne]
  | west x hx y =>
    refine ⟨fun _ _ => rfl, fun f hf => ?_⟩
    have hne : f ≠ (⟨x + 1, by omega⟩, y) := by rintro rfl; exact hf.elim cb.2.1 cb.2.2.2
    simp [SquareDualStep.crossings, squarePointMass, hne]
  | north x y hy =>
    refine ⟨fun f hf => ?_, fun _ _ => rfl⟩
    have hne : f ≠ (x, ⟨y + 1, by omega⟩) := by rintro rfl; exact hf.elim ca.2.2.1 ca.2.2.2
    simp [SquareDualStep.crossings, squarePointMass, hne]
  | south x y hy =>
    refine ⟨fun f hf => ?_, fun _ _ => rfl⟩
    have hne : f ≠ (x, ⟨y + 1, by omega⟩) := by rintro rfl; exact hf.elim cb.2.2.1 cb.2.2.2
    simp [SquareDualStep.crossings, squarePointMass, hne]

private theorem square_path_crossings_zero {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) {a b : SquarePlaquette W H}
    (q : SquareDualPath a b)
    (hq : ∀ v ∈ (squareDualPathGraphWalk q).support, v ∉ squareIncidentDualPlaquettes R) :
    (∀ f : SquareHorizBond W H, ((f.1.castSucc, f.2) ∈ R ∨ (f.1.succ, f.2) ∈ R) →
      (squareDualPathCrossings q).1 f = 0) ∧
    (∀ f : SquareVertBond W H, ((f.1, f.2.castSucc) ∈ R ∨ (f.1, f.2.succ) ∈ R) →
      (squareDualPathCrossings q).2 f = 0) := by
  induction q with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | @cons b c q e ih =>
    have hsup := cons_support_eq q e
    have hqp : ∀ v ∈ (squareDualPathGraphWalk q).support,
        v ∉ squareIncidentDualPlaquettes R :=
      fun v hv => hq v (by rw [hsup]; exact List.mem_append_left _ hv)
    have hb := hqp b (squareDualPathGraphWalk q).end_mem_support
    have hc := hq c (by rw [hsup]; exact List.mem_append_right _ (by simp))
    obtain ⟨ihh, ihv⟩ := ih hqp
    obtain ⟨eh, ev⟩ := square_step_crossings_zero R e hb hc
    exact ⟨fun f hf => by
        change (squareDualPathCrossings q).1 f + e.crossings.1 f = 0
        rw [ihh f hf, eh f hf, zero_add],
      fun f hf => by
        change (squareDualPathCrossings q).2 f + e.crossings.2 f = 0
        rw [ihv f hf, ev f hf, zero_add]⟩

/-- **Graph-reachability open-square avoiding detour:** whenever two plaquettes outside
`F` lie in the same component of the induced complement of `F`, there exists a simple
(`Nodup`-support) open-square dual path avoiding `F`. Source: SCP10, Lemma 6.14. -/
theorem exists_squareDualPath_avoiding_of_reachable {W H : ℕ}
    (F : Finset (SquarePlaquette W H)) {a b : SquarePlaquette W H}
    (ha : a ∉ F) (hb : b ∉ F)
    (hreach : ((squareLatticeGraph W H).induce ((Finset.univ \ F : Finset _) : Set _)).Reachable
      ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
      ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩) :
    ∃ q : SquareDualPath a b,
      (squareDualPathGraphWalk q).support.Nodup ∧
      ∀ v ∈ (squareDualPathGraphWalk q).support, v ∉ F := by
  obtain ⟨w, hw⟩ := hreach.exists_isPath
  let w' : (squareLatticeGraph W H).Walk a b := w.map ⟨Subtype.val, fun {_ _} h => h⟩
  obtain ⟨q, hq⟩ := exists_squareDualPath_of_walk w'
  refine ⟨q, ?_, ?_⟩
  · rw [hq, SimpleGraph.Walk.support_map]
    exact hw.support_nodup.map Subtype.val_injective
  · intro v hv
    rw [hq, SimpleGraph.Walk.support_map] at hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact (Finset.mem_sdiff.mp u.2).2

/-- **Geometric avoiding-detour existence on the open square lattice:** if a forbidden
plaquette set `F` is strictly interior in `SquarePlaquette W H` with simply connected
closed-cell realization, then every open-square dual path with endpoints outside `F` is
homotopic across strictly interior vertices to a simple dual detour avoiding `F`.
Open-square analogue of `exists_torusDualPath_avoiding_of_isSimplyConnected`.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2166–2214. -/
theorem exists_squareDualPath_avoiding_of_isSimplyConnected {W H : ℕ}
    (F : Finset (SquarePlaquette W H))
    (hInt : ∀ q ∈ F, 0 < q.1.1 ∧ q.1.1 + 1 < W ∧ 0 < q.2.1 ∧ q.2.1 + 1 < H)
    (hSC : IsSimplyConnected (squareCellRealization F))
    {a b : SquarePlaquette W H} (p : SquareDualPath a b) (ha : a ∉ F) (hb : b ∉ F) :
    ∃ q : SquareDualPath a b,
      SquareDualHomotopy (squareInteriorVertices W H) p q ∧
      (squareDualPathGraphWalk q).support.Nodup ∧
      ∀ v ∈ (squareDualPathGraphWalk q).support, v ∉ F := by
  have hconn := squareLatticeGraph_compl_connected_of_isSimplyConnected F hInt hSC
  obtain ⟨q, hnodup, havoid⟩ := exists_squareDualPath_avoiding_of_reachable F ha hb
    (hconn.preconnected _ _)
  exact ⟨q, squareDualPath_homotopy p q, hnodup, havoid⟩

/-- **Incident-bond avoiding detour on the open square lattice:** when the four-corner
dual collar `squareIncidentDualPlaquettes R` is strictly interior and simply connected
and excludes both endpoints of `p`, there exists a simple homotopic detour `q` whose
signed crossing counts vanish on every bond incident to `R`. Source: SCP10, Lemma 6.14. -/
theorem exists_squareDualPath_zero_crossings_on_incident {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1)))
    (hBint : ∀ q ∈ squareIncidentDualPlaquettes R,
      0 < q.1.1 ∧ q.1.1 + 1 < W ∧ 0 < q.2.1 ∧ q.2.1 + 1 < H)
    (hBSC : IsSimplyConnected (squareCellRealization (squareIncidentDualPlaquettes R)))
    {a b : SquarePlaquette W H} (p : SquareDualPath a b)
    (ha : a ∉ squareIncidentDualPlaquettes R) (hb : b ∉ squareIncidentDualPlaquettes R) :
    ∃ q : SquareDualPath a b,
      SquareDualHomotopy (squareInteriorVertices W H) p q ∧
      (squareDualPathGraphWalk q).support.Nodup ∧
      (∀ v ∈ (squareDualPathGraphWalk q).support, v ∉ squareIncidentDualPlaquettes R) ∧
      (∀ f : SquareHorizBond W H, ((f.1.castSucc, f.2) ∈ R ∨ (f.1.succ, f.2) ∈ R) →
        (squareDualPathCrossings q).1 f = 0) ∧
      (∀ f : SquareVertBond W H, ((f.1, f.2.castSucc) ∈ R ∨ (f.1, f.2.succ) ∈ R) →
        (squareDualPathCrossings q).2 f = 0) := by
  obtain ⟨q, hhom, hnodup, havoid⟩ :=
    exists_squareDualPath_avoiding_of_isSimplyConnected (squareIncidentDualPlaquettes R)
      hBint hBSC p ha hb
  obtain ⟨hh, hv⟩ := square_path_crossings_zero R q havoid
  exact ⟨q, hhom, hnodup, havoid, hh, hv⟩

/-- Strict interiority of the four-corner dual collar `squareIncidentDualPlaquettes R`
automatically implies every vertex of `R` lies in `squareInteriorVertices W H`. -/
theorem squareInterior_of_incident_interior {W H : ℕ}
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1)))
    (hW : 0 < W) (hH : 0 < H)
    (hBint : ∀ q ∈ squareIncidentDualPlaquettes R,
      0 < q.1.1 ∧ q.1.1 + 1 < W ∧ 0 < q.2.1 ∧ q.2.1 + 1 < H) :
    ∀ v ∈ R, v ∈ squareInteriorVertices W H := by
  intro ⟨⟨vx, hvx⟩, ⟨vy, hvy⟩⟩ hvR
  let qx : Fin W := if h : vx < W then ⟨vx, h⟩ else ⟨W - 1, by omega⟩
  let qy : Fin H := if h : vy < H then ⟨vy, h⟩ else ⟨H - 1, by omega⟩
  have hmem : (qx, qy) ∈ squareIncidentDualPlaquettes R := by
    simp only [squareIncidentDualPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : vx < W <;> by_cases h2 : vy < H
    · left; convert hvR using 1; ext <;> simp [qx, qy, h1, h2]
    · right; right; left; convert hvR using 1; ext <;> simp [qx, qy, h1, h2]; omega
    · right; left; convert hvR using 1; ext <;> simp [qx, qy, h1, h2]; omega
    · right; right; right; convert hvR using 1; ext <;> simp [qx, qy, h1, h2] <;> omega
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hBint (qx, qy) hmem
  dsimp only at hq1 hq2 hq3 hq4
  have h1 : vx < W := by
    by_contra h
    have : qx.1 = W - 1 := by simp [qx, h]
    omega
  have h2 : vy < H := by
    by_contra h
    have : qy.1 = H - 1 := by simp [qy, h]
    omega
  have hqx : qx.1 = vx := by dsimp [qx]; rw [dite_eq_left h1]
  have hqy : qy.1 = vy := by dsimp [qy]; rw [dite_eq_left h2]
  rw [hqx] at hq1
  rw [hqy] at hq3
  exact ⟨hq1, h1, hq3, h2⟩

end DualWalkAvoidance

section ZeroCrossingConnectivity

variable {W H : ℕ}
local instance : Quiver (SquarePlaquette W H) := squareDualQuiver W H

/-- The finite physical graph on `SquareLatticeVertex (W + 1) (H + 1)` retaining
precisely those internal bonds with zero signed crossing count under `p`.
Independent of any flux group or insertion element. -/
def squareDualZeroCrossingGraph {a b : SquarePlaquette W H}
    (p : SquareDualPath a b) : SimpleGraph (SquareLatticeVertex (W + 1) (H + 1)) where
  Adj v w :=
    (squareLatticeGraph (W + 1) (H + 1)).Adj v w ∧
      (∀ (x : Fin W) (y : Fin (H + 1)),
        ((v = (x.castSucc, y) ∧ w = (x.succ, y)) ∨
          (w = (x.castSucc, y) ∧ v = (x.succ, y))) →
          (squareDualPathCrossings p).1 (x, y) = 0) ∧
      (∀ (x : Fin (W + 1)) (y : Fin H),
        ((v = (x, y.castSucc) ∧ w = (x, y.succ)) ∨
          (w = (x, y.castSucc) ∧ v = (x, y.succ))) →
          (squareDualPathCrossings p).2 (x, y) = 0)
  symm := ⟨by
    intro v w ⟨h1, h2, h3⟩
    exact ⟨h1.symm, fun x y h => h2 x y h.symm, fun x y h => h3 x y h.symm⟩⟩
  loopless := ⟨fun _ h => (SimpleGraph.ne_of_adj _ h.1) rfl⟩

private theorem squareDualZeroCrossingGraph_adj_horiz
    {a b : SquarePlaquette W H} (p : SquareDualPath a b) (x : Fin W) (y : Fin (H + 1))
    (hz : (squareDualPathCrossings p).1 (x, y) = 0) :
    (squareDualZeroCrossingGraph p).Adj (x.castSucc, y) (x.succ, y) := by
  refine ⟨squareLatticeGraph_adj_right x.castSucc y (by simp), ?_, ?_⟩
  · intro x' y' h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x' = x := Fin.ext (by
        have := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.1.1) h1
        simpa using this.symm)
      have hy : y' = y := (congrArg Prod.snd h1).symm
      subst hx hy; exact hz
    · exfalso
      have h1x := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.1.1) h1
      have h2x := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.1.1) h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1x h2x
      omega
  · intro x' y' h
    exfalso
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · have h1x := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.1.1) h1
      have h2x := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.1.1) h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1x h2x
      omega

private theorem squareDualZeroCrossingGraph_adj_vert
    {a b : SquarePlaquette W H} (p : SquareDualPath a b) (x : Fin (W + 1)) (y : Fin H)
    (hz : (squareDualPathCrossings p).2 (x, y) = 0) :
    (squareDualZeroCrossingGraph p).Adj (x, y.castSucc) (x, y.succ) := by
  refine ⟨squareLatticeGraph_adj_up x y.castSucc (by simp), ?_, ?_⟩
  · intro x' y' h
    exfalso
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · have h1y := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.2.1) h1
      have h2y := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.2.1) h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1y h2y
      omega
  · intro x' y' h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x' = x := (congrArg Prod.fst h1).symm
      have hy : y' = y := Fin.ext (by
        have := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.2.1) h1
        simpa using this.symm)
      subst hx hy; exact hz
    · exfalso
      have h1y := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.2.1) h1
      have h2y := congrArg (fun p : SquareLatticeVertex (W + 1) (H + 1) => p.2.1) h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1y h2y
      omega

private theorem step_crossings_zero_around_unvisited
    {a b : SquarePlaquette W H} (e : SquareDualStep W H a b) (c : SquarePlaquette W H)
    (ha : a ≠ c) (hb : b ≠ c) :
    e.crossings.1 (c.1, c.2.castSucc) = 0 ∧
    e.crossings.1 (c.1, c.2.succ) = 0 ∧
    e.crossings.2 (c.1.castSucc, c.2) = 0 ∧
    e.crossings.2 (c.1.succ, c.2) = 0 := by
  rcases c with ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩⟩
  cases e with
  | east x hx y =>
    have h1 : ((⟨cx, hcx⟩ : Fin W).castSucc, ⟨cy, hcy⟩) ≠ (⟨x + 1, by omega⟩, y) := by
      intro h; apply hb; ext
      · exact (congrArg (fun p : SquareVertBond W H => p.1.1) h).symm
      · exact (congrArg (fun p : SquareVertBond W H => p.2.1) h).symm
    have h2 : ((⟨cx, hcx⟩ : Fin W).succ, ⟨cy, hcy⟩) ≠ (⟨x + 1, by omega⟩, y) := by
      intro h; apply ha; ext
      · have := congrArg (fun p : SquareVertBond W H => p.1.1) h
        simp only [Fin.val_succ] at this; dsimp only; omega
      · exact (congrArg (fun p : SquareVertBond W H => p.2.1) h).symm
    exact ⟨rfl, rfl, by rw [SquareDualStep.crossings]; exact ite_eq_right h1,
      by rw [SquareDualStep.crossings]; exact ite_eq_right h2⟩
  | west x hx y =>
    have h1 : ((⟨cx, hcx⟩ : Fin W).castSucc, ⟨cy, hcy⟩) ≠ (⟨x + 1, by omega⟩, y) := by
      intro h; apply ha; ext
      · exact (congrArg (fun p : SquareVertBond W H => p.1.1) h).symm
      · exact (congrArg (fun p : SquareVertBond W H => p.2.1) h).symm
    have h2 : ((⟨cx, hcx⟩ : Fin W).succ, ⟨cy, hcy⟩) ≠ (⟨x + 1, by omega⟩, y) := by
      intro h; apply hb; ext
      · have := congrArg (fun p : SquareVertBond W H => p.1.1) h
        simp only [Fin.val_succ] at this; dsimp only; omega
      · exact (congrArg (fun p : SquareVertBond W H => p.2.1) h).symm
    exact ⟨rfl, rfl,
      by rw [SquareDualStep.crossings]; change -squarePointMass _ _ = 0
         rw [squarePointMass, ite_eq_right h1, neg_zero],
      by rw [SquareDualStep.crossings]; change -squarePointMass _ _ = 0
         rw [squarePointMass, ite_eq_right h2, neg_zero]⟩
  | north x y hy =>
    have h1 : (⟨cx, hcx⟩, (⟨cy, hcy⟩ : Fin H).castSucc) ≠ (x, ⟨y + 1, by omega⟩) := by
      intro h; apply hb; ext
      · exact (congrArg (fun p : SquareHorizBond W H => p.1.1) h).symm
      · exact (congrArg (fun p : SquareHorizBond W H => p.2.1) h).symm
    have h2 : (⟨cx, hcx⟩, (⟨cy, hcy⟩ : Fin H).succ) ≠ (x, ⟨y + 1, by omega⟩) := by
      intro h; apply ha; ext
      · exact (congrArg (fun p : SquareHorizBond W H => p.1.1) h).symm
      · have := congrArg (fun p : SquareHorizBond W H => p.2.1) h
        simp only [Fin.val_succ] at this; dsimp only; omega
    exact ⟨by rw [SquareDualStep.crossings]; exact ite_eq_right h1,
      by rw [SquareDualStep.crossings]; exact ite_eq_right h2, rfl, rfl⟩
  | south x y hy =>
    have h1 : (⟨cx, hcx⟩, (⟨cy, hcy⟩ : Fin H).castSucc) ≠ (x, ⟨y + 1, by omega⟩) := by
      intro h; apply ha; ext
      · exact (congrArg (fun p : SquareHorizBond W H => p.1.1) h).symm
      · exact (congrArg (fun p : SquareHorizBond W H => p.2.1) h).symm
    have h2 : (⟨cx, hcx⟩, (⟨cy, hcy⟩ : Fin H).succ) ≠ (x, ⟨y + 1, by omega⟩) := by
      intro h; apply hb; ext
      · exact (congrArg (fun p : SquareHorizBond W H => p.1.1) h).symm
      · have := congrArg (fun p : SquareHorizBond W H => p.2.1) h
        simp only [Fin.val_succ] at this; dsimp only; omega
    exact ⟨by rw [SquareDualStep.crossings]; change -squarePointMass _ _ = 0
              rw [squarePointMass, ite_eq_right h1, neg_zero],
      by rw [SquareDualStep.crossings]; change -squarePointMass _ _ = 0
         rw [squarePointMass, ite_eq_right h2, neg_zero],
      rfl, rfl⟩

private theorem path_crossings_zero_around_unvisited
    {a b : SquarePlaquette W H} (q : SquareDualPath a b) (c : SquarePlaquette W H)
    (hc : c ∉ (squareDualPathGraphWalk q).support) :
    (squareDualPathCrossings q).1 (c.1, c.2.castSucc) = 0 ∧
    (squareDualPathCrossings q).1 (c.1, c.2.succ) = 0 ∧
    (squareDualPathCrossings q).2 (c.1.castSucc, c.2) = 0 ∧
    (squareDualPathCrossings q).2 (c.1.succ, c.2) = 0 := by
  induction q with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | @cons b d q e ih =>
    have hsup := cons_support_eq q e
    have hcq : c ∉ (squareDualPathGraphWalk q).support :=
      fun h => hc (by rw [hsup]; exact List.mem_append_left _ h)
    have hbc : b ≠ c := fun h => hcq (h ▸ (squareDualPathGraphWalk q).end_mem_support)
    have hdc : d ≠ c := fun h => hc (by rw [hsup]; exact List.mem_append_right _ (by simp [h]))
    obtain ⟨q1, q2, q3, q4⟩ := ih hcq
    obtain ⟨e1, e2, e3, e4⟩ := step_crossings_zero_around_unvisited e c hbc hdc
    exact ⟨by change (squareDualPathCrossings q).1 _ + e.crossings.1 _ = 0; rw [q1, e1, zero_add],
      by change (squareDualPathCrossings q).1 _ + e.crossings.1 _ = 0; rw [q2, e2, zero_add],
      by change (squareDualPathCrossings q).2 _ + e.crossings.2 _ = 0; rw [q3, e3, zero_add],
      by change (squareDualPathCrossings q).2 _ + e.crossings.2 _ = 0; rw [q4, e4, zero_add]⟩

private theorem step_detour_reachable
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1))) {a b c : SquarePlaquette W H}
    (q : SquareDualPath a b) (e : SquareDualStep W H b c)
    (hcavoid : c ∉ squareIncidentDualPlaquettes R)
    (hcz : (squareDualPathCrossings q).1 (c.1, c.2.castSucc) = 0 ∧
      (squareDualPathCrossings q).1 (c.1, c.2.succ) = 0 ∧
      (squareDualPathCrossings q).2 (c.1.castSucc, c.2) = 0 ∧
      (squareDualPathCrossings q).2 (c.1.succ, c.2) = 0)
    {u v : {u : SquareLatticeVertex (W + 1) (H + 1) // u ∈ Finset.univ \ R}}
    (huv : ((squareDualZeroCrossingGraph q).induce
      ((Finset.univ \ R : Finset _) : Set _)).Adj u v) :
    ((squareDualZeroCrossingGraph (q.cons e)).induce
      ((Finset.univ \ R : Finset _) : Set _)).Reachable u v := by
  let G' := (squareDualZeroCrossingGraph (q.cons e)).induce
    ((Finset.univ \ R : Finset _) : Set _)
  by_cases hstill : G'.Adj u v
  · exact hstill.reachable
  · have hcc := square_corners_outside R hcavoid
    let mkV (w : SquareLatticeVertex (W + 1) (H + 1)) (hw : w ∉ R) :
        {u : SquareLatticeVertex (W + 1) (H + 1) // u ∈ Finset.univ \ R} :=
      ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩
    cases e with
    | east x hx y =>
      let c0 : SquarePlaquette W H := (⟨x + 1, hx⟩, y)
      let c00 := mkV (c0.1.castSucc, c0.2.castSucc) hcc.1
      let c10 := mkV (c0.1.succ, c0.2.castSucc) hcc.2.1
      let c01 := mkV (c0.1.castSucc, c0.2.succ) hcc.2.2.1
      let c11 := mkV (c0.1.succ, c0.2.succ) hcc.2.2.2
      have hbot : (squareDualPathCrossings (q.cons (.east x hx y))).1
          (c0.1, c0.2.castSucc) = 0 := by
        change (squareDualPathCrossings q).1 _ + _ = 0; rw [hcz.1]; rfl
      have htop : (squareDualPathCrossings (q.cons (.east x hx y))).1 (c0.1, c0.2.succ) = 0 := by
        change (squareDualPathCrossings q).1 _ + _ = 0; rw [hcz.2.1]; rfl
      have hrgt : (squareDualPathCrossings (q.cons (.east x hx y))).2 (c0.1.succ, c0.2) = 0 := by
        change (squareDualPathCrossings q).2 _ + _ = 0
        rw [hcz.2.2.2, zero_add]
        simp [SquareDualStep.crossings, squarePointMass, c0, Fin.ext_iff]
      have hdet : G'.Reachable c00 c01 :=
        (show G'.Adj c00 c10 from squareDualZeroCrossingGraph_adj_horiz _ _ _ hbot).reachable.trans
          ((show G'.Adj c10 c11 from
              squareDualZeroCrossingGraph_adj_vert _ _ _ hrgt).reachable.trans
            (show G'.Adj c11 c01 from
              (squareDualZeroCrossingGraph_adj_horiz _ _ _ htop).symm).reachable)
      have hmiss : (u = c00 ∧ v = c01) ∨ (v = c00 ∧ u = c01) := by
        by_contra hne
        apply hstill
        refine ⟨huv.1, fun x' y' h => by
            change (squareDualPathCrossings q).1 _ + _ = 0; rw [huv.2.1 x' y' h]; rfl,
          fun x' y' h => ?_⟩
        change (squareDualPathCrossings q).2 _ + _ = 0
        rw [huv.2.2 x' y' h, zero_add]
        have hne' : (x', y') ≠ (⟨x + 1, by omega⟩, y) := by
          rintro ⟨rfl, rfl⟩
          exact hne (h.imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
            (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
        rw [SquareDualStep.crossings]; exact ite_eq_right hne'
      rcases hmiss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdet
      · exact hdet.symm
    | west x hx y =>
      let c0 : SquarePlaquette W H := (⟨x, by omega⟩, y)
      let c00 := mkV (c0.1.castSucc, c0.2.castSucc) hcc.1
      let c10 := mkV (c0.1.succ, c0.2.castSucc) hcc.2.1
      let c01 := mkV (c0.1.castSucc, c0.2.succ) hcc.2.2.1
      let c11 := mkV (c0.1.succ, c0.2.succ) hcc.2.2.2
      have hbot : (squareDualPathCrossings (q.cons (.west x hx y))).1
          (c0.1, c0.2.castSucc) = 0 := by
        change (squareDualPathCrossings q).1 _ + _ = 0; rw [hcz.1]; rfl
      have htop : (squareDualPathCrossings (q.cons (.west x hx y))).1 (c0.1, c0.2.succ) = 0 := by
        change (squareDualPathCrossings q).1 _ + _ = 0; rw [hcz.2.1]; rfl
      have hlft : (squareDualPathCrossings (q.cons (.west x hx y))).2
          (c0.1.castSucc, c0.2) = 0 := by
        change (squareDualPathCrossings q).2 _ + _ = 0
        rw [hcz.2.2.1, zero_add]
        simp [SquareDualStep.crossings, squarePointMass, c0, Fin.ext_iff]
      have hdet : G'.Reachable c10 c11 :=
        (show G'.Adj c10 c00 from
          (squareDualZeroCrossingGraph_adj_horiz _ _ _ hbot).symm).reachable.trans
          ((show G'.Adj c00 c01 from
              squareDualZeroCrossingGraph_adj_vert _ _ _ hlft).reachable.trans
            (show G'.Adj c01 c11 from squareDualZeroCrossingGraph_adj_horiz _ _ _ htop).reachable)
      have hmiss : (u = c10 ∧ v = c11) ∨ (v = c10 ∧ u = c11) := by
        by_contra hne
        apply hstill
        refine ⟨huv.1, fun x' y' h => by
            change (squareDualPathCrossings q).1 _ + _ = 0; rw [huv.2.1 x' y' h]; rfl,
          fun x' y' h => ?_⟩
        change (squareDualPathCrossings q).2 _ + _ = 0
        rw [huv.2.2 x' y' h, zero_add]
        have hne' : (x', y') ≠ (⟨x + 1, by omega⟩, y) := by
          rintro ⟨rfl, rfl⟩
          exact hne (h.imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
            (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
        rw [SquareDualStep.crossings]; change -squarePointMass _ _ = 0
        rw [squarePointMass, ite_eq_right hne', neg_zero]
      rcases hmiss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdet
      · exact hdet.symm
    | north x y hy =>
      let c0 : SquarePlaquette W H := (x, ⟨y + 1, hy⟩)
      let c00 := mkV (c0.1.castSucc, c0.2.castSucc) hcc.1
      let c10 := mkV (c0.1.succ, c0.2.castSucc) hcc.2.1
      let c01 := mkV (c0.1.castSucc, c0.2.succ) hcc.2.2.1
      let c11 := mkV (c0.1.succ, c0.2.succ) hcc.2.2.2
      have htop : (squareDualPathCrossings (q.cons (.north x y hy))).1 (c0.1, c0.2.succ) = 0 := by
        change (squareDualPathCrossings q).1 _ + _ = 0
        rw [hcz.2.1, zero_add]
        simp [SquareDualStep.crossings, squarePointMass, c0, Fin.ext_iff]
      have hlft : (squareDualPathCrossings (q.cons (.north x y hy))).2
          (c0.1.castSucc, c0.2) = 0 := by
        change (squareDualPathCrossings q).2 _ + _ = 0; rw [hcz.2.2.1]; rfl
      have hrgt : (squareDualPathCrossings (q.cons (.north x y hy))).2 (c0.1.succ, c0.2) = 0 := by
        change (squareDualPathCrossings q).2 _ + _ = 0; rw [hcz.2.2.2]; rfl
      have hdet : G'.Reachable c00 c10 :=
        (show G'.Adj c00 c01 from squareDualZeroCrossingGraph_adj_vert _ _ _ hlft).reachable.trans
          ((show G'.Adj c01 c11 from
              squareDualZeroCrossingGraph_adj_horiz _ _ _ htop).reachable.trans
            (show G'.Adj c11 c10 from
              (squareDualZeroCrossingGraph_adj_vert _ _ _ hrgt).symm).reachable)
      have hmiss : (u = c00 ∧ v = c10) ∨ (v = c00 ∧ u = c10) := by
        by_contra hne
        apply hstill
        refine ⟨huv.1, fun x' y' h => ?_, fun x' y' h => by
            change (squareDualPathCrossings q).2 _ + _ = 0; rw [huv.2.2 x' y' h]; rfl⟩
        change (squareDualPathCrossings q).1 _ + _ = 0
        rw [huv.2.1 x' y' h, zero_add]
        have hne' : (x', y') ≠ (x, ⟨y + 1, by omega⟩) := by
          rintro ⟨rfl, rfl⟩
          exact hne (h.imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
            (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
        rw [SquareDualStep.crossings]; exact ite_eq_right hne'
      rcases hmiss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdet
      · exact hdet.symm
    | south x y hy =>
      let c0 : SquarePlaquette W H := (x, ⟨y, by omega⟩)
      let c00 := mkV (c0.1.castSucc, c0.2.castSucc) hcc.1
      let c10 := mkV (c0.1.succ, c0.2.castSucc) hcc.2.1
      let c01 := mkV (c0.1.castSucc, c0.2.succ) hcc.2.2.1
      let c11 := mkV (c0.1.succ, c0.2.succ) hcc.2.2.2
      have hbot : (squareDualPathCrossings (q.cons (.south x y hy))).1
          (c0.1, c0.2.castSucc) = 0 := by
        change (squareDualPathCrossings q).1 _ + _ = 0
        rw [hcz.1, zero_add]
        simp [SquareDualStep.crossings, squarePointMass, c0, Fin.ext_iff]
      have hlft : (squareDualPathCrossings (q.cons (.south x y hy))).2
          (c0.1.castSucc, c0.2) = 0 := by
        change (squareDualPathCrossings q).2 _ + _ = 0; rw [hcz.2.2.1]; rfl
      have hrgt : (squareDualPathCrossings (q.cons (.south x y hy))).2 (c0.1.succ, c0.2) = 0 := by
        change (squareDualPathCrossings q).2 _ + _ = 0; rw [hcz.2.2.2]; rfl
      have hdet : G'.Reachable c01 c11 :=
        (show G'.Adj c01 c00 from
          (squareDualZeroCrossingGraph_adj_vert _ _ _ hlft).symm).reachable.trans
          ((show G'.Adj c00 c10 from
              squareDualZeroCrossingGraph_adj_horiz _ _ _ hbot).reachable.trans
            (show G'.Adj c10 c11 from squareDualZeroCrossingGraph_adj_vert _ _ _ hrgt).reachable)
      have hmiss : (u = c01 ∧ v = c11) ∨ (v = c01 ∧ u = c11) := by
        by_contra hne
        apply hstill
        refine ⟨huv.1, fun x' y' h => ?_, fun x' y' h => by
            change (squareDualPathCrossings q).2 _ + _ = 0; rw [huv.2.2 x' y' h]; rfl⟩
        change (squareDualPathCrossings q).1 _ + _ = 0
        rw [huv.2.1 x' y' h, zero_add]
        have hne' : (x', y') ≠ (x, ⟨y + 1, by omega⟩) := by
          rintro ⟨rfl, rfl⟩
          exact hne (h.imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
            (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
        rw [SquareDualStep.crossings]; change -squarePointMass _ _ = 0
        rw [squarePointMass, ite_eq_right hne', neg_zero]
      rcases hmiss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdet
      · exact hdet.symm

/-- **Simple avoiding dual paths preserve complement zero-crossing connectivity:**
if the complement of `R` is connected in `squareLatticeGraph (W + 1) (H + 1)` and `q`
is a simple (`Nodup`-support) open-square dual path avoiding
`squareIncidentDualPlaquettes R`, then the induced zero-crossing subgraph on
`Finset.univ \ R` remains connected. Source: SCP10, Lemma 6.14. -/
theorem squareDualZeroCrossingGraph_compl_connected_of_simple_avoiding
    (R : Finset (SquareLatticeVertex (W + 1) (H + 1)))
    (hS : ((squareLatticeGraph (W + 1) (H + 1)).induce
      ((Finset.univ \ R : Finset _) : Set _)).Connected)
    {a b : SquarePlaquette W H} (q : SquareDualPath a b)
    (hnodup : (squareDualPathGraphWalk q).support.Nodup)
    (havoid : ∀ v ∈ (squareDualPathGraphWalk q).support, v ∉ squareIncidentDualPlaquettes R) :
    ((squareDualZeroCrossingGraph q).induce
      ((Finset.univ \ R : Finset _) : Set _)).Connected := by
  induction q with
  | nil =>
    have hEq : squareDualZeroCrossingGraph (Quiver.Path.nil : SquareDualPath a a) =
        squareLatticeGraph (W + 1) (H + 1) := by
      ext v w
      simp [squareDualZeroCrossingGraph]
    simpa only [hEq] using hS
  | @cons b c q e ih =>
    have hsup := cons_support_eq q e
    rw [hsup, List.nodup_append] at hnodup
    have hcnot : c ∉ (squareDualPathGraphWalk q).support :=
      fun h => hnodup.2.2 c h c (by simp) rfl
    have hqavoid : ∀ v ∈ (squareDualPathGraphWalk q).support,
        v ∉ squareIncidentDualPlaquettes R :=
      fun v hv => havoid v (by rw [hsup]; exact List.mem_append_left _ hv)
    have hcavoid : c ∉ squareIncidentDualPlaquettes R :=
      havoid c (by rw [hsup]; exact List.mem_append_right _ (by simp))
    have hprev := ih hnodup.1 hqavoid
    have hcz := path_crossings_zero_around_unvisited q c hcnot
    refine { nonempty := hprev.nonempty, preconnected := fun u v => ?_ }
    obtain ⟨w⟩ := hprev.preconnected u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ihw => exact (step_detour_reachable R q e hcavoid hcz h).trans ihw

end ZeroCrossingConnectivity

end TNLean.PEPS
