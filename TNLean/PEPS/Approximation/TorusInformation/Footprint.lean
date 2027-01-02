/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Box
import QICLean.ManyBody.Sites.Lattice.Chain

/-!
# The range of a torus interaction after opening the cycles

Opening doubles the range in each coordinate. Joining by two
straight paths therefore costs at most four times the original
sup diameter. This is a bound on the actual graph distance in the
finite domain.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ} [NeZero n]

open SimpleGraph

omit [NeZero n] in
private theorem grid_distance (x y : SquareLatticeVertex n n) :
    (squareLatticeGraph n n).edist x y ≤
      ↑(Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val) := by
  let row : pathGraph n →g squareLatticeGraph n n :=
    ⟨fun i ↦ (i, x.2), fun h ↦ Or.inl ⟨rfl, pathGraph_adj.mp h⟩⟩
  let col : pathGraph n →g squareLatticeGraph n n :=
    ⟨fun j ↦ (y.1, j), fun h ↦ Or.inr ⟨rfl, pathGraph_adj.mp h⟩⟩
  rw [Nat.cast_add, ← pathGraph_edist, ← pathGraph_edist]
  exact SimpleGraph.edist_triangle.trans (add_le_add (row.edist_le x.1 y.1) (col.edist_le x.2 y.2))

/-- Relabel directly into the integer domain of the plane interaction. -/
noncomputable def Box.plane (V : Box n n) :
    TorusVertex n n ≃ ↥(rectangularDomain n n) :=
  V.order.trans (rectangleSiteEquiv n n)

theorem Box.range (V : Box n n) (x y : TorusVertex n n) :
    (planeDomainGraph (rectangularDomain n n)).edist (V.plane x) (V.plane y) ≤
      ↑(4 * boxGap x y) := by
  refine ((rectangleGraphIso n n).edist_eq (V.order x) (V.order y)).le.trans
    ((grid_distance _ _).trans (Nat.cast_le.mpr ?_))
  have hx : Nat.dist (V.order x).1.val (V.order y).1.val ≤ 2 * arcGap x.1 y.1 :=
    axis_dist _ _ _
  have hy : Nat.dist (V.order x).2.val (V.order y).2.val ≤ 2 * arcGap x.2 y.2 :=
    axis_dist _ _ _
  unfold boxGap
  omega

/-- A bounded nonempty torus support remains admissible on the open square. -/
theorem Box.admissible (V : Box n n) {S : Finset (TorusVertex n n)} {R : ℕ}
    (hne : S.Nonempty) (hd : ∀ x ∈ S, ∀ y ∈ S, boxGap x y ≤ R) :
    IsAdmissibleSupport (rectangularDomain n n) (4 * R) (S.map V.plane.toEmbedding) := by
  refine ⟨Finset.map_nonempty.mpr hne, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact (exists_walk_length_le_iff_edist_le ..).mpr
    ((V.range a b).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (hd a ha b hb))))

end TNLean.PEPS.TorusInformation
