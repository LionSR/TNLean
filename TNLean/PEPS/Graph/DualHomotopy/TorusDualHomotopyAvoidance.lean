/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.DualHomotopy.TorusDualWinding
public import TNLean.PEPS.Graph.Cell.TorusRegionRealization
public import TNLean.PEPS.Graph.Walk.TorusWalkWinding
public import Mathlib.Topology.Instances.AddCircle.Defs
import TNLean.PEPS.Graph.DualHomotopy.TorusDualRectangle
import TNLean.PEPS.Graph.Cell.TorusComplementPathReplacement
import TNLean.PEPS.Graph.Cell.IntegerCellBoundaryContour
import TNLean.PEPS.Graph.Cell.TorusRegionExteriorCollar

/-!
# Full-support dual homotopy classification and simply connected avoidance

Two finite labelled torus dual paths with the same endpoints are related by
generated square and backtrack moves on the whole torus exactly when their
lifted integer displacements agree. Every path lifts into a finite rectangle
whose margin is its length, and the rectangle comb produces the homotopy.

When both torus periods are at least three and a forbidden region has simply
connected closed-cell realization, every finite torus graph walk with endpoints
outside the region has a complementary walk with the same seam crossing numbers,
constructed one maximal interior segment at a time along the genuine exterior
collar. Lifting to four-labelled dual paths yields a detour in the same lifted
displacement class avoiding the forbidden plaquettes. Taking the forbidden
plaquettes to be those having at least one corner in a physical observation
region produces a same-displacement detour with zero signed crossings on every
bond incident to that region.

Source: SCP10, arXiv:1001.3807v3, Definition 6.13, Lemma 6.14, and the exterior
collar construction in the proof of Theorem 6.9, local source lines 1935–1990
and 2174–2214.

**Scope restriction (full swept support and simply connected forbidden cells):**
Homotopy classification here allows every primal vertex as a square-move support;
walk and physical-bond avoidance require both torus periods to be at least
three and simple connectedness of the forbidden closed-cell realization (or of
the computed four-corner dual plaquette collar). Restricted-support homotopy
classification and non-simply-connected obstructions are treated separately in
`TorusDualPresentation`, `TorusDualHomotopyDecision`, and
`TorusAnnularFluxObstruction`; see
`docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

@[expose] public section

noncomputable section
namespace TNLean.PEPS

section FullSupportClassification

variable {width height : ℕ}
local notation "X" => TorusVertex width height
local instance : Quiver X := torusDualQuiver width height

private theorem displacement_bounds {a b : X} (p : TorusDualPath a b) :
    -(p.length : ℤ) ≤ (torusDualPathDisplacement p).1 ∧
      (torusDualPathDisplacement p).1 ≤ p.length ∧
      -(p.length : ℤ) ≤ (torusDualPathDisplacement p).2 ∧
      (torusDualPathDisplacement p).2 ≤ p.length := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rcases ih with ⟨hx, hx', hy, hy'⟩
    cases e <;>
      simp only [Quiver.Path.length_cons, torusDualPathDisplacement_cons,
        TorusDualStep.displacement, Prod.fst_add, Prod.snd_add, Nat.cast_add,
        Nat.cast_one] <;> omega

private theorem exists_rectStep (x : ZMod width) (y : ZMod height)
    {W H : ℕ} {a b : X} (e : TorusDualStep a b)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hiW : i < W) (hjH : j < H)
    (ha : (torusRectCoord x i, torusRectCoord y j) = a) :
    ∃ c : ℕ × ℕ, (torusRectCoord x c.1, torusRectCoord y c.2) = b ∧
      ∃ f : RectDualStep W H (i, j) c,
        HEq (f.toTorus x y) e ∧
          (c.1 : ℤ) = i + e.displacement.1 ∧
          (c.2 : ℤ) = j + e.displacement.2 := by
  cases e with
  | east u v =>
    obtain ⟨hx, hy⟩ := Prod.mk.inj ha
    cases hx
    cases hy
    refine ⟨(i + 1, j), rfl, .east i j hiW (Nat.le_of_lt hjH), HEq.rfl, ?_, ?_⟩
    all_goals simp [TorusDualStep.displacement]
  | west u v =>
    cases i with
    | zero => omega
    | succ i =>
      have hx : torusRectCoord x i = u := by
        have h := congrArg Prod.fst ha
        change torusRectCoord x i + 1 = u + 1 at h
        exact add_right_cancel h
      have hy := congrArg Prod.snd ha
      cases hx
      cases hy
      refine ⟨(i, j), rfl, .west i j (by omega) (Nat.le_of_lt hjH), HEq.rfl, ?_, ?_⟩
      all_goals simp [TorusDualStep.displacement]
  | north u v =>
    obtain ⟨hx, hy⟩ := Prod.mk.inj ha
    cases hx
    cases hy
    refine ⟨(i, j + 1), rfl, .north i j (Nat.le_of_lt hiW) hjH, HEq.rfl, ?_, ?_⟩
    all_goals simp [TorusDualStep.displacement]
  | south u v =>
    cases j with
    | zero => omega
    | succ j =>
      have hx := congrArg Prod.fst ha
      have hy : torusRectCoord y j = v := by
        have h := congrArg Prod.snd ha
        change torusRectCoord y j + 1 = v + 1 at h
        exact add_right_cancel h
      cases hx
      cases hy
      refine ⟨(i, j), rfl, .south i j (Nat.le_of_lt hiW) (by omega), HEq.rfl, ?_, ?_⟩
      all_goals simp [TorusDualStep.displacement]

private theorem exists_rectLift {a b : X} (p : TorusDualPath a b) :
    ∀ (x : ZMod width) (y : ZMod height) (W H i j : ℕ),
      (torusRectCoord x i, torusRectCoord y j) = a →
      p.length ≤ i → i + p.length ≤ W → p.length ≤ j → j + p.length ≤ H →
      ∃ c : ℕ × ℕ,
        ((c.1 : ℤ) = i + (torusDualPathDisplacement p).1 ∧
          (c.2 : ℤ) = j + (torusDualPathDisplacement p).2) ∧
        (torusRectCoord x c.1, torusRectCoord y c.2) = b ∧
        ∃ r : @Quiver.Path (ℕ × ℕ) (rectDualQuiver W H) (i, j) c,
          HEq (rectDualPathToTorus x y r) p := by
  induction p with
  | nil =>
    intro x y W H i j ha _ _ _ _
    let : Quiver (ℕ × ℕ) := rectDualQuiver W H
    refine ⟨(i, j), by simp, ha, .nil, ?_⟩
    cases ha
    rfl
  | @cons b c p e ih =>
    intro x y W H i j ha hi hiW hj hjH
    let : Quiver (ℕ × ℕ) := rectDualQuiver W H
    simp only [Quiver.Path.length_cons] at hi hiW hj hjH
    obtain ⟨z, hz, hb, r, hr⟩ := ih x y W H i j ha
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hx, hx', hy, hy'⟩ := displacement_bounds p
    have hzi : 0 < z.1 := by omega
    have hzj : 0 < z.2 := by omega
    have hziW : z.1 < W := by omega
    have hzjH : z.2 < H := by omega
    obtain ⟨z', hc, s, hs, hsi, hsj⟩ :=
      exists_rectStep x y e z.1 z.2 hzi hzj hziW hzjH hb
    refine ⟨z', ?_, hc, r.cons s, ?_⟩
    · simp only [torusDualPathDisplacement_cons, Prod.fst_add, Prod.snd_add]
      constructor <;> omega
    · change HEq ((rectDualPathToTorus x y r).cons (s.toTorus x y)) (p.cons e)
      cases ha
      cases hb
      cases hc
      exact heq_of_eq (congrArg₂ (fun r s ↦ r.cons s) (eq_of_heq hr) (eq_of_heq hs))

private theorem homotopy_of_heq {R : Set X} {a b a' b' : X}
    {p q : TorusDualPath a b} {p' q' : TorusDualPath a' b'}
    (ha : a' = a) (hb : b' = b) (hp : HEq p' p) (hq : HEq q' q)
    (h : TorusDualHomotopy R p' q') : TorusDualHomotopy R p q := by
  cases ha
  cases hb
  simpa only [eq_of_heq hp, eq_of_heq hq] using h

/-- The generated homotopy relation on the full labelled torus is classified
by lifted integer displacement. The converse derives rectangular lifts of both
paths and normalizes them by square moves and backtracks. No side-length or
positive-period hypothesis is needed. Source: SCP10, Lemma 6.14. -/
theorem torusDualHomotopy_univ_iff_displacement_eq {a b : X}
    (p q : TorusDualPath a b) :
    TorusDualHomotopy Set.univ p q ↔
      torusDualPathDisplacement p = torusDualPathDisplacement q := by
  refine ⟨TorusDualHomotopy.displacement_eq, ?_⟩
  intro h
  let N := p.length + q.length
  let x := a.1 - (N : ZMod width)
  let y := a.2 - (N : ZMod height)
  have ha : (torusRectCoord x N, torusRectCoord y N) = a := by
    simp [torusRectCoord_eq, x, y]
  obtain ⟨c, hc, hb, p', hp⟩ := exists_rectLift p x y (2 * N) (2 * N) N N ha
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨d, hd, _, q', hq⟩ := exists_rectLift q x y (2 * N) (2 * N) N N ha
    (by omega) (by omega) (by omega) (by omega)
  have hcd : c = d := by
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> omega
  subst d
  exact homotopy_of_heq ha hb hp hq ((rectDualPath_homotopy x y p' q').mono (Set.subset_univ _))

end FullSupportClassification

section WalkAvoidance

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height
local instance dualAvoidanceQuiver : Quiver X := torusDualQuiver width height

/-- A step of the dual lattice as a walk of length one on the torus. -/
def dualStepWalk {a b : X} : TorusDualStep a b → (Γₜ).Walk a b
  | .east x y => .cons (torusGraph_adj_right x y) .nil
  | .west x y => .cons (torusGraph_adj_right x y).symm .nil
  | .north x y => .cons (torusGraph_adj_up x y) .nil
  | .south x y => .cons (torusGraph_adj_up x y).symm .nil

/-- Record the visited dual plaquettes as a walk in the native torus graph.
The four direction labels are retained when constructing this walk.
Source: SCP10, Definition 6.13 and Lemma 6.14. -/
def torusDualPathGraphWalk {a : X} : {b : X} → TorusDualPath a b → (Γₜ).Walk a b
  | _, .nil => .nil
  | _, .cons p e => (torusDualPathGraphWalk p).append (dualStepWalk e)

private theorem graphWalk_comp {a b c : X} (p : TorusDualPath a b) (q : TorusDualPath b c) :
    torusDualPathGraphWalk (p.comp q) =
      (torusDualPathGraphWalk p).append (torusDualPathGraphWalk q) := by
  induction q with
  | nil => simp [torusDualPathGraphWalk]
  | cons q e ih =>
    simp only [Quiver.Path.comp_cons, torusDualPathGraphWalk, ih,
      SimpleGraph.Walk.append_assoc]

private theorem exists_dualStep {a b : X} (h : (Γₜ).Adj a b) :
    ∃ e : TorusDualStep a b, dualStepWalk e = .cons h .nil := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · cases hy
    cases hx
    exact ⟨.east x y, rfl⟩
  · cases hy
    cases hx
    exact ⟨.west u y, rfl⟩
  · cases hx
    cases hy
    exact ⟨.north x y, rfl⟩
  · cases hx
    cases hy
    exact ⟨.south x v, rfl⟩

private theorem exists_dualPath {a b : X} (p : (Γₜ).Walk a b) :
    ∃ q : TorusDualPath a b, torusDualPathGraphWalk q = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons h p ih =>
    obtain ⟨e, he⟩ := exists_dualStep h
    obtain ⟨q, hq⟩ := ih
    refine ⟨(Quiver.Hom.toPath e).comp q, ?_⟩
    rw [graphWalk_comp, hq]
    change (dualStepWalk e).append p = .cons h p
    rw [he]
    rfl

private theorem val_step {n : ℕ} [NeZero n] [Fact (1 < n)] (x : ZMod n) :
    ((x + 1).val : ℤ) - x.val + (n : ℤ) * (if x + 1 = 0 then 1 else 0) = 1 := by
  have hx := ZMod.val_lt x
  by_cases hlt : x.val + 1 < n
  · have hv : (x + 1).val = x.val + 1 := by
      simpa only [ZMod.val_one] using
        (ZMod.val_add_of_lt (a := x) (b := 1) (by simpa only [ZMod.val_one] using hlt))
    have hn : x + 1 ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at hv
      omega
    simp [hn, hv]
  · have hle : n ≤ x.val + (1 : ZMod n).val := by
      simpa only [ZMod.val_one] using Nat.le_of_not_gt hlt
    have hv := ZMod.val_add_val_of_le hle
    have hz : (x + 1).val = 0 := by
      simp only [ZMod.val_one] at hv
      omega
    have hzero : x + 1 = 0 := (ZMod.val_eq_zero _).mp hz
    simp only [hzero, ite_true, ZMod.val_zero, mul_one]
    simp only [hzero, ZMod.val_one, ZMod.val_zero] at hv
    omega

private theorem step_displacement {a b : X} (e : TorusDualStep a b) :
    e.displacement =
      ((b.1.val : ℤ) - a.1.val + (width : ℤ) * (torusWalkWinding (dualStepWalk e)).1,
        (b.2.val : ℤ) - a.2.val + (height : ℤ) * (torusWalkWinding (dualStepWalk e)).2) := by
  cases e with
  | east x y =>
    simp only [dualStepWalk, torusWalkWinding, zero_add]
    rw [torusDirectedWinding_right (x, y)]
    exact Prod.ext (val_step x).symm (by simp [TorusDualStep.displacement])
  | west x y =>
    simp only [dualStepWalk, torusWalkWinding, zero_add]
    rw [torusDirectedWinding_symm (torusGraph_adj_right x y),
      torusDirectedWinding_right (x, y)]
    apply Prod.ext
    · change -1 = (x.val : ℤ) - (x + 1).val +
        (width : ℤ) * -(if x + 1 = 0 then 1 else 0)
      rw [mul_neg]
      linarith [val_step x]
    · simp [TorusDualStep.displacement]
  | north x y =>
    simp only [dualStepWalk, torusWalkWinding, zero_add]
    rw [torusDirectedWinding_up (x, y)]
    exact Prod.ext (by simp [TorusDualStep.displacement]) (val_step y).symm
  | south x y =>
    simp only [dualStepWalk, torusWalkWinding, zero_add]
    rw [torusDirectedWinding_symm (torusGraph_adj_up x y),
      torusDirectedWinding_up (x, y)]
    apply Prod.ext
    · simp [TorusDualStep.displacement]
    · change -1 = (y.val : ℤ) - (y + 1).val +
        (height : ℤ) * -(if y + 1 = 0 then 1 else 0)
      rw [mul_neg]
      linarith [val_step y]

private theorem path_displacement {a b : X} (p : TorusDualPath a b) :
    torusDualPathDisplacement p =
      ((b.1.val : ℤ) - a.1.val + (width : ℤ) * (torusWalkWinding (torusDualPathGraphWalk p)).1,
        (b.2.val : ℤ) - a.2.val +
          (height : ℤ) * (torusWalkWinding (torusDualPathGraphWalk p)).2) := by
  induction p with
  | nil => ext <;> simp [torusDualPathGraphWalk, torusWalkWinding]
  | cons p e ih =>
    simp only [torusDualPathDisplacement_cons, torusDualPathGraphWalk,
      torusWalkWinding_append, ih, step_displacement e]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

omit [NeZero width] [NeZero height] in
/-- Split a walk from an interior vertex to an exterior endpoint at its first exit:
the prefix ends at the last interior vertex, and the suffix starts outside the region. -/
private theorem split_first_exit {u v : X} (p : (Γₜ).Walk u v)
    (R : Finset X) (hu : u ∈ R) (hv : v ∉ R) :
    ∃ (r : {v : X // v ∈ R}) (w : X) (_hw : w ∉ R)
      (h : (Γₜ).Adj r.val w)
      (pR : ((Γₜ).induce (R : Set X)).Walk ⟨u, hu⟩ r)
      (pS : (Γₜ).Walk w v),
      p = (pR.map ⟨Subtype.val, fun {_ _} h ↦ h⟩).append (.cons h pS) := by
  revert hu hv
  induction p with
  | nil =>
    intro hu hv
    exact (hv hu).elim
  | @cons u z v h p ih =>
    intro hu hv
    by_cases hz : z ∈ R
    · obtain ⟨r, w, hw, hr, pR, pS, hp⟩ := ih hz hv
      refine ⟨r, w, hw, hr,
        .cons (show ((Γₜ).induce (R : Set X)).Adj ⟨u, hu⟩ ⟨z, hz⟩ from h) pR, pS, ?_⟩
      simpa only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.cons_append] using
        congrArg (SimpleGraph.Walk.cons h) hp
    · exact ⟨⟨u, hu⟩, z, hz, h, .nil, p, rfl⟩

/-- Replace one interior crossing-to-crossing segment by an exterior collar walk
with the same winding, using simple connectedness of the forbidden region. -/
private theorem replace_region_segment
    (R : Finset X) (hSC : IsSimplyConnected (torusRegionRealization R))
    {v₀ v : {v : X // v ∈ R}} (p : ((Γₜ).induce (R : Set X)).Walk v₀ v)
    (w₀ w : {v : X // v ∈ Finset.univ \ R})
    (h₀ : (Γₜ).Adj v₀.val w₀.val) (h : (Γₜ).Adj v.val w.val) :
    ∃ q : ((Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)).Walk w₀ w,
      torusWalkWinding (q.map ⟨Subtype.val, fun {_ _} h ↦ h⟩) =
        torusWalkWinding
          ((SimpleGraph.Walk.cons h₀.symm
            (p.map ⟨Subtype.val, fun {_ _} h ↦ h⟩)).append (.cons h .nil)) := by
  obtain ⟨L, hL, hP, hπ⟩ :=
    exists_integerLift_simplyConnected_exteriorCollar_of_isSimplyConnected R hSC
  exact exists_complementWalk_of_integerExteriorCollarGraph_connected R L hL hπ
    (integerExteriorCollarGraph_connected_of_isSimplyConnected _ hP) p w₀ w h₀ h

/-- Every finite torus graph walk with endpoints outside a simply connected
forbidden region has a complementary walk with exactly the same seam crossing
numbers. The complementary walk is derived, not assumed. No graph connectivity
or collar hypothesis is supplied. Source: SCP10, Lemma 6.14 and the exterior
replacement argument in Theorem 6.9, lines 1935–1990 and 2199–2214. -/
theorem exists_complementWalk_same_winding_of_isSimplyConnected
    (R : Finset X) (hSC : IsSimplyConnected (torusRegionRealization R))
    {a b : X} (p : (Γₜ).Walk a b) (ha : a ∉ R) (hb : b ∉ R) :
    ∃ q : ((Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)).Walk
        ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
        ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩,
      torusWalkWinding (q.map ⟨Subtype.val, fun {_ _} h ↦ h⟩) = torusWalkWinding p := by
  classical
  have H (n : ℕ) : ∀ {a b : X} (p : (Γₜ).Walk a b), p.length = n →
      ∀ (ha : a ∉ R) (hb : b ∉ R),
      ∃ q : ((Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)).Walk
          ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩,
        torusWalkWinding (q.map ⟨Subtype.val, fun {_ _} h ↦ h⟩) = torusWalkWinding p := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b p hn ha hb
      cases p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons a z b h p =>
        by_cases hz : z ∈ R
        · obtain ⟨r, w, hw, hr, pR, pS, hp⟩ := split_first_exit p R hz hb
          have hlen : pS.length < n := by
            have hl := congrArg SimpleGraph.Walk.length hp
            simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_map,
              SimpleGraph.Walk.length_cons] at hl
            simp only [SimpleGraph.Walk.length_cons] at hn
            omega
          obtain ⟨qS, hqS⟩ := ih pS.length hlen pS rfl hw hb
          obtain ⟨qR, hqR⟩ := replace_region_segment R hSC pR
            ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
            ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩ h.symm hr
          refine ⟨qR.append qS, ?_⟩
          simp only [SimpleGraph.Walk.map_append, torusWalkWinding_append, hqR, hqS]
          rw [hp]
          simp only [torusWalkWinding_append, torusWalkWinding]
          abel
        · have hlen : p.length < n := by
            simp only [SimpleGraph.Walk.length_cons] at hn
            omega
          obtain ⟨q, hq⟩ := ih p.length hlen p rfl hz hb
          refine ⟨.cons (show ((Γₜ).induce ((Finset.univ \ R : Finset X) : Set X)).Adj
            ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
            ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩ from h) q, ?_⟩
          simp only [SimpleGraph.Walk.map_cons, torusWalkWinding, hq]
  exact H p.length p rfl ha hb

/-- A finite four-labelled dual path can be replaced by one avoiding any
simply connected forbidden plaquette region, with its lifted displacement
unchanged. Endpoint exclusion and actual simple connectedness are the geometric
hypotheses; no avoiding path or homotopy is supplied.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14. -/
theorem exists_torusDualPath_avoiding_of_isSimplyConnected
    (R : Finset X) (hSC : IsSimplyConnected (torusRegionRealization R))
    {a b : X} (p : TorusDualPath a b) (ha : a ∉ R) (hb : b ∉ R) :
    ∃ q : TorusDualPath a b,
      torusDualPathDisplacement q = torusDualPathDisplacement p ∧
        ∀ v ∈ (torusDualPathGraphWalk q).support, v ∉ R := by
  obtain ⟨r, hr⟩ := exists_complementWalk_same_winding_of_isSimplyConnected
    R hSC (torusDualPathGraphWalk p) ha hb
  obtain ⟨q, hq⟩ := exists_dualPath (r.map ⟨Subtype.val, fun {_ _} h ↦ h⟩)
  refine ⟨q, ?_, ?_⟩
  · rw [path_displacement q, path_displacement p, hq, hr]
    rfl
  · intro v hv
    rw [hq, SimpleGraph.Walk.support_map] at hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact (Finset.mem_sdiff.mp w.property).2

end WalkAvoidance

section PhysicalAvoidance

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "X" => TorusVertex width height
local instance physicalAvoidanceQuiver : Quiver X := torusDualQuiver width height

/-- Dual plaquettes whose four physical corners meet the observation region.
Source: SCP10, the native string incidence in Definition 6.13. -/
def torusIncidentDualPlaquettes (R : Finset X) : Finset X :=
  Finset.univ.filter fun v ↦ v ∈ R ∨ (v.1 + 1, v.2) ∈ R ∨
    (v.1, v.2 + 1) ∈ R ∨ (v.1 + 1, v.2 + 1) ∈ R

private theorem corners_outside (R : Finset X) {v : X}
    (hv : v ∉ torusIncidentDualPlaquettes R) :
    v ∉ R ∧ (v.1 + 1, v.2) ∉ R ∧ (v.1, v.2 + 1) ∉ R ∧
      (v.1 + 1, v.2 + 1) ∉ R := by
  simpa only [torusIncidentDualPlaquettes, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or] using hv

omit [NeZero width] [NeZero height] in
private theorem step_crossings_zero (R : Finset X) {a b : X}
    (e : TorusDualStep a b)
    (ha : a ∉ R ∧ (a.1 + 1, a.2) ∉ R ∧ (a.1, a.2 + 1) ∉ R ∧
      (a.1 + 1, a.2 + 1) ∉ R)
    (hb : b ∉ R ∧ (b.1 + 1, b.2) ∉ R ∧ (b.1, b.2 + 1) ∉ R ∧
      (b.1 + 1, b.2 + 1) ∉ R) (v : X) :
    ((v ∈ R ∨ (v.1 + 1, v.2) ∈ R) → e.crossings.1 v = 0) ∧
      ((v ∈ R ∨ (v.1, v.2 + 1) ∈ R) → e.crossings.2 v = 0) := by
  cases e with
  | east x y =>
    constructor
    · intro _; rfl
    · intro hv
      have hne : v ≠ (x + 1, y) := by
        rintro rfl
        exact hv.elim ha.2.1 ha.2.2.2
      simp [TorusDualStep.crossings, torusPointMass, hne]
  | west x y =>
    constructor
    · intro _; rfl
    · intro hv
      have hne : v ≠ (x + 1, y) := by
        rintro rfl
        exact hv.elim hb.2.1 hb.2.2.2
      simp [TorusDualStep.crossings, torusPointMass, hne]
  | north x y =>
    constructor
    · intro hv
      have hne : v ≠ (x, y + 1) := by
        rintro rfl
        exact hv.elim ha.2.2.1 ha.2.2.2
      simp [TorusDualStep.crossings, torusPointMass, hne]
    · intro _; rfl
  | south x y =>
    constructor
    · intro hv
      have hne : v ≠ (x, y + 1) := by
        rintro rfl
        exact hv.elim hb.2.2.1 hb.2.2.2
      simp [TorusDualStep.crossings, torusPointMass, hne]
    · intro _; rfl

variable [Fact (2 < width)] [Fact (2 < height)]

private theorem path_crossings_zero (R : Finset X) {a b : X} (p : TorusDualPath a b)
    (h : ∀ v ∈ (torusDualPathGraphWalk p).support,
      v ∉ R ∧ (v.1 + 1, v.2) ∉ R ∧ (v.1, v.2 + 1) ∉ R ∧
        (v.1 + 1, v.2 + 1) ∉ R) :
    ∀ v : X,
      ((v ∈ R ∨ (v.1 + 1, v.2) ∈ R) → (torusDualPathCrossings p).1 v = 0) ∧
        ((v ∈ R ∨ (v.1, v.2 + 1) ∈ R) → (torusDualPathCrossings p).2 v = 0) := by
  revert h
  induction p with
  | nil => intro _ v; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | @cons b c p e ih =>
    intro h v
    have hp : ∀ w ∈ (torusDualPathGraphWalk p).support,
        w ∉ R ∧ (w.1 + 1, w.2) ∉ R ∧ (w.1, w.2 + 1) ∉ R ∧
          (w.1 + 1, w.2 + 1) ∉ R := by
      intro w hw
      apply h w
      simp only [torusDualPathGraphWalk, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl hw
    have hb := hp b (torusDualPathGraphWalk p).end_mem_support
    have hc := h c (torusDualPathGraphWalk (p.cons e)).end_mem_support
    obtain ⟨hph, hpv⟩ := ih hp v
    obtain ⟨heh, hev⟩ := step_crossings_zero R e hb hc v
    constructor
    · intro hv
      change (torusDualPathCrossings p).1 v + e.crossings.1 v = 0
      rw [hph hv, heh hv, zero_add]
    · intro hv
      change (torusDualPathCrossings p).2 v + e.crossings.2 v = 0
      rw [hpv hv, hev hv, zero_add]

/-- Construct a native dual detour in the original displacement class whose
signed crossing count vanishes on every bond incident to the physical region.
The forbidden dual set is computed from the physical corners. No detour or
bond-avoidance premise is supplied. Source: SCP10, Lemma 6.14. -/
theorem exists_torusDualPath_zero_crossings_on_incident
    (R : Finset X)
    (hSC : IsSimplyConnected (torusRegionRealization (torusIncidentDualPlaquettes R)))
    {a b : X} (p : TorusDualPath a b)
    (ha : a ∉ torusIncidentDualPlaquettes R) (hb : b ∉ torusIncidentDualPlaquettes R) :
    ∃ q : TorusDualPath a b,
      torusDualPathDisplacement q = torusDualPathDisplacement p ∧
        ∀ v : X,
          ((v ∈ R ∨ (v.1 + 1, v.2) ∈ R) → (torusDualPathCrossings q).1 v = 0) ∧
            ((v ∈ R ∨ (v.1, v.2 + 1) ∈ R) → (torusDualPathCrossings q).2 v = 0) := by
  obtain ⟨q, hd, hq⟩ := exists_torusDualPath_avoiding_of_isSimplyConnected
    (torusIncidentDualPlaquettes R) hSC p ha hb
  exact ⟨q, hd, path_crossings_zero R q (fun v hv ↦ corners_outside R (hq v hv))⟩

end PhysicalAvoidance

end TNLean.PEPS
