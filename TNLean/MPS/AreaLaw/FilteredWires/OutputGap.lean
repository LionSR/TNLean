/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.ParentScale

/-!
# A gap for the microscopic filtered parent under open gaps

For each pair of adjacent chunks specify the microscopic indices within
it, including inherited endpoint checks. Use triples to control overlaps,
and the actual circuit light cones to bound the number of neighbours and
the distortion of a fixed patch. No full-box closeness is required.
-/

@[expose] public section

noncomputable section

open Finset Matrix ContinuousLinearMap InnerProductSpace ManyBody Real
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires.Parent

variable {W ι κ : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {L q : ℕ} {m n t r : ℕ} {ε g : ℝ}

local notation "E" => Space (W × Fin L) q

/-- Two-chunk open gaps, overlapping triples, and the multiplicity of the
cover. All subspaces are those of the **input**. -/
structure Cover (A : κ → Submodule ℂ E) (g : ℝ) (t r : ℕ) (ι : Type*) [Fintype ι] where
  B : ι → Submodule ℂ E
  C : ι → Finset κ
  S : ι → Finset (W × Fin L)
  contains : ∀ i j, j ∈ C i → B i ≤ A j
  micro : ∀ i j, j ∈ C i → Local (S i) (A j)
  block : ∀ i, Local (S i) (B i)
  gap : ∀ i (x : E), g * ‖(B i)ᗮ.starProjection x‖ ^ 2 ≤
    ∑ j ∈ C i, ‖(A j)ᗮ.starProjection x‖ ^ 2
  overlaps : ∀ i j, i ≠ j → ¬ Disjoint (S i) (S j) →
    Nonempty (Triple (B i) (B j) g t) ∨ Nonempty (Triple (B j) (B i) g t)
  cover : ∀ j, ∃ i, j ∈ C i
  count : ∀ j, (univ.filter fun i ↦ j ∈ C i).card ≤ r

variable {A : κ → Submodule ℂ (Space (W × Fin L) q)}
  (p : Cover A g t r ι) {l : List (Gate W L q)}

/-- Geometric bounds after propagating the supports through the circuit. -/
structure Geometry (p : Cover A g t r ι) (l : List (Gate W L q)) (m n : ℕ) : Prop where
  degree : ∀ i, ((univ.erase i).filter fun j ↦
    ¬ Disjoint (cone (p.S i) l).1 (cone (p.S j) l).1).card ≤ m
  size : ∀ i j, (cone (p.S i ∪ p.S j) l).2.length ≤ n

omit [Fintype κ] [DecidableEq ι] in
theorem Cover.pair (hm : 0 < m) (he : Tolerance m n ε)
    (hw : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) {i j : ι} (hij : i ≠ j)
    (hs : (cone (p.S i ∪ p.S j) l).2.length ≤ n) :
    Pair (image (applyAll l) (p.B i)) (image (applyAll l) (p.B j)) m t g := by
  have hi := he.injective hw
  refine ⟨p.B i, p.B j, _, (((p.block i).mono subset_union_left).cone_image hi).2,
    (((p.block j).mono subset_union_right).cone_image hi).2, he.close hm hw hs, ?_⟩
  by_cases hd : Disjoint (p.S i) (p.S j)
  · exact Or.inl (localOps_commute (p.block i).projection (p.block j).projection hd)
  exact Or.inr (p.overlaps i j hij hd)

omit [Fintype κ] [DecidableEq ι] in
def Cover.patch (hm : 0 < m) (he : Tolerance m n ε)
    (hw : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) (i : ι)
    (hs : (cone (p.S i) l).2.length ≤ n) :
    Patch (image (applyAll l) (p.B i)) (fun j ↦ image (applyAll l) (A j)) (p.C i) g where
  T := applyAll (cone (p.S i) l).2
  close := (he.close hm hw hs).trans (half_of_degree hm)
  B := p.B i
  V := A
  sub := p.contains i
  gap := p.gap i
  coarse := ((p.block i).cone_image (he.injective hw)).2
  micro j hj := ((p.micro i j hj).cone_image (he.injective hw)).2

theorem Cover.output_gap (hm : 0 < m) (hr : 0 < r) (hg : 0 < g)
    (ht : (√(1 + g / ((2 : ℝ) + 1) ^ 2))⁻¹ ^ t ≤ 1 / (16 * m))
    (he : Tolerance m n ε) (hw : ∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε)
    (hgeo : Geometry p l m n) :
    Gap (fun j ↦ image (applyAll l) (A j)) (g / (32 * r)) := by
  have hi := he.injective hw
  let near (i j : ι) := ¬ Disjoint (cone (p.S i) l).1 (cone (p.S j) l).1
  have hs (i j) : near i j ↔ near j i := not_congr disjoint_comm
  have hc : Gap (fun i ↦ image (applyAll l) (p.B i)) (1 / 2) := by
    refine coarse_gap _ hm hg ht near hs hgeo.degree ?_
      (fun i j hij _ ↦ p.pair hm he hw hij (hgeo.size i j))
    intro i j _ hfar
    have hc := localOps_commute (projected_check_local (p.block i) hi)
      (projected_check_local (p.block j) hi) (not_not.mp hfar)
    exact congrArg ContinuousLinearMap.toLinearMap hc.eq
  exact microscopic_gap hc p.C (fun i ↦ p.patch hm he hw i (by simpa using hgeo.size i i))
    hg p.cover hr p.count

/-- Choose the triple overlap and the gate tolerance uniformly. The number
of retained gates may depend on the overlap, but the overlap degree is fixed. -/
theorem exists_output_gap (hg : 0 < g) (hm : 0 < m) (hr : 0 < r) (gates : ℕ → ℕ) :
    ∃ (t : ℕ) (ε : ℝ), 0 < ε ∧
    ∀ {W ι κ : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
      [Fintype κ] [DecidableEq κ] {L q : ℕ} {A : κ → Submodule ℂ (Space (W × Fin L) q)}
      (p : Cover A g t r ι) (l : List (Gate W L q)),
      Geometry p l m (gates t) → (∀ i ∈ l, ‖i.matrix - 1‖ ≤ ε) →
      Gap (fun j ↦ image (applyAll l) (A j)) (g / (32 * r)) := by
  have hs : 1 < √(1 + g / ((2 : ℝ) + 1) ^ 2) := by
    simpa only [Real.sqrt_one] using sqrt_lt_sqrt (x := 1) (by norm_num)
      (lt_add_of_pos_right 1 (show 0 < g / ((2 : ℝ) + 1) ^ 2 by positivity))
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (16 * m) by positivity) (inv_lt_one_of_one_lt₀ hs)
  obtain ⟨ε, he⟩ := exists_tolerance hm (gates t)
  refine ⟨t, ε, he.pos, ?_⟩
  intro W ι κ _ _ _ _ _ _ L q A p l hgeo hw
  exact p.output_gap hm hr hg ht.le he hw hgeo

end TNLean.MPS.AreaLaw.FilteredWires.Parent

end
