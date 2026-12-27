/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.FilteredArray
public import TNLean.MPS.AreaLaw.FilteredWires.CellConstruction

/-!
# Surface law in the physical gate norm

The sites are `W × Fin L`, the region meets a marked wire in the interval
from the lower cut to the upper cut, and a gate is a matrix on its own
support. Only the sum of the sizes of the *crossing* gate supports is
charged against the area. The other gates enter through local counts.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real ManyBody
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

open Gate

variable {V W : Type*} [Fintype W] [DecidableEq W] [DecidableEq V] [Fintype V]
  {L q : ℕ} {w : W → Wire V (WireSpace L q)} {a : V → ℂ}
  {l : List (Gate W L q)} {f : Presentation w a l}
  {D : Finset (W × Fin L)} {M t : ℕ} {g : ℝ} {j : W}

/-- The gate-cut basis has the required coordinate split precisely when
the region has the specified intersections with the wires. -/
theorem coordinates_of_intervals (u : Tiling (f.expand D) g M t j)
    (h : ∀ i : Fin L, (j, i) ∈ D ↔ (w j).marked = true ∧ u.b ≤ i.val ∧ i.val < u.c) :
    Coordinates u := by
  have he (x : Local q D) (y : ComplConfig (fun _ ↦ Fin q) D) (i : Fin L) :
      wires q D (x, y) j i = (cutEquiv (fun _ ↦ Fin q) D).symm (x, y) (j, i) := rfl
  constructor
  · intro hm
    constructor
    · intro x x' y i hi
      have hn : (j, i) ∉ D := by
        simp only [mem_interval] at hi
        rw [h]
        omega
      dsimp only
      rw [he, he, cutEquiv_symm_apply_not_mem _ _ hn, cutEquiv_symm_apply_not_mem _ _ hn]
    · intro x y y' i hi hi'
      have hn : (j, i) ∈ D := (h i).mpr ⟨hm, by
        simp only [mem_interval] at hi hi'
        omega⟩
      dsimp only
      rw [he, he, cutEquiv_symm_apply_mem _ _ hn, cutEquiv_symm_apply_mem _ _ hn]
  · intro hm x x' y
    funext i
    have hn : (j, i) ∉ D := by simp [h, hm]
    rw [he, he, cutEquiv_symm_apply_not_mem _ _ hn, cutEquiv_symm_apply_not_mem _ _ hn]

omit [DecidableEq V] [Fintype V] in
theorem crossing_cost (hq : 1 ≤ q) {R k : ℕ}
    (hc : (l.map (charge D)).sum ≤ k * R ^ 2) :
    √((circuit D l).operatorSchmidtRank : ℝ) ≤ exp ((k * log q / 2) * R ^ 2) := by
  have hs := (rank_circuit D hq l).trans (Nat.pow_le_pow_right hq hc)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  apply (sqrt_le_iff).mpr
  refine ⟨(exp_pos _).le, (Nat.cast_le.mpr hs).trans_eq ?_⟩
  rw [Nat.cast_pow, ← exp_natCast_mul, ← exp_log (pow_pos hq' (k * R ^ 2)),
    log_pow]
  push_cast
  ring_nf

/-- Weak-gate wire law. Given the uniform physical dimension, full gap,
neighbour counts and crossing budget, choose a length and a strictly positive
gate threshold *before* choosing the size or the gates. The `Presentation`
records the matrix-unit indices and their collection into ordered cells.
`Tiling` checks the cell rules on each individual wire. Use
`Presentation.cell` for the canonical product of site factors. The gate norm
hypothesis is the operator norm on the gate support. -/
theorem exists_wire_law (hq : 2 ≤ q) (hg : 0 < g) (hg1 : g ≤ 1) (M k : ℕ)
    (gates : ℕ → ℕ) :
    ∃ (t : ℕ) (ε C : ℝ), 0 < ε ∧
    ∀ {V W : Type*} [Fintype W] [DecidableEq W] [DecidableEq V] [Fintype V] {L R : ℕ}
      {w : W → Wire V (WireSpace L q)} {a : V → ℂ}
      {N : V → Finset V} {Z B : Finset V}
      (D : Finset (W × Fin L)) (l : List (Gate W L q))
      (f : Presentation w a l) (u : ∀ j, Tiling (f.expand D) g M t j),
      (∀ j (i : Fin L), (j, i) ∈ D ↔
        (w j).marked = true ∧ (u j).b ≤ i.val ∧ i.val < (u j).c) →
      (∀ j i, Cell.Local N B ((w j).cells i)) →
      (∀ x, (insert x (N x) \ events f.groups).card ≤ M) →
      (∀ x, (insert x (N x) ∩ events f.groups).card ≤ gates t) →
      (∀ h ∈ l, ‖h.matrix - 1‖ ≤ ε) →
      (univ.filter fun j ↦ (w j).marked).card ≤ R ^ 2 →
      Z.card ≤ 2 * R ^ 2 → B ⊆ Z.biUnion N →
      (l.map (charge D)).sum ≤ k * R ^ 2 →
      let A := normalized (filtered (circuit D l) (regroup (wires q D) fun j ↦ (w j).Ω))
      renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
        C * R ^ 2 := by
  obtain ⟨t, ε, C, hε, hb⟩ := exists_filtered_array_bound hq hg hg1 M gates (k * log q / 2)
  refine ⟨t, ε, C, hε, ?_⟩
  intro V W _ _ _ _ L R w a N Z B D l f u hi hc hd hcount hw hm hz hB hk
  exact hb (f.expand D) u (fun j ↦ coordinates_of_intervals _ (hi j)) hc hd hcount
    (f.bound hw) hm hz hB (crossing_cost (by omega) hk)

end TNLean.MPS.AreaLaw.FilteredWires

end
