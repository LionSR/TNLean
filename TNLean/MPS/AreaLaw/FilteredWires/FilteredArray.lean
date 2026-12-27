/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.CanonicalCut
public import TNLean.MPS.AreaLaw.FilteredWires.Circuit

/-!
# Weakly filtered arrays of frustration-free quantum wires

For the specified local dimension and full input gap choose a sweep length
and a positive gate threshold, both independent of the array size. Private
events of clean cells and the alternatives of complex gates have different
budgets. The physical entropy is measured across the cut, after normalizing
the coherent output of the entire circuit.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real
open scoped Matrix ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

/-- Uniform surface law. `M` bounds neighbouring private variables, `gates t`
bounds neighbouring gate alternatives at sweep length `t`, and `r` is the
half-logarithmic operator Schmidt cost per unit area. `Z` consists of at most
two event centres per crossing column. The input may be different on each
wire, and none of its restrictions is assumed to be gapped.

Use `local_expansion` on each small physical gate, `GateExpansion.ofGates` to
multiply those expansions, and `rank_circuit_le` to charge the crossing gates. -/
theorem exists_filtered_array_bound {q : ℕ} (hq : 2 ≤ q) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (M : ℕ) (gates : ℕ → ℕ) (r : ℝ) :
    ∃ (t : ℕ) (ε C : ℝ), 0 < ε ∧
    ∀ {V W m n : Type*} [Fintype W] [Fintype m] [Fintype n]
      [DecidableEq m] [DecidableEq V] [Fintype V] {L R : ℕ}
      {w : W → Wire V (WireSpace L q)} {e : m × n ≃ (W → Fin L → Fin q)}
      {K : Matrix (m × n) (m × n) ℂ} {a : V → ℂ}
      {N : V → Finset V} {Z B : Finset V}
      (p : GateExpansion w a e K) (u : ∀ j, Tiling p g M t j),
      (∀ j, Coordinates (u j)) →
      (∀ j i, Cell.Local N B ((w j).cells i)) →
      (∀ x, (insert x (N x) \ p.G).card ≤ M) →
      (∀ x, (insert x (N x) ∩ p.G).card ≤ gates t) →
      (∀ x ∈ p.G, ‖a x‖ ≤ ε) →
      (univ.filter fun j ↦ (w j).marked).card ≤ R ^ 2 →
      Z.card ≤ 2 * R ^ 2 → B ⊆ Z.biUnion N →
      √(operatorSchmidtRank K : ℝ) ≤ exp (r * R ^ 2) →
      let A := normalized (filtered K (regroup e fun j ↦ (w j).Ω))
      renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
        C * R ^ 2 := by
  obtain ⟨t, ht, hε⟩ := exists_scale hg 2 M gates
  simp only [Nat.cast_ofNat] at ht
  obtain ⟨C, hC⟩ := exists_area_bound hq hg hg1 r (1 / 8)
  refine ⟨t, budget (gates t), C, hε, ?_⟩
  intro V W m n _ _ _ _ _ _ L R w e K a N Z B p u hcoord hc hd hcount ha hm hz hb hr
  let D := fun j ↦ column (u j) (hcoord j)
  let d := canonicalCut D
  have hw : Weak N a := by
    refine weak_of_counts hd hcount ?_ ha
    intro x hx
    obtain ⟨j, hj, _⟩ := p.privateCells.unique _ hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp
      (show 0 < ((w j).blocks.map (p.key j)).count x by omega))
    rw [(u j).private_value hy, Complex.norm_real, Real.norm_of_nonneg (budget_pos M).le]
  refine hC p d hw ?_ ?_ ?_ (fun j ↦ (u j).gapped) (fun j ↦ (D j).spectrum)
    hm (hw.mark_budget hz hb) hr
  · intro A hA j
    exact (u j).supports (i := (w j).free) ⟨one_mem _, one_mem _⟩ ⟨one_mem _, one_mem _⟩
      ((u j).ready ht) hg.le hA
  · intro s A hA j
    exact (u j).supports (i := d.labels s j) ((D j).lower (s j).1) ((D j).upper (s j).2)
      ((u j).ready ht) hg.le hA
  · intro s
    exact ⟨fun j ↦ hc j _, fun j ↦ (u j).admissible (i := d.labels s j)
      ((D j).lower (s j).1)
      ((D j).upper (s j).2) ((u j).ready ht) hg.le⟩

end TNLean.MPS.AreaLaw.FilteredWires

end
