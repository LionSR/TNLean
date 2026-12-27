/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Prism
public import TNLean.MPS.AreaLaw.FilteredWires.Box

/-!
# An area law for cubes in a weakly filtered array of gapped FF wires

Only the physical wire data and the local gate list appear in the
hypotheses. The constants are chosen before the box and cube sizes.
The output is the coherent sum normalized by its actual norm.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real ManyBody
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

open Gate Box

/-- Order-one-half Rényi surface law for all cubes. On each wire use
positive nearest-neighbour contractions, a unit common zero and a gap
above its span. The circuit has site congestion at most `d`, coordinate
diameter at most `r`, nonempty supports and small local gate deviations.
No open restriction or output gap occurs. -/
theorem exists_cube_law {q : ℕ} (hq : 2 ≤ q) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (r d : ℕ) :
    ∃ (ε K : ℝ), 0 < ε ∧
    ∀ {X Y L R a b c : ℕ} (Ω : Columns X Y → WireSpace L q)
      (l : List (Gate (Columns X Y) L q)),
      a + R ≤ X → b + R ≤ Y → c + R ≤ L →
      (∀ j, ‖Ω j‖ = 1) → (∀ j, Gapped g (Ω j)) →
      Box.Circuit l r d → (∀ h ∈ l, ‖h.matrix - 1‖ ≤ ε) →
      let D := cube X Y L a b c R
      let T := filtered (circuit D l) (regroup (wires q D) Ω)
      let A := normalized T
      T ≠ 0 ∧ renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
        K * R ^ 2 := by
  obtain ⟨ε, K, hε, hb⟩ := exists_prism_law hq hg hg1
    (Nat.one_le_of_lt (by positivity : 0 < (2 * r + 1) ^ 3)) d
    ((2 * r + 1) ^ 3 * (6 * r * d))
  refine ⟨ε, K, hε, ?_⟩
  intro X Y L R a b c Ω l _ _ hz hu hf hl hw
  have hc : (side X a R ×ˢ side Y b R).card ≤ R ^ 2 := by
    rw [card_product, sq]
    exact Nat.mul_le_mul (card_side ..) (card_side ..)
  exact hb (b := c) Ω _ l hu hf hc hz hl.sparse (hl.surface a b c R) hw

end TNLean.MPS.AreaLaw.FilteredWires

end
