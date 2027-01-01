/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Partition

/-!
# A horizontal cycle with a positive overlap

Each of the two rows costs at most one unit of the contact bound
per cell. The two retained sets cost at most twice as much together.
The same row circuits work for all numbers of replicas.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

open Approximation TorusInformation TorusHorizontal TorusExtension

variable {m n b h q R : ℕ} [NeZero m] [NeZero n]
  {I : Type} (σ : Cells m h I) (Y : Rows n h)

variable [Fintype I] {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)} {C D : ℝ}

/-- Cost of independent preparation in the actual tapered geometry. -/
theorem horizontal_cost (hc : ContactBound u 6 b h C) (hu : ‖u‖ = 1)
    (hw : 16 * h + 8 * b ≤ min m n) :
    informationCost u (inside σ Y) (outside σ Y) (both σ Y) ≤ 4 * Fintype.card I * C := by
  unfold informationCost
  refine (add_le_add (ContactBound.retained σ Y hc hu hw)
    (List.sum_le_length_nsmul _ C ?_)).trans_eq ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, rfl⟩ := (mem_both σ Y).mp hi
    rw [piece_support]
    exact ContactBound.missing σ Y hc hw p
  · simp only [List.length_map, both, side, List.length_append, Finset.length_toList,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_add]
    ring

/-- A single preparation with exact target readout and two disjoint
corrections at every cycle length. The corrections implement the
conjugated circuit, retaining its cell-by-cell decomposition. -/
def Joins (D : ℝ) (u : EuclideanSpace ℂ (TorusVertex m n → Fin q)) : Prop :=
  let f := physical (inside σ Y) (outside σ Y)
  let g := partner (TorusVertex m n)
  let S := collar m Y false
  let T := collar m Y true
  ∃ G z, Prepared u (inside σ Y) (outside σ Y) (both σ Y) D G z ∧
    ∀ k : ℕ, [NeZero k] → ∃ P Q, LocalGate (across (Fin k) (front f g S T)) P ∧
      LocalGate (across (Fin k) (back f g T)) Q ∧
      dressed k (both σ Y) G = rotate q k ((rows m Y).map f) * P * Q ∧
      Real.exp (-(k : ℝ) * D) ≤
        (⟪toEuclideanLin (rotate q k ((rows m Y).map f) * P * Q)
          (copies (Fin k) z), copies (Fin k) z⟫_ℂ).re

/-- Positive weak join on the two horizontal collars. In particular
`k = 2` gives the weak swap, with score at least `exp(-2D)`. -/
theorem horizontal_join [NeZero q] (hc : ContactBound u 6 b h C) (hu : ‖u‖ = 1)
    (hw : 16 * h + 8 * b ≤ min m n) (hd : 4 * Fintype.card I * C ≤ D) :
    Joins σ Y D u := by
  obtain ⟨G, z, hp⟩ := exists_prepared (horizontal_split σ Y) hu
    ((horizontal_cost σ Y hc hu hw).trans hd)
  refine ⟨G, z, hp, fun k _ ↦ ?_⟩
  exact hp.join (side_collar σ Y false) (side_collar σ Y true)
    (collars Y m) (flat_band σ Y) k

end TNLean.PEPS.TorusPreparation
