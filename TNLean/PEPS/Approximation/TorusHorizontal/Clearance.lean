/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Retained

/-!
# How much room remains in the two directions?

In a shifted slice the gap can shrink only at offset `len - 4h`.
At either vertical edge the full gap is present. There a retained
site avoiding the wedges must be near an end of the vertical
shielding rectangle.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {I : Type} {σ : Cells m h I} {Y : Rows n h}
  {i : I} {x : TorusVertex m n} {d : ℕ}

theorem Cells.available {u : ZMod m} (hu : (u - σ.mid i).val < σ.len i)
    (hd : d ≤ h) (hs : d < Nat.dist (u - σ.mid i).val (σ.len i - 4 * h)) :
    ∃ j, (u - σ.start j).val < σ.len j ∧ d ≤ depth h (σ.len j) (u - σ.start j).val := by
  have := σ.lower i
  have := σ.lower (σ.next i)
  unfold Nat.dist at hs
  rcases σ.locate i hu with ⟨hc, he⟩ | ⟨hc, he⟩
  · refine ⟨i, by omega, ?_⟩
    unfold depth
    omega
  · refine ⟨σ.next i, by omega, ?_⟩
    unfold depth
    omega

variable [Fintype I]

theorem inside_clearance (ha : x ∈ inside σ Y)
    (hx : (x.1 - σ.mid i).val < σ.len i) (hd : d ≤ h)
    (hs : d < Nat.dist (x.1 - σ.mid i).val (σ.len i - 4 * h)) :
    d ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + d < Y.len := by
  obtain ⟨j, hj, hr⟩ := Cells.available hx hd hs
  have hy := mem_rows.mp (Finset.mem_sdiff.mp ha).1
  constructor
  · by_contra! hh
    exact away ha (gap_start hj (hh.trans_le hr))
  · by_contra! hh
    exact away ha (gap_end hj hy (hh.trans (Nat.add_le_add_left hr _)))

theorem no_wedge (hw : x ∉ wedges σ Y)
    (hx : (x.1 - σ.mid i).val < σ.len i)
    (ht : h ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + h < Y.len)
    (he : (x.1 - σ.mid i).val < d ∨ σ.len i ≤ (x.1 - σ.mid i).val + d) :
    depth h (Y.len - 2 * h) ((x.2 - Y.start).val - h) ≤ d := by
  by_contra! hd
  apply hw
  rcases he with hl | hr
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      wedge_at_mid.mpr ⟨ht, Or.inl (hl.trans hd)⟩⟩
  · refine Finset.mem_biUnion.mpr ⟨σ.next i, Finset.mem_univ _,
      wedge_at_mid.mpr ⟨ht, Or.inr ?_⟩⟩
    rw [σ.mid_next, passed hx (σ.fits i)]
    omega

theorem side_clearance (ha : x ∈ inside σ Y) (hw : x ∉ wedges σ Y)
    (hx : (x.1 - σ.mid i).val < σ.len i) (hd : d < h)
    (he : (x.1 - σ.mid i).val < d ∨ σ.len i ≤ (x.1 - σ.mid i).val + d) :
    Nat.dist (x.2 - Y.start).val h ≤ d + 1 ∨
      Nat.dist (x.2 - Y.start).val (Y.len - h) ≤ d + 1 := by
  have := σ.lower i
  have ht := inside_clearance ha hx (d := h) le_rfl (by unfold Nat.dist; omega)
  have hp := no_wedge hw hx ht he
  unfold depth at hp
  unfold Nat.dist
  omega

end TNLean.PEPS.TorusHorizontal
