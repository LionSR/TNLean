/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.CylinderTranslation
public import TNLean.PEPS.Approximation.Commuting.StripExchange

/-!
# Closing a short cylinder inside a long one

To close the first `w` columns, exchange the first `r` columns with the `r`
columns immediately after the cut. All new tests then occur among the old tests.
No old test sees both strips, and the two have identical states by translation.
The swap is therefore a nonzero overlap witness.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

variable {n w r d : ℕ} [NeZero n] [NeZero w] {Y α ι : Type*}

/-- Include the first `w` columns without identifying the edges. -/
def includeColumns (h : w ≤ n) : ZMod w × Y ↪ ZMod n × Y where
  toFun a := (a.1.val, a.2)
  inj' a b he := by
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    refine Prod.ext (ZMod.val_injective _ ?_) hy
    simpa only [ZMod.val_natCast_of_lt (a.1.val_lt.trans_le h),
      ZMod.val_natCast_of_lt (b.1.val_lt.trans_le h)] using congrArg ZMod.val hx

omit [NeZero n] in
theorem includeColumns_apply (h : w ≤ n) (x : ZMod w × Y) :
    includeColumns h x = ((x.1.val : ZMod n), x.2) := rfl

omit [NeZero n] in
/-- Placements not crossing the new cut are identical in the two geometries. -/
theorem columns_include (h : w ≤ n) (hw : r ≤ w) (hn : r ≤ n) (x : ZMod w)
    (hx : x.val + r ≤ w) :
    (columns hw (Y := Y) x).trans (includeColumns h) = columns hn x.val := by
  ext1 a
  rw [Function.Embedding.trans_apply, columns_apply, includeColumns_apply,
    columns_apply, arc_val_of_lt _ _ _ (by omega), Nat.cast_add, arc_apply hn]

omit [NeZero w] in
private theorem val_at_cut (hn : r ≤ n) (hw : w + r ≤ n) (a : Fin r) :
    (arc hn (w : ZMod n) a).val = w + a.val := by
  have ha := a.isLt
  have he : (w : ZMod n).val = w := ZMod.val_natCast_of_lt (by omega)
  rw [arc_val_of_lt _ _ _ (by omega), he]

omit [NeZero n] in
private theorem val_at_zero (hn : r ≤ n) (a : Fin r) :
    (arc hn 0 a).val = a.val := by
  rw [arc_apply, zero_add, ZMod.val_natCast_of_lt (a.isLt.trans_le hn)]

omit [NeZero w] in
private theorem distinct_strips (hn : r ≤ n) (hw : 2 * r ≤ w) (hs : w + 2 * r ≤ n)
    (a b : Fin r × Y) : columns hn 0 a ≠ columns hn w b := by
  intro he
  have hv := congrArg (fun p : ZMod n × Y ↦ p.1.val) he
  simp only [columns_apply, val_at_zero, val_at_cut hn (show w + r ≤ n by omega)] at hv
  omega

/-- A strip crossing the new cut is moved to an honest consecutive run in the
large cylinder. The columns before the cut stay fixed. -/
private theorem columns_new_seam (h : w ≤ n) (hw : 2 * r ≤ w) (hs : w + 2 * r ≤ n)
    (hr : r ≤ w) (hn : r ≤ n) (x : ZMod w) (hx : w < x.val + r) :
    ((columns hr (Y := Y) x).trans (includeColumns h)).trans
        (exchange (columns hn 0) (columns hn w) (distinct_strips hn hw hs)).toEmbedding =
      columns hn x.val := by
  have hxl := x.val_lt
  ext1 a
  rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    columns_apply, includeColumns_apply, columns_apply]
  by_cases ha : x.val + a.1.val < w
  · rw [arc_val_of_lt _ _ _ ha, exchange_outside, Nat.cast_add, arc_apply hn]
    · intro b he
      have hv := congrArg (fun p : ZMod n × Y ↦ p.1.val) he
      simp only [columns_apply, val_at_zero, ZMod.val_natCast_of_lt (ha.trans_le h)] at hv
      omega
    · intro b he
      have hv := congrArg (fun p : ZMod n × Y ↦ p.1.val) he
      simp only [columns_apply, val_at_cut hn (show w + r ≤ n by omega),
        ZMod.val_natCast_of_lt (ha.trans_le h)] at hv
      omega
  · let b : Fin r := ⟨x.val + a.1.val - w, by omega⟩
    have he : ((arc hr x a.1).val : ZMod n) = arc hn 0 b := by
      rw [arc_val_of_le _ _ _ (le_of_not_gt ha), arc_apply, zero_add]
    rw [he]
    change exchange _ _ _ (columns hn 0 (b, a.2)) = _
    rw [exchange_left, columns_apply, arc_apply, arc_apply]
    have he' : w + b.val = x.val + a.1.val := by dsimp [b]; omega
    rw [← Nat.cast_add, he', Nat.cast_add]

variable [Fintype Y] [DecidableEq Y] [DecidableEq α] [Fintype α]

/-- A coordinate check suffices for disjointness of entire column operators. -/
theorem commute_columns (hr : r ≤ n) (hd : d ≤ n) (x y : ZMod n)
    (A : Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ)
    (B : Matrix (Fin d × Y → α) (Fin d × Y → α) ℂ)
    (he : ∀ a b, (arc hr x a).val ≠ (arc hd y b).val) :
    Commute (placeAlong (X := fun _ ↦ α) (columns hr x) A)
      (placeAlong (X := fun _ ↦ α) (columns hd y) B) := by
  apply commute_placeAlong_of_disjoint
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨a, _, rfl⟩ := mem_map.mp hv
  obtain ⟨b, _, h⟩ := mem_map.mp hv'
  exact he a.1 b.1 (congrArg (fun p : ZMod n × Y ↦ p.1.val) h.symm)

omit [NeZero w] in
private theorem misses_one_strip (hn : r ≤ n) (hw : 2 * r ≤ w) (hs : w + 2 * r ≤ n)
    (x : ZMod n) (A B C : Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ) :
    Commute (placeAlong (X := fun _ ↦ α) (columns hn x) A)
        (placeAlong (X := fun _ ↦ α) (columns hn 0) B) ∨
      Commute (placeAlong (X := fun _ ↦ α) (columns hn x) A)
        (placeAlong (X := fun _ ↦ α) (columns hn w) C) := by
  by_cases hx : r ≤ x.val ∧ x.val + r ≤ n
  · left
    apply commute_columns
    intro a b
    rw [arc_val_of_lt _ _ _ (by omega), val_at_zero]
    omega
  · right
    apply commute_columns
    intro a b
    rw [val_at_cut hn (show w + r ≤ n by omega)]
    have hxl := x.val_lt
    by_cases ha : x.val + a.val < n
    · rw [arc_val_of_lt _ _ _ ha]; omega
    · rw [arc_val_of_le _ _ _ (le_of_not_gt ha)]; omega

variable [Fintype ι] {P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ}

/-- Closing the first `w` columns of a longer cylinder has nonzero success probability. -/
theorem close_overlap {hr : r ≤ w} {hn : r ≤ n}
    (hw : 2 * r ≤ w) (hs : w + 2 * r ≤ n)
    (hc : Compatible (ringTests hr P)) (hc' : Compatible (ringTests hn P))
    (hu : (joint (ringTests hn P)).rank = 1) :
    placeAlong (X := fun _ ↦ α) (includeColumns (show w ≤ n by omega))
      (joint (ringTests hr P)) * joint (ringTests hn P) ≠ 0 := by
  have h : w ≤ n := by omega
  let f := columns (Y := Y) hn 0
  let g := columns (Y := Y) hn w
  let π := exchange f g (distinct_strips hn hw hs)
  have ht : trace (joint (ringTests hn P) * sitePermOp π) ≠ 0 :=
    hc'.exchange_trace_ne_zero (distinct_strips hn hw hs) hu
      (fun i A B ↦ misses_one_strip hn hw hs i.1 (P i.2) A B)
      (trace_shift_columns hc' hn w)
  rw [← joint_place]
  apply hc'.overlap_of_move (hc.place (includeColumns h)) (sitePermOp_mem_unitary π).1 ht
  rintro ⟨x, i⟩
  refine ⟨(x.val, i), ?_⟩
  simp only [ringTests, placeAlong_placeAlong]
  by_cases hx : x.val + r ≤ w
  · left
    rw [columns_include h hr hn x hx]
  · right
    rw [sitePermOp_mul_placeAlong_mul_conjTranspose, columns_new_seam h hw hs hr hn x
      (lt_of_not_ge hx)]

/-- If the larger cylinder has a unique line, the shorter one has a nonzero joint space. -/
theorem close_ne_zero {hr : r ≤ w} {hn : r ≤ n} (hw : 2 * r ≤ w) (hs : w + 2 * r ≤ n)
    (hc : Compatible (ringTests hr P)) (hc' : Compatible (ringTests hn P))
    (hu : (joint (ringTests hn P)).rank = 1) : joint (ringTests hr P) ≠ 0 := by
  intro hz
  exact close_overlap hw hs hc hc' hu (by rw [hz, placeAlong_zero, Matrix.zero_mul])

end TNLean.PEPS.CommutingTorus
