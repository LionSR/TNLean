/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.CylinderCrop

/-!
# Exact stabilization of cylinder marginals

Compare an observable on `d` consecutive columns with the same observable after
closing a strip. Translate it to have a collar of `r` columns on either side.
All tests that can fail to commute with it occur in both systems. The strip
exchange gives the nonzero product needed by the comparison lemma.
-/

@[expose] public section

open Matrix ManyBody

namespace TNLean.PEPS.CommutingTorus

variable {n w r d : ℕ} [NeZero n] [NeZero w] {Y α ι : Type*}
  [Fintype Y] [DecidableEq Y] [DecidableEq α] [Fintype α] [Fintype ι]
  {P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ}

omit [NeZero w] in
private theorem misses_core (hr : r ≤ n) (hd : d ≤ n) (hw : d + 2 * r ≤ w)
    (hn : w ≤ n) (x : ZMod n) (hx : ¬(x.val < w ∧ x.val + r ≤ w))
    (A : Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ)
    (B : Matrix (Fin d × Y → α) (Fin d × Y → α) ℂ) :
    Commute (placeAlong (X := fun _ ↦ α) (columns hr x) A)
      (placeAlong (X := fun _ ↦ α) (columns hd r) B) := by
  apply commute_columns
  intro a b
  have hxl := x.val_lt
  have hbl := b.isLt
  have hl : (r : ZMod n).val = r := ZMod.val_natCast_of_lt (by omega)
  rw [arc_val_of_lt hd _ _ (by omega), hl]
  by_cases ha : x.val + a.val < n
  · rw [arc_val_of_lt _ _ _ ha]; omega
  · rw [arc_val_of_le _ _ _ (le_of_not_gt ha)]; omega

omit [Fintype α] in
private theorem include_core (hd : d ≤ w) (hd' : d ≤ n)
    (hw : d + 2 * r ≤ w) (hn : w ≤ n) (A : Matrix (Fin d × Y → α) (Fin d × Y → α) ℂ) :
    placeAlong (X := fun _ ↦ α) (includeColumns hn)
      (placeAlong (X := fun _ ↦ α) (columns hd r) A) =
      placeAlong (X := fun _ ↦ α) (columns hd' r) A := by
  have hw0 := NeZero.pos w
  have hl : (r : ZMod w).val = r := ZMod.val_natCast_of_lt (by omega)
  rw [placeAlong_placeAlong, columns_include hn hd hd' _ (by omega), hl]

/-- A strip observable with a range-sized collar has exactly the same expectation
before and after closing the strip. No bound on the transverse size is used. -/
theorem close_trace_eq {hr : r ≤ w} {hr' : r ≤ n}
    (hd : d ≤ w) (hd' : d ≤ n) (hw : d + 2 * r ≤ w) (hs : w + 2 * r ≤ n)
    (hc : Compatible (ringTests hr P)) (hc' : Compatible (ringTests hr' P))
    (hu : (joint (ringTests hr P)).rank = 1) (hu' : (joint (ringTests hr' P)).rank = 1)
    (A : Matrix (Fin d × Y → α) (Fin d × Y → α) ℂ) :
    trace (joint (ringTests hr P) * placeAlong (X := fun _ ↦ α) (columns hd 0) A) =
      trace (joint (ringTests hr' P) * placeAlong (X := fun _ ↦ α) (columns hd' 0) A) := by
  have hn : w ≤ n := by omega
  let e := includeColumns (Y := Y) hn
  let B := placeAlong (X := fun _ ↦ α) (columns hd r) A
  let B' := placeAlong (X := fun _ ↦ α) (columns hd' r) A
  have hB : placeAlong (X := fun _ ↦ α) e B = B' := include_core hd hd' hw hn A
  have hov := close_overlap (show 2 * r ≤ w by omega) hs hc hc' hu'
  rw [← joint_place] at hov
  rw [trace_shift_columns hc hd r, trace_shift_columns hc' hd' r,
    trace_mul_comm (joint _), trace_mul_comm (joint _)]
  apply (hc.place e).compression_eq hc' hov (A := B')
  · rintro ⟨x, i⟩
    by_cases hx : x.val < w ∧ x.val + r ≤ w
    · right
      refine ⟨(x.val, i), ?_⟩
      rw [ringTests, ringTests, placeAlong_placeAlong, columns_include hn hr hr' _ hx.2]
    · left
      rw [← hB]
      exact (misses_core hr hd hw le_rfl x hx (P i) A).map (placeAlongHom (X := fun _ ↦ α) e)
  · rintro ⟨x, i⟩
    by_cases hx : x.val < w ∧ x.val + r ≤ w
    · right
      refine ⟨(x.val, i), ?_⟩
      have hv : (x.val : ZMod w).val = x.val := ZMod.val_natCast_of_lt hx.1
      rw [ringTests, ringTests, placeAlong_placeAlong,
        columns_include hn hr hr' (x.val : ZMod w) (by rw [hv]; exact hx.2),
        hv, ZMod.natCast_zmod_val]
    · exact .inl (misses_core hr' hd' hw hn x hx (P i) A)
  · rw [joint_place, ← hB, ← placeAlong_mul, ← placeAlong_mul, sandwich_of_rank_one hu,
      placeAlong_smul]
  · exact sandwich_of_rank_one hu' B'

variable {B : ℕ}

/-- If degeneracy is excluded at all large periods, one nonempty period suffices
for every large period. The seed period and target period can be coprime. -/
theorem all_periods_of_one (hB : 2 * r ≤ B)
    (hc : ∀ (m : ℕ) [NeZero m] (hm : B ≤ m),
      Compatible (ringTests (show r ≤ m by omega) P))
    (hr : ∀ (m : ℕ) [NeZero m] (hm : B ≤ m),
      (joint (ringTests (show r ≤ m by omega) P)).rank ≤ 1)
    (hn : B ≤ n) (hs : joint (ringTests (show r ≤ n by omega) P) ≠ 0)
    (hw : B ≤ w) : (joint (ringTests (show r ≤ w by omega) P)).rank = 1 := by
  let k := w + 2 * r + 1
  have : NeZero k := ⟨Nat.succ_ne_zero _⟩
  have hk : w + 2 * r ≤ k * n :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (NeZero.pos n))
  have hb : B ≤ k * n := by omega
  have hj := joined_ringTests (show r ≤ n by omega) (show r ≤ k * n by omega)
    (show 2 * r ≤ n by omega) P
  have he := hj.ne_zero (hc n hn) (hc _ hb) hs
  have hu := le_antisymm (hr _ hb) (one_le_rank_of_ne_zero he)
  exact le_antisymm (hr w hw) (one_le_rank_of_ne_zero
    (close_ne_zero (by omega) hk (hc w hw) (hc _ hb) hu))

/-- A fixed number of columns has an exactly stable marginal on all sufficiently
long cylinders with unique joint spaces. -/
theorem stable_columns (hB : 2 * r ≤ B)
    (hc : ∀ (m : ℕ) [NeZero m] (hm : B ≤ m),
      Compatible (ringTests (show r ≤ m by omega) P))
    (hr : ∀ (m : ℕ) [NeZero m] (hm : B ≤ m),
      (joint (ringTests (show r ≤ m by omega) P)).rank = 1)
    (hn : B ≤ n) (hw : B ≤ w) (hd : d + 2 * r ≤ n) (hd' : d + 2 * r ≤ w)
    (A : Matrix (Fin d × Y → α) (Fin d × Y → α) ℂ) :
    trace (joint (ringTests (show r ≤ n by omega) P) *
        placeAlong (X := fun _ ↦ α) (columns (show d ≤ n by omega) 0) A) =
      trace (joint (ringTests (show r ≤ w by omega) P) *
        placeAlong (X := fun _ ↦ α) (columns (show d ≤ w by omega) 0) A) := by
  let m := n + w + 2 * r + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  have hm : B ≤ m := by dsimp [m]; omega
  have hdm : d ≤ m := by dsimp [m]; omega
  exact (close_trace_eq (by omega) hdm hd (by dsimp [m]; omega)
    (hc _ hn) (hc _ hm) (hr _ hn) (hr _ hm) A).trans
    (close_trace_eq (by omega) hdm hd' (by dsimp [m]; omega)
      (hc _ hw) (hc _ hm) (hr _ hw) (hr _ hm) A).symm

end TNLean.PEPS.CommutingTorus
