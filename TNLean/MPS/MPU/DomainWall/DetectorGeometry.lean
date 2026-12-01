/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.DomainWall.TruncatedWallCreation

/-!
# Line-2108 detector geometry, list slices, and intermediate states

This module defines the endpoint spacing geometry `DetectorGeometry m` for the line-2108
prose ordering `i_0 < i_1 < ... < i_m < j_0 < j_m < ... < j_1` of arXiv:2405.00439, Section V
(`Papers/2405.00439/MPU-DW.tex`, line 2108), together with the forward and undo string
operators (`correctedForwardOp`, `correctedUndoOp`), non-dependent list-slice operations
(`sliceFn`, `wordSlice`), and the intermediate state families (`forwardState`, `undoOuterState`,
`undoFinalState`) used to prove the unconditional line-2108 anomaly detection theorem in
`FiniteGroupDetectorCorrected`.
-/

open Matrix
open scoped Matrix BigOperators

namespace MPOTensor.FiniteGroupDetector

/-! ### Line-2108 endpoint geometry -/

/-- Geometric spacing data for the line-2108 finite-group anomaly detector
`i_0 < i_1 < ... < i_m < j_0 < j_m < ... < j_1` on a periodic chain. -/
structure DetectorGeometry (m : ℕ) where
  /-- Interior buffer width absorbed into each `(K + 1)`-site effective wall. -/
  K : ℕ
  /-- Left and right buffer width of the fixed central window around `j_0`. -/
  b : ℕ
  /-- Exterior sites before `i_0`. -/
  p₀ : ℕ
  /-- Exterior sites after `j_1`. -/
  q₀ : ℕ
  /-- Positive pure-block gaps after each left wall `i_0, ..., i_m`. -/
  cL : Fin (m + 1) → ℕ
  /-- Positive pure-block gaps before each right wall `j_1, ..., j_m` (`t = 0` is `j_1`). -/
  cR : Fin m → ℕ
  /-- Every left gap is positive. -/
  hcL : ∀ r, 0 < cL r
  /-- Every right gap is positive. -/
  hcR : ∀ r, 0 < cR r

namespace DetectorGeometry

variable {m : ℕ} (G : DetectorGeometry m)

/-- Length of the `k`-th left segment (wall + gap). -/
def leftSeg (k : Fin (m + 1)) : ℕ := G.K + 1 + G.cL k

/-- Length of the `t`-th right segment (gap + wall). -/
def rightSeg (t : Fin m) : ℕ := G.cR t + (G.K + 1)

/-- Start position `i_r` of the `r`-th left wall (`0 ≤ r ≤ m`), with `leftPos (m + 1)` equal
to the start of the fixed central window. -/
def leftPos (r : ℕ) : ℕ :=
  G.p₀ + ∑ k : Fin (m + 1), if k.val < r then G.leftSeg k else 0

/-- Start of the fixed central window around `j_0`. -/
def wStart : ℕ := G.leftPos (m + 1)

/-- Total length of the fixed central window around `j_0`. -/
abbrev wLen : ℕ := G.b + (G.K + 1) + G.b

/-- Position immediately after the fixed central window around `j_0`. -/
def wEnd : ℕ := G.wStart + G.wLen

/-- Sum of right segments strictly inside the `r` outermost right walls (`t ≥ r`). -/
def rightInnerSum (r : ℕ) : ℕ :=
  ∑ t : Fin m, if r ≤ t.val then G.rightSeg t else 0

/-- Sum of the `r` outermost right segments (`t < r`). -/
def rightOuterSum (r : ℕ) : ℕ :=
  ∑ t : Fin m, if t.val < r then G.rightSeg t else 0

/-- Start of the `r`-th right-wall suffix (`wEnd + rightInnerSum r`). -/
def rightPos (r : ℕ) : ℕ := G.wEnd + G.rightInnerSum r

/-- Total length of the periodic chain. -/
def chainLen : ℕ := G.wEnd + G.rightInnerSum 0 + G.q₀

theorem leftPos_zero : G.leftPos 0 = G.p₀ := by
  simp [leftPos]

theorem leftPos_succ (r : ℕ) (hr : r < m + 1) :
    G.leftPos (r + 1) = G.leftPos r + G.leftSeg ⟨r, hr⟩ := by
  simp only [leftPos, add_assoc]
  congr 1
  have hsplit : ∀ k : Fin (m + 1),
      (if k.val < r + 1 then G.leftSeg k else 0) =
        (if k.val < r then G.leftSeg k else 0) +
          (if k = ⟨r, hr⟩ then G.leftSeg k else 0) := fun k ↦ by
    by_cases h1 : k.val < r
    · have h2 : k.val < r + 1 := by omega
      have h3 : k ≠ ⟨r, hr⟩ := fun he ↦ by simp [he] at h1
      simp [h1, h2, h3]
    · by_cases h3 : k = ⟨r, hr⟩
      · subst h3; simp
      · have h2 : ¬ k.val < r + 1 := fun hlt ↦ h3 (Fin.ext (show k.val = r by omega))
        simp [h1, h2, h3]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

theorem leftPos_mono : Monotone G.leftPos := by
  intro a b hab
  simp only [leftPos]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦ ?_) _
  split_ifs <;> omega

theorem leftPos_le_wStart {r : ℕ} (hr : r ≤ m + 1) : G.leftPos r ≤ G.wStart :=
  G.leftPos_mono hr

theorem rightInnerSum_add_outer (r : ℕ) :
    G.rightInnerSum r + G.rightOuterSum r = G.rightInnerSum 0 := by
  simp only [rightInnerSum, rightOuterSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> omega

theorem rightInnerSum_self : G.rightInnerSum m = 0 :=
  Finset.sum_eq_zero fun t _ ↦ by simp [show ¬ m ≤ t.val by omega]

theorem rightOuterSum_zero : G.rightOuterSum 0 = 0 := by
  simp [rightOuterSum]

theorem rightOuterSum_self : G.rightOuterSum m = G.rightInnerSum 0 := by
  have h := G.rightInnerSum_add_outer m
  rw [G.rightInnerSum_self, zero_add] at h
  exact h

theorem rightInnerSum_eq_succ_add (r : ℕ) (hr : r < m) :
    G.rightInnerSum r = G.rightInnerSum (r + 1) + G.rightSeg ⟨r, hr⟩ := by
  simp only [rightInnerSum]
  have hsplit : ∀ t : Fin m,
      (if r ≤ t.val then G.rightSeg t else 0) =
        (if r + 1 ≤ t.val then G.rightSeg t else 0) +
          (if t = ⟨r, hr⟩ then G.rightSeg t else 0) := fun t ↦ by
    by_cases h1 : r + 1 ≤ t.val
    · have h2 : r ≤ t.val := by omega
      have h3 : t ≠ ⟨r, hr⟩ := fun he ↦ by simp [he] at h1
      simp [h1, h2, h3]
    · by_cases h3 : t = ⟨r, hr⟩
      · subst h3; simp
      · have h2 : ¬ r ≤ t.val := fun hle ↦ h3 (Fin.ext (show t.val = r by omega))
        simp [h1, h2, h3]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

theorem rightOuterSum_succ (r : ℕ) (hr : r < m) :
    G.rightOuterSum (r + 1) = G.rightOuterSum r + G.rightSeg ⟨r, hr⟩ := by
  have h1 := G.rightInnerSum_add_outer r
  have h2 := G.rightInnerSum_add_outer (r + 1)
  have h3 := G.rightInnerSum_eq_succ_add r hr
  omega

theorem rightPos_add_outer (r : ℕ) :
    G.rightPos r + (G.rightOuterSum r + G.q₀) = G.chainLen := by
  have h := G.rightInnerSum_add_outer r
  simp only [rightPos, chainLen]
  omega

theorem rightPos_eq_succ_add (r : ℕ) (hr : r < m) :
    G.rightPos r = G.rightPos (r + 1) + G.cR ⟨r, hr⟩ + (G.K + 1) := by
  have h := G.rightInnerSum_eq_succ_add r hr
  simp only [rightPos, rightSeg] at h ⊢
  omega

theorem rightPos_self : G.rightPos m = G.wEnd := by
  simp [rightPos, rightInnerSum_self]

/-- Interior middle length for `F 0` on `[i_0, j_0]`. -/
def f0MidLen : ℕ := G.cL ⟨0, Nat.zero_lt_succ m⟩ + (G.wStart - G.leftPos 1) + G.b

theorem f0MidLen_pos : 0 < G.f0MidLen := by
  have h := G.hcL ⟨0, Nat.zero_lt_succ m⟩
  simp only [f0MidLen]
  omega

theorem f0_eq :
    G.leftPos 0 + 1 + (G.K + G.f0MidLen + G.K) + 1 + (G.b + G.rightInnerSum 0 + G.q₀) =
      G.chainLen := by
  have h1 : G.leftPos 1 = G.leftPos 0 + G.leftSeg ⟨0, Nat.zero_lt_succ m⟩ :=
    G.leftPos_succ 0 (Nat.zero_lt_succ m)
  have h2 := G.leftPos_le_wStart (r := 1) (by omega)
  simp only [f0MidLen, leftSeg, wEnd, wLen, chainLen] at h1 h2 ⊢
  omega

/-- Left interior gap for `F (r + 1)` (`r < m`). -/
def fStepLeftGap (r : ℕ) (hr : r < m) : ℕ :=
  G.cL ⟨r + 1, by omega⟩ + (G.wStart - G.leftPos (r + 2))

theorem fStepLeftGap_pos (r : ℕ) (hr : r < m) : 0 < G.fStepLeftGap r hr := by
  have h := G.hcL ⟨r + 1, by omega⟩
  simp only [fStepLeftGap]
  omega

/-- Right interior gap for `F (r + 1)` (`r < m`). -/
def fStepRightGap (r : ℕ) (hr : r < m) : ℕ :=
  G.rightInnerSum (r + 1) + G.cR ⟨r, hr⟩

theorem fStepRightGap_pos (r : ℕ) (hr : r < m) : 0 < G.fStepRightGap r hr := by
  have h := G.hcR ⟨r, hr⟩
  simp only [fStepRightGap]
  omega

theorem fStep_eq (r : ℕ) (hr : r < m) :
    G.leftPos (r + 1) + 1 +
        (G.K + G.fStepLeftGap r hr + G.wLen + (G.fStepRightGap r hr + G.K)) +
        1 + (G.rightOuterSum r + G.q₀) = G.chainLen := by
  have h1 : G.leftPos (r + 2) = G.leftPos (r + 1) + G.leftSeg ⟨r + 1, by omega⟩ :=
    G.leftPos_succ (r + 1) (by omega)
  have h2 := G.leftPos_le_wStart (r := r + 2) (by omega)
  have h3 := G.rightPos_add_outer r
  have h4 := G.rightPos_eq_succ_add r hr
  simp only [fStepLeftGap, fStepRightGap, leftSeg, rightPos, wEnd, chainLen] at h1 h2 h3 h4 ⊢
  omega

/-- Middle length for the inner undo operator `D 0` on `[i_m, j_0]`. -/
def d0MidLen : ℕ := G.cL ⟨m, Nat.lt_succ_self m⟩ + G.b

theorem d0MidLen_pos : 0 < G.d0MidLen := by
  have h := G.hcL ⟨m, Nat.lt_succ_self m⟩
  simp only [d0MidLen]
  omega

theorem d0_eq :
    G.leftPos m + 1 + (G.K + G.d0MidLen + G.K) + 1 + (G.b + G.rightInnerSum 0 + G.q₀) =
      G.chainLen := by
  have h1 := G.leftPos_succ m (Nat.lt_succ_self m)
  simp only [d0MidLen, leftSeg, wStart, wEnd, wLen, chainLen] at h1 ⊢
  omega

/-- Middle length for the outer undo operator `D (m - t)` on `[i_t, j_{t + 1}]` (`t < m`). -/
def dOuterMidLen (t : ℕ) (ht : t < m) : ℕ :=
  G.cL ⟨t, by omega⟩ + (G.wStart - G.leftPos (t + 1)) + G.wLen +
    G.rightInnerSum (t + 1) + G.cR ⟨t, ht⟩

theorem dOuterMidLen_pos (t : ℕ) (ht : t < m) : 0 < G.dOuterMidLen t ht := by
  have h := G.hcL ⟨t, by omega⟩
  simp only [dOuterMidLen]
  omega

theorem dOuter_eq (t : ℕ) (ht : t < m) :
    G.leftPos t + 1 + (G.K + G.dOuterMidLen t ht + G.K) + 1 + (G.rightOuterSum t + G.q₀) =
      G.chainLen := by
  have h1 := G.leftPos_succ t (by omega)
  have h2 := G.leftPos_le_wStart (r := t + 1) (by omega)
  have h3 := G.rightPos_add_outer t
  have h4 := G.rightPos_eq_succ_add t ht
  simp only [dOuterMidLen, leftSeg, rightPos, wEnd, chainLen] at h1 h2 h3 h4 ⊢
  omega

end DetectorGeometry

/-! ### Line-2108 forward and undo string operators -/

section Operators

variable {d D₁ : ℕ}

/-- The `r`-th forward operator of the line-2108 detector (`F 0` on `[i_0, j_0]`,
`F (r + 1)` on `[i_{r + 1}, j_{r + 1}]` for `r < m`). -/
noncomputable def correctedForwardOp (T : MPOTensor d D₁)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin D₁) (Fin 1) ℂ)
    {m : ℕ} (G : DetectorGeometry m) :
    ℕ → Matrix (Fin G.chainLen → Fin d) (Fin G.chainLen → Fin d) ℂ
  | 0 => stringOperator T EL ER (G.leftPos 0) (G.K + G.f0MidLen + G.K)
      (G.b + G.rightInnerSum 0 + G.q₀) G.f0_eq
  | r + 1 =>
      if hr : r < m then
        stringOperator T EL ER (G.leftPos (r + 1))
          (G.K + G.fStepLeftGap r hr + G.wLen + (G.fStepRightGap r hr + G.K))
          (G.rightOuterSum r + G.q₀) (G.fStep_eq r hr)
      else 1

/-- The `s`-th undo operator of the line-2108 detector (`D 0` on `[i_m, j_0]`,
`D s` on `[i_{m - s}, j_{m + 1 - s}]` for `1 ≤ s ≤ m`). -/
noncomputable def correctedUndoOp (T : MPOTensor d D₁)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin D₁) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin D₁) (Fin 1) ℂ)
    {m : ℕ} (G : DetectorGeometry m) :
    ℕ → Matrix (Fin G.chainLen → Fin d) (Fin G.chainLen → Fin d) ℂ
  | 0 => stringOperator T EL ER (G.leftPos m) (G.K + G.d0MidLen + G.K)
      (G.b + G.rightInnerSum 0 + G.q₀) G.d0_eq
  | s + 1 =>
      if hs : s < m then
        stringOperator T EL ER (G.leftPos (m - 1 - s))
          (G.K + G.dOuterMidLen (m - 1 - s) (by omega) + G.K)
          (G.rightOuterSum (m - 1 - s) + G.q₀) (G.dOuter_eq (m - 1 - s) (by omega))
      else 1

end Operators

/-! ### Non-dependent list-slice operations -/

section ListSlices

variable {d : ℕ}

/-- Extract a length-`n` configuration from the slice `[pos, pos + n)` of a list, falling back
to `⟨0, hd⟩` out of bounds so that no length proof appears in the term. -/
def sliceFn (hd : 0 < d) (n : ℕ) (w : List (Fin d)) (pos : ℕ) : Fin n → Fin d :=
  fun i ↦ w.getD (pos + i.val) ⟨0, hd⟩

/-- Evaluate an MPS tensor word along the contiguous slice `[pos, pos + len)` of a list. -/
noncomputable def wordSlice {D' : ℕ} (B : MPSTensor d D')
    (w : List (Fin d)) (pos len : ℕ) : Matrix (Fin D') (Fin D') ℂ :=
  Kraus.evalWord B ((w.drop pos).take len)

theorem ofFn_fin_snoc {K : ℕ} (μ : Fin K → Fin d) (b : Fin d) :
    List.ofFn (Fin.snoc μ b) = List.ofFn μ ++ [b] := by
  refine List.ext_getElem (by simp) fun idx hidx _ ↦ ?_
  simp only [List.length_ofFn] at hidx
  by_cases hlt : idx < K
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
    simpa [Fin.castSucc] using Fin.snoc_castSucc (α := fun _ ↦ Fin d) b μ ⟨idx, hlt⟩
  · have heq : idx = K := by omega
    subst heq
    rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
    simpa [Fin.last] using Fin.snoc_last (α := fun _ ↦ Fin d) b μ

theorem wordSlice_add {D' : ℕ} (B : MPSTensor d D') (w : List (Fin d)) (pos a b : ℕ) :
    wordSlice B w pos (a + b) = wordSlice B w pos a * wordSlice B w (pos + a) b := by
  simp only [wordSlice, ← Kraus.evalWord_append]
  congr 1
  rw [List.take_add, List.drop_drop]

theorem wordSlice_full {D' : ℕ} (B : MPSTensor d D') (w : List (Fin d)) :
    wordSlice B w 0 w.length = Kraus.evalWord B w := by
  simp [wordSlice]

theorem sliceFn_append_left (hd : 0 < d) (n : ℕ) (u v : List (Fin d)) (pos : ℕ)
    (hu : pos + n ≤ u.length) :
    sliceFn hd n (u ++ v) pos = sliceFn hd n u pos := by
  funext i
  have h1 : pos + i.val < u.length := by omega
  have h2 : pos + i.val < (u ++ v).length := by simp; omega
  simp only [sliceFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some]
  exact List.getElem_append_left h1

theorem sliceFn_drop (hd : 0 < d) (n : ℕ) (w : List (Fin d)) (k pos : ℕ) :
    sliceFn hd n (w.drop k) pos = sliceFn hd n w (k + pos) := by
  funext i
  simp only [sliceFn, List.getD_eq_getElem?_getD, List.getElem?_drop, add_assoc]

theorem wordSlice_append_left {D' : ℕ} (B : MPSTensor d D')
    (u v : List (Fin d)) (pos len : ℕ) (hu : pos + len ≤ u.length) :
    wordSlice B (u ++ v) pos len = wordSlice B u pos len := by
  simp only [wordSlice]
  congr 1
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem wordSlice_append_right {D' : ℕ} (B : MPSTensor d D')
    (u v : List (Fin d)) (pos len : ℕ) (hu : u.length ≤ pos) :
    wordSlice B (u ++ v) pos len = wordSlice B v (pos - u.length) len := by
  simp only [wordSlice]
  congr 1
  rw [List.drop_append, List.drop_eq_nil_of_le hu, List.nil_append]

theorem wordSlice_mid_ofFn_of_eq {D' : ℕ} (B : MPSTensor d D') {n : ℕ}
    (u : List (Fin d)) (σ : Fin n → Fin d) (v : List (Fin d)) {pos : ℕ} (hpos : pos = u.length) :
    wordSlice B (u ++ List.ofFn σ ++ v) pos n = Kraus.evalWord B (List.ofFn σ) := by
  subst hpos
  rw [List.append_assoc, wordSlice_append_right _ _ _ _ _ le_rfl, Nat.sub_self,
    wordSlice_append_left _ _ _ _ _ (by simp), wordSlice, List.drop_zero,
    List.take_of_length_le (by simp)]

theorem wordSlice_mid_singleton_of_eq {D' : ℕ} (B : MPSTensor d D')
    (u : List (Fin d)) (a : Fin d) (v : List (Fin d)) {pos : ℕ} (hpos : pos = u.length) :
    wordSlice B (u ++ [a] ++ v) pos 1 = B a := by
  subst hpos
  rw [List.append_assoc, wordSlice_append_right _ _ _ _ _ le_rfl, Nat.sub_self,
    wordSlice_append_left _ _ _ _ _ (by simp)]
  simp [wordSlice]

theorem sliceFn_mid_ofFn_of_eq (hd : 0 < d) {n : ℕ}
    (u : List (Fin d)) (σ : Fin n → Fin d) (v : List (Fin d)) {pos : ℕ} (hpos : pos = u.length) :
    sliceFn hd n (u ++ List.ofFn σ ++ v) pos = σ := by
  subst hpos
  funext i
  have hlt : u.length + i.val < (u ++ List.ofFn σ ++ v).length := by simp; omega
  simp only [sliceFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
  simp

theorem sliceFn_cons_mid_of_eq (hd : 0 < d) {K : ℕ}
    (u : List (Fin d)) (a : Fin d) (μ : Fin K → Fin d) (v : List (Fin d))
    {pos : ℕ} (hpos : pos = u.length) :
    sliceFn hd (K + 1) (u ++ [a] ++ List.ofFn μ ++ v) pos = Fin.cons a μ := by
  have heq : u ++ [a] ++ List.ofFn μ ++ v = u ++ List.ofFn (Fin.cons a μ) ++ v := by
    simp [List.ofFn_succ, List.append_assoc]
  rw [heq]
  exact sliceFn_mid_ofFn_of_eq hd u (Fin.cons a μ) v hpos

theorem sliceFn_snoc_mid_of_eq (hd : 0 < d) {K : ℕ}
    (u : List (Fin d)) (μ : Fin K → Fin d) (b : Fin d) (v : List (Fin d))
    {pos : ℕ} (hpos : pos = u.length) :
    sliceFn hd (K + 1) (u ++ List.ofFn μ ++ [b] ++ v) pos = Fin.snoc μ b := by
  have heq : u ++ List.ofFn μ ++ [b] ++ v = u ++ List.ofFn (Fin.snoc μ b) ++ v := by
    rw [ofFn_fin_snoc]
    simp [List.append_assoc]
  rw [heq]
  exact sliceFn_mid_ofFn_of_eq hd u (Fin.snoc μ b) v hpos

theorem ofFn_sliceFn (hd : 0 < d) (n : ℕ) (w : List (Fin d)) (pos : ℕ) (h : pos + n ≤ w.length) :
    List.ofFn (sliceFn hd n w pos) = (w.drop pos).take n := by
  refine List.ext_getElem (by simp; omega) fun idx hidx _ ↦ ?_
  have hlt : pos + idx < w.length := by simp at hidx; omega
  simp [sliceFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

end ListSlices

end MPOTensor.FiniteGroupDetector

/-! ### Intermediate states for the line-2108 detector -/

namespace MPOTensor.GroupFamily.BlockActionData

open MPOTensor.FiniteGroupDetector

variable {d : ℕ} {G : Type} {X : Type*} [Group G] {F : GroupFamily G (Fin d)}
  [MulAction G X] {D : X → ℕ} {A : (x : X) → MPSTensor d (D x)}
  (ad : BlockActionData F A)

section States

theorem pow_succ_comm (g : G) (r : ℕ) (x : X) : g ^ (r + 1) • x = g ^ r • (g • x) := by
  rw [pow_succ, mul_smul]

theorem pow_m_succ_eq {g : G} {m : ℕ} (hg : g ^ m = 1) (x : X) : g • x = g ^ (m + 1) • x := by
  rw [pow_succ', hg, mul_one]

theorem castIndex_mul_wordSlice {a b : X} (e : a = b) (w : List (Fin d)) (pos len : ℕ) :
    castIndex D e * wordSlice (A a) w pos len * castIndex D e.symm = wordSlice (A b) w pos len :=
  castIndex_evalWord (A := A) e _

theorem castIndex_mul_effectiveLeftWall (g : G) {a b : X} (e : a = b)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ) (K : ℕ)
    (σ : Fin (K + 1) → Fin d) :
    ad.effectiveLeftWall g a EL K σ =
      castIndex D e.symm * ad.effectiveLeftWall g b EL K σ *
        castIndex D (congrArg (g • ·) e) := by
  subst e
  simp

/-- Left wall-prefix product covering `[0, geom.leftPos r)` (`r` left walls `i_0, ..., i_{r - 1}`
and their trailing gaps). -/
noncomputable def leftWallPrefix (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) :
    ∀ (r : ℕ), r ≤ m + 1 → List (Fin d) → Matrix (Fin (D x)) (Fin (D (g ^ r • x))) ℂ
  | 0, _, w => wordSlice (A x) w 0 geom.p₀ * castIndex D (pow_zero_smul_eq g x)
  | r + 1, hr, w =>
      leftWallPrefix hd g x EL geom r (by omega) w *
        (ad.effectiveLeftWall g (g ^ r • x) EL geom.K (sliceFn hd (geom.K + 1) w (geom.leftPos r)) *
          castIndex D (pow_succ'_smul_eq g r x).symm) *
        wordSlice (A (g ^ (r + 1) • x)) w (geom.leftPos r + (geom.K + 1)) (geom.cL ⟨r, by omega⟩)

theorem leftWallPrefix_append (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) :
    ∀ (r : ℕ) (hr : r ≤ m + 1) (u v : List (Fin d)), geom.leftPos r ≤ u.length →
      ad.leftWallPrefix hd g x EL geom r hr (u ++ v) = ad.leftWallPrefix hd g x EL geom r hr u
  | 0, _, u, v, hu => by
      simp only [leftWallPrefix]
      rw [wordSlice_append_left _ _ _ _ _ (by simpa [DetectorGeometry.leftPos_zero] using hu)]
  | r + 1, hr, u, v, hu => by
      have hpos := geom.leftPos_succ r (by omega)
      simp only [leftWallPrefix]
      rw [leftWallPrefix_append hd g x EL geom r (by omega) u v (by omega),
        sliceFn_append_left hd _ _ _ _ (by simp only [DetectorGeometry.leftSeg] at hpos; omega),
        wordSlice_append_left _ _ _ _ _ (by simp only [DetectorGeometry.leftSeg] at hpos; omega)]

/-- Right wall-suffix product covering a suffix of length at least `geom.rightOuterSum r + geom.q₀`
(`r` right walls `j_r, ..., j_1` with their leading gaps, followed by `q₀`). -/
noncomputable def rightWallSuffix (hd : 0 < d) (g : G) (x : X)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) :
    ∀ (r : ℕ), r ≤ m → List (Fin d) → Matrix (Fin (D (g ^ r • x))) (Fin (D x)) ℂ
  | 0, _, w => castIndex D (pow_zero_smul_eq g x).symm * wordSlice (A x) w 0 geom.q₀
  | r + 1, hr, w =>
      wordSlice (A (g ^ (r + 1) • x)) w 0 (geom.cR ⟨r, by omega⟩) *
        (castIndex D (pow_succ'_smul_eq g r x) *
          ad.effectiveRightWall g (g ^ r • x) ER geom.K
            (sliceFn hd (geom.K + 1) w (geom.cR ⟨r, by omega⟩))) *
        rightWallSuffix hd g x ER geom r (by omega) (w.drop (geom.rightSeg ⟨r, by omega⟩))

/-- The `r`-th forward state `v r` (`0 ≤ r ≤ m`), carrying `r + 1` left walls `i_0, ..., i_r`,
`centralActIter ... r` on the fixed central window `W`, and `r` right walls `j_r, ..., j_1`. -/
noncomputable def forwardState (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) (r : ℕ) (hr : r ≤ m)
    (σ : Fin geom.chainLen → Fin d) : ℂ :=
  let w := List.ofFn σ
  (ad.leftWallPrefix hd g x EL geom (r + 1) (by omega) w *
    wordSlice (A (g ^ (r + 1) • x)) w (geom.leftPos (r + 1)) (geom.wStart - geom.leftPos (r + 1)) *
    (castIndex D (pow_succ_comm g r x).symm *
      ad.centralActIter g (g • x) x
        (bufferedWindow A (g • x) x (bL := geom.b) (bR := geom.b)
          (ad.effectiveRightWall g x ER geom.K)) r
        (sliceFn hd geom.wLen w geom.wStart)) *
    wordSlice (A (g ^ r • x)) w geom.wEnd (geom.rightInnerSum r) *
    ad.rightWallSuffix hd g x ER geom r hr (w.drop (geom.rightPos r))).trace

/-- The undo state with `t` concentric outer pairs `[i_0, j_1], ..., [i_{t - 1}, j_t]` and pure
`A (g ^ t • x)` inside `[i_t, j_t)` (`0 ≤ t ≤ m`). -/
noncomputable def undoOuterState (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) (t : ℕ) (ht : t ≤ m)
    (σ : Fin geom.chainLen → Fin d) : ℂ :=
  let w := List.ofFn σ
  (ad.leftWallPrefix hd g x EL geom t (by omega) w *
    wordSlice (A (g ^ t • x)) w (geom.leftPos t) (geom.rightPos t - geom.leftPos t) *
    ad.rightWallSuffix hd g x ER geom t ht (w.drop (geom.rightPos t))).trace

/-- The target undo state `w 0`: `m` concentric outer pairs plus the inner pair `[i_m, j_0]`. -/
noncomputable def undoFinalState (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) (hg : g ^ m = 1)
    (σ : Fin geom.chainLen → Fin d) : ℂ :=
  let w := List.ofFn σ
  (ad.leftWallPrefix hd g x EL geom (m + 1) le_rfl w *
    (castIndex D (pow_m_succ_eq hg x) *
      bufferedWindow A (g • x) x (bL := geom.b) (bR := geom.b)
        (ad.effectiveRightWall g x ER geom.K)
        (sliceFn hd geom.wLen w geom.wStart) *
      castIndex D (pow_m_smul_eq hg x)) *
    ad.rightWallSuffix hd g x ER geom m le_rfl (w.drop (geom.rightPos m))).trace

/-- At `t = 0`, `undoOuterState` reduces identically to `MPTensor.mpv (A x)`. -/
theorem undoOuterState_zero (hd : 0 < d) (g : G) (x : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) :
    ad.undoOuterState hd g x EL ER geom 0 (Nat.zero_le m) = MPTensor.mpv (A x) := by
  funext σ
  simp only [undoOuterState, leftWallPrefix, rightWallSuffix]
  have h0 : geom.leftPos 0 = geom.p₀ := geom.leftPos_zero
  have hr0 : geom.rightPos 0 + geom.q₀ = geom.chainLen := by
    have := geom.rightPos_add_outer 0
    simpa [DetectorGeometry.rightOuterSum_zero] using this
  have hle : geom.p₀ ≤ geom.rightPos 0 := by
    have := geom.leftPos_le_wStart (r := 0) (Nat.zero_le _)
    simp only [DetectorGeometry.rightPos, DetectorGeometry.wEnd, h0] at this ⊢
    omega
  have hmid : castIndex D (pow_zero_smul_eq g x) *
      wordSlice (A (g ^ 0 • x)) (List.ofFn σ) (geom.leftPos 0) (geom.rightPos 0 - geom.leftPos 0) *
      castIndex D (pow_zero_smul_eq g x).symm =
      wordSlice (A x) (List.ofFn σ) geom.p₀ (geom.rightPos 0 - geom.p₀) := by
    rw [h0]
    exact castIndex_mul_wordSlice (A := A) (pow_zero_smul_eq g x) _ _ _
  have htail : wordSlice (A x) ((List.ofFn σ).drop (geom.rightPos 0)) 0 geom.q₀ =
      wordSlice (A x) (List.ofFn σ) (geom.rightPos 0) geom.q₀ := by
    simp [wordSlice]
  rw [htail]
  have hprod :
      wordSlice (A x) (List.ofFn σ) 0 geom.p₀ * castIndex D (pow_zero_smul_eq g x) *
        wordSlice (A (g ^ 0 • x)) (List.ofFn σ) (geom.leftPos 0)
          (geom.rightPos 0 - geom.leftPos 0) *
        (castIndex D (pow_zero_smul_eq g x).symm *
          wordSlice (A x) (List.ofFn σ) (geom.rightPos 0) geom.q₀) =
      wordSlice (A x) (List.ofFn σ) 0 geom.chainLen := by
    calc _ = wordSlice (A x) (List.ofFn σ) 0 geom.p₀ *
            (castIndex D (pow_zero_smul_eq g x) *
              wordSlice (A (g ^ 0 • x)) (List.ofFn σ) (geom.leftPos 0)
                (geom.rightPos 0 - geom.leftPos 0) *
              castIndex D (pow_zero_smul_eq g x).symm) *
            wordSlice (A x) (List.ofFn σ) (geom.rightPos 0) geom.q₀ := by
          simp only [Matrix.mul_assoc]
      _ = wordSlice (A x) (List.ofFn σ) 0 (geom.p₀ + (geom.rightPos 0 - geom.p₀)) *
            wordSlice (A x) (List.ofFn σ) (geom.rightPos 0) geom.q₀ := by
          rw [hmid, wordSlice_add, zero_add]
      _ = wordSlice (A x) (List.ofFn σ) 0 (geom.rightPos 0 + geom.q₀) := by
          rw [Nat.add_sub_of_le hle, wordSlice_add, zero_add]
      _ = _ := by rw [hr0]
  rw [hprod]
  have hfull : wordSlice (A x) (List.ofFn σ) 0 geom.chainLen =
      Kraus.evalWord (A x) (List.ofFn σ) := by
    simpa only [List.length_ofFn] using wordSlice_full (A x) (List.ofFn σ)
  rw [hfull, MPTensor.mpv_eq, MPTensor.coeff]

/-- At `r = m` (when `g ^ m = 1` and `geom.b` exceeds the central-window collapse threshold),
`forwardState m` equals `(cyclicInvariant fd.omega g m)⁻¹` times `undoFinalState`,
independently of the endpoint tensors `(EL, ER)`. -/
theorem forwardState_m_eq_smul_undoFinalState
    (fd : FusionData F) (hF : F.IsNormalRepresentation) (hd : 0 < d)
    (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    {g : G} {m : ℕ} (hg : g ^ m = 1) (x : X) :
    ∃ B₀ : ℕ, ∀ (geom : DetectorGeometry m), B₀ ≤ geom.b →
      ∀ (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
        (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ),
        ad.forwardState hd g x EL ER geom m le_rfl =
          (((ScalarThreeCochain.cyclicInvariant fd.omega g m)⁻¹ : ℂˣ) : ℂ) •
            ad.undoFinalState hd g x EL ER geom hg := by
  obtain ⟨B₀, hB₀⟩ :=
    ad.exists_centralActIter_eq_inv_cyclicInvariant fd hF hd hone hA hD hperm hg x
  refine ⟨B₀, fun geom hb EL ER ↦ funext fun σ ↦ ?_⟩
  simp only [forwardState, undoFinalState, Pi.smul_apply, smul_eq_mul]
  have hmid0 : geom.wStart - geom.leftPos (m + 1) = 0 := by simp [DetectorGeometry.wStart]
  have hr0 : geom.rightInnerSum m = 0 := geom.rightInnerSum_self
  rw [hmid0, hr0]
  simp only [wordSlice, List.take_zero, Kraus.evalWord_nil, Matrix.mul_one]
  rw [hB₀ hb hb (ad.effectiveRightWall g x ER geom.K)
    (sliceFn hd geom.wLen (List.ofFn σ) geom.wStart)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 2
  simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc]

end States

end MPOTensor.GroupFamily.BlockActionData
