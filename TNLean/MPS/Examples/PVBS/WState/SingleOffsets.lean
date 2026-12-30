/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.PinnedWindows
public import TNLean.Algebra.IntervalSineBound

/-!
# The possible offsets of an isolated particle

For a fixed particle, the set of its offsets in singly occupied
windows is a discrete interval. Its right endpoint bounds the
distance to a pin from below and its left endpoint bounds it from
above. This permits summing the unshifted sine ratios exactly.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

variable {σ : Fin N → Fin 2} {hL : L ≤ N} {x a : Fin N} {i j k : Fin L}

/-- Offsets in all translates in which `x` is the only particle. -/
def singleOffsets (hL : L ≤ N) (σ : Fin N → Fin 2) (x : Fin N) : Finset (Fin L) :=
  univ.filter fun i ↦ σ ∘ ringWindow hL (x - Fin.castLE hL i) = singleDown i

omit [NeZero N] in
theorem mem_singleOffsets (hL : L ≤ N) :
    i ∈ singleOffsets hL σ x ↔ σ ∘ ringWindow hL (x - Fin.castLE hL i) = singleDown i := by
  simp [singleOffsets]

theorem ringWindow_mem_singleOffsets (hL : L ≤ N) :
    i ∈ singleOffsets hL σ (ringWindow hL a i) ↔ σ ∘ ringWindow hL a = singleDown i := by
  rw [mem_singleOffsets, ringWindow_apply, add_sub_cancel_right]

theorem windowIsolated_of_mem_singleOffsets (hi : i ∈ singleOffsets hL σ x) :
    WindowIsolated hL (occupied σ) x := by
  let b := x - Fin.castLE hL i
  have he : ringWindow hL b i = x := by simp [b]
  have hs : σ ∘ ringWindow hL b = singleDown i := (mem_singleOffsets hL).mp hi
  have hu (j : Fin L) : σ (ringWindow hL b j) = if j = i then 1 else 0 := congrFun hs j
  refine ⟨?_, b, i, he, fun j hj ↦ ?_⟩
  · rw [← he]
    simp [-ringWindow_apply, occupied, hu]
  simpa [-ringWindow_apply, occupied, hu] using hj

theorem mem_singleOffsets_between (hi : i ∈ singleOffsets hL σ x)
    (hk : k ∈ singleOffsets hL σ x) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ singleOffsets hL σ x := by
  let b (l : Fin L) := x - Fin.castLE hL l
  have he (l : Fin L) : ringWindow hL (b l) l = x := by simp [b]
  have hs (l : Fin L) (hl : l ∈ singleOffsets hL σ x) :
      σ ∘ ringWindow hL (b l) = singleDown l := (mem_singleOffsets hL).mp hl
  rw [mem_singleOffsets]
  funext p
  change σ (ringWindow hL (b j) p) = _
  have hu (l : Fin L) (hl : l ∈ singleOffsets hL σ x)
      (hp : ∃ q, ringWindow hL (b j) p = ringWindow hL (b l) q) :
      σ (ringWindow hL (b j) p) = singleDown j p := by
    obtain ⟨q, hq⟩ := hp
    have hiff : q = l ↔ p = j := by
      rw [← (ringWindow hL (b l)).injective.eq_iff, ← hq, he,
        ← (ringWindow hL (b j)).injective.eq_iff, he]
    rw [hq, show σ (ringWindow hL (b l) q) = singleDown l q from congrFun (hs l hl) q]
    simp [singleDown, hiff]
  exact (ringWindow_between hL ((he j).trans (he i).symm) ((he j).trans (he k).symm)
    hij hjk p).elim (hu _ hi) (hu _ hk)

theorem pinnedOffset_of_mem_singleOffsets (hk : weight σ ≠ 1)
    (hi : i ∈ singleOffsets hL σ x) :
    i.val + 1 ≤ pinnedOffset σ x ∧ pinnedOffset σ x + L ≤ N + (i.val : ℝ) := by
  have h := pinnedOffset_window ((mem_singleOffsets hL).mp hi) hk
  simpa only [ringWindow_apply, sub_add_cancel] using h

/-- Sum over the possible placements of a fixed particle, including
a credit of half the vacuum weight for each disallowed placement. -/
theorem sum_sineRatio_singleOffsets (hL : L ≤ N) (hk : weight σ ≠ 1) (x : Fin N) :
    let s := singleOffsets hL σ x
    ∑ i ∈ s, sineRatio L (π / N) (pinnedOffset σ x) i.val ≤
      ((L : ℝ) + s.card) * uniformWeight N L / 2 := by
  intro s
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    have := uniformWeight_nonneg N L
    positivity
  let p := s.min' h
  let q := s.max' h
  have hp : p ∈ s := s.min'_mem h
  have hq : q ∈ s := s.max'_mem h
  have hpq : p ≤ q := s.min'_le _ hq
  let m := q.val + 1 - p.val
  have hm : 0 < m := by unfold m; omega
  have he : p.val + m = q.val + 1 := by unfold m; omega
  let e : Fin m ↪ Fin L := ⟨fun j ↦ ⟨p.val + j.val, by omega⟩, by
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))⟩
  have hs : s = univ.map e := by
    ext i
    rw [mem_map]
    constructor
    · intro hi
      have hu : p ≤ i := s.min'_le _ hi
      have hv : i ≤ q := s.le_max' _ hi
      exact ⟨⟨i.val - p.val, by omega⟩, mem_univ _,
        Fin.ext (show p.val + (i.val - p.val) = i.val by omega)⟩
    rintro ⟨j, _, rfl⟩
    have hv : (e j).val = p.val + j.val := rfl
    exact mem_singleOffsets_between hp hq (by omega) (by omega)
  have hr := (pinnedOffset_of_mem_singleOffsets hk hq).1
  have hn := (pinnedOffset_of_mem_singleOffsets hk hp).2
  have he' : (p.val : ℝ) + m = q.val + 1 := by exact_mod_cast he
  rw [hs, sum_map, card_map, card_univ, Fintype.card_fin]
  simp only [show ∀ j, (e j).val = p.val + j.val from fun _ ↦ rfl, Nat.cast_add]
  exact sum_sineRatio_le hm (Nat.cast_nonneg _) (by exact_mod_cast (show p.val + m ≤ L by omega))
    (by linarith) (by linarith)

end MPSTensor.WState
