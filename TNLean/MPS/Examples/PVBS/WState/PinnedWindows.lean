/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.PinnedSine
public import TNLean.MPS.Examples.PVBS.WState.Windows

/-!
# Pinned positive vectors for ring windows

Given a movable particle, pin any one of the remaining particles
and cut the ring there. The pin is chosen from the remaining set
alone. It is unchanged by all moves of the particle in a singly
occupied window and by changes of window at a fixed particle.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

open Real

/-- The first remaining particle in the site order, with a default for empty sets. -/
def pin (S : Finset (Fin N)) : Fin N :=
  if h : S.Nonempty then S.min' h else 0

/-- Distance from the chosen pin after removing the particle at `x`. -/
def pinnedOffset (σ : Fin N → Fin 2) (x : Fin N) : ℝ :=
  (x - pin ((occupied σ).erase x)).val

theorem pinnedOffset_mem (σ : Fin N → Fin 2) (x : Fin N) :
    pinnedOffset σ x ∈ Set.Icc (0 : ℝ) N :=
  ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Fin.isLt _).le⟩

variable {a : Fin N} {i : Fin L} {σ : Fin N → Fin 2} {hN : L ≤ N}

omit [NeZero N] in
private theorem erase_restrict (w : Fin L ↪ Fin N) (hσ : σ ∘ w = singleDown i) :
    (occupied σ).erase (w i) = occupied σ \ univ.map w := by
  ext x
  by_cases h : ∃ j, w j = x
  · obtain ⟨j, rfl⟩ := h
    have he : σ (w j) = singleDown i j := congrFun hσ j
    simp [occupied, he, singleDown, w.injective.eq_iff]
  simp [h, show x ≠ w i from fun he ↦ h ⟨_, he.symm⟩]

omit [NeZero N] in
private theorem erase_extend (w : Fin L ↪ Fin N) (hσ : σ ∘ w = singleDown i)
    (j : Fin L) : (occupied (Function.extend w (singleDown j) σ)).erase (w j) =
      (occupied σ).erase (w i) := by
  rw [erase_restrict w (restrict_extend _ _ _), erase_restrict w hσ]
  ext x
  by_cases h : ∃ k, w k = x
  · obtain ⟨k, rfl⟩ := h
    simp
  simp [occupied, Function.extend_apply' _ _ _ h]

private theorem pin_outside (w : Fin L ↪ Fin N) (hσ : σ ∘ w = singleDown i)
    (hk : weight σ ≠ 1) : ∀ j, w j ≠ pin ((occupied σ).erase (w i)) := by
  have hi : w i ∈ occupied σ := by
    have he : σ (w i) = singleDown i i := congrFun hσ i
    simp [occupied, he, singleDown]
  have hne : ((occupied σ).erase (w i)).Nonempty := by
    rw [← card_pos, card_erase_of_mem hi]
    change (occupied σ).card ≠ 1 at hk
    have := card_pos.mpr (show (occupied σ).Nonempty from ⟨_, hi⟩)
    omega
  have hp : pin ((occupied σ).erase (w i)) ∈ (occupied σ).erase (w i) := by
    rw [pin, dite_eq_left hne]
    exact min'_mem _ _
  have hs := (mem_sdiff.mp (show pin ((occupied σ).erase (w i)) ∈ occupied σ \ univ.map w
    from (erase_restrict w hσ) ▸ hp)).2
  exact fun j he ↦ hs (mem_map.mpr ⟨j, mem_univ _, he⟩)

/-- At a singly occupied window, the pin lies strictly outside.
In the coordinates of the cut ring the window stays in `[1,N-1]`. -/
theorem pinnedOffset_window (hσ : σ ∘ ringWindow hN a = singleDown i)
    (hk : weight σ ≠ 1) :
    let r := pinnedOffset σ (ringWindow hN a i)
    i.val + 1 ≤ r ∧ r + L ≤ N + (i.val : ℝ) := by
  let y := pin ((occupied σ).erase (ringWindow hN a i))
  have hy := pin_outside _ hσ hk
  have hi := i.isLt
  let j : Fin L := ⟨L - 1, by omega⟩
  have he := val_ringWindow_sub hN hy j
  change (ringWindow hN a j - y).val = N - (y - a).val + (L - 1) at he
  change (i.val : ℝ) + 1 ≤ ((ringWindow hN a i - y).val : ℝ) ∧
    ((ringWindow hN a i - y).val : ℝ) + L ≤ (N : ℝ) + i.val
  rw [val_ringWindow_sub hN hy]
  exact_mod_cast (show i.val + 1 ≤ N - (y - a).val + i.val ∧
    N - (y - a).val + i.val + L ≤ N + i.val by omega)

/-- A hop in a singly occupied window is an ordinary displacement
in the coordinates of the cut ring. -/
theorem pinnedOffset_sub (hσ : σ ∘ ringWindow hN a = singleDown i)
    (hk : weight σ ≠ 1) (j : Fin L) :
    pinnedOffset (Function.extend (ringWindow hN a) (singleDown j) σ) (ringWindow hN a j) -
      pinnedOffset σ (ringWindow hN a i) = coord j - coord i := by
  rw [pinnedOffset, pinnedOffset, erase_extend _ hσ,
    val_ringWindow_sub hN (pin_outside _ hσ hk),
    val_ringWindow_sub hN (pin_outside _ hσ hk), coord_sub, Nat.cast_add, Nat.cast_add,
    add_sub_add_left_eq_sub]

/-- Positive test vector, chosen separately for each local summand. -/
def pinnedTest (u : ℝ → ℝ) (hN : L ≤ N) (a : Fin N) (σ : Fin N → Fin 2) : ℝ :=
  if h : ∃ i, σ ∘ ringWindow hN a = singleDown i then
    u (pinnedOffset σ (ringWindow hN a h.choose))
  else 1

theorem pinnedTest_pos {u : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc (0 : ℝ) N, 0 < u x)
    (hN : L ≤ N) (a : Fin N) (σ : Fin N → Fin 2) :
    0 < pinnedTest u hN a σ := by
  rw [pinnedTest]
  split
  · exact hu _ (pinnedOffset_mem _ _)
  exact one_pos

theorem pinnedTest_apply {u : ℝ → ℝ} (hσ : σ ∘ ringWindow hN a = singleDown i) :
    pinnedTest u hN a σ = u (pinnedOffset σ (ringWindow hN a i)) := by
  have he : ∃ j, σ ∘ ringWindow hN a = singleDown j := ⟨i, hσ⟩
  rw [pinnedTest, dite_eq_left he, singleDown_injective (he.choose_spec.symm.trans hσ)]

local notation "g" => (fun r ↦ sin (phase N L r))

/-- Weighted sum of the proposed moves of a single particle. -/
theorem sum_pinnedTest (hL : 2 ≤ L) (hσ : σ ∘ ringWindow hN a = singleDown i)
    (hk : weight σ ≠ 1) :
    (∑ j, profile i * profile j *
      pinnedTest g hN a (Function.extend (ringWindow hN a) (singleDown j) σ)) =
      tilted (frequency N L) (drift N L (pinnedOffset σ (ringWindow hN a i))) i *
        pinnedTest g hN a σ := by
  rw [tilted, mul_sum, sum_mul, pinnedTest_apply hσ]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pinnedTest_apply (restrict_extend _ _ _),
    sin_phase_eq hL (pinnedOffset_mem σ (ringWindow hN a i)), pinnedOffset_sub hσ hk]
  ring

end MPSTensor.WState
