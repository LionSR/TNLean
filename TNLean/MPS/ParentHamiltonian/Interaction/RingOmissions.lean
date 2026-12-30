/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Interaction.RingCoordinates

/-!
# Almost full windows on a ring

For a fixed exterior point the starts of length-`L` windows avoiding
it are parametrized by `N-L` successive offsets. When `N≤2L` the
number of sites lost on shifting between two such windows is exactly
the distance between their offsets.
-/

@[expose] public section

noncomputable section

open Finset Fin.CommRing

namespace ManyBody

variable {N L : ℕ} [NeZero N] {x y a b : Fin N} {i j : Fin (N - L)}

/-- Sites inside a translated window. -/
def windowSites (hL : L ≤ N) (a : Fin N) : Finset (Fin N) :=
  univ.map (ringWindow hL a)

/-- Window starts omitting a specified site. -/
def missingStarts (hL : L ≤ N) (y : Fin N) : Finset (Fin N) :=
  univ.filter fun a ↦ y ∉ windowSites hL a

omit [NeZero N] in
theorem mem_missingStarts (hL : L ≤ N) : a ∈ missingStarts hL y ↔ y ∉ windowSites hL a := by
  simp [missingStarts]

omit [NeZero N] in
theorem card_windowSites (hL : L ≤ N) (a : Fin N) : (windowSites hL a).card = L := by
  simp [windowSites]

omit [NeZero N] in
theorem mem_missingStarts_iff (hL : L ≤ N) :
    a ∈ missingStarts hL y ↔ ∀ p, ringWindow hL a p ≠ y := by
  simp [mem_missingStarts, windowSites]

theorem mem_missingStarts_iff_offset (hL : L ≤ N) :
    a ∈ missingStarts hL y ↔ L ≤ (y - a).val := by
  rw [mem_missingStarts_iff]
  constructor
  · intro h
    by_contra! hn
    exact h ⟨(y - a).val, hn⟩ (show a + (y - a) = y by abel)
  intro h p hp
  have he : y - a = Fin.castLE hL p := by rw [← hp, ringWindow_apply, add_sub_cancel_left]
  rw [he, Fin.val_castLE] at h
  exact p.isLt.not_ge h

/-- Offset from the omitted site, in reverse order of the starts. -/
def missingStart (y : Fin N) (L : ℕ) : Fin (N - L) ↪ Fin N where
  toFun (i : Fin (N - L)) := y - (⟨L + i.val, by omega⟩ : Fin N)
  inj' i j he := by
    have hi : (⟨L + i.val, by omega⟩ : Fin N) = ⟨L + j.val, by omega⟩ :=
      sub_right_injective (b := y) he
    have h : L + i.val = L + j.val := congrArg Fin.val hi
    exact Fin.ext (Nat.add_left_cancel h)

theorem sub_missingStart_val (y : Fin N) (i : Fin (N - L)) :
    (y - missingStart y L i).val = L + i.val := by
  change (y - (y - (⟨L + i.val, by omega⟩ : Fin N))).val = _
  rw [sub_sub_cancel]

theorem map_missingStart (hL : L ≤ N) (y : Fin N) :
    univ.map (missingStart y L) = missingStarts hL y := by
  ext a
  rw [mem_missingStarts_iff_offset, mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    rw [sub_missingStart_val]
    omega
  intro ha
  refine ⟨⟨(y - a).val - L, by omega⟩, mem_univ _, ?_⟩
  apply sub_right_injective (b := y)
  exact Fin.ext ((sub_missingStart_val _ _).trans (Nat.add_sub_of_le ha))

theorem card_missingStarts (hL : L ≤ N) (y : Fin N) :
    (missingStarts hL y).card = N - L := by
  rw [← map_missingStart, card_map, card_univ, Fintype.card_fin]

theorem val_missingStart_window (hL : L ≤ N) (y : Fin N) (i : Fin (N - L)) (p : Fin L) :
    (ringWindow hL (missingStart y L i) p - y).val = N - (L + i.val) + p.val := by
  have h : missingStart y L i ∈ missingStarts hL y := by
    rw [mem_missingStarts_iff_offset, sub_missingStart_val]
    omega
  rw [val_ringWindow_sub hL ((mem_missingStarts_iff hL).mp h), sub_missingStart_val]

private theorem card_missingStart_sdiff (hL : L ≤ N) (hn : N ≤ 2 * L)
    (y : Fin N) (h : i ≤ j) :
    (windowSites hL (missingStart y L j) \ windowSites hL (missingStart y L i)).card =
      j.val - i.val := by
  let w := ringWindow hL (missingStart y L j)
  have hle : j.val - i.val ≤ L := by omega
  have he : windowSites hL (missingStart y L j) \ windowSites hL (missingStart y L i) =
      univ.map ((Fin.castLEEmb hle).trans w) := by
    ext x
    simp only [mem_sdiff, windowSites, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨⟨p, rfl⟩, hx⟩
      have hp : p.val < j.val - i.val := by
        by_contra! hh
        let q : Fin L := ⟨p.val - (j.val - i.val), by omega⟩
        apply hx
        refine ⟨q, sub_left_injective (b := y) (Fin.ext ?_)⟩
        rw [val_missingStart_window hL, val_missingStart_window hL]
        unfold q
        simp only
        omega
      exact ⟨⟨p.val, hp⟩, rfl⟩
    rintro ⟨p, rfl⟩
    refine ⟨⟨Fin.castLE hle p, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    change ringWindow hL _ q = ringWindow hL _ (Fin.castLE hle p) at hq
    have hv := congrArg (fun z : Fin N ↦ (z - y).val) hq
    simp only [val_missingStart_window, Fin.val_castLE] at hv
    omega
  rw [he, card_map, card_univ, Fintype.card_fin]

/-- Sliding a window while keeping one fixed site outside. -/
theorem card_windowSites_sdiff (hL : L ≤ N) (hn : N ≤ 2 * L)
    (y : Fin N) (i j : Fin (N - L)) :
    (windowSites hL (missingStart y L i) \ windowSites hL (missingStart y L j)).card =
      i.val - j.val + (j.val - i.val) := by
  rcases le_total j i with h | h
  · rw [card_missingStart_sdiff hL hn y h]
    omega
  have he := card_sdiff_add_card_inter (windowSites hL (missingStart y L i))
    (windowSites hL (missingStart y L j))
  have hf := card_sdiff_add_card_inter (windowSites hL (missingStart y L j))
    (windowSites hL (missingStart y L i))
  rw [card_missingStart_sdiff hL hn y h, inter_comm, card_windowSites] at hf
  rw [card_windowSites] at he
  omega

end ManyBody
