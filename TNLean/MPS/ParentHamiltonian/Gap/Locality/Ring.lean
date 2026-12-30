/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Intervals
public import QICLean.ManyBody.Hamiltonian.Models

/-!
# Weighted cyclic intervals

Opening a ring at a cut adds at most the total width of the arcs
crossed by the cut to the peak load on a site. A good cut costs at
most the average crossing load. In particular, unit terms placed at
every cyclic shift of a length-`k` window have no spectral gap greater
than `2k - 1`. No translation invariance of the terms is needed.
These are project results.
-/

@[expose] public section

noncomputable section

open Fin.CommRing Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {N k : ℕ} [NeZero N] {T : ι → Finset V} {w : ι → ℝ}
  {e : V → Fin N} {p : ι → Fin N} {r : ι → ℕ} {b : ℝ}

/-- For an arc that does not wrap after opening the ring, a site in
its interval hull is still in the original arc. -/
private theorem mem_arc_of_no_wrap {x y j a s : Fin N}
    (hx : (x - a).val < k) (hy : (y - a).val < k)
    (hxj : x - s ≤ j) (hjy : j ≤ y - s) (hw : (a - s).val + k ≤ N) :
    (j + s - a).val < k := by
  have he (u : Fin N) (hu : (u - a).val < k) :
      (u - s).val = (a - s).val + (u - a).val := by
    rw [show u - s = (a - s) + (u - a) by abel, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have hx' : (x - s).val ≤ j.val := hxj
  have hy' : j.val ≤ (y - s).val := hjy
  rw [he x hx] at hx'
  rw [he y hy] at hy'
  have hdiff : j + s - a = ((j.val - (a - s).val : ℕ) : Fin N) := by
    rw [Nat.cast_sub (by omega : (a - s).val ≤ j.val), Fin.cast_val_eq_self,
      Fin.cast_val_eq_self]
    abel
  rw [hdiff, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

omit [Fintype V] [DecidableEq V] in
/-- An opening with small extra load, obtained by averaging over all
starting sites. -/
theorem exists_cut_le_average (p : ι → Fin N) (r : ι → ℕ) (hw : ∀ i, 0 ≤ w i) :
    ∃ s : Fin N, (∑ i with N < (p i - s).val + r i, w i) ≤
      (∑ i, ((r i - 1 : ℕ) : ℝ) * w i) / N := by
  let g (s : Fin N) := ∑ i with N < (p i - s).val + r i, w i
  obtain ⟨s, _, hs⟩ := exists_min_image univ g univ_nonempty
  refine ⟨s,
    (le_div_iff₀' (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) : 0 < (N : ℝ))).mpr ?_⟩
  have hsum : (N : ℝ) * g s ≤ ∑ t, g t := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) hs
  refine hsum.trans ?_
  simp only [g, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  let S := univ.filter fun t : Fin N ↦ N < (p i - t).val + r i
  have hc : #S ≤ #(range (r i - 1)) := by
    refine card_le_card_of_injOn (fun t : Fin N ↦ N - 1 - (p i - t).val) ?_ ?_
    · intro t ht
      have he := (mem_filter.mp ht).2
      change N < (p i - t).val + r i at he
      rw [mem_coe, mem_range]
      dsimp
      omega
    · intro t _ u _ he
      dsimp at he
      exact sub_right_injective (Fin.ext (by omega : (p i - t).val = (p i - u).val))
  rw [card_range] at hc
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw i)

/-- A ring ordering with an arbitrary choice of arc for every support.
The interval lengths and weights may both vary. -/
theorem HasTreeLayout.of_cyclic_positions (e : V → Fin N)
    (hs : ∀ i, ∀ v ∈ T i, (e v - p i).val < r i) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ j : Fin N, ∑ i with (j - p i).val < r i, w i ≤ b) :
    HasTreeLayout T w (b + (∑ i, ((r i - 1 : ℕ) : ℝ) * w i) / N) univ := by
  classical
  obtain ⟨s, hcut⟩ := exists_cut_le_average p r hw
  refine .of_positions (fun v ↦ e v - s) hw fun j ↦ ?_
  let A := univ.filter fun i ↦ (j + s - p i).val < r i
  let B := univ.filter fun i ↦ N < (p i - s).val + r i
  have hsub : positionTerms T (fun v ↦ e v - s) j ⊆ A ∪ B := by
    intro i hi
    obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := mem_positionTerms.mp hi
    apply mem_union.mpr
    by_cases h : N < (p i - s).val + r i
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,
      mem_arc_of_no_wrap (hs i u hu) (hs i v hv) hu' hv' (le_of_not_gt h)⟩)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hw i).trans ?_
  refine (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) fun i _ ↦ hw i)).trans ?_
  rw [sum_union_inter]
  exact add_le_add (hb (j + s)) hcut

/-- Any collection of range-`k` terms on the standard ring windows
admits the width `2k - 1` when the individual widths are one. -/
theorem HasTreeLayout.ringWindows (N k : ℕ) [NeZero N] :
    HasTreeLayout (fun i : Fin N ↦ (range k).image fun j : ℕ ↦ i + (j : Fin N))
      (fun _ ↦ 1) ((k : ℝ) + ((k - 1 : ℕ) : ℝ)) univ := by
  have hcount (j : Fin N) : ∑ i : Fin N with (j - i).val < k, (1 : ℝ) ≤ k := by
    have hc : #{i : Fin N | (j - i).val < k} ≤ #(range k) :=
      card_le_card_of_injOn (fun i : Fin N ↦ (j - i).val)
        (fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ he ↦ sub_right_injective (Fin.ext he))
    rw [card_range] at hc
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  have hT (i : Fin N) (v) (hv : v ∈ (range k).image fun j : ℕ ↦ i + (j : Fin N)) :
      (v - i).val < k := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    rw [add_sub_cancel_left, Fin.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (mem_range.mp hj)
  have h := of_cyclic_positions (T := fun i : Fin N ↦
    (range k).image fun j : ℕ ↦ i + (j : Fin N)) (p := id) (r := fun _ ↦ k)
    (w := fun _ ↦ 1) id hT (by simp) hcount
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N : (N : ℝ) ≠ 0)] using h

/-- Degeneracy-independent bound for all spectral gaps of a ring of
unit-width windows. The term at each starting site is arbitrary. -/
theorem Interaction.spectralCut_le_ringWindows {X : Fin N → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Φ : Interaction X (fun i : Fin N ↦ (range k).image fun j : ℕ ↦ i + (j : Fin N))}
    {E δ : ℝ} {hH : Φ.hamiltonian.IsHermitian} (h : hH.SpectralCut E δ)
    {c : Fin N → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ 1) :
    δ ≤ min (N : ℝ) ((k : ℝ) + ((k - 1 : ℕ) : ℝ)) := by
  refine le_min ?_ (spectralCut_le_of_centered_treeLayout h (by positivity) hw
    (.ringWindows N k))
  refine spectralCut_le_of_centered_treeLayout h (by positivity) hw
    (.extend .empty (empty_subset _) ?_)
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)

end ManyBody
