/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingNumber
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberGap
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberMultiplicity
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Exact excitation gaps at fixed particle number

In the interior of the band an ordinary cut has a single adjacent
spacing. At a half-turn twist the two levels touching the cut coincide.
The next spacing on either side, when present, then determines the true
gap. Flat, empty and full sectors have no excited state.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody ManyBody.Fermion Real
open scoped ComplexOrder

namespace MPSTensor

variable {N k : ℕ}

/-- Spacing across label `j` at residual half-separation `b/N`. -/
def pvbsRingSpacing (q : ℂ) (N j : ℕ) (b : ℝ) : ℝ :=
  2 * (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * sin (j * (π / N)) * sin (b / N)

/-- Consecutive mode spacings alternate between two angular separations. -/
theorem pvbsOrderedDispersion_sub (q p : ℂ) (N : ℕ) {j : ℕ} (hj : 0 < j) :
    pvbsOrderedDispersion q N p j - pvbsOrderedDispersion q N p (j - 1) =
      pvbsRingSpacing q N j (if j % 2 = 0 then pvbsRingResidual q N p
        else π - pvbsRingResidual q N p) := by
  let a := pvbsRingResidual q N p
  let b := if j % 2 = 0 then a else π - a
  have ht : cosGridAngle a N j = j * (π / N) + b / N := by
    unfold cosGridAngle b
    split <;> ring
  have hs : cosGridAngle a N (j - 1) = j * (π / N) - b / N := by
    unfold cosGridAngle b
    rw [Nat.cast_sub hj, Nat.cast_one]
    split <;> split <;> first | omega | ring
  change 1 - _ * cos (cosGridAngle a N j) - (1 - _ * cos (cosGridAngle a N (j - 1))) =
    pvbsRingSpacing q N j b
  rw [ht, hs, cos_add, cos_sub, pvbsRingSpacing]
  ring

private theorem spacing_at_cut (q : ℂ) (N k : ℕ) :
    let a := pvbsRingResidual q N ((-1) ^ k)
    (if k % 2 = 0 then a else π - a) = π - |(q ^ N).arg| := by
  dsimp only [pvbsRingResidual]
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h, (Nat.even_iff.mpr h).neg_one_pow, ite_eq_left rfl]
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)).neg_one_pow,
      ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1)]

/-- The exchange between the highest occupied and lowest empty modes
costs the product of a filling factor and a phase factor. -/
theorem pvbsRingSpacing_eq_cut (q : ℂ) (N : ℕ) (hk : 0 < k) :
    pvbsRingSpacing q N k (π - |(q ^ N).arg|) =
      pvbsOrderedDispersion q N ((-1) ^ k) k - pvbsOrderedDispersion q N ((-1) ^ k) (k - 1) := by
  rw [pvbsOrderedDispersion_sub q _ _ hk, spacing_at_cut q N k]

private theorem spacing_neighbour (q : ℂ) (N : ℕ) {j : ℕ} (hj : 0 < j)
    (hjk : j % 2 ≠ k % 2) :
    pvbsOrderedDispersion q N ((-1) ^ k) j - pvbsOrderedDispersion q N ((-1) ^ k) (j - 1) =
      pvbsRingSpacing q N j |(q ^ N).arg| := by
  rw [pvbsOrderedDispersion_sub q _ _ hj]
  have h := spacing_at_cut q N k
  dsimp only at h
  by_cases he : k % 2 = 0
  · rw [ite_eq_left he] at h
    rw [ite_eq_right (by omega : ¬ j % 2 = 0), h, sub_sub_cancel]
  rw [ite_eq_right he] at h
  rw [ite_eq_left (by omega : j % 2 = 0), sub_right_injective h]

theorem pvbsRingSpacing_pos {q : ℂ} (hq : q ≠ 0) (hk : 0 < k) (hkN : k < N)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ π) : 0 < pvbsRingSpacing q N k b := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hs : 0 < sin (k * (π / N)) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hkN) pi_pos
  have hu := sin_pos_of_pos_of_lt_pi (by positivity : 0 < b / N)
    ((div_lt_self hb hn).trans_le hb')
  unfold pvbsRingSpacing
  positivity

/-- At a half-turn boundary twist exactly two adjacent energies
coincide at each interior cut. The neighbours are separated by
explicit positive amounts whenever present. -/
theorem pvbsOrderedDispersion_double {q : ℂ} (hq : q ≠ 0) (h₀ : 0 < k) (hkN : k < N)
    (hπ : |(q ^ N).arg| = π) :
    let d := pvbsOrderedDispersion q N ((-1) ^ k)
    d (k - 1) = d k ∧ (2 ≤ k → d (k - 2) < d k) ∧ (k + 1 < N → d k < d (k + 1)) ∧
      (2 ≤ k → pvbsRingSpacing q N (k - 1) π = d k - d (k - 2)) ∧
      (k + 1 < N → pvbsRingSpacing q N (k + 1) π = d (k + 1) - d k) := by
  let d := pvbsOrderedDispersion q N ((-1) ^ k)
  have he : pvbsRingSpacing q N k (π - |(q ^ N).arg|) = d k - d (k - 1) :=
    pvbsRingSpacing_eq_cut q N h₀
  rw [hπ, sub_self, pvbsRingSpacing, zero_div, sin_zero, mul_zero] at he
  have ht : d (k - 1) = d k := (sub_eq_zero.mp he.symm).symm
  have hl (h : 2 ≤ k) : pvbsRingSpacing q N (k - 1) π = d k - d (k - 2) := by
    have h' := spacing_neighbour (k := k) q N (by omega : 0 < k - 1) (by omega)
    rw [hπ, Nat.sub_sub] at h'
    rw [← ht]
    exact h'.symm
  have hu (h : k + 1 < N) : pvbsRingSpacing q N (k + 1) π = d (k + 1) - d k := by
    have h' := spacing_neighbour (k := k) q N (by omega : 0 < k + 1) (by omega)
    rw [hπ, Nat.add_sub_cancel] at h'
    exact h'.symm
  have hl' (h : 2 ≤ k) : d (k - 2) < d k := sub_pos.mp ((hl h).symm ▸
    pvbsRingSpacing_pos hq (by omega : 0 < k - 1) (by omega : k - 1 < N) pi_pos le_rfl)
  have hu' (h : k + 1 < N) : d k < d (k + 1) := sub_pos.mp ((hu h).symm ▸
    pvbsRingSpacing_pos hq (by omega : 0 < k + 1) h pi_pos le_rfl)
  exact ⟨ht, hl', hu', hl, hu⟩

/-- At any other twist a nonflat band has strict separation at the cut. -/
theorem pvbsOrderedDispersion_lt {q : ℂ} (hq : q ≠ 0) (h₀ : 0 < k) (hkN : k < N)
    (hπ : |(q ^ N).arg| ≠ π) :
    pvbsOrderedDispersion q N ((-1) ^ k) (k - 1) < pvbsOrderedDispersion q N ((-1) ^ k) k := by
  have hpos := pvbsRingSpacing_pos hq h₀ hkN
    (sub_pos.mpr (lt_of_le_of_ne (Complex.abs_arg_le_pi _) hπ)) (sub_le_self π (abs_nonneg _))
  rw [pvbsRingSpacing_eq_cut q N h₀] at hpos
  exact sub_pos.mp hpos

/-- Ground multiplicity at a fixed particle count. -/
def pvbsRingSectorMultiplicity (q : ℂ) (N k : ℕ) : ℕ :=
  if q = 0 then N.choose k else if 0 < k ∧ k < N ∧ |(q ^ N).arg| = π then 2 else 1

variable [NeZero N]

/-- The fixed-number ground state is simple except at a flat band
or an interior half-turn crossing. The latter has exact multiplicity two. -/
theorem finrank_groundSpace_numberSector_parentRingInteraction_pvbs (q : ℂ) (hN : 2 ≤ N)
    (hk : k ≤ N) :
    Module.finrank ℂ (ManyBody.groundSpace
      (numberSector (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian k)
        (pvbsRingSectorEnergy q N k)) = pvbsRingSectorMultiplicity q N k := by
  let d := pvbsOrderedDispersion q N ((-1) ^ k)
  have hH := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian
  have hd := monotone_pvbsOrderedDispersion q ((-1) ^ k) N
  have hc := charpoly_numberSector_parentRingInteraction_pvbs q hN k
  rw [pvbsRingSectorEnergy_eq_sum q hN, pvbsRingSectorMultiplicity]
  split
  · rename_i hq
    rw [finrank_groundSpace_numberSector hH d hc 1 (Nat.zero_le k) hk le_rfl _ _,
      Nat.sub_zero, Nat.sub_zero]
    · simp [d, hq, pvbsOrderedDispersion]
    · intro i hi
      simp [d, hq, pvbsOrderedDispersion, hi]
  rename_i hq
  split
  · rename_i ht
    obtain ⟨h₀, hkN, hp⟩ := ht
    obtain ⟨he, hl, hu, _⟩ := pvbsOrderedDispersion_double hq h₀ hkN hp
    exact finrank_groundSpace_numberSector_of_double hH d hd h₀ hkN hc he hl hu
  rename_i ht
  exact finrank_groundSpace_numberSector_of_lt hH d hd hk hc fun h₀ hkN ↦
    pvbsOrderedDispersion_lt hq h₀ hkN (fun hp ↦ ht ⟨h₀, hkN, hp⟩)

/-- **Exact fixed-number excitation test for every complex parameter.**
At a half-turn twist the zero-cost exchange is skipped. Missing
neighbours cause no restriction. The condition is vacuous in a
one-dimensional sector or in a flat band. -/
theorem isGapped_numberSector_parentRingInteraction_pvbs_iff (q : ℂ) (hN : 2 ≤ N)
    (hk : k ≤ N) {γ : ℝ} :
    IsGapped (numberSector (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian k)
      (pvbsRingSectorEnergy q N k) γ ↔
    (q ≠ 0 → 0 < k → k < N →
      if |(q ^ N).arg| = π then
        (2 ≤ k → γ ≤ pvbsRingSpacing q N (k - 1) π) ∧
          (k + 1 < N → γ ≤ pvbsRingSpacing q N (k + 1) π)
      else γ ≤ pvbsRingSpacing q N k (π - |(q ^ N).arg|)) := by
  let d := pvbsOrderedDispersion q N ((-1) ^ k)
  have hd := monotone_pvbsOrderedDispersion q ((-1) ^ k) N
  have hc := charpoly_numberSector_parentRingInteraction_pvbs q hN k
  rw [pvbsRingSectorEnergy_eq_sum q hN]
  by_cases hn : q ≠ 0 ∧ 0 < k ∧ k < N
  case neg =>
    rw [isGapped_numberSector_iff d hd hk hc]
    refine iff_of_true (fun i j hi hj ↦ ?_) (fun hq h₀ hkN ↦ (hn ⟨hq, h₀, hkN⟩).elim)
    have hq : q = 0 := by by_contra hq; exact hn ⟨hq, by omega, by omega⟩
    left
    simp [d, hq, pvbsOrderedDispersion]
  obtain ⟨hq, h₀, hkN⟩ := hn
  rw [imp_iff_right hq, imp_iff_right h₀, imp_iff_right hkN]
  have he : pvbsRingSpacing q N k (π - |(q ^ N).arg|) = d k - d (k - 1) :=
    pvbsRingSpacing_eq_cut q N h₀
  split
  · rename_i hπ
    obtain ⟨ht, hl', hu', hl, hu⟩ := pvbsOrderedDispersion_double hq h₀ hkN hπ
    rw [isGapped_numberSector_iff_of_double d hd h₀ hkN hc ht hl' hu']
    exact and_congr (forall_congr' fun h ↦ by rw [hl h]) (forall_congr' fun h ↦ by rw [hu h])
  · rename_i hπ
    rw [he, isGapped_numberSector_iff_of_lt d hd h₀ hkN hc
      (pvbsOrderedDispersion_lt hq h₀ hkN hπ)]

end MPSTensor
