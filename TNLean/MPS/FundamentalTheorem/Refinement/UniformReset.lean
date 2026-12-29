/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.PeripheralAlphabet
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.KrausMap.KrausRepresentation
import TNLean.MPS.FundamentalTheorem.Refinement.SectorEnsemble

/-!
# Exact square-root cost for the maximally mixed reset

The channel which discards its input and prepares the maximally mixed state
has Choi rank \(D^2\). A projective measurement followed by preparation in
the Fourier basis resets in two steps, with just \(D\) Kraus operators.
The word count forces this many operators in any completely positive square
root. Thus the linear dependence on dimension for full peripheral support
is optimal in order.
-/

@[expose] public section

open Matrix Finset MPTensor

namespace MPSTensor

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private theorem choiRank_uniform_reset (hd : 0 < D)
    {E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (he : ∀ Y, E Y = ((D : ℂ)⁻¹ * Y.trace) • (1 : Mat)) :
    Channel.choiRank E = D ^ 2 := by
  have hc : ChoiRectangular.choiMatrix E = ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) • 1 := by
    ext ⟨i, j⟩ ⟨a, b⟩
    rw [ChoiRectangular.choiMatrix_apply_single, he]
    by_cases hj : j = b
    · subst b
      simp [Matrix.one_apply, trace_single_eq_same]
    · simp [trace_single_eq_of_ne _ _ _ hj, Matrix.one_apply, hj]
  rw [Channel.choiRank, hc, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (by positivity)), rank_one, Fintype.card_prod, Fintype.card_fin, pow_two]

private theorem exists_reset_family (hd : 0 < D) :
    ∃ A : MPSTensor D D, IsChannel (Kraus.mapLM A) ∧
      ∀ Y, (Kraus.mapLM A ^ 2) Y = ((D : ℂ)⁻¹ * Y.trace) • (1 : Mat) := by
  obtain ⟨f, hf, ho⟩ := SectorTransport.exists_amplitudes hd
    (w := fun _ ↦ (D : ℝ)⁻¹) (fun _ ↦ by positivity)
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast] at hf ho
  let A : MPSTensor D D := fun k ↦ Matrix.of fun i j ↦ if j = k then f i k else 0
  have h (Y : Mat) (i j) : Kraus.mapLM A Y i j =
      ∑ k, Y k k * (f i k * star (f j k)) := by
    rw [Kraus.mapLM_apply, Kraus.map_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [A, Matrix.mul_apply, mul_left_comm, mul_comm, mul_assoc]
  have hdiag (Y : Mat) (i) : Kraus.mapLM A Y i i = (D : ℂ)⁻¹ * Y.trace := by
    rw [h]
    simp only [hf, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply, mul_comm]
  refine ⟨A, ⟨Kraus.isCPMap_mapLM _, fun Y ↦ ?_⟩, fun Y ↦ ?_⟩
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply, hdiag, sum_const, card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_mul]
  · ext i j
    rw [pow_two, mul_apply_eq_comp, h]
    simp only [hdiag, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [mul_assoc, mul_left_comm, ho]
    split_ifs <;> simp [mul_comm]

/-- **Sharp linear cost of the maximally mixed reset.** One tensor with
\(D\) letters realizes the reset at every length from two onward, and every
completely positive square root has Choi rank at least \(D\). -/
theorem exists_optimal_uniform_reset_tensor (hd : 0 < D) :
    ∃ A : MPSTensor D D, IsLeftCanonical A ∧
      (∀ n, 2 ≤ n → ∀ Y, (Kraus.mapLM A ^ n) Y = ((D : ℂ)⁻¹ * Y.trace) • (1 : Mat)) ∧
      Channel.choiRank (Kraus.mapLM A) = D ∧
      ∀ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ), IsCPMap F →
        F ^ 2 = Kraus.mapLM A ^ 2 → D ≤ Channel.choiRank F := by
  obtain ⟨A, hA, he⟩ := exists_reset_family hd
  have hr := choiRank_uniform_reset hd he
  refine ⟨A, kraus_sum_conjTranspose_mul_of_tp A _ (fun _ ↦ rfl) hA.tp, ?_,
    le_antisymm (Channel.choiRank_le_of_hasKrausCard ⟨A, fun _ ↦ rfl⟩)
      (le_choiRank_of_sq_full hA.cp hr), fun F hF hp ↦ le_choiRank_of_sq_full hF (hp ▸ hr)⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact he
  | succ n _ ih =>
    intro Y
    rw [pow_succ, mul_apply_eq_comp, ih, hA.tp]

end MPSTensor
