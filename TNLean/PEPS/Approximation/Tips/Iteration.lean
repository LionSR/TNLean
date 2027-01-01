/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.CellIncrease
public import TNLean.PEPS.Approximation.Tips.Precision
import TNLean.PEPS.Approximation.Information.AngularResetWidthFromCellInformation
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Descending one scale

Starting with an exponentially small bound at `2s`, pay for the
additional cells, reset, and add back only the information of the
old sites. The constants are fixed before choosing the sample.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}


variable {q R L : ℕ} {J Δ b c : ℝ} {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}

private theorem reset_step (g : Profile h k D) (he : Separated h U E) (hs : 2 ≤ s)
    (hΩ : IsRangeSquareGroundState q R J Δ m Ω) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hold : regionMutualInformation Ω (target h (2 * s) U) (core h (2 * s) E) ≤
      (L : ℝ) ^ (-(1 : ℝ)))
    (hb : 0 ≤ b)
    (hi : regionMutualInformation Ω (rounded h s (retained h s U)) (core h (2 * s) E) ≤ b)
    (hL : threshold q Δ 1 ≤ L) (hC : 25 * volume k D * s ^ 2 ≤ (L : ℝ) ^ 2)
    (hE : spatialCost k D * s ^ 2 * Real.exp (-(s / 16)) ≤ Real.exp (-(s / 32)))
    (hw : slope (velocity R J) Δ 12 * (1 + b + Real.log L) ≤ s / 32) :
    regionMutualInformation Ω (target h s U) (core h s E) ≤
      (L : ℝ) ^ (-(1 : ℝ)) + (L : ℝ) ^ (-(1 : ℝ)) := by
  classical
  have hl : 1 ≤ s := by linarith
  have hc := collars g he hs
  let B := target h s U ∩ target h (2 * s) U
  have hB : B ⊆ target h (2 * s) U := Finset.inter_subset_right
  have hd := old_disjoint g he hs
  have h₁ := regionMutualInformation_mono_left (fun _ ↦ Fin q) Ω _ _ _ hB hd
  have h₂ := regionMutualInformation_mono_right (fun _ ↦ Fin q) Ω hc.right (hd.mono_left hB)
  refine (square_reset (B := B) hΩ hq hJ hΔ zero_lt_one hc hb hi hL
    Finset.inter_subset_left ?_ ?_).trans
    (add_le_add_left (h₂.trans (h₁.trans hold)) _)
  · have hh : target h s U \ B = target h s U \ target h (2 * s) U := by
      ext x
      simp [B]
    rw [hh]
    exact_mod_cast (new_sites g hl U).trans hC
  · refine ((g.spatial hl _).trans hE).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    norm_num
    exact hw

/-- The same exponent and starting scale work for every finite sample. -/
theorem exists_step (k : ℕ) (D : ℝ) (R : ℕ) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℝ, 2 ≤ s₀ ∧ ∀ s ≥ s₀, ∀ {m : ℕ}
      {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}
      {h : SquareLatticeVertex m m → ℝ} {U E : Finset (SquareLatticeVertex m m)},
      IsRangeSquareGroundState q R J Δ m Ω → Profile h k D → Separated h U E →
      regionMutualInformation Ω (target h (2 * s) U) (core h (2 * s) E) ≤ decay c (2 * s) →
      regionMutualInformation Ω (target h s U) (core h s E) ≤ decay c s := by
  let Cp := slope (velocity R J) Δ 12
  let C := cellInformationConstantClosed q R J Δ 1
  let K := cellInformationExponentClosed q R J Δ 1
  let N : ℝ := cellCount k D
  let M := angularCellResetThreshold (3 / 32) (1 / 2) Cp C N K
  obtain ⟨c, hc, s₀, hs₀, hp⟩ := exists_precision
    (one_le_angularCellResetSlope Cp (3 / 32) (1 / 2))
    (max M (threshold q Δ 1)) (25 * volume k D) (spatialCost k D)
  refine ⟨c, hc, s₀, hs₀, ?_⟩
  intro s hs m Ω h U E hΩ g he hold
  obtain ⟨L, hM, hD, hC, hE, h₂, h₁⟩ := hp s hs
  have hCp : 0 < Cp := zero_lt_one.trans_le (slope_ge_one (velocity_nonneg R hJ) hΔ
    (by norm_num))
  have hC' : 0 < C := cellInformationConstantClosed_pos q R J Δ 1
  have hK : 0 ≤ K := (cellInformationExponentClosed_pos q R J Δ 1).le
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨hd, hw⟩ := angular_reset_width_lt_of_cell_information (a' := 3 / 32)
    (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hCp hC' hN hK zero_lt_one
    le_rfl L (le_trans (le_max_left _ _) hM) s hD
  have hi := cell_increase g he (hs₀.trans hs) hΩ hq hJ hΔ (hold.trans h₂)
  refine (reset_step g he (hs₀.trans hs) hΩ hq hJ hΔ (hold.trans h₂) ?_ hi
    ((le_max_right _ _).trans hM) hC hE ?_).trans h₁
  · have hlog := Real.log_nonneg hd
    have := cellInformationConstantClosed_pos q R J Δ 1
    positivity
  · change Cp * (1 + ((L : ℝ) ^ (-(1 : ℝ)) + N * C * (1 + Real.log (1 / 2 * s)) ^ K) +
      Real.log L) ≤ s / 32
    rw [← add_assoc]
    exact hw.le.trans_eq (by ring)

end TNLean.PEPS.Approximation.Tips
