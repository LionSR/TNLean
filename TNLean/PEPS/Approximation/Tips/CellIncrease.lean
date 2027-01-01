/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.NewCells
public import TNLean.PEPS.Approximation.Information.CellConditionalInformationFromGap
import TNLean.PEPS.Approximation.Information.AngularWholeCellInformation
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Paying for the extra cells before the reset

The entropy of all cells inherited from the preceding scale is
controlled by monotonicity. Only the newly added cells incur the
polylogarithmic conditional information bound.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}

variable {q R : ℕ} {J Δ u : ℝ} {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}

theorem cell_increase (g : Profile h k D) (he : Separated h U E) (hs : 2 ≤ s)
    (hΩ : IsRangeSquareGroundState q R J Δ m Ω) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hold : regionMutualInformation Ω (target h (2 * s) U) (core h (2 * s) E) ≤ u) :
    regionMutualInformation Ω (rounded h s (retained h s U)) (core h (2 * s) E) ≤
      u + cellCount k D * cellInformationConstantClosed q R J Δ 1 *
        (1 + Real.log (1 / 2 * s)) ^ cellInformationExponentClosed q R J Δ 1 := by
  classical
  have hl : 1 ≤ s := by linarith
  have hd : 1 ≤ 1 / 2 * s := by linarith
  have hpre := (regionMutualInformation_mono_left (fun _ ↦ Fin q) Ω _ _ _
    (rounded_subset hl) (old_disjoint g he hs)).trans hold
  obtain ⟨S, hS, hn⟩ := new_cells g hl U
  have hcell := IsRangeSquareGroundState.squareCellInformationBound (R := R) hq hJ hΔ
    (c := 1) zero_lt_one
  have hh := mutualInformation_selectedRegion_le_of_cell_bound Ω (core h (2 * s) E)
    (by positivity) zero_lt_one (old_subset h hl U) S hS
    (fun x hx _ hy ↦ by rw [one_mul]; exact cell_clearance g he hs hx hy)
    (fun i _ I hi ↦ hcell _ hd 0 i I hi m Ω hΩ (core h (2 * s) E)) hpre
  refine hh.trans ?_
  rw [← mul_assoc]
  have hC := cellInformationConstantClosed_pos q R J Δ 1
  have hlog := Real.log_nonneg hd
  gcongr

end TNLean.PEPS.Approximation.Tips
