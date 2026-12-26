/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.CanonicalForm.Periodic.NormalCanonicalPeriodOne
import TNLean.MPS.FundamentalTheorem.Periodic.PhaseClasses
import TNLean.MPS.FundamentalTheorem.Periodic.PhaseClassGrouping
import TNLean.MPS.FundamentalTheorem.Periodic.Proportional

/-!
# Periodic blocks have no canonical form

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix Product States: Theory
  and Applications*, arXiv:1708.00029, lines 174--178.
-/

public section

open MPTensor

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- **A periodic block has no canonical form.** The matrix product vectors of an irreducible block
of spectral radius one and period `m ≠ 1` are not those of a tensor in canonical form, of whatever
bond dimension and with whatever weights. Otherwise the block would be repeated with one of the
normal blocks of the canonical form, which have period one.

Source: arXiv:1708.00029, lines 174--178. -/
theorem IsSpectrallyPeriodic.not_sameMPV₂Pos_of_isCanonicalForm {D E m : ℕ}
    {A : MPTensor α (Fin D)} (hA : IsSpectrallyPeriodic m A) (hm : m ≠ 1)
    {T : MPTensor α (Fin E)} (hT : IsCanonicalForm T) : ¬ SameMPV₂Pos T A := by
  intro h
  obtain ⟨data⟩ := hT
  have hOne (k) : IsSpectrallyPeriodic 1 (data.blocks k) :=
    isSpectrallyPeriodic_one_iff.mpr (data.blocks_normal k)
  let classes := mpvPhaseClassData data.blocks
  obtain ⟨ξ, hξ, -, hgroup, -⟩ :=
    classes.exists_sectorDecomposition data.weights data.weights_ne_zero hOne
  let P := classes.toSectorDecomposition data.weights ξ data.weights_ne_zero hξ
  have hPA : SameMPV₂Pos P.toTensor A :=
    hgroup.symm.trans (data.sameMPV₂Pos_toTensorFromBlocks.symm.trans h)
  by_cases hg : classes.g = 0
  · obtain ⟨N₀, h0⟩ := Filter.eventually_atTop.1 <|
      eventually_linearIndependent_of_isSpectrallyPeriodic (fun _ : Unit ↦ A) (fun _ ↦ hA) (by simp)
    have hN : 0 < m * (N₀ + 1) := Nat.mul_pos hA.period_pos N₀.succ_pos
    have hle : N₀ ≤ m * (N₀ + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hA.period_pos)
    refine (h0 _ hle).ne_zero ⟨(), dvd_mul_right _ _⟩ (PiLp.ext fun σ ↦ ?_)
    rw [mpvState_apply, ← hPA _ hN σ, SectorDecomposition.mpv_toTensor_eq_sum_coeff]
    exact Finset.sum_eq_zero fun j _ ↦ (Nat.not_lt_zero _ (j.isLt.trans_eq hg)).elim
  · obtain ⟨-, hrep⟩ := SectorDecomposition.exists_hetRepeatedBlocks_of_mpvState_eq_sum
      (P := P) (B := fun _ : Unit ↦ A) (periodB := fun _ ↦ m) (periodP := fun _ ↦ 1)
      (fun j ↦ hOne _) (fun _ ↦ hA) (classes.not_hetRepeatedBlocks) (by simp)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ⟨fun _ ↦ 1, by
        simp only [Finset.univ_unique, Finset.sum_singleton, one_smul]
        exact PiLp.ext fun σ ↦ by simpa using hPA N hN σ⟩⟩) ⟨0, Nat.pos_of_ne_zero hg⟩
    exact hm ((hOne _).period_eq_of_hetRepeatedBlocks hA hrep).symm

end MPSTensor
