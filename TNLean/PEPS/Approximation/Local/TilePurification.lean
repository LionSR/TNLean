/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Approximation.Local.MarginalPurification
import TNLean.PEPS.Approximation.Local.TileWindows

/-!
# Pure tile states with prescribed window marginals

Start from the target's data marginal and impose the actual translated-window restrictions.
Its low-rank representative fits in the physical purification sites of the same tile.
-/

open Matrix ManyBody
open scoped Matrix ComplexOrder

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m w q : ℕ} [NeZero m]

private theorem five_mul_le_pow (m : ℕ) (hm : 8 ≤ m) : 5 * m ≤ 2 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ]
    omega

omit [NeZero m] in
/-- The rank bound from the window measurements fits in the tile's `w(m-1)` physical sites. -/
theorem rank_le_register_capacity {r : ℕ} (hq : 2 ≤ q) (hw : 1 ≤ w) (hm : 8 * w ≤ m)
    (hr : r ^ 2 ≤ 1 + 16 * m ^ 2 * q ^ (2 * w ^ 2)) :
    r ≤ q ^ (w * (m - 1)) := by
  have hm' : 8 ≤ m := by omega
  let d := q ^ (w ^ 2)
  have hd : 1 ≤ d := Nat.one_le_pow _ _ (by omega)
  have hsq : q ^ (2 * w ^ 2) = d ^ 2 := by rw [Nat.mul_comm 2, pow_mul]
  rw [hsq] at hr
  have hsmall : r ≤ 5 * m * d := by
    by_contra! hn
    nlinarith [Nat.mul_self_le_mul_self hn, Nat.one_le_pow 2 (m*d) (by positivity)]
  have hexp : (m - 2) + w ^ 2 ≤ w * (m - 1) := by
    have hp : (0 : ℤ) ≤ ((w : ℤ) - 1) * ((m : ℤ) - w - 2) := mul_nonneg (by omega) (by omega)
    zify [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]
    nlinarith only [hp]
  calc
    r ≤ (5 * m) * d := hsmall
    _ ≤ q ^ (m - 2) * d := Nat.mul_le_mul_right _
      ((five_mul_le_pow m hm').trans (Nat.pow_le_pow_left hq _))
    _ = q ^ ((m - 2) + w ^ 2) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp

/-- On a fixed tile, a low-rank density matrix preserves all the measured window marginals
of the target data state. This imposes at most `16m² q^(2w²)` real constraints. -/
theorem exists_lowRank_tile_data (hw : w < m) (hq : 2 ≤ q) (t : ZMod m) (i j : AxisIndex L t)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    let B := dataSites hw t i j
    ∃ σ : Matrix (RegionConfig (Qudits _ q) B) (RegionConfig (Qudits _ q) B) ℂ,
      σ.PosSemidef ∧ σ.trace = 1 ∧ σ.rank ^ 2 ≤ 1 + 16 * m ^ 2 * q ^ (2 * w ^ 2) ∧
      ∀ p, regionMatrix σ (tileMeasurement hw t i j p) =
        regionMatrix (regionState Ω B) (tileMeasurement hw t i j p) := by
  classical
  let B := dataSites hw t i j
  let S := tileMeasurement hw t i j
  obtain ⟨σ, hσ, htr, he, hr⟩ := exists_lowRank_same_marginals (X := Qudits B q) S
    (regionState_posSemidef B Ω)
  refine ⟨σ, hσ, htr.trans (trace_regionState_eq_one hΩ), hr.trans ?_, he⟩
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _p : Fin (4 * m) × Fin (4 * m), q ^ (2 * w ^ 2) := by
      apply Finset.sum_le_sum
      intro p _
      change Fintype.card (S p → Fin q) ^ 2 ≤ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      have h := card_windowOn_le B w (↑(left t i) - (w : ℤ) + 1 + p.1.val)
        (↑(left t j) - (w : ℤ) + 1 + p.2.val)
      change (S p).card ≤ w ^ 2 at h
      omega
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id]
      ring

/-- There is one normalized pure vector on the original data and register configurations of a
tile. All its measured data marginals agree with those of the target. -/
theorem exists_purified_tile (hw : 1 ≤ w) (hm : 8 * w ≤ m) (hq : 2 ≤ q) (t : ZMod m)
    (i j : AxisIndex L t)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    let h : w < m := by omega
    let B := dataSites h t i j
    let P := register h t i j
    ∃ ψ : EuclideanSpace ℂ (RegionConfig (Qudits _ q) B × RegionConfig (Qudits _ q) P),
      ‖ψ‖ = 1 ∧ ∀ (x y : ℤ) (R : Finset B), R ⊆ windowOn B w x y →
        regionMatrix (partialTraceRight (vecMulVec ψ.ofLp (star ψ.ofLp))) R =
          regionMatrix (regionState Ω B) R := by
  classical
  have h : w < m := by omega
  obtain ⟨σ, hσ, htr, hr, he⟩ := exists_lowRank_tile_data h hq t i j Ω hΩ
  have hcap : σ.rank ≤ Fintype.card (RegionConfig (Qudits _ q) (register h t i j)) := by
    change σ.rank ≤ Fintype.card (register h t i j → Fin q)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_register]
    exact rank_le_register_capacity hq hw hm hr
  obtain ⟨ψ, hψ, hp⟩ := exists_unit_purification_on_register hσ htr hcap
  refine ⟨ψ, hψ, fun x y R hR ↦ ?_⟩
  rw [hp]
  apply regionMatrix_eq_on_subset hR
  rcases (windowOn (dataSites h t i j) w x y).eq_empty_or_nonempty with hz | hn
  · rw [hz]
    exact regionMatrix_empty_eq_of_trace_eq (htr.trans (trace_regionState_eq_one hΩ).symm)
  · obtain ⟨p, hp⟩ := exists_tileMeasurement h t i j x y hn
    rw [← hp]
    exact he p

end TNLean.PEPS.Approximation.ShiftedTiling
