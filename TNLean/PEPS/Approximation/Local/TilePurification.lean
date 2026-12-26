/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.TileWindows
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Channel.PSDConeAutomorphism.MeasurementRankReduction
import QICLean.ManyBody.Sites.RegisterPurification
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Pure tile states with prescribed window marginals

Start from the target's data marginal and impose the actual translated-window restrictions via
rank reduction (`Matrix.exists_rank_sq_le_same_measurements`). Its low-rank representative fits in
the physical purification sites of the same tile (`Matrix.exists_unit_purification_on_register`).
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix ComplexOrder

namespace TNLean.PEPS.Approximation

section MarginalRankReduction

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {X : V → Type*} [∀ v, Fintype (X v)]

private noncomputable def marginalMap (S : Finset V) :
    Matrix (Config X) (Config X) ℂ →ₗ[ℝ] Matrix (RegionConfig X S) (RegionConfig X S) ℂ where
  toFun A := regionMatrix A S
  map_add' A B := by ext; simp [Finset.sum_add_distrib]
  map_smul' c A := by ext; simp [Finset.smul_sum]

/-- Preserve the marginals of a positive matrix on a finite family of regions, bounding
the squared rank by the total number of real Hermitian coordinates plus the trace. -/
theorem exists_lowRank_same_marginals (S : I → Finset V) {A : Matrix (Config X) (Config X) ℂ}
    (hA : A.PosSemidef) :
    ∃ B : Matrix (Config X) (Config X) ℂ, B.PosSemidef ∧ B.trace = A.trace ∧
      (∀ i, regionMatrix B (S i) = regionMatrix A (S i)) ∧
      B.rank ^ 2 ≤ 1 + ∑ i, Fintype.card (RegionConfig X (S i)) ^ 2 := by
  classical
  let (i : I) : FiniteDimensional ℝ
      (selfAdjoint (Matrix (RegionConfig X (S i)) (RegionConfig X (S i)) ℂ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ
      (Matrix (RegionConfig X (S i)) (RegionConfig X (S i)) ℂ)))
  let F := LinearMap.pi (fun i ↦ realPart.comp (marginalMap (X := X) (S i)))
  obtain ⟨B, hB, htr, hF, hr⟩ := exists_rank_sq_le_same_measurements F hA
  refine ⟨B, hB, htr, fun i ↦ ?_, ?_⟩
  · have he := congrArg Subtype.val (congrFun hF i)
    change (realPart (regionMatrix B (S i))).val = (realPart (regionMatrix A (S i))).val at he
    have h₁ : IsSelfAdjoint (regionMatrix B (S i)) := (regionMatrix_posSemidef X hB _).isHermitian
    have h₂ : IsSelfAdjoint (regionMatrix A (S i)) := (regionMatrix_posSemidef X hA _).isHermitian
    simpa only [h₁.coe_realPart, h₂.coe_realPart] using he
  · simpa only [Module.finrank_pi_fintype, finrank_selfAdjoint_matrix] using hr

end MarginalRankReduction

namespace ShiftedTiling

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
    nlinarith only [hr, Nat.mul_self_le_mul_self hn, Nat.one_le_pow 2 (m*d) (by positivity)]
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

end ShiftedTiling

end TNLean.PEPS.Approximation
