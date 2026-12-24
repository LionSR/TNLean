/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionState
public import TNLean.PEPS.Approximation.Local.WindowShifts
import TNLean.PEPS.Approximation.Local.TilePurification
import QICLean.ManyBody.Sites.RegisterPurification

/-!
# Purify all small data marginals on a shifted tile

On a tile with data set `B`, impose the marginals only at cardinality
`min k |B|`. Smaller marginals follow by restriction. The number and size of these
measurements give a rank bound that fits on the actual `k(m-1)` register sites, even
when the data set is smaller than the test size.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix ComplexOrder

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m k q : ℕ} [NeZero m]

/-- The data of a shifted tile fit inside an actual square of side `3m`. -/
theorem card_dataSites_le (hk : k < m) (t : ZMod m) (i j : AxisIndex L t) :
    (dataSites hk t i j).card ≤ (3 * m) ^ 2 := by
  let B := dataSites hk t i j
  have hcover : windowOn B (3 * m) (left t i) (left t j) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    have h := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.property).1).1).2
    have hx := (side_bounds t i).2
    have hy := (side_bounds t j).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  simpa only [hcover, Finset.card_univ, Fintype.card_coe] using
    card_windowOn_le B (3 * m) (left t i) (left t j)

/-- A feasible tile data state preserves all marginals on at most `k` sites and has rank
at most `(3mq)^k`. The tested sites may be arbitrarily separated within the tile. -/
theorem exists_lowRank_sparse_tile (hk : k < m) (hq : 2 ≤ q) (t : ZMod m) (i j : AxisIndex L t)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    let B := dataSites hk t i j
    ∃ σ : Matrix (RegionConfig (Qudits _ q) B) (RegionConfig (Qudits _ q) B) ℂ,
      σ.PosSemidef ∧ σ.trace = 1 ∧ σ.rank ≤ (3 * m * q) ^ k ∧
      ∀ R : Finset B, R.card ≤ k → regionMatrix σ R = regionMatrix (regionState Ω B) R := by
  classical
  let B := dataSites hk t i j
  let n := min k B.card
  let tests := (Finset.univ : Finset B).powersetCard n
  obtain ⟨σ, hσ, htr, he, hr⟩ := exists_lowRank_same_marginals (X := Qudits B q)
    (fun i : tests ↦ i.val) (regionState_posSemidef B Ω)
  refine ⟨σ, hσ, htr.trans (trace_regionState_eq_one hΩ), ?_, ?_⟩
  · have hdim (a : tests) : Fintype.card (RegionConfig (Qudits B q) a.val) = q ^ n := by
      change Fintype.card (a.val → Fin q) = _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        (Finset.mem_powersetCard.mp a.property).2]
    simp only [hdim, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Nat.cast_id, tests, Finset.card_powersetCard] at hr
    have hm : 0 < m := NeZero.pos m
    have hk' : n ≤ k := min_le_left ..
    have harea : B.card ≤ (3*m)^2 := card_dataSites_le hk t i j
    have hcounts : B.card.choose n ≤ ((3*m)^2)^k :=
      (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left harea n).trans
        (Nat.pow_le_pow_right (by positivity) hk'))
    have hqdim := Nat.pow_le_pow_right (by omega : 0 < q) hk'
    have heq : ((3*m)^2)^k * (q^k)^2 = ((3*m*q)^k)^2 := by
      rw [mul_pow (3*m) q k, mul_pow ((3*m)^k) (q^k) 2, ← pow_mul,
        ← pow_mul (3*m) k 2, Nat.mul_comm 2 k]
    have hs := hr.trans (Nat.add_le_add_left
      (Nat.mul_le_mul hcounts (Nat.pow_le_pow_left hqdim 2)) 1)
    rw [heq] at hs
    by_contra! h
    have hpos : 0 < (3*m*q)^k := by positivity
    linarith [Nat.mul_self_le_mul_self (Nat.succ_le_of_lt h)]
  · intro R hR
    have hRn : R.card ≤ n := le_min hR (by simpa using Finset.card_le_univ R)
    obtain ⟨A, hRA, hA, hn⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ R) hRn
      (by simpa only [Finset.card_univ, Fintype.card_coe] using
        (show n ≤ B.card from min_le_right ..))
    exact regionMatrix_eq_on_subset hRA (he ⟨A, Finset.mem_powersetCard.mpr ⟨hA,hn⟩⟩)

/-- One normalized vector on the tile's data and physical register realizes every target
data marginal of cardinality at most `k`. No external purifying system is introduced. -/
theorem exists_sparse_purified_tile (hk : k < m) (hm : 8 ≤ m) (hq : 2 ≤ q) (t : ZMod m)
    (i j : AxisIndex L t)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    let B := dataSites hk t i j
    let P := register hk t i j
    ∃ ψ : EuclideanSpace ℂ (RegionConfig (Qudits _ q) B × RegionConfig (Qudits _ q) P),
      ‖ψ‖ = 1 ∧ ∀ R : Finset B, R.card ≤ k →
        regionMatrix (partialTraceRight (vecMulVec ψ.ofLp (star ψ.ofLp))) R =
          regionMatrix (regionState Ω B) R := by
  obtain ⟨σ, hσ, htr, hr, he⟩ := exists_lowRank_sparse_tile hk hq t i j Ω hΩ
  have hone : 3*m*q ≤ q ^ (m-1) := by
    have hsq : (3*m*q)^2 ≤ 1 + 16*m^2*q^(2*1^2) := by
      norm_num
      linarith [Nat.zero_le ((m*q)^2)]
    simpa only [one_mul] using rank_le_register_capacity (w := 1) hq (by omega) (by omega) hsq
  have hcap : σ.rank ≤ Fintype.card (RegionConfig (Qudits _ q) (register hk t i j)) := by
    change σ.rank ≤ Fintype.card (register hk t i j → Fin q)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_register,
      Nat.mul_comm k, pow_mul]
    exact hr.trans (Nat.pow_le_pow_left hone k)
  obtain ⟨ψ, hψ, hp⟩ := exists_unit_purification_on_register hσ htr hcap
  exact ⟨ψ, hψ, fun R hR ↦ hp ▸ he R hR⟩

end TNLean.PEPS.Approximation.ShiftedTiling
