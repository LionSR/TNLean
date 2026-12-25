/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.SparseBranches
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QICLean.Analysis.Norm.SchattenNorm
import TNLean.PEPS.Approximation.Local.SparseAveraging
import TNLean.PEPS.Approximation.Local.WindowPEPS
import TNLean.PEPS.Approximation.Local.WindowParameters

/-!
# A single open-square PEPS for arbitrary sparse marginals

Fix the interaction range, strength bound, gap and physical dimension before choosing
the approximation constant. The test sites may occupy any positions in the square.
Small squares use the exact whole-square snake.
-/

@[expose] public section

open ManyBody Matrix
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.ShiftedTiling

/-- At a prescribed large-square tile scale, the normalized sparse PEPS has explicit
bond and error estimates in terms of the target clustering constants. -/
theorem exists_sparse_peps_at_scale {L m k q c : ℕ} [NeZero m] (hl : 3 * m ≤ L)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hkm : k < m) (hm : 8 ≤ m) (hc : 1 ≤ c)
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hcq : (q : ℝ) ^ 2 ≤ Real.exp (κ * c))
    (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (cluster : ∀ (R : Finset (SquareLatticeVertex L L)) (n : ℕ) (t : ZMod m), 1 ≤ n →
      t ∉ sparseExclusions m k n R → let P := sparseTilePieces hl t R
      traceNorm (regionState Ω (P.biUnion id) - productOfMarginals (by omega) Ω P) ≤
        (q : ℝ) ^ (2 * R.card) * (2 * C * R.card * Real.exp (-κ * n))) :
    ∃ A : Tensor (squareLatticeGraph L L) q,
      (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ m * q ^ (9 * m ^ 2 / 2)) ∧ ‖pepsVector A‖ = 1 ∧
      ∀ R : Finset (SquareLatticeVertex L L), R.card ≤ k →
        traceNorm (regionState (pepsVector A) R - regionState Ω R) ≤
          (8 * C * (1 - Real.exp (-κ))⁻¹ + 8 * c + 4) * k ^ 2 / m := by
  let u (t : ZMod m) := tileProduct hl hkm t (fun i ↦ sparsePurifiedTile hkm hm hq t i Ω hΩ)
  obtain ⟨A,hb,he⟩ := exists_markedSum_tensor hl hkm hq
    (fun t i ↦ sparsePurifiedTile hkm hm hq t i Ω hΩ)
  have hnorm (t : ZMod m) : ‖u t‖ = 1 := by simp [u, norm_tileProduct]
  obtain ⟨hψ, hall⟩ := markedSum_sparse_geometric (by omega : 2 * m ≤ L) hq hk hc hC hκ hcq
    u hnorm Ω hΩ fun R hR n hn t ht ↦ sparseBranch_error_of_tile_clustering hl hkm hm hq Ω hΩ
      R hR t hn ht (cluster R n t hn ht)
  exact ⟨A, hb, he ▸ hψ, fun R hR ↦ he ▸ hall R hR⟩

/-- For a normalized unique finite-volume gapped ground state, one normalized PEPS
simultaneously approximates every marginal on at most `k` sites. The logarithmic bond
budget scales as `k⁴ / ε²`, uniformly in the side length and the tested sites. -/
theorem exists_open_square_sparse_peps (r q : ℕ) (hq : 2 ≤ q) (J Δ : ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ), 2 ≤ L → ∀ {I : Type} [Fintype I]
      {T : I → Finset (SquareLatticeVertex L L)} (Φ : Interaction (Qudits _ q) T),
      (∀ i, (Φ.term i).IsHermitian) →
      (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r) →
      SquareInteractionStrengthLE Φ J → ∀ {E : ℝ}, IsGapped Φ.hamiltonian E Δ →
      ∀ (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)), ‖Ω‖ = 1 →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ (k : ℕ), 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (D : ℕ) (A : Tensor (squareLatticeGraph L L) q), 1 ≤ D ∧
        Real.logb q D ≤ K * (k : ℝ) ^ 4 / ε ^ 2 ∧ (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ D) ∧
        ‖pepsVector A‖ = 1 ∧ ∀ R : Finset (SquareLatticeVertex L L), R.card ≤ k →
          traceNorm (regionState (pepsVector A) R - regionState Ω R) ≤ ε := by
  obtain ⟨C, κ, hC, hκ, cluster⟩ := exists_good_shift_tile_product r J Δ hJ hΔ
  obtain ⟨c, hc⟩ := exists_nat_gt (max 1 (Real.log ((q : ℝ) ^ 2) / κ))
  have hc1 : 1 ≤ c := by exact_mod_cast (le_max_left ..).trans hc.le
  have hcq : (q : ℝ) ^ 2 ≤ Real.exp (κ * c) := by
    rw [← Real.exp_log (by positivity : 0 < (q : ℝ) ^ 2)]
    apply Real.exp_le_exp.mpr
    simpa [mul_comm] using (div_le_iff₀ hκ).mp ((le_max_right ..).trans hc.le)
  let B := 8 * C * (1 - Real.exp (-κ))⁻¹ + 8 * c + 4
  obtain ⟨a, ha⟩ := exists_nat_gt (max 1 B)
  have ha1 : 1 ≤ a := by exact_mod_cast (le_max_left ..).trans ha.le
  have hBa : B ≤ (a : ℝ) := (le_max_right ..).trans ha.le
  refine ⟨320 * (a : ℝ) ^ 2, by positivity, ?_⟩
  intro L hL I _ T Φ hHerm hdiam hstrength E hgap Ω hΩ hline k hk ε hε hε₁
  let w := a * k ^ 2
  have hkw : k ≤ w := by
    change k ≤ a * k ^ 2
    calc
      k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
      _ ≤ a * k ^ 2 := Nat.le_mul_of_pos_left _ ha1
  have hw : 1 ≤ w := hk.trans hkw
  let m := windowScale w ε
  obtain ⟨hwm, herr, _⟩ := windowScale_bounds hw hε hε₁
  change 8 * w ≤ m at hwm
  have hm : 8 ≤ m := by omega
  have hkm : k < m := by omega
  have : NeZero m := ⟨by omega⟩
  let D := m * q ^ (9 * m ^ 2 / 2)
  have hD : 1 ≤ D := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hlog : Real.logb q D ≤ (320 * (a : ℝ) ^ 2) * (k : ℝ) ^ 4 / ε ^ 2 := by
    apply (show Real.logb q D ≤ 320 * (w : ℝ) ^ 2 / ε ^ 2 by
      simpa only [D, Nat.cast_mul, Nat.cast_pow] using
        logb_window_bond_budget hw hq hε hε₁).trans_eq
    dsimp only [w]
    push_cast
    ring
  by_cases hl : 3 * m ≤ L
  · obtain ⟨A, hb, hψ, hall⟩ := exists_sparse_peps_at_scale hl hq hk hkm hm hc1 hC hκ hcq Ω hΩ
      (fun R n t ↦ cluster L q (by omega) Φ hHerm hdiam hstrength hgap Ω hΩ hline m hl R k n t)
    refine ⟨D, A, hD, hlog, hb, hψ, fun R hR ↦ (hall R hR).trans (le_trans ?_ herr)⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    change B * (k : ℝ) ^ 2 ≤ 6 * (w : ℝ)
    dsimp only [w]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hBa (sq_nonneg (k : ℝ)),
      mul_nonneg (by positivity : 0 ≤ (a : ℝ)) (sq_nonneg (k : ℝ))]
  · obtain ⟨A, hb, he⟩ := exists_exact_square_snake (by omega : 0 < L) (by omega : 1 ≤ q) Ω
    refine ⟨D, A, hD, hlog, fun e ↦ ⟨(hb e).1, (hb e).2.trans ?_⟩, he ▸ hΩ, ?_⟩
    · have hsize : L ^ 2 ≤ 9 * m ^ 2 := by
        have := Nat.mul_self_le_mul_self (by omega : L ≤ 3 * m)
        linarith
      exact (Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right hsize)).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    · intro R _
      simpa [he] using hε.le

/-- Supremum over all sparse tests for the same physical PEPS. The approximation
constant is chosen before the finite square, Hamiltonian, target and accuracy. -/
theorem exists_open_square_sparse_peps_sup (r q : ℕ) (hq : 2 ≤ q) (J Δ : ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ), 2 ≤ L → ∀ {I : Type} [Fintype I]
      {T : I → Finset (SquareLatticeVertex L L)} (Φ : Interaction (Qudits _ q) T),
      (∀ i, (Φ.term i).IsHermitian) →
      (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r) →
      SquareInteractionStrengthLE Φ J → ∀ {E : ℝ}, IsGapped Φ.hamiltonian E Δ →
      ∀ (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)), ‖Ω‖ = 1 →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ (k : ℕ), 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (D : ℕ) (A : Tensor (squareLatticeGraph L L) q), 1 ≤ D ∧
        Real.logb q D ≤ K * (k : ℝ) ^ 4 / ε ^ 2 ∧ (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ D) ∧
        ‖pepsVector A‖ = 1 ∧ sSup {d : ℝ | ∃ R : Finset (SquareLatticeVertex L L), R.card ≤ k ∧
          d = traceNorm (regionState (pepsVector A) R - regionState Ω R)} ≤ ε := by
  obtain ⟨K,hK,h⟩ := exists_open_square_sparse_peps r q hq J Δ hJ hΔ
  refine ⟨K, hK, ?_⟩
  intro L hL I _ T Φ hHerm hdiam hstrength E hgap Ω hΩ hline k hk ε hε hε₁
  obtain ⟨D,A,hD,hlog,hb,hψ,hall⟩ :=
    h L hL Φ hHerm hdiam hstrength hgap Ω hΩ hline k hk hε hε₁
  refine ⟨D,A,hD,hlog,hb,hψ,csSup_le ?_ ?_⟩
  · exact ⟨_, ∅, by simp, rfl⟩
  · rintro _ ⟨R,hR,rfl⟩
    exact hall R hR

/-- Uniform termwise strength version for a Hamiltonian indexed by distinct physical
supports. Finite interaction range supplies a uniform bound on their local multiplicity. -/
theorem exists_open_square_sparse_peps_sup_of_distinct_supports (r q : ℕ) (hq : 2 ≤ q) (J Δ : ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ), 2 ≤ L → ∀ {I : Type} [Fintype I]
      {T : I → Finset (SquareLatticeVertex L L)} (Φ : Interaction (Qudits _ q) T),
      (∀ i, (Φ.term i).IsHermitian) →
      (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r) →
      Function.Injective T → (∀ i, ‖Φ.term i‖ ≤ J) → ∀ {E : ℝ}, IsGapped Φ.hamiltonian E Δ →
      ∀ (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)), ‖Ω‖ = 1 →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ (k : ℕ), 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (D : ℕ) (A : Tensor (squareLatticeGraph L L) q), 1 ≤ D ∧
        Real.logb q D ≤ K * (k : ℝ) ^ 4 / ε ^ 2 ∧ (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ D) ∧
        ‖pepsVector A‖ = 1 ∧ sSup {d : ℝ | ∃ R : Finset (SquareLatticeVertex L L), R.card ≤ k ∧
          d = traceNorm (regionState (pepsVector A) R - regionState Ω R)} ≤ ε := by
  let J' := (5 : ℝ) ^ r * (2 ^ (5 ^ r : ℕ) * J)
  have hJ' : 0 < J' := by dsimp only [J']; positivity
  obtain ⟨K, hK, h⟩ := exists_open_square_sparse_peps_sup r q hq J' Δ hJ' hΔ
  refine ⟨K, hK, ?_⟩
  intro L hL I _ T Φ hHerm hdiam hinj hb
  exact h L hL Φ hHerm hdiam
    (SquareInteractionStrengthLE.of_distinct_supports Φ hJ.le hdiam hinj hb)

end TNLean.PEPS.Approximation.ShiftedTiling
