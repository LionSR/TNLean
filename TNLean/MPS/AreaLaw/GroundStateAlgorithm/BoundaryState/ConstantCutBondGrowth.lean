/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ConstantRankCut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TNLean.MPS.AreaLaw.Entropy.LogarithmicAreaLaw
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound

/-!
# The constant bond dimension grows as `exp (O (ε⁻¹ log³ d log 1/δ))`

Lemma `constantbondapprox` of Landau, Vazirani and Vidick asserts that across every cut the ground
state can be trimmed to a bond dimension `B_δ = exp (O (ε⁻¹ log³ d log 1/δ))` with overlap at
least `1 - δ`. The bond dimension of `TNLean.MPS.AreaLaw.constantCutBond` has this size. Its
logarithm is `C + 32 s log (2 e^{e/2} / δ)`. The entropy bound `C` of an interval is at most a
constant times `(1 + J/Δ) log³ d`, because the area law bounds the number of terms that the cut
budget has to cover by `1 + J/Δ` and pays `log d` for each site. The width `s = √((1 + J/Δ) b)`
is at most a constant times `√(1 + J/Δ) log d`, because `b` grows as `log² d`. Neither estimate
involves the logarithm of the gap.

For a nearest-neighbour chain with `0 ≤ H_i ≤ 1` and a unique ground state the gap is at most one,
so `1 + 1/ε ≤ 2/ε` and the printed form follows.

## Main results

* `TNLean.MPS.AreaLaw.exists_log_constantCutBond_le_add` and
  `TNLean.MPS.AreaLaw.exists_log_constantCutBond_le`: the growth of the bond dimension for a
  finite-range chain.
* `TNLean.MPS.AreaLaw.exists_constant_bond_overlap`: Lemma `constantbondapprox` with the printed
  bond dimension.

## References

* Z. Landau, U. Vazirani, T. Vidick, arXiv:1307.5143v1, `algo53.tex`, line 283 (the Hamiltonian)
  and lines 342–345 (Lemma `constantbondapprox`).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace interval)

namespace TNLean.MPS.AreaLaw

/-- **Growth of the constant bond dimension, sharp in the accuracy.** For a fixed range `R`, the
logarithm of `constantCutBond q R J Δ δ` is at most
`K ((1 + J/Δ) log³ q + √(1 + J/Δ) log q log (1/δ))`, with `K` chosen before the local dimension,
the interaction strength, the gap and the accuracy `δ ≤ 1/2`. The accuracy is paid for with the
square root of the inverse gap only, so an accuracy polynomial in the gap costs no logarithm of
the gap. arXiv:1307.5143v1, `algo53.tex`, lines 342–345. -/
theorem exists_log_constantCutBond_le_add (R : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) (J Δ δ : ℝ), 2 ≤ q → 0 ≤ J → 0 < Δ → 0 < δ → δ ≤ 1 / 2 →
      Real.log (constantCutBond q R J Δ δ) ≤
        K * ((1 + J / Δ) * Real.log q ^ 3 +
          √(1 + J / Δ) * Real.log q * Real.log (1 / δ)) := by
  set t := Real.log 2
  have ht : 0 < t := Real.log_pos one_lt_two
  have hexp : (1 : ℝ) ≤ 2 * Real.exp (Real.exp 1 / 2) := by
    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ Real.exp 1 / 2)]
  set c := Real.log (2 * Real.exp (Real.exp 1 / 2))
  have hc : 0 ≤ c := Real.log_nonneg hexp
  set b := ManyBody.chainBudgetConst 2 R / t ^ 2
  have hb : 0 < b := div_pos (by linarith [ManyBody.one_le_chainBudgetConst 2 R]) (by positivity)
  refine ⟨|chainLogCubeConst R| + 32 * √b * (c / t + 1), by positivity, ?_⟩
  intro q J Δ δ hq hJ hΔ hδ hδ2
  set x := 1 + J / Δ
  have hx : 1 ≤ x := le_add_of_nonneg_right (div_nonneg hJ hΔ.le)
  set l := Real.log (q : ℝ)
  have hl0 : 0 < l := ht.trans_le (Real.log_le_log two_pos (by exact_mod_cast hq))
  set y := Real.log (1 / δ)
  have hy : t ≤ y := Real.log_le_log two_pos ((le_div_iff₀ hδ).mpr (by linarith))
  have hy0 : 0 < y := ht.trans_le hy
  -- The entropy bound.
  have hC : chainIntervalEntropyBound q R J Δ ≤ |chainLogCubeConst R| * (x * l ^ 3) := by
    calc chainIntervalEntropyBound q R J Δ ≤ chainAreaLawConst q R * x :=
          chainIntervalEntropyBound_le (by omega) hJ hΔ
      _ ≤ |chainLogCubeConst R| * l ^ 3 * x := by
          refine mul_le_mul_of_nonneg_right ((chainAreaLawConst_le_mul_log_cube hq).trans ?_)
            (by linarith)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by ring
  -- The width of the tail.
  have hs : √(x * ManyBody.chainBudgetConst q R) ≤ √b * (√x * l) := by
    calc √(x * ManyBody.chainBudgetConst q R) ≤ √(x * (b * l ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (ManyBody.chainBudgetConst_le_mul_log_sq hq) (by linarith))
      _ = _ := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_mul hb.le, Real.sqrt_sq hl0.le]
          ring
  have hlog : Real.log (2 * Real.exp (Real.exp 1 / 2) / δ) ≤ (c / t + 1) * y := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity), add_one_mul]
    refine add_le_add ?_ le_rfl
    calc c = c / t * t := by field_simp
      _ ≤ c / t * y := by gcongr
  have hlog0 : 0 ≤ Real.log (2 * Real.exp (Real.exp 1 / 2) / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  set X := chainIntervalEntropyBound q R J Δ +
    32 * √(x * ManyBody.chainBudgetConst q R) *
      Real.log (2 * Real.exp (Real.exp 1 / 2) / δ) with hX
  have hX0 : 0 ≤ X := add_nonneg (chainIntervalEntropyBound_nonneg (by omega) hJ hΔ)
    (mul_nonneg (by positivity) hlog0)
  have h1 : 1 ≤ constantCutBond q R J Δ δ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp hX0)
  calc Real.log (constantCutBond q R J Δ δ) ≤ Real.log (Real.exp X) :=
        Real.log_le_log (by exact_mod_cast h1) (Nat.floor_le (Real.exp_pos _).le)
    _ = X := Real.log_exp _
    _ ≤ |chainLogCubeConst R| * (x * l ^ 3) +
        32 * (√b * (√x * l)) * ((c / t + 1) * y) := by rw [hX]; gcongr
    _ = |chainLogCubeConst R| * (x * l ^ 3) +
        32 * √b * (c / t + 1) * (√x * l * y) := by ring
    _ ≤ (|chainLogCubeConst R| + 32 * √b * (c / t + 1)) * (x * l ^ 3) +
        (|chainLogCubeConst R| + 32 * √b * (c / t + 1)) * (√x * l * y) := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left (by positivity)
    _ = _ := by ring

/-- **Growth of the constant bond dimension.** For a fixed range `R`, the logarithm of
`constantCutBond q R J Δ δ` is at most `K (1 + J/Δ) log³ q log (1/δ)`, with `K` chosen before
the local dimension, the interaction strength, the gap and the accuracy `δ ≤ 1/2`.
arXiv:1307.5143v1, `algo53.tex`, lines 342–345. -/
theorem exists_log_constantCutBond_le (R : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) (J Δ δ : ℝ), 2 ≤ q → 0 ≤ J → 0 < Δ → 0 < δ → δ ≤ 1 / 2 →
      Real.log (constantCutBond q R J Δ δ) ≤
        K * (1 + J / Δ) * Real.log q ^ 3 * Real.log (1 / δ) := by
  obtain ⟨K, hK, hgrowth⟩ := exists_log_constantCutBond_le_add R
  set t := Real.log 2
  have ht : 0 < t := Real.log_pos one_lt_two
  refine ⟨K * (1 / t + 1 / t ^ 2), by positivity, fun q J Δ δ hq hJ hΔ hδ hδ2 ↦
    (hgrowth q J Δ δ hq hJ hΔ hδ hδ2).trans ?_⟩
  set x := 1 + J / Δ
  have hx : 1 ≤ x := le_add_of_nonneg_right (div_nonneg hJ hΔ.le)
  set l := Real.log (q : ℝ)
  have hl : t ≤ l := Real.log_le_log two_pos (by exact_mod_cast hq)
  have hl0 : 0 < l := ht.trans_le hl
  set y := Real.log (1 / δ)
  have hy : t ≤ y := Real.log_le_log two_pos ((le_div_iff₀ hδ).mpr (by linarith))
  have hy0 : 0 < y := ht.trans_le hy
  have h1 : x * l ^ 3 ≤ 1 / t * (x * l ^ 3 * y) := by
    calc x * l ^ 3 = 1 / t * (x * l ^ 3 * t) := by field_simp
      _ ≤ _ := by gcongr
  have hsqrt : √x ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hx two_ne_zero⟩
  have h2 : √x * l * y ≤ 1 / t ^ 2 * (x * l ^ 3 * y) := by
    calc √x * l * y ≤ x * l * y := by gcongr
      _ = 1 / t ^ 2 * (x * (l * t ^ 2) * y) := by field_simp
      _ ≤ 1 / t ^ 2 * (x * (l * l ^ 2) * y) := by gcongr
      _ = _ := by ring
  calc K * (x * l ^ 3 + √x * l * y) ≤
        K * (1 / t * (x * l ^ 3 * y) + 1 / t ^ 2 * (x * l ^ 3 * y)) := by gcongr
    _ = _ := by ring

/-- **Lemma `constantbondapprox`** (arXiv:1307.5143v1, `algo53.tex`, lines 342–345). There is a
universal constant `K` with the following property. For every local dimension `d ≥ 2`, gap
`ε > 0` and accuracy `0 < δ ≤ 1/2` there is a bond dimension
`B_δ ≤ exp (K ε⁻¹ log³ d log (1/δ))`, independent of the length of the chain and of the cut,
such that for every nearest-neighbour Hamiltonian with `0 ≤ H_i ≤ 1`, unique ground state `Γ`
and gap `ε`, trimming `Γ` across any cut to `B_δ` Schmidt terms and normalizing gives a vector
with overlap at least `1 - δ` with `Γ`. The source's "any constant `δ`" is read as `δ ≤ 1/2`,
since `log (1/δ)` vanishes as `δ` approaches one. -/
theorem exists_constant_bond_overlap :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ) (ε δ : ℝ), 2 ≤ d → 0 < ε → 0 < δ → δ ≤ 1 / 2 →
      ∃ B : ℕ, (B : ℝ) ≤ Real.exp (K / ε * Real.log d ^ 3 * Real.log (1 / δ)) ∧
        ∀ (n : ℕ) (Φ : ManyBody.BondInteraction n d), 0 < n →
          (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
          ∀ (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin n → Fin d)), ‖Γ‖ = 1 →
          IsGapped Φ.hamiltonian E₀ ε →
          groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} →
          ∀ (k : ℕ) (P : LeftBlockMatrix n d k),
            IsTrimmingProjection (ManyBody.cutVector (X := fun _ ↦ Fin d) (interval n 0 k) Γ)
              B P →
            1 - δ ≤ (⟪‖chainTrim Γ k P‖⁻¹ • chainTrim Γ k P, Γ⟫_ℂ).re := by
  obtain ⟨K, hK, hgrowth⟩ := exists_log_constantCutBond_le 1
  refine ⟨2 * K, by positivity, fun d ε δ hd hε hδ hδ2 ↦ ?_⟩
  by_cases hε1 : ε ≤ 1
  · refine ⟨constantCutBond d 1 1 ε δ, ?_, ?_⟩
    · rcases (constantCutBond d 1 1 ε δ).eq_zero_or_pos with h | h
      · rw [h, Nat.cast_zero]
        exact (Real.exp_pos _).le
      · rw [← Real.log_le_iff_le_exp (by exact_mod_cast h)]
        refine (hgrowth d 1 ε δ hd zero_le_one hε hδ hδ2).trans ?_
        have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
        have hlogδ : 0 ≤ Real.log (1 / δ) :=
          Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
        have hinv : 1 + 1 / ε ≤ 2 / ε := by
          rw [le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
          linarith
        calc K * (1 + 1 / ε) * Real.log d ^ 3 * Real.log (1 / δ) ≤
              K * (2 / ε) * Real.log d ^ 3 * Real.log (1 / δ) := by gcongr
          _ = _ := by ring
    · intro n Φ _ h0 h1 E₀ Γ hΓ hgap hspan k P hP
      have hherm (i) : (Φ.term i).IsHermitian := (IsSelfAdjoint.of_nonneg (h0 i)).isHermitian
      have hnorm (i) : ‖Φ.term i‖ ≤ 1 :=
        (CStarAlgebra.norm_le_one_iff_of_nonneg _ (h0 i)).mpr (h1 i)
      have hext : Φ.toChainInteraction.hamiltonian = Φ.hamiltonian :=
        ManyBody.Interaction.hamiltonian_extend
      exact Φ.toChainInteraction.one_sub_le_re_inner_chainTrim
        (ManyBody.Interaction.isHermitian_extend_term hherm)
        (ManyBody.Interaction.norm_extend_term_le zero_le_one hnorm) (by omega) zero_le_one hε hΓ
        (hext ▸ hgap) (hext ▸ hspan) hδ k hP
  · exact ⟨0, by simpa using (Real.exp_pos _).le, fun n Φ hn h0 h1 E₀ Γ hΓ hgap hspan ↦
      absurd (Φ.gap_le_one_of_nonneg_of_le_one hn hd h0 h1 hΓ hgap hspan) hε1⟩

end TNLean.MPS.AreaLaw
