/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.WindowSeparation
public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import TNLean.MPS.Preparation.Correlations.WindowClustering
import Mathlib.Algebra.Order.Field.GeomSum
import TNLean.MPS.Tensor.VarianceOfAverages
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Averages over separated windows in a normal matrix product state

For a normal tensor in the gauge `eq:ldp_normal_gauge`, the normalized vector `φ_N` is
translation invariant on windows that do not wrap around the ring, and a weighted average of
translates of one operator over windows spaced `Δ` apart has variance of order `1/n` in `φ_N`,
uniformly in the window length and in `N`.

These are the facts "zero expectation in `φ_N` by translation invariance" and "every average of
`n` of these operators, or of their pair products, has variance at most `C₁/n` in `φ_N`" of the
chapter's proof of `thm:ldp_depth_lower_bound` (the chapter's version of arXiv:2307.01696,
Theorem 1).

## Main results

* `MPSTensor.exists_norm_sub_inner_smul_sq_le_mpv`: the variance bound in `φ_N`.
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.Operator ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-- A geometric sum with ratio `0 ≤ r < 1` is at most `1 / (1 - r)`. -/
theorem sum_range_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1
  rwa [← Finset.range_eq_Ico, pow_zero] at h

/-- The reflected geometric sum `∑_{j<n} r^{n-j}` is at most `1 / (1 - r)` for `0 ≤ r < 1`. -/
theorem sum_range_pow_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ (n - j) ≤ 1 / (1 - r) := by
  refine le_trans ?_ (sum_range_pow_le hr0 hr1 n)
  rw [← Finset.sum_range_reflect (fun j ↦ r ^ j) n]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj := Finset.mem_range.mp hj
  exact pow_le_pow_of_le_one hr0 hr1.le (by omega)

/-- **Variance of averages in a normal matrix product state.** For a normal tensor in the gauge
`eq:ldp_normal_gauge`, a rate `‖λ₂‖ < r < 1` and a bound `M`, there is `C'` such that: for a
Hermitian operator `X` on `w` sites of operator norm at most `M`, placed on the windows starting
at `k Δ`, `k < n`, with `w < Δ` and `n Δ ≤ N`, and real weights `|c_k| ≤ γ`, the sum
`Z = ∑ c_k X^{(k)}` satisfies `‖(Z - ⟨Z⟩_φ) φ‖² ≤ γ² · 3n · C'` in the normalized vector
`φ = φ_N`, whenever `φ_N(A) ≠ 0`.

This is "every average of `n` of these operators, or of their pair products, has variance at
most `C₁/n` in `φ_N`" in the chapter's proof of `thm:ldp_depth_lower_bound` (the chapter's
version of arXiv:2307.01696, Theorem 1). -/
theorem exists_norm_sub_inner_smul_sq_le_mpv [NeZero D] {A : MPSTensor d D} {L₀ : ℕ}
    (hL1 : 1 ≤ L₀) (hL : Kraus.IsNBlkInjective A L₀) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {lam₂ : ℂ}
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    {r : ℝ} (hr : ‖lam₂‖ < r) (hr1 : r < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (w Δ n N : ℕ) (hw : 0 < w) (hwΔ : w < Δ) (hn : n * Δ ≤ N),
      mpvState A N ≠ 0 →
      ∀ X : Matrix (Fin w → Fin d) (Fin w → Fin d) ℂ, X.IsHermitian →
        ‖Matrix.toEuclideanCLM (n := Fin w → Fin d) (𝕜 := ℂ) X‖ ≤ M →
        ∀ (c : Fin n → ℝ) (γ : ℝ), (∀ k, |c k| ≤ γ) →
          ‖(∑ k : Fin n, (c k : ℂ) • Matrix.toEuclideanLin
                (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (k.val * Δ)
                  (MPSPreparation.window_lt_and_le hw hwΔ.le hn k.isLt).2) X))
                (((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N) -
              ⟪((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N,
                (∑ k : Fin n, (c k : ℂ) • Matrix.toEuclideanLin
                  (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (k.val * Δ)
                    (MPSPreparation.window_lt_and_le hw hwΔ.le hn k.isLt).2) X))
                  (((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N)⟫_ℂ •
                (((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N)‖ ^ 2 ≤
            γ ^ 2 * (3 * n * C') := by
  classical
  obtain ⟨C, hC, hclus⟩ :=
    exists_norm_mpvExpectation_mul_sub_mul_le hL1 hL hA hρ hρfix hρtr hmax hr hr1.le hM
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr.le
  refine ⟨2 * M ^ 2 + C * (2 * (1 / (1 - r))), ?_, ?_⟩
  · have : 0 < 1 - r := by linarith
    positivity
  intro w Δ n N hw hwΔ hn hne X hX hXM c γ hc
  set χ : MPVSpace (Fin d) N := ((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N
  have hχ : ‖χ‖ = 1 := norm_normalizedMPVState hne
  have hwin := fun k : Fin n ↦ MPSPreparation.window_lt_and_le (N := N) hw hwΔ.le hn k.isLt
  set Xk : Fin n → Matrix (Cfg d N) (Cfg d N) ℂ := fun k ↦
    ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow (k.val * Δ) (hwin k).2) X
  have hnorm : ∀ k, ‖Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) (Xk k)‖ ≤ M := fun k ↦
    (ManyBody.norm_placeAlong_le (X := fun _ ↦ Fin d) _ X).trans hXM
  set f : ℕ → ℝ := fun j ↦ (if j = 0 then 2 * M ^ 2 else 0) + C * (r ^ j + r ^ (n - j))
  have hf : ∀ j, 0 ≤ f j := fun j ↦ by
    simp only [f]
    have : 0 ≤ (if j = 0 then 2 * M ^ 2 else 0) := by split_ifs <;> positivity
    positivity
  have hmain := MPSPreparation.norm_sub_inner_smul_sq_le (fun k ↦ Matrix.toEuclideanLin (Xk k))
    (fun k ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin d) _ hX)) hχ c hc f hf
    (fun k ↦ by
      refine (MPSPreparation.norm_inner_sq_sub_le (Xk k) (hnorm k) hχ).trans ?_
      simp only [f, ite_true, Nat.sub_zero]
      have : 0 ≤ C * (r ^ 0 + r ^ n) := by positivity
      linarith)
    (fun k l hkl ↦ by
      obtain ⟨j, hj⟩ : ∃ j, l.val = k.val + j :=
        ⟨l.val - k.val, by have := Fin.lt_def.mp hkl; omega⟩
      have hj1 : 1 ≤ j := by have := Fin.lt_def.mp hkl; omega
      have hjn : j < n := by have := l.isLt; omega
      have hjk : l.val - k.val = j := by omega
      rw [hjk]
      -- positions
      set p := k.val * Δ with hp
      set q := l.val * Δ with hq
      have hqp : q = p + j * Δ := by rw [hq, hp, hj, Nat.add_mul]
      have hjΔ : j ≤ j * Δ := Nat.le_mul_of_pos_right j (by omega)
      have hjΔw : j * Δ ≥ (j - 1) * Δ + Δ := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
      have hlast : (l.val + 1) * Δ ≤ n * Δ := Nat.mul_le_mul_right _ l.isLt
      rw [Nat.succ_mul] at hlast
      have hnj : (n - j) * Δ + j * Δ ≤ n * Δ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hjn.le]
      have hnjΔ : n - j ≤ (n - j - 1) * Δ + 1 := by
        have : n - j - 1 ≤ (n - j - 1) * Δ := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hnjΔ' : (n - j - 1) * Δ + Δ = (n - j) * Δ := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have hjΔ' : j - 1 ≤ (j - 1) * Δ := Nat.le_mul_of_pos_right _ (by omega)
      set g := j * Δ - w with hg
      set h := N - q - w with hh
      have hN : p + (w + g + w + h) = N := by omega
      have hg1 : 1 ≤ g := by omega
      have hh1 : 1 ≤ h + p := by omega
      have hpos : p + (w + g) = q := by omega
      have hcl := hclus w hw X X hXM hXM p g h N hN hg1 hh1
      simp only [hpos] at hcl
      have hcov : ⟪χ, Matrix.toEuclideanLin (Xk k) (Matrix.toEuclideanLin (Xk l) χ)⟫_ℂ -
          ⟪χ, Matrix.toEuclideanLin (Xk k) χ⟫_ℂ * ⟪χ, Matrix.toEuclideanLin (Xk l) χ⟫_ℂ =
          mpvExpectation A N
              (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow p (by omega)) X *
                ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow q (by omega)) X) -
            mpvExpectation A N
                (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow p (by omega)) X) *
              mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d)
                (ManyBody.chainWindow q (by omega)) X) := by
        rw [← Matrix.toEuclideanLin_mul_apply]
        rfl
      rw [hcov]
      refine hcl.trans ?_
      have hg' : j ≤ g := by omega
      have hh' : n - j ≤ h + p := by omega
      have e1 : r ^ g ≤ r ^ j := pow_le_pow_of_le_one hr0 hr1.le hg'
      have e2 : r ^ (h + p) ≤ r ^ (n - j) := pow_le_pow_of_le_one hr0 hr1.le hh'
      have hj0 : j ≠ 0 := by omega
      simp only [f, hj0, ite_false, zero_add]
      gcongr)
  refine hmain.trans ?_
  gcongr
  have hsplit : ∑ j ∈ Finset.range n, f j =
      ∑ j ∈ Finset.range n, (if j = 0 then 2 * M ^ 2 else 0) +
        C * (∑ j ∈ Finset.range n, r ^ j + ∑ j ∈ Finset.range n, r ^ (n - j)) := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have h1 : ∑ j ∈ Finset.range n, (if j = 0 then 2 * M ^ 2 else 0) ≤ 2 * M ^ 2 := by
    rw [Finset.sum_ite_eq' (Finset.range n) 0]
    split_ifs
    · exact le_rfl
    · positivity
  have h2 := sum_range_pow_le hr0 hr1 n
  have h3 := sum_range_pow_sub_le hr0 hr1 n
  have : C * (∑ j ∈ Finset.range n, r ^ j + ∑ j ∈ Finset.range n, r ^ (n - j)) ≤
      C * (2 * (1 / (1 - r))) := by
    gcongr
    linarith
  linarith

end MPSTensor
