/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Sheet

/-!
# Eliminate all extra physical letters

Select one common product-basis outcome by squared norms, then
normalize the resulting ket. Fixing the extra letters changes
no virtual dimension.
-/

@[expose] public section

open Matrix ManyBody

namespace TNLean.PEPS.Approximation.Empirical

variable {W Z : Type} [Fintype W] [LinearOrder W] [Finite Z] [DecidableEq Z]
  {G : SimpleGraph W} [DecidableRel G.Adj] {d q D : ℕ} (e : Fin q × Z ≃ Fin d)

theorem Bond.smul {u : (W → Fin q) → ℂ} (h : Bond G D u) (hG : G.Connected) (c : ℂ) :
    Bond G D (c • u) := by
  obtain ⟨A, hA, rfl⟩ := h
  let B := Tensor.coherentSum (fun _ : Unit ↦ A) (fun _ ↦ c) (Classical.choice hG.nonempty)
  refine ⟨B, fun i ↦ ?_, funext fun x ↦ ?_⟩
  · simpa [B] using hA i
  · simp [B, Tensor.stateCoeff_coherentSum hG.preconnected]

omit [Finite Z] [DecidableEq Z] in
theorem Bond.slice {ψ : EuclideanSpace ℂ (W → Fin d)} (h : Bond G D ψ.ofLp) (z : W → Z) :
    Bond G D (Sheet.slice e ψ z).ofLp := by
  obtain ⟨A, hA, ha⟩ := h
  let B : Tensor G q := ⟨A.bondDim, fun v η s ↦ A.component v η (e (s, z v))⟩
  exact ⟨B, hA, funext fun x ↦ congrFun ha (Sheet.words e W (x, z))⟩

variable {J : Type*} [Fintype J] {r : ℝ}

omit [Fintype J] in
theorem Bond.normalize {u : EuclideanSpace ℂ (W → Fin q)} (h : Bond G D u.ofLp)
    (hG : G.Connected) (hu : u ≠ 0) (X : J → Matrix (W → Fin q) (W → Fin q) ℂ)
    (hr : ∀ j, ‖toEuclideanLin (X j) u‖ ≤ r * ‖u‖) :
    ∃ v : EuclideanSpace ℂ (W → Fin q), ‖v‖ = 1 ∧ Bond G D v.ofLp ∧
      ∀ j, ‖toEuclideanLin (X j) v‖ ≤ r := by
  have hn := norm_pos_iff.mpr hu
  let c := ((‖u‖⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = ‖u‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨c • u, ?_, h.smul hG c, fun j ↦ ?_⟩
  · rw [norm_smul, hc, inv_mul_cancel₀ hn.ne']
  · rw [map_smul, norm_smul, hc, inv_mul_le_iff₀ hn, mul_comm]
    exact hr j

namespace Sheet

/-- Retain a single sheet without mixing or expanding the output
alphabet. The loss is the square root of the number of tests. -/
theorem select (hG : G.Connected) (X : J → Matrix (W → Fin q) (W → Fin q) ℂ)
    {ψ : EuclideanSpace ℂ (W → Fin d)} (hψ : ψ ≠ 0) (hb : Bond G D ψ.ofLp)
    (hr : 0 ≤ r) (h : ∀ j, ‖toEuclideanLin (extend e (X j)) ψ‖ ≤ r * ‖ψ‖) :
    ∃ v : EuclideanSpace ℂ (W → Fin q), ‖v‖ = 1 ∧ Bond G D v.ofLp ∧
      ∀ j, ‖toEuclideanLin (X j) v‖ ≤ √(Fintype.card J : ℝ) * r := by
  let := Fintype.ofFinite Z
  have ht : 0 < ∑ z, ‖slice e ψ z‖ ^ 2 := by rw [mass]; exact pow_pos (norm_pos_iff.mpr hψ) _
  have hs : ∑ j, ∑ z, ‖toEuclideanLin (X j) (slice e ψ z)‖ ^ 2 ≤
      (√(Fintype.card J : ℝ) * r) ^ 2 * ∑ z, ‖slice e ψ z‖ ^ 2 := by
    simp only [← slice_action, mass, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (h j) 2)).trans_eq ?_
    simp [mul_pow, mul_assoc]
  obtain ⟨z, hz, hX⟩ := exists_slice _ _ ht (by positivity) hs
  exact (hb.slice e z).normalize hG hz X hX

end Sheet

end TNLean.PEPS.Approximation.Empirical
