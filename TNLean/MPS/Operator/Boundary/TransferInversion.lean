/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.TransferSlope
public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# A strip estimate for transfer-matrix inversion

The row identity has an error with one zero per site. A bound on just
two lines suffices to turn this high order zero into exponential
control at every fixed imaginary parameter. We use a disc Schwarz
lemma on a strip of width one. No root count or completeness of an
eigenvector construction enters the argument.
-/

@[expose] public section

noncomputable section

open Complex Metric Filter Set Asymptotics
open scoped Topology Filter ComplexConjugate Real

namespace MPOTensor.TransferRow

/-- Maximum principle on a vertical strip for bounded functions. -/
theorem strip_max {a b C : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ f z)
    (hb : ∃ B : ℝ, ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ B)
    (h₁ : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ C)
    (h₂ : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ C)
    {z : ℂ} (hz : z.re ∈ Icc a b) : ‖f z‖ ≤ C := by
  have h : closure (Complex.re ⁻¹' Ioo a b) ⊆ Complex.re ⁻¹' Icc a b :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have df : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo a b) :=
    DifferentiableOn.diffContOnCl fun _ hw ↦ (hd _ (h hw)).differentiableWithinAt
  apply PhragmenLindelof.vertical_strip df _ h₁ h₂ hz.1 hz.2
  obtain ⟨B, hB⟩ := hb
  refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hab), 0, isBigO_iff.mpr ⟨B, ?_⟩⟩
  filter_upwards [mem_inf_of_right (mem_principal_self (s := Complex.re ⁻¹' Ioo a b))]
    with w hw
  simpa using hB w (Ioo_subset_Icc_self hw)

private lemma disc_power {n : ℕ} (hn : 0 < n) {a b : ℂ → ℂ} {C : ℝ}
    (da : DifferentiableOn ℂ a (ball 0 1))
    (db : DifferentiableOn ℂ b (ball 0 1))
    (h0 : a 0 = 0) (bounded : ∀ z, ‖z‖ < 1 → ‖a z ^ n * b z‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖a z ^ n * b z‖ ≤ C * ‖z‖ ^ n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ n =>
    let f (w : ℂ) := a w ^ (n + 1) * b w
    have df : DifferentiableOn ℂ f (ball 0 1) := (da.pow _).mul db
    have f0 : f 0 = 0 := by simp [f, h0]
    have maps : MapsTo f (ball 0 1) (closedBall (f 0) C) := by
      rw [f0]
      exact fun _ hw ↦ mem_closedBall_zero_iff.mpr (bounded _ (mem_ball_zero_iff.mp hw))
    have d := da.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)
    have d' := db.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)
    have little : (fun w ↦ a w * b w) =o[𝓝 (0 : ℂ)] (fun _ ↦ (1 : ℝ)) := by
      apply (isLittleO_one_iff ℝ).mpr
      change Tendsto (a * b) _ _
      simpa only [Pi.mul_apply, h0, zero_mul] using (d.mul d').continuousAt.tendsto
    have est : (fun w ↦ f w - f 0) =o[𝓝 (0 : ℂ)] (fun w ↦ ‖w - 0‖ ^ n) := by
      rw [f0]
      simpa only [h0, sub_zero, f, pow_succ, mul_assoc, mul_one] using
        (d.hasDerivAt.isBigO_sub.norm_right.pow n).mul_isLittleO little
    have res := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO df maps est
      (mem_ball_zero_iff.mpr hz)
    simpa only [f0, dist_zero_right, div_one] using res

/-- On the middle line of a strip, a zero of order `n` at the origin
improves the edge estimate by the `n`th power of the disc radius. -/
theorem strip_power {n : ℕ} (hn : 0 < n) {a b : ℂ → ℂ} {C : ℝ}
    (da : ∀ z : ℂ, z.re ∈ Icc (-(1 / 2)) (1 / 2) → DifferentiableAt ℂ a z)
    (db : ∀ z : ℂ, z.re ∈ Icc (-(1 / 2)) (1 / 2) → DifferentiableAt ℂ b z)
    (h0 : a 0 = 0)
    (hb : ∃ B : ℝ, ∀ z : ℂ, z.re ∈ Icc (-(1 / 2)) (1 / 2) → ‖a z ^ n * b z‖ ≤ B)
    (edges : ∀ z : ℂ, |z.re| = 1 / 2 → ‖a z ^ n * b z‖ ≤ C)
    (y : ℝ) : ‖a (I * y) ^ n * b (I * y)‖ ≤ C * |radius y| ^ n := by
  let g z := stripPoint z - 1 / 2
  have g0 : g 0 = 0 := by simp [g, stripPoint, halfPlane]
  have dg : DifferentiableOn ℂ g (ball 0 1) := stripPoint_differentiable.sub_const _
  have valid (w : ℂ) (hw : ‖w‖ < 1) : (g w).re ∈ Icc (-(1 / 2)) (1 / 2) := by
    have m := stripPoint_mem hw
    norm_num [g, Complex.div_re]
    constructor <;> linarith [m.1, m.2]
  have small (w) (hw : ‖w‖ < 1) : ‖a (g w) ^ n * b (g w)‖ ≤ C :=
    strip_max (f := fun z ↦ a z ^ n * b z) (by norm_num : -(1 / 2 : ℝ) < 1 / 2)
      (fun z hz ↦ ((da z hz).pow n).mul (db z hz)) hb
      (fun z hz ↦ edges _ (by rw [hz, abs_neg, abs_of_pos (by norm_num)]))
      (fun z hz ↦ edges _ (by rw [hz, abs_of_pos (by norm_num)])) (valid w hw)
  have comp (u : ℂ → ℂ)
      (du : ∀ z : ℂ, z.re ∈ Icc (-(1 / 2)) (1 / 2) → DifferentiableAt ℂ u z) :
      DifferentiableOn ℂ (fun w ↦ u (g w)) (ball 0 1) :=
    fun w hw ↦ (du _ (valid w (mem_ball_zero_iff.mp hw))).comp_differentiableWithinAt
      w (dg w hw)
  have ht : ‖-I * radius y‖ < 1 := by simpa using radius_lt y
  have res := disc_power hn (comp _ da) (comp _ db) (by rw [g0, h0]) small ht
  rw [show g (-I * radius y) = I * y from stripPoint_radius y,
    show ‖-I * (radius y : ℂ)‖ = |radius y| by simp] at res
  exact res

private lemma denominator {z : ℂ} (hz : z.re ∈ Icc (-(1 / 2)) (1 / 2)) :
    1 + ‖z‖ ^ 2 ≤ 2 * ‖1 - z ^ 2‖ := by
  have h := Complex.re_le_norm (1 - z ^ 2)
  rw [Complex.sub_re, Complex.one_re, sq, Complex.mul_re] at h
  rw [Complex.sq_norm, Complex.normSq_apply, sq]
  nlinarith [hz.1, hz.2]

private lemma edge_norm {z : ℂ} (hz : |z.re| = 1 / 2) :
    ‖1 - z ^ 2‖ = ‖z‖ * ‖3 / 2 + I * (z.im : ℂ)‖ := by
  have hr := congrArg (fun t : ℝ ↦ t ^ 2) hz
  simp only [sq_abs] at hr
  have sqeq : ‖1 - z ^ 2‖ ^ 2 = (‖z‖ * ‖3 / 2 + I * (z.im : ℂ)‖) ^ 2 := by
    rw [mul_pow]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    norm_num [Complex.normSq_apply, sq, Complex.div_re, Complex.div_im]
    linear_combination (z.re ^ 2 + z.im ^ 2 - 4) * hr
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp sqeq

/-- Entire rows with a polynomial bound of degree `n`. A length `n`
contraction of local affine matrices satisfies this condition. -/
structure RowGrowth (n : ℕ) (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖f z‖ ≤ B * (1 + ‖z‖) ^ n

private lemma denom_pos {z : ℂ} (hz : z.re ∈ Icc (-(1 / 2)) (1 / 2)) :
    0 < ‖1 - z ^ 2‖ := by nlinarith [denominator hz]

private lemma fused_bound {n : ℕ} {F : ℂ → ℂ} (hf : RowGrowth n F) :
    ∃ B : ℝ, ∀ z : ℂ, z.re ∈ Icc (-(1 / 2)) (1 / 2) →
      ‖(-z / (1 - z ^ 2)) ^ n * F z‖ ≤ B := by
  obtain ⟨B, hB, bd⟩ := hf.bound
  refine ⟨B * 4 ^ n, fun z hz ↦ ?_⟩
  have e : ‖z‖ / ‖1 - z ^ 2‖ * (1 + ‖z‖) ≤ 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (denom_pos hz)]
    nlinarith [denominator hz, sq_nonneg (‖z‖ - 1)]
  rw [norm_mul, norm_pow, norm_div, norm_neg]
  apply le_trans (mul_le_mul_of_nonneg_left (bd z) (by positivity))
  rw [mul_left_comm, ← mul_pow]
  gcongr

/-- The two-row identity has a uniformly bounded fused remainder on the
strip edges. Reflection turns the product into a squared modulus. -/
theorem inversion_estimate {n : ℕ} (hn : 0 < n) {T F : ℂ → ℂ} (hf : RowGrowth n F)
    (symm : ∀ z, T (1 - conj z) = conj (T z))
    (inv : ∀ z, T (z + 1) * T z = (1 - z ^ 2) ^ n + (-z) ^ n * F z)
    (edges : ∀ z : ℂ, |z.re| = 1 / 2 → ‖F z‖ ≤ 3 * ‖3 / 2 + I * (z.im : ℂ)‖ ^ n)
    (y : ℝ) : ‖T (I * y)‖ ^ 2 ≤ (1 + y ^ 2) ^ n * (1 + 3 * |radius y| ^ n) := by
  let a (z : ℂ) := -z / (1 - z ^ 2)
  have da (z : ℂ) (hz : z.re ∈ Icc (-(1 / 2)) (1 / 2)) :
      DifferentiableAt ℂ a z :=
    differentiableAt_id.neg.div
      (differentiableAt_const _ |>.sub (differentiableAt_id.pow 2))
      (norm_pos_iff.mp (denom_pos hz))
  have edge (z : ℂ) (hz : |z.re| = 1 / 2) : ‖a z ^ n * F z‖ ≤ 3 := by
    rw [norm_mul, norm_pow, show a z = -z / (1 - z ^ 2) from rfl,
      norm_div, norm_neg, div_pow, div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos (denom_pos (abs_le.mp hz.le)) _), edge_norm hz, mul_pow,
      mul_left_comm (3 : ℝ)]
    gcongr
    exact edges z hz
  have err := strip_power hn da (fun z _ ↦ hf.diff z) (by simp [a]) (fused_bound hf) edge y
  let z : ℂ := I * y
  have e : z + 1 = 1 - conj z := by simp [z, add_comm]
  have val : 1 - z ^ 2 = ((1 + y ^ 2 : ℝ) : ℂ) := by
    simp [z, mul_pow, Complex.I_sq]
  have nz : 1 - z ^ 2 ≠ 0 := by rw [val]; positivity
  have eq : conj (T z) * T z = (1 - z ^ 2) ^ n * (1 + a z ^ n * F z) := by
    rw [← symm, ← e, inv, mul_add, mul_one,
      show a z = -z / (1 - z ^ 2) from rfl, div_pow, ← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero n nz)]
  have h := congrArg norm eq
  rw [norm_mul, Complex.norm_conj, ← sq, norm_mul, norm_pow, val,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  apply le_trans h.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_add_le _ _).trans (add_le_add norm_one.le err)

theorem RowGrowth.const (c : ℂ) : RowGrowth 0 (fun _ ↦ c) :=
  ⟨differentiable_const _, ‖c‖, norm_nonneg _, by simp⟩

theorem RowGrowth.affine (a b : ℂ) : RowGrowth 1 (fun z ↦ a + z * b) := by
  refine ⟨by fun_prop, ‖a‖ + ‖b‖, by positivity, fun z ↦ ?_⟩
  apply (norm_add_le _ _).trans
  rw [norm_mul, pow_one]
  nlinarith [norm_nonneg b, mul_nonneg (norm_nonneg a) (norm_nonneg z)]

theorem RowGrowth.mul {n m : ℕ} {f g : ℂ → ℂ} (hf : RowGrowth n f)
    (hg : RowGrowth m g) : RowGrowth (n + m) (fun z ↦ f z * g z) := by
  obtain ⟨a, ha, h⟩ := hf.bound
  obtain ⟨b, hb, h'⟩ := hg.bound
  refine ⟨hf.diff.mul hg.diff, a * b, by positivity, fun z ↦ ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm a]
  gcongr
  · exact h z
  · exact h' z

theorem RowGrowth.sum {ι : Type*} {n : ℕ} {f : ι → ℂ → ℂ} (s : Finset ι)
    (h : ∀ i, RowGrowth n (f i)) : RowGrowth n (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  choose b hb h' using fun i ↦ (h i).bound
  refine ⟨Differentiable.fun_sum fun i _ ↦ (h i).diff, ∑ i ∈ s, b i,
    Finset.sum_nonneg fun i _ ↦ hb i, fun z ↦ ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h' i z)

end MPOTensor.TransferRow
