/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fixed-dimension optimum in the product-weighted box comparison

Tan, Zhang and Liao (arXiv:2612.35848, Eq. (25)) give upper trials indexed
by a positive parameter. Section V asks for the infimum over general
profiles at fixed spatial dimension. The finite inequality here compares
an arbitrary admissible product with one member of their trial family.
It needs only the collinear overlap condition.

The key is to choose the mass of a discrete Dirichlet resolvent *after*
seeing the longitudinal energy. This produces the correct power of the
longitudinal mean. The overlap condition then transfers the result to
all transverse factors at once.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace TNLean.PEPS.BoxProduct

private lemma sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope sinh cosh hx
    continuous_sinh.continuousOn (fun u _ ↦ hasDerivAt_sinh u)
  rw [sinh_zero, sub_zero, sub_zero] at he
  rw [mul_comm, ← div_lt_iff₀ hx, ← he]
  exact cosh_strictMonoOn (le_of_lt hy.1) hx.le hy.2

/-- Integral of the normalized Helmholtz profile, Eq. (23a). -/
def first (a : ℝ) := 1 - tanh a / a

theorem first_pos {a : ℝ} (ha : 0 < a) : 0 < first a := by
  rw [first, sub_pos, div_lt_iff₀ ha, one_mul, tanh_eq_sinh_div_cosh,
    div_lt_iff₀ (cosh_pos a)]
  exact sinh_lt_mul_cosh ha

/-- Unit-source response multiplied by the mass, sampled on a grid of
`n` steps with both endpoints fixed at zero. -/
private def profile {n : ℕ} (x : ℝ) (i : Fin n) : ℝ :=
  1 - cosh ((2 * i.val - (n : ℝ)) * x) / cosh (n * x)

private lemma sum_cosh (n : ℕ) (x : ℝ) :
    2 * sinh x * ∑ i : Fin n, cosh ((2 * i.val - (n : ℝ)) * x) =
    2 * sinh (n * x) * cosh x := by
  let f (i : ℕ) := sinh ((2 * (i : ℝ) - n) * x - x)
  have ht (i : ℕ) :
      2 * sinh x * cosh ((2 * (i : ℝ) - n) * x) = f (i + 1) - f i := by
    dsimp only [f]
    push_cast
    rw [show (2 * ((i : ℝ) + 1) - n) * x - x = (2 * (i : ℝ) - n) * x + x by ring,
      sinh_add, sinh_sub]
    ring
  rw [mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦
    2 * sinh x * cosh ((2 * (i : ℝ) - n) * x))]
  simp_rw [ht]
  rw [sum_range_sub]
  unfold f
  push_cast
  rw [show (2 * (n : ℝ) - n) * x - x = n * x - x by ring,
    show (2 * (0 : ℝ) - n) * x - x = -(n * x + x) by ring, sinh_neg,
    sinh_sub, sinh_add]
  ring

private lemma profile_mass {n : ℕ} [NeZero n] {x : ℝ} (hx : 0 < x) :
    ∑ i : Fin n, profile x i ≤ n * first (n * x) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hs := sinh_pos_iff.mpr (mul_pos hn hx)
  have hp := sinh_pos_iff.mpr hx
  have hl : sinh (n * x) / x ≤ ∑ i : Fin n, cosh ((2 * i.val - (n : ℝ)) * x) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * sinh x by positivity)
    rw [sum_cosh]
    field_simp
    exact (sinh_lt_mul_cosh hx).le
  simp only [profile, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← div_eq_mul_inv]
  refine (sub_le_sub (le_refl _) (div_le_div_of_nonneg_right hl (cosh_pos _).le)).trans_eq ?_
  rw [first, tanh_eq_sinh_div_cosh]
  field_simp

variable {ℓ : ℕ}

private lemma profile_zero (x : ℝ) :
    profile x (0 : Fin (ℓ + 1)) = 0 := by
  simp only [profile, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub, neg_mul, cosh_neg]
  rw [div_self (cosh_pos _).ne', sub_self]

private lemma profile_equation (x : ℝ) {i : Fin (ℓ + 1)} (hi : i ≠ 0) :
    (2 + 4 * sinh x ^ 2) * profile x i -
      profile x (i + 1) - profile x (i - 1) = 4 * sinh x ^ 2 := by
  let y := (2 * (i.val : ℝ) - (ℓ + 1 : ℕ)) * x
  have ha : profile x (i + 1) = 1 - cosh (y + 2 * x) / cosh ((ℓ + 1 : ℕ) * x) := by
    simp only [profile, Fin.val_add_one]
    dsimp only [y]
    split
    · rename_i he
      subst i
      rw [Fin.val_last]
      push_cast
      rw [show (2 * (0 : ℝ) - (ℓ + 1)) * x =
        -((2 * (ℓ : ℝ) - (ℓ + 1)) * x + 2 * x) by ring, cosh_neg]
    · push_cast
      rw [show (2 * ((i.val : ℝ) + 1) - (ℓ + 1)) * x =
        (2 * (i.val : ℝ) - (ℓ + 1)) * x + 2 * x by ring]
  have hb : profile x (i - 1) = 1 - cosh (y - 2 * x) / cosh ((ℓ + 1 : ℕ) * x) := by
    have hk : 1 ≤ i.val := Fin.pos_iff_ne_zero.mpr hi
    simp only [profile, Fin.val_sub_one_of_ne_zero hi, Nat.cast_sub hk, Nat.cast_one, y]
    rw [show (2 * ((i.val : ℝ) - 1) - (ℓ + 1 : ℕ)) * x =
      (2 * (i.val : ℝ) - (ℓ + 1 : ℕ)) * x - 2 * x by ring]
  rw [ha, hb, cosh_add, cosh_sub, cosh_two_mul, cosh_sq x]
  unfold profile
  dsimp only [y]
  ring


/-- Twice the longitudinal difference cost plus a mass term. -/
private def form (m : ℝ) (c d : Fin (ℓ + 1) → ℝ) : ℝ :=
  ∑ i, ((c (i + 1) - c i) * (d (i + 1) - d i) + m * c i * d i)

private lemma form_apply (m : ℝ) (c d : Fin (ℓ + 1) → ℝ) :
    form m c d = ∑ i, c i * ((2 + m) * d i - d (i + 1) - d (i - 1)) := by
  have he : ∑ i, c (i + 1) * (d (i + 1) - d i) = ∑ i, c i * (d i - d (i - 1)) := by
    simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin (ℓ + 1))) (fun i ↦ c i * (d i - d (i - 1)))
  calc
    _ = (∑ i, c (i + 1) * (d (i + 1) - d i)) +
        ∑ i, c i * ((1 + m) * d i - d (i + 1)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by
      rw [he, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring

private lemma form_profile (x : ℝ) {c : Fin (ℓ + 1) → ℝ} (h : c 0 = 0) :
    form (4 * sinh x ^ 2) c (profile x) = 4 * sinh x ^ 2 * ∑ i, c i := by
  rw [form_apply, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 0
  · simp [hi, h]
  rw [profile_equation x hi, mul_comm]

private lemma form_self (m : ℝ) (c : Fin (ℓ + 1) → ℝ) :
    form m c c = (2 + m) * ∑ i, c i ^ 2 - 2 * ∑ i, c i * c (i + 1) := by
  have he : ∑ i, c (i + 1) ^ 2 = ∑ i, c i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (ℓ + 1))) (fun i ↦ c i ^ 2)
  calc
    _ = (∑ i, c (i + 1) ^ 2) +
        ∑ i, ((1 + m) * c i ^ 2 - 2 * (c i * c (i + 1))) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by
      rw [he, sum_sub_distrib, ← mul_sum, ← mul_sum]
      ring

private lemma form_cauchy {m : ℝ} (hm : 0 ≤ m)
    (c d : Fin (ℓ + 1) → ℝ) (hc : 0 < form m c c) :
    (form m c d) ^ 2 ≤ form m c c * form m d d := by
  let z i := form m c c * d i - form m c d * c i
  have hp : 0 ≤ form m z z := by
    apply sum_nonneg
    intro i _
    rw [mul_assoc]
    exact add_nonneg (mul_self_nonneg _) (mul_nonneg hm (mul_self_nonneg _))
  have he : form m z z = form m c c ^ 2 * form m d d -
      2 * form m c c * form m c d * form m c d + form m c d ^ 2 * form m c c := by
    suffices ∀ a b : ℝ,
        form m (fun i ↦ a * d i - b * c i) (fun i ↦ a * d i - b * c i) =
          a ^ 2 * form m d d - 2 * a * b * form m c d + b ^ 2 * form m c c from this _ _
    intro a b
    simp only [form, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  exact le_of_mul_le_mul_left (by linarith only [hp, he]) hc


/-- Match the mass to `r` times the normalized longitudinal difference
energy. The parameter `r` is the number of transverse directions. -/
private lemma massive_control {c : Fin (ℓ + 1) → ℝ} (hc : c 0 = 0)
    (hc' : ∑ i, c i ^ 2 = (ℓ : ℝ) + 1)
    {b : ℝ} (hb : 0 < b) (he : ∑ i, c i * c (i + 1) = (1 - b) * (ℓ + 1))
    {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ 2 * a ^ 2 ≤ ((ℓ : ℝ) + 1) ^ 2 * r * b ∧
      r * ((∑ i, c i) / (ℓ + 1)) ^ 2 ≤ (r + 1) * first a := by
  let x := arsinh √(r * b / 2)
  let n : ℝ := (ℓ : ℝ) + 1
  have hn : 0 < n := by unfold n; positivity
  have hx : 0 < x := arsinh_pos_iff.mpr (by positivity)
  have hs : 4 * sinh x ^ 2 = 2 * r * b := by
    rw [show sinh x = √(r * b / 2) from sinh_arsinh _, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨n * x, mul_pos hn hx, ?_, ?_⟩
  · rw [mul_pow]
    have hr' : 2 * x ^ 2 ≤ r * b := by
      linarith only [hs, pow_le_pow_left₀ hx.le (self_le_sinh_iff.mpr hx.le) 2]
    change 2 * (n ^ 2 * x ^ 2) ≤ n ^ 2 * r * b
    linarith only [mul_le_mul_of_nonneg_left hr' (sq_nonneg n)]
  have hj : form (4 * sinh x ^ 2) c c = 2 * b * n * (r + 1) := by
    rw [form_self, hc', he, hs]
    unfold n
    ring
  have hp := form_cauchy (show 0 ≤ 4 * sinh x ^ 2 by positivity) c (profile x)
    (hj.symm ▸ (by positivity : 0 < 2 * b * n * (r + 1)))
  rw [hj, form_profile x hc, form_profile x (profile_zero x), hs] at hp
  have hm := profile_mass (n := ℓ + 1) hx
  rw [Nat.cast_add, Nat.cast_one] at hm
  have hq := hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2 * r * b by positivity)) (by positivity))
  change r * ((∑ i, c i) / n) ^ 2 ≤ (r + 1) * first (n * x)
  change (2 * r * b * ∑ i, c i) ^ 2 ≤
    2 * b * n * (r + 1) * (2 * r * b * (n * first (n * x))) at hq
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * r * b ^ 2 by positivity)
  linarith only [hq]

/-- Product arrays with `ℓ` longitudinal and `ℓ+1` transverse entries.
Both sequences have squared norm `ℓ+1`. Insert a zero in the first
position of the longitudinal array. No profile shape is required. -/
structure Profiles (ℓ : ℕ) where
  c : Fin (ℓ + 1) → ℝ
  d : Fin (ℓ + 1) → ℝ
  zero : c 0 = 0
  bond_norm : ∑ i, c i ^ 2 = (ℓ : ℝ) + 1
  site_norm : ∑ i, d i ^ 2 = (ℓ : ℝ) + 1
  bond_pos : 0 < ∑ i, c i
  site_pos : 0 < ∑ i, d i
  align : 0 ≤ ∑ i, c i * d i
  along : ((ℓ : ℝ) + 1) * (∑ i, c i * c (i + 1)) ≤ (∑ i, c i * d i) ^ 2

namespace Profiles

variable (W : Profiles ℓ)

def bondMean : ℝ := (∑ i, W.c i) / (ℓ + 1)
def siteMean : ℝ := (∑ i, W.d i) / (ℓ + 1)
def loss : ℝ := 1 - (∑ i, W.c i * W.c (i + 1)) / (ℓ + 1)
def alignment : ℝ := (∑ i, W.c i * W.d i) / (ℓ + 1)

/-- `K₄ / K₀` with `r` transverse directions. -/
def meanRatio (r : ℕ) : ℝ :=
  (((ℓ : ℝ) + 1) / ℓ) * W.bondMean ^ 2 * (W.siteMean ^ 2) ^ r

/-- The threshold in Eq. (3) in dimension `r + 1`. -/
def threshold (r : ℕ) : ℝ :=
  (2 * W.loss + W.alignment ^ 2 - 1) / W.meanRatio r

private lemma along_eq :
    ∑ i, W.c i * W.c (i + 1) = (1 - W.loss) * (ℓ + 1) := by
  rw [loss, sub_sub_cancel, div_mul_cancel₀ _ (by positivity)]

theorem loss_pos : 0 < W.loss := by
  have he : ∑ i, (W.c (i + 1) - W.c i) ^ 2 = 2 * W.loss * (ℓ + 1) := by
    have h := form_self 0 W.c
    rw [W.bond_norm, W.along_eq] at h
    simp only [form, zero_mul, add_zero, ← sq] at h
    linarith
  by_contra! h
  have hz : ∑ i, (W.c (i + 1) - W.c i) ^ 2 = 0 :=
    le_antisymm (he.trans_le (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) (by positivity)))
      (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hconst (i : Fin (ℓ + 1)) : W.c (i + 1) = W.c i := by
    have hh := (sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg (W.c (j + 1) - W.c j))).mp hz i (mem_univ i)
    simpa [sub_eq_zero] using hh
  have hall (i : Fin (ℓ + 1)) : W.c i = 0 := by
    induction i using Fin.induction with
    | zero => exact W.zero
    | succ i ih =>
      rw [show i.succ = i.castSucc + 1 by simp, hconst, ih]
  exact W.bond_pos.ne' (sum_eq_zero fun i _ ↦ hall i)


theorem bondMean_pos : 0 < W.bondMean := div_pos W.bond_pos (by positivity)
theorem siteMean_pos : 0 < W.siteMean := div_pos W.site_pos (by positivity)

private lemma mean_sq (f : Fin (ℓ + 1) → ℝ) :
    (((∑ i, f i) / (ℓ + 1)) : ℝ) ^ 2 ≤ (∑ i, f i ^ 2) / (ℓ + 1) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one] at h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (ℓ : ℝ) + 1)).trans_eq (by ring)

theorem siteMean_sq_le : W.siteMean ^ 2 ≤ 1 :=
  (mean_sq W.d).trans_eq (by rw [W.site_norm, div_self (by positivity)])

private lemma overlap : 1 - W.loss ≤ W.alignment ^ 2 := by
  rw [loss, sub_sub_cancel, alignment, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_right W.along (by positivity : 0 ≤ (ℓ : ℝ) + 1))

private lemma alignment_le : W.alignment ^ 2 ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ W.c W.d
  rw [W.bond_norm, W.site_norm, ← sq] at h
  rw [alignment, div_pow, div_le_iff₀ (by positivity), one_mul]
  exact h

theorem siteMean_le : W.siteMean ≤ W.bondMean + √(2 * W.loss) := by
  have ha : W.alignment ^ 2 ≤ W.alignment := by
    have h₀ : 0 ≤ W.alignment := div_nonneg W.align (by positivity)
    have h₁ : W.alignment ≤ 1 := by nlinarith only [W.alignment_le]
    simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left h₁ h₀
  have he : (∑ i, (W.d i - W.c i) ^ 2) / (ℓ + 1) = 2 * (1 - W.alignment) := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum,
      W.site_norm, W.bond_norm, alignment]
    rw [show (∑ i, W.d i * W.c i) = ∑ i, W.c i * W.d i by
      exact sum_congr rfl fun i _ ↦ mul_comm _ _]
    field_simp
    ring
  have h := mean_sq (fun i ↦ W.d i - W.c i)
  rw [he, sum_sub_distrib, sub_div] at h
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt
    (h.trans (by linarith only [ha, W.overlap])))

theorem meanRatio_pos (hℓ : 0 < ℓ) (r : ℕ) : 0 < W.meanRatio r := by
  have hb := W.bondMean_pos
  have hs := W.siteMean_pos
  unfold meanRatio
  positivity

theorem loss_le (hℓ : 0 < ℓ) (r : ℕ) : W.loss ≤ W.threshold r * W.meanRatio r := by
  rw [threshold, div_mul_cancel₀ _ (W.meanRatio_pos hℓ r).ne']
  linarith only [W.overlap]

theorem threshold_pos (hℓ : 0 < ℓ) (r : ℕ) : 0 < W.threshold r :=
  pos_of_mul_pos_left (W.loss_pos.trans_le (W.loss_le hℓ r)) (W.meanRatio_pos hℓ r).le

/-- Quantitative transfer of the normalized bond mean to every transverse
factor. A bounded scaled threshold makes the correction tend to one. -/
theorem mean_transfer (hℓ : 0 < ℓ) (r : ℕ) :
    W.siteMean ≤ W.bondMean *
      (1 + √(2 * W.threshold r * (((ℓ : ℝ) + 1) / ℓ))) := by
  have ht := W.threshold_pos hℓ r
  have hb := W.bondMean_pos
  refine W.siteMean_le.trans ?_
  rw [mul_add, mul_one]
  refine add_le_add (le_refl _) ?_
  rw [← Real.sqrt_sq hb.le, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hh := pow_le_pow_left₀ (sq_nonneg _) W.siteMean_sq_le r
  rw [one_pow] at hh
  have hl : W.meanRatio r ≤ ((ℓ + 1) / (ℓ : ℝ)) * W.bondMean ^ 2 :=
    (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (mul_one _)
  have hz := (W.loss_le hℓ r).trans (mul_le_mul_of_nonneg_left hl ht.le)
  linarith only [hz]

end Profiles


/-- Integral of the squared Helmholtz profile, Eq. (23b). -/
def second (a : ℝ) := 1 - 3 * tanh a / (2 * a) + 1 / (2 * cosh a ^ 2)

theorem second_pos {a : ℝ} (ha : 0 < a) : 0 < second a := by
  let f x := 2 * x * cosh x ^ 2 + x - 3 * sinh x * cosh x
  let f' x := 4 * sinh x * (x * cosh x - sinh x)
  have hd (x : ℝ) : HasDerivAt f (f' x) x := by
    have hx := hasDerivAt_id' x
    have hs := hasDerivAt_sinh x
    have hc := hasDerivAt_cosh x
    convert (((hx.const_mul 2).mul (hc.pow 2)).add hx).sub
      ((hs.const_mul 3).mul hc) using 1
    unfold f'
    norm_num [Pi.pow_apply]
    nlinarith only [cosh_sq_sub_sinh_sq x]
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f f' ha
    (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).continuousOn
    (fun x _ ↦ hd x)
  have he' : 0 < f' x := mul_pos (mul_pos (by norm_num) (sinh_pos_iff.mpr hx.1))
    (sub_pos.mpr (sinh_lt_mul_cosh hx.1))
  rw [he, show f 0 = 0 by simp [f], sub_zero, sub_zero] at he'
  have hp := (div_pos_iff_of_pos_right ha).mp he'
  unfold f at hp
  rw [second, tanh_eq_sinh_div_cosh]
  have hc := cosh_pos a
  field_simp
  linarith only [hp]

/-- The trial coefficient `Φ` in dimension `r + 1`, in the form obtained
using the energy identity `J = 4 a² (I₁ - I₂)`. -/
def trial (r : ℕ) (a : ℝ) : ℝ :=
  2 * a ^ 2 * (first a - second a) * second a ^ r / (first a ^ 2) ^ (r + 1)

/-- Dual expression for the leading threshold in dimension `r + 1`. -/
def dual (r : ℕ) (a : ℝ) : ℝ :=
  2 * a ^ 2 / r * ((r : ℝ) / ((r + 1) * first a)) ^ (r + 1)

private lemma weighted_amgm {y : ℝ} (hy : 0 < y) (r : ℕ) :
    (r + 1 - r * y) * y ^ r ≤ 1 := by
  have he := one_add_mul_le_pow (show -2 ≤ (1 / y - 1) by
    linarith only [one_div_pos.mpr hy]) (r + 1)
  rw [add_sub_cancel, div_pow, one_pow, le_div_iff₀ (pow_pos hy _), pow_succ] at he
  push_cast at he
  refine le_trans (le_of_eq ?_) he
  field_simp
  ring

theorem trial_le_dual {r : ℕ} (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    trial r a ≤ dual r a := by
  have h₁ := first_pos ha
  have h₂ := second_pos ha
  let y := (r + 1) * second a / (r * first a)
  have hy : 0 < y := by unfold y; positivity
  have hd : 0 ≤ dual r a := by unfold dual; positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (weighted_amgm hy r) hd).trans_eq (mul_one _))
  unfold trial dual y
  rw [pow_succ, pow_succ]
  simp only [div_pow, mul_pow]
  field_simp
  ring


/-- A dual trial controlled by the longitudinal difference cost alone. -/
theorem Profiles.exists_dual (W : Profiles ℓ) {r : ℕ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ dual r a * (W.bondMean ^ 2) ^ (r + 1) ≤
      ((ℓ : ℝ) + 1) ^ 2 * W.loss := by
  obtain ⟨a, ha, hb, hh⟩ := massive_control W.zero W.bond_norm W.loss_pos W.along_eq
    (show (0 : ℝ) < r by positivity)
  have h₁ := first_pos ha
  have ht : (r : ℝ) / ((r + 1) * first a) * W.bondMean ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    exact hh
  refine ⟨a, ha, ?_⟩
  rw [dual, mul_assoc, ← mul_pow]
  have hp := pow_le_pow_left₀ (by positivity) ht (r + 1)
  rw [one_pow] at hp
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  rw [mul_one, div_le_iff₀ (by positivity)]
  linarith only [hb]

private lemma Profiles.exists_dual_bound (W : Profiles ℓ) (hℓ : 0 < ℓ) {r : ℕ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ dual r a ≤
      ((ℓ : ℝ) + 1) ^ 2 * (((ℓ : ℝ) + 1) / ℓ) * W.threshold r *
        (1 + √(2 * W.threshold r * (((ℓ : ℝ) + 1) / ℓ))) ^ (2 * r) := by
  obtain ⟨a, ha, hc⟩ := W.exists_dual hr
  have hb := W.bondMean_pos
  have hs := W.siteMean_pos
  have ht := W.threshold_pos hℓ r
  refine ⟨a, ha, ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < (W.bondMean ^ 2) ^ (r + 1) by positivity)
  refine hc.trans ((mul_le_mul_of_nonneg_left (W.loss_le hℓ r) (sq_nonneg _)).trans ?_)
  let f := 1 + √(2 * W.threshold r * (((ℓ : ℝ) + 1) / ℓ))
  have he : (W.siteMean ^ 2) ^ r ≤ (W.bondMean ^ 2) ^ r * f ^ (2 * r) := by
    rw [pow_mul f, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hs.le (W.mean_transfer hℓ r) 2) r
  unfold meanRatio
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) ht.le) (sq_nonneg _)).trans_eq ?_
  rw [pow_succ]
  dsimp only [f]
  ring


/-- The stationarity equation for spatial dimension `d`. There is one
strictly positive root when `d ≥ 2`. -/
def stationarity (d x : ℝ) : ℝ :=
  (d + 2) * (x - tanh x) - d * x * tanh x ^ 2

private lemma tanh_sub_sq (x : ℝ) : 1 - tanh x ^ 2 = 1 / cosh x ^ 2 := by
  rw [tanh_eq_sinh_div_cosh, div_pow]
  have h := cosh_pos x
  field_simp
  linarith only [cosh_sq_sub_sinh_sq x]

private lemma tanh_deriv (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  rw [tanh_sub_sq]
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq] at h
  rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
  exact h

private def slope (d x : ℝ) : ℝ :=
  tanh x / cosh x ^ 2 * (sinh (2 * x) - d * (2 * x))

private lemma stationary_deriv (d x : ℝ) :
    HasDerivAt (stationarity d) (slope d x) x := by
  have hx := hasDerivAt_id' x
  have ht := tanh_deriv x
  convert (((hx.sub ht).const_mul (d + 2)).sub
    ((hx.const_mul d).mul (ht.pow 2))) using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  unfold slope
  rw [sinh_two_mul, tanh_sub_sq, tanh_eq_sinh_div_cosh]
  have hc := cosh_pos x
  field_simp
  nlinarith only [congrArg (fun y ↦ y * d * cosh x ^ 2) (cosh_sq_sub_sinh_sq x)]

private lemma stationary_mvt (d : ℝ) {x y : ℝ} (h : x < y) :
    ∃ z ∈ Set.Ioo x y, slope d z = (stationarity d y - stationarity d x) / (y - x) :=
  exists_hasDerivAt_eq_slope _ _ h
    (continuous_iff_continuousAt.mpr fun z ↦ (stationary_deriv d z).continuousAt).continuousOn
    (fun z _ ↦ stationary_deriv d z)

private lemma slope_sign {x : ℝ} (hx : 0 < x) : 0 < tanh x / cosh x ^ 2 := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (div_pos (sinh_pos_iff.mpr hx) (cosh_pos _)) (pow_pos (cosh_pos _) _)

private lemma increasing_ratio {x y : ℝ} (hx : 0 < x) (h : x < y) :
    sinh x / x < sinh y / y := by
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (fun t ↦ sinh t / t)
    (fun t ↦ (cosh t * t - sinh t * 1) / t ^ 2) h
    (continuous_sinh.continuousOn.div continuous_id.continuousOn
      (fun u hu ↦ (hx.trans_le hu.1).ne'))
    (fun u hu ↦ (hasDerivAt_sinh u).div (hasDerivAt_id' u) (hx.trans hu.1).ne')
  have hp := hx.trans hz.1
  have ht : 0 < (cosh z * z - sinh z * 1) / z ^ 2 :=
    div_pos (sub_pos.mpr (by simpa [mul_comm] using sinh_lt_mul_cosh hp)) (pow_pos hp _)
  rw [he, div_pos_iff_of_pos_right (sub_pos.mpr h), sub_pos] at ht
  exact ht

private lemma stationary_persistent {d x y : ℝ} (hx : 0 < x)
    (hg : 0 ≤ stationarity d x) (h : x < y) :
    0 < stationarity d y := by
  obtain ⟨a, ha, he⟩ := stationary_mvt d hx
  obtain ⟨b, hb, hf⟩ := stationary_mvt d h
  have h₁ : d ≤ sinh (2 * a) / (2 * a) := by
    rw [le_div_iff₀ (by linarith [ha.1] : 0 < 2 * a), ← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ (slope_sign ha.1)
    change 0 ≤ slope d a
    rw [he, show stationarity d 0 = 0 by simp [stationarity, tanh_eq_sinh_div_cosh],
      sub_zero, sub_zero]
    exact div_nonneg hg hx.le
  have h₂ := h₁.trans_lt (increasing_ratio (by linarith [ha.1]) (by linarith [ha.2, hb.1] :
    2 * a < 2 * b))
  rw [lt_div_iff₀ (by linarith [hb.1] : 0 < 2 * b)] at h₂
  have hs : 0 < slope d b := mul_pos (slope_sign (hx.trans hb.1)) (sub_pos.mpr h₂)
  rw [hf, div_pos_iff_of_pos_right (sub_pos.mpr h), sub_pos] at hs
  exact hg.trans_lt hs

theorem exists_unique_parameter {d : ℝ} (hd : 2 ≤ d) :
    ∃! a : ℝ, 0 < a ∧ stationarity d a = 0 := by
  let x := arsinh 1 / 2
  have hx : 0 < x := div_pos (arsinh_pos_iff.mpr (by norm_num)) (by norm_num)
  have hsmall : stationarity d x < 0 := by
    obtain ⟨a, ha, he⟩ := stationary_mvt d hx
    have hc : cosh (2 * a) < d := by
      refine (cosh_strictMonoOn (show (0 : ℝ) ≤ 2 * a by linarith [ha.1])
        (show 0 ≤ arsinh 1 by unfold x at hx; linarith)
        (show 2 * a < arsinh 1 by unfold x at ha; linarith [ha.2])).trans_le ?_
      rw [cosh_arsinh]
      exact (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : √(1 + (1 : ℝ) ^ 2) ≤ 2).trans hd
    have hp : 0 < 2 * a := by linarith [ha.1]
    have hh : sinh (2 * a) < d * (2 * a) :=
      (sinh_lt_mul_cosh hp).trans (by rw [mul_comm d]; exact mul_lt_mul_of_pos_left hc hp)
    have h₁ : slope d a < 0 := mul_neg_of_pos_of_neg (slope_sign ha.1) (sub_neg.mpr hh)
    rw [he, show stationarity d 0 = 0 by simp [stationarity, tanh_eq_sinh_div_cosh],
      sub_zero, sub_zero, div_lt_iff₀ hx, zero_mul] at h₁
    exact h₁
  let y := x + d + 2
  have hy : x < y := by unfold y; linarith
  have hbig : 0 < stationarity d y := by
    have hp : 0 < d * y := mul_pos (by linarith) (hx.trans hy)
    have ht : tanh y ^ 2 < 1 :=
      sub_pos.mp ((tanh_sub_sq y).symm ▸ (one_div_pos.mpr (pow_pos (cosh_pos y) 2)))
    unfold stationarity
    have ha := tanh_lt_one y
    have hb : 2 * y > d + 2 := by unfold y; linarith
    linarith only [mul_lt_mul_of_pos_left ht hp, hb,
      mul_lt_mul_of_pos_left ha (show 0 < d + 2 by linarith)]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hy.le
    (continuous_iff_continuousAt.mpr fun z ↦ (stationary_deriv d z).continuousAt).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hsmall.le, hbig.le⟩)
  have hp := hx.trans_le ha.1
  refine ⟨a, ⟨hp, he⟩, ?_⟩
  rintro b ⟨hb, hf⟩
  rcases lt_trichotomy b a with h | h | h
  · exact False.elim ((stationary_persistent hb hf.ge h).ne' he)
  · exact h
  · exact False.elim ((stationary_persistent hp he.ge h).ne' hf)


private lemma diff_pos {x : ℝ} (hx : 0 < x) : 0 < x - tanh x := by
  rw [sub_pos, tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos _)]
  exact sinh_lt_mul_cosh hx

private def ratio (r : ℕ) (x : ℝ) := x ^ (r + 3) / (x - tanh x) ^ (r + 1)

private def ratioSlope (r : ℕ) (x : ℝ) :=
  x ^ (r + 2) * (x - tanh x) ^ r / ((x - tanh x) ^ (r + 1)) ^ 2 *
    stationarity (r + 1) x

private lemma ratio_deriv (r : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ratio r) (ratioSlope r x) x := by
  have hi := hasDerivAt_id' x
  have ht : HasDerivAt (fun y ↦ y - tanh y) (tanh x ^ 2) x := by
    have ht := hi.sub (tanh_deriv x)
    rw [sub_sub_cancel] at ht
    exact ht
  have hp := pow_pos (diff_pos hx) (r + 1)
  convert (hi.pow (r + 3)).div (ht.pow (r + 1)) hp.ne' using 1 <;> try rfl
  simp only [ratioSlope, stationarity, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.add_sub_cancel, show r + 3 - 1 = r + 2 by omega, div_mul_eq_mul_div]
  congr 1
  rw [pow_succ x (r + 2), pow_succ (x - tanh x) r]
  ring

private lemma ratio_mvt (r : ℕ) {x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ z ∈ Set.Ioo x y, ratioSlope r z = (ratio r y - ratio r x) / (y - x) :=
  exists_hasDerivAt_eq_slope _ _ h
    (fun _ hz ↦ (ratio_deriv r (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz ↦ ratio_deriv r (hx.trans hz.1))

private lemma ratio_min {r : ℕ} {a : ℝ} (ha : 0 < a) (he : stationarity (r + 1) a = 0)
    {x : ℝ} (hx : 0 < x) : ratio r a ≤ ratio r x := by
  rcases lt_trichotomy x a with h | rfl | h
  · obtain ⟨z, hz, hf⟩ := ratio_mvt r hx h
    have hp := hx.trans hz.1
    have hs : stationarity (r + 1) z < 0 := by
      by_contra! h'
      exact (stationary_persistent hp h' hz.2).ne' he
    have hd := diff_pos hp
    have hn : ratioSlope r z < 0 := mul_neg_of_pos_of_neg (by positivity) hs
    rw [hf, div_lt_iff₀ (sub_pos.mpr h), zero_mul, sub_neg] at hn
    exact hn.le
  · exact le_rfl
  · obtain ⟨z, hz, hf⟩ := ratio_mvt r ha h
    have hp := ha.trans hz.1
    have hd := diff_pos hp
    have hn : 0 < ratioSlope r z :=
      mul_pos (by positivity) (stationary_persistent ha he.ge hz.1)
    rw [hf, div_pos_iff_of_pos_right (sub_pos.mpr h), sub_pos] at hn
    exact hn.le

private lemma dual_eq (r : ℕ) {x : ℝ} (hx : 0 < x) :
    dual r x = 2 / r * ((r : ℝ) / (r + 1)) ^ (r + 1) * ratio r x := by
  have he : first x = (x - tanh x) / x := by
    rw [first, sub_div, div_self hx.ne']
  rw [dual, he, ratio, show r + 3 = (r + 1) + 2 by omega,
    pow_add x (r + 1) 2]
  simp only [mul_pow, div_eq_mul_inv, mul_inv, inv_inv, inv_pow]
  ring

theorem dual_min {r : ℕ} {a : ℝ} (ha : 0 < a) (he : stationarity (r + 1) a = 0)
    {x : ℝ} (hx : 0 < x) : dual r a ≤ dual r x := by
  rw [dual_eq r ha, dual_eq r hx]
  exact mul_le_mul_of_nonneg_left (ratio_min ha he hx) (by positivity)

theorem trial_eq_dual {r : ℕ} (hr : 0 < r) {a : ℝ} (ha : 0 < a)
    (he : stationarity (r + 1) a = 0) : trial r a = dual r a := by
  have h₁ := first_pos ha
  have hd : second a = r * first a / (r + 1) := by
    rw [second, first, show 1 / (2 * cosh a ^ 2) =
      (1 - tanh a ^ 2) / 2 by rw [tanh_sub_sq]; ring]
    unfold stationarity at he
    field_simp
    linarith only [he]
  rw [trial, dual, hd]
  simp only [pow_succ, div_pow, mul_pow]
  field_simp
  ring


/-- **Comparison with a single limiting Helmholtz trial.** Take the unique
positive stationary parameter in dimension `r + 1`. Its trial coefficient
is at most the finite threshold times `ℓ²` and a factor tending to one for
bounded scaled thresholds. The bound is uniform in the two profiles. -/
theorem Profiles.trial_bound (W : Profiles ℓ) (hℓ : 0 < ℓ) {r : ℕ} (hr : 0 < r)
    {a : ℝ} (ha : 0 < a) (he : stationarity (r + 1) a = 0) :
    trial r a ≤
      ((ℓ : ℝ) + 1) ^ 2 * (((ℓ : ℝ) + 1) / ℓ) * W.threshold r *
        (1 + √(2 * W.threshold r * (((ℓ : ℝ) + 1) / ℓ))) ^ (2 * r) := by
  obtain ⟨x, hx, h⟩ := W.exists_dual_bound hℓ hr
  rw [trial_eq_dual hr ha he]
  exact (dual_min ha he hx).trans h

open Filter Topology

/-- Lower half of the fixed-dimension optimum. Even if the two arrays
are chosen independently at each box size, no sequence of admissible
products has a strictly smaller limiting coefficient. -/
theorem eventually_lt_scaled {r : ℕ} (hr : 0 < r) {a : ℝ} (ha : 0 < a)
    (he : stationarity (r + 1) a = 0) {b : ℝ} (hb : b < trial r a) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ W : Profiles ℓ, b < (ℓ : ℝ) ^ 2 * W.threshold r := by
  have hi : Tendsto (fun ℓ : ℕ ↦ 1 / (ℓ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let y (ℓ : ℕ) := 1 + 1 / (ℓ : ℝ)
  have hy : Tendsto y atTop (𝓝 1) := by simpa [y] using hi.const_add 1
  have hlim : Tendsto (fun ℓ : ℕ ↦ b * y ℓ ^ 3 *
      (1 + √(2 * b * (1 / (ℓ : ℝ)) ^ 2 * y ℓ)) ^ (2 * r)) atTop (𝓝 b) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero, add_zero,
      one_pow, mul_one] using ((hy.pow 3).const_mul b).mul
      (((((hi.pow 2).const_mul (2 * b)).mul hy).sqrt.const_add 1).pow (2 * r))
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hb)] with ℓ hℓ h W
  have ht := W.threshold_pos hℓ r
  have hp : 0 < (ℓ : ℝ) := by positivity
  by_contra! hw
  have hx : W.threshold r ≤ b * (1 / (ℓ : ℝ)) ^ 2 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
    exact hw
  have hb₀ : 0 ≤ b := (by positivity : 0 ≤ (ℓ : ℝ) ^ 2 * W.threshold r).trans hw
  have hy' : 0 < y ℓ := by unfold y; positivity
  have hz : ((ℓ : ℝ) + 1) / ℓ = y ℓ := by
    unfold y
    rw [add_div, div_self hp.ne']
  have hb' := W.trial_bound hℓ hr ha he
  rw [hz] at hb'
  refine (not_le_of_gt h) (hb'.trans ?_)
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl _)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hy'.le))) _) (by positivity)
    (by positivity)
  · refine (mul_le_mul_of_nonneg_left hx (by positivity :
      0 ≤ ((ℓ : ℝ) + 1) ^ 2 * y ℓ)).trans_eq ?_
    rw [← hz]
    field_simp
  · linarith only [hx]

end TNLean.PEPS.BoxProduct
