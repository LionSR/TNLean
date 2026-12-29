/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.Plaquette
public import TNLean.PEPS.ParentHamiltonian.Gap.BoxSpectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The optimal leading threshold for plaquette tests

A diagonal step preserves the checkerboard colour. Its Dirichlet form
controls the ordinary Laplacian on a smoothed part of the profile and
the signless Laplacian on the remainder. Testing the first part against
the torsion function and the second against a constant edge field costs
only `2T + m(m+1)/4` in the squared mass bound, where `T` is the rigidity.
This gives matching leading constants and finite relative error of
inverse-square order for arbitrary real families of profiles.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology

namespace TNLean.PEPS.Plaquette

open BoxWeights TNLean.PEPS.BoxWeights.Lattice

variable {m : ℕ} [NeZero m]

private lemma part_symm (i : Fin 2) (f g : Box 2 m → ℝ) :
    ∑ x, part i f x * g x = ∑ x, part i g x * f x := by
  rw [sum_part_mul, sum_part_mul]
  simp only [mul_comm]

private lemma laplace_symm (f g : Box 2 m → ℝ) :
    ∑ x, laplace f x * g x = ∑ x, laplace g x * f x := by
  simp only [laplace_apply, Fin.sum_univ_two, add_mul, sum_add_distrib]
  rw [part_symm 0 f, part_symm 1 f]

private def energy (f : Box 2 m → ℝ) : ℝ := ∑ x, laplace f x * f x

private lemma energy_nonneg (f : Box 2 m → ℝ) : 0 ≤ energy f := by
  have h (i : Fin 2) : 0 ≤ ∑ x, part i f x * f x := by
    rw [sum_part_mul]
    refine add_nonneg (sum_nonneg fun _ _ ↦ mul_self_nonneg _) (sum_nonneg fun x _ ↦ ?_)
    split <;> first | exact le_rfl | exact mul_self_nonneg _
  simp only [energy, laplace_apply, Fin.sum_univ_two, add_mul, sum_add_distrib]
  exact add_nonneg (h 0) (h 1)

private lemma ordinary (f : Box 2 m → ℝ) (a : ℝ) :
    2 * a * ∑ x, f x - a ^ 2 * rigidity 2 m ≤ energy f := by
  have h := energy_nonneg (f - a • torsion 2 m)
  have hh := laplace_symm f (torsion 2 m)
  simp only [laplace_torsion, Pi.one_apply, one_mul] at hh
  simp only [energy, map_sub, map_smul, laplace_torsion, Pi.sub_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, sub_mul, mul_sub,
    mul_left_comm (laplace f _) a, sum_sub_distrib, ← mul_sum, hh] at h
  unfold rigidity energy
  linarith only [h]

private lemma face_count (i : Fin 2) (a : ℝ) :
    ∑ x : Box 2 m, (if x i = 0 then a else 0) = m * a := by
  have he : (univ : Finset (Box 2 m)).filter (fun x ↦ x i = 0) =
      Fintype.piFinset (fun j ↦ if j = i then {0} else (univ : Finset (Fin m))) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hx j
      by_cases h : j = i <;> simp [h, hx]
    · intro h
      simpa using h i
  rw [← sum_filter, sum_const, nsmul_eq_mul, he, Fintype.card_piFinset, Fin.prod_univ_two]
  fin_cases i <;> simp

-- In a single direction the signless energy is the sum of squared
-- endpoint sums, including one exterior edge at either end of a line.
private lemma signless_part (i : Fin 2) (v : Box 2 m → ℝ) (a : ℝ) :
    a * ∑ x, v x - m * (m + 1 : ℝ) * (a / 4) ^ 2 ≤
      4 * (∑ x, v x ^ 2) - ∑ x, part i v x * v x := by
  let g (r : ℝ) := 2 * r ^ 2 - a / 2 * r
  let s (x : Box 2 m) := step i true v x
  have hs : ∑ x, g (s x) =
      ∑ x, (g (v x) - if x i = 0 then g (v x) else 0) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective _ (shift_bijective i))
      (fun x ↦ g (v x) - if x i = 0 then g (v x) else 0)]
    refine sum_congr rfl fun x _ ↦ ?_
    have he : s x = if x i + 1 = 0 then 0 else v (shift i x) := by rfl
    rw [he]
    simp only [Equiv.ofBijective_apply, show shift i x i = x i + 1 by simp [shift]]
    by_cases hh : x i + 1 = 0 <;> simp [g, hh]
  have he (x : Box 2 m) :
      (v x + s x - a / 4) ^ 2 + difference i v x * difference i v x =
      g (v x) + g (s x) + (a / 4) ^ 2 := by
    simp only [difference, g, s]
    ring
  have hf (x : Box 2 m) :
      (if x i = 0 then (v x - a / 4) ^ 2 else 0) + (if x i = 0 then v x * v x else 0) =
      (if x i = 0 then g (v x) else 0) + if x i = 0 then (a / 4) ^ 2 else 0 := by
    unfold g
    split <;> ring
  have hp := sum_congr (s₁ := univ) rfl fun x _ ↦ he x
  have hq := sum_congr (s₁ := univ) rfl fun x _ ↦ hf x
  have ha : 0 ≤ ∑ x, (v x + s x - a / 4) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ x, if x i = 0 then (v x - a / 4) ^ 2 else 0 :=
    sum_nonneg fun x _ ↦ by split <;> first | exact sq_nonneg _ | exact le_rfl
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Box, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow] at hp
  simp only [sum_add_distrib, face_count] at hq
  conv at hs => rhs; rw [sum_sub_distrib]
  have hg : ∑ x, g (v x) = 2 * (∑ x, v x ^ 2) - a / 2 * ∑ x, v x := by
    simp only [g, sum_sub_distrib, mul_sum]
  rw [sum_part_mul]
  linarith only [ha, hb, hp, hq, hs, hg]

private lemma signless (v : Box 2 m → ℝ) (a : ℝ) :
    2 * a * ∑ x, v x - a ^ 2 * (m * (m + 1 : ℝ) / 8) ≤
      8 * (∑ x, v x ^ 2) - energy v := by
  simp only [energy, laplace_apply, Fin.sum_univ_two, add_mul, sum_add_distrib]
  linarith only [signless_part 0 v a, signless_part 1 v a]


/-- Mean of the four losses of overlap at diagonal neighbours, in
terms of the two ordinary directional Laplacians. -/
def diagonalForm (f : Box 2 m → ℝ) : ℝ :=
  ∑ x, (laplace f x * f x / 2 - part 0 f x * part 1 f x / 4)

-- Smooth once by `I - L/8`. The difference of directional Laplacians
-- supplies exactly the unused nonnegative square.
private lemma split_energy (f : Box 2 m → ℝ) :
    let v := (1 / 8 : ℝ) • laplace f
    energy (f - v) + (8 * (∑ x, v x ^ 2) - energy v) ≤ 2 * diagonalForm f := by
  intro v
  have he : energy (f - v) + (8 * (∑ x, v x ^ 2) - energy v) =
      ∑ x, (laplace f x * f x - 2 * (laplace f x * v x) + 8 * v x ^ 2) := by
    simp only [energy, map_sub, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, laplace_symm v f]
    ring
  rw [he, diagonalForm, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  simp only [v, Pi.smul_apply, smul_eq_mul, laplace_apply, Fin.sum_univ_two]
  linarith only [sq_nonneg (part 0 f x - part 1 f x)]

private lemma complete (f : Box 2 m → ℝ) (a : ℝ) :
    2 * a * ∑ x, f x - a ^ 2 * (rigidity 2 m + m * (m + 1 : ℝ) / 8) ≤
      2 * diagonalForm f := by
  let v := (1 / 8 : ℝ) • laplace f
  apply le_trans _ (split_energy f)
  have h := add_le_add (ordinary (f - v) a) (signless v a)
  simp only [Pi.sub_apply, sum_sub_distrib] at h
  exact le_trans (le_of_eq (by ring)) h

theorem diagonalForm_nonneg (f : Box 2 m → ℝ) : 0 ≤ diagonalForm f := by
  have h := complete f 0
  linarith only [h]

/-- **Finite obstruction from diagonal steps alone.** The leading term
is twice the discrete torsional rigidity. The entire additional cost
is at most a quarter of the number of bonds in one orientation of a
square with `m+1` sites on each side. -/
theorem diagonalForm_mass (f : Box 2 m → ℝ) :
    (∑ x, f x) ^ 2 ≤ (2 * rigidity 2 m + m * (m + 1 : ℝ) / 4) * diagonalForm f := by
  let A := rigidity 2 m + m * (m + 1 : ℝ) / 8
  have hp := rigidity_pos (d := 2) (n := m)
  have ha : 0 < A := by unfold A; positivity
  have he : 2 * rigidity 2 m + m * (m + 1 : ℝ) / 4 = 2 * A := by unfold A; ring
  have h : 2 * ((∑ x, f x) / A) * ∑ x, f x - ((∑ x, f x) / A) ^ 2 * A ≤
      2 * diagonalForm f := complete f _
  rw [he]
  field_simp at h
  linarith only [h]


private lemma mixed_step (f : Box 2 m → ℝ) (x : Box 2 m) :
    2 * laplace f x - part 0 (part 1 f) x =
      4 * f x - (extend f (point x + (axis 0 + axis 1)) +
        extend f (point x + (axis 0 - axis 1)) +
        extend f (point x + (-axis 0 + axis 1)) +
        extend f (point x + (-axis 0 - axis 1))) := by
  rw [laplace_apply, Fin.sum_univ_two, part_eq (part 1 f),
    extend_part _ _ _ (by simp [point]) (by simp [point]),
    extend_part _ _ _ (by simp [point]) (by simp [point]), part_eq f 0, part_eq f 1]
  simp only [sub_eq_add_neg, add_assoc]
  ring

private lemma diagonal_eq (f : Box 2 m → ℝ) :
    diagonalForm f = (∑ x, f x * f x) -
      ((∑ x, f x * extend f (point x + (axis 0 + axis 1))) +
        (∑ x, f x * extend f (point x + (axis 0 - axis 1))) +
        (∑ x, f x * extend f (point x + (-axis 0 + axis 1))) +
        (∑ x, f x * extend f (point x + (-axis 0 - axis 1)))) / 4 := by
  have hl : 4 * diagonalForm f = ∑ x, f x *
      (2 * laplace f x - part 0 (part 1 f) x) := by
    rw [diagonalForm, sum_sub_distrib, ← sum_div, ← sum_div, part_symm]
    simp only [mul_sub, sum_sub_distrib, mul_comm (f _) (part 0 _ _),
      mul_comm (f _) (2 * _), mul_assoc, ← mul_sum]
    ring
  simp_rw [mixed_step, mul_sub, mul_add, mul_left_comm (f _) (4 : ℝ),
    sum_sub_distrib, sum_add_distrib, ← mul_sum] at hl
  linarith only [hl]

variable {α : Type*} [Fintype α] {w : α → Box 2 m → ℝ} {a : α} {S q k : ℝ}

/-- The four diagonal coefficients suffice. In particular the obstruction
does not use the constraints on disjoint pairs. -/
theorem sum_diagonalForm (w : α → Box 2 m → ℝ) :
    ∑ b, diagonalForm (w b) = score w 0 -
      (score w (axis 0 + axis 1) + score w (axis 0 - axis 1) +
        score w (-axis 0 + axis 1) + score w (-axis 0 - axis 1)) / 4 := by
  simp only [diagonal_eq, score, add_zero, extend_point, sum_sub_distrib,
    ← sum_div, sum_add_distrib]


/-- The same lower comparison holds with the sum of squared masses
over *all* components in the local gain. -/
theorem family_mass (w : α → Box 2 m → ℝ) :
    ∑ b, (∑ x, w b x) ^ 2 ≤ (2 * rigidity 2 m + m * (m + 1 : ℝ) / 4) *
      (score w 0 - (score w (axis 0 + axis 1) + score w (axis 0 - axis 1) +
        score w (-axis 0 + axis 1) + score w (-axis 0 - axis 1)) / 4) := by
  rw [← sum_diagonalForm, mul_sum]
  exact sum_le_sum fun b _ ↦ diagonalForm_mass (w b)

/-- Threshold below which the diagonal coefficients alone prohibit
a test using any number of real components. -/
def obstruction (m : ℕ) [NeZero m] : ℝ :=
  (m : ℝ) ^ 2 / (2 * rigidity 2 m + m * (m + 1 : ℝ) / 4)

theorem Test.lower (T : Test w a S q k) (hS : 0 < S) :
    obstruction m ≤ (q - k) / (S ^ 2 / (m : ℝ) ^ 2) := by
  have hd : score w (axis 0 + axis 1) = k ∧ score w (axis 0 - axis 1) = k ∧
      score w (-axis 0 + axis 1) = k ∧ score w (-axis 0 - axis 1) = k := by
    refine ⟨T.near _ ?_ ?_, T.near _ ?_ ?_, T.near _ ?_ ?_, T.near _ ?_ ?_⟩
    all_goals
      first
      | intro he; have h := congrFun he 0; norm_num [axis] at h
      | rintro ⟨i, hi⟩; fin_cases i <;> norm_num [axis] at hi
  have hm := NeZero.pos m
  have ht := rigidity_pos (d := 2) (n := m)
  have hu := family_mass w
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, show (k+k+k+k) / 4 = k by ring] at hu
  have hl := (pow_le_pow_left₀ hS.le T.mass 2).trans
    (single_le_sum (f := fun b ↦ (∑ x, w b x) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ a))
  have hx := (hl.trans hu).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub T.self le_rfl) (by positivity))
  unfold obstruction
  field_simp
  linarith only [hx]

omit [NeZero m] in
/-- All thresholds in the open plaquette comparison. -/
def thresholds (m : ℕ) : Set ℝ :=
  {t | ∃ (α : Type) (_ : Fintype α) (w : α → Box 2 m → ℝ) (a : α) (S q k : ℝ),
    0 < S ∧ 0 < k ∧ Test w a S q k ∧ t = (q - k) / (S ^ 2 / (m : ℝ) ^ 2)}

theorem threshold_mem (hm : 2 ≤ m) : threshold m ∈ thresholds m := by
  refine ⟨Bool, _, profile m, true, _, _, _, rigidity_pos, shared_pos hm, profile_test hm, ?_⟩
  rw [threshold, mean, shared, mul_sub]

/-- Finite bracket on the *optimum*, including all disjoint coefficients. -/
theorem bounds (hm : 2 ≤ m) :
    obstruction m ≤ sInf (thresholds m) ∧ sInf (thresholds m) ≤ threshold m := by
  have h (t : ℝ) (ht : t ∈ thresholds m) : obstruction m ≤ t := by
    obtain ⟨_, _, _, _, _, _, _, hS, _, T, rfl⟩ := ht
    exact T.lower hS
  exact ⟨le_csInf ⟨_, threshold_mem hm⟩ h, csInf_le ⟨_, h⟩ (threshold_mem hm)⟩

/-- Relative overhead above *any* test, using only the rigidity and
the side length. The correction tends to zero as the inverse area. -/
theorem near_optimal (hm : 2 ≤ m) :
    let b := (m : ℝ) ^ 2 / (2 * rigidity 2 m)
    threshold m ≤ (1 + b) * (1 + m * (m + 1 : ℝ) / (8 * rigidity 2 m)) *
      sInf (thresholds m) := by
  intro b
  have hp := rigidity_pos (d := 2) (n := m)
  have hm' := NeZero.pos m
  apply (threshold_le hm).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bounds hm).1 (by unfold b; positivity))
  unfold b obstruction
  exact le_of_eq (by field_simp; ring)


private lemma tendsto_mass :
    Tendsto (fun n : ℕ ↦ rigidity 2 (n + 1) / ((n : ℝ) + 1) ^ 4)
      atTop (𝓝 (Sine.continuum 2)) := by
  have hs : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have ht := (Sine.tendsto_rigidity 2).mul (hs.pow 4)
  rw [one_pow, mul_one] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp
  norm_num
  field_simp
  ring

theorem tendsto_obstruction :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * obstruction (n + 1))
      atTop (𝓝 (1 / (2 * Sine.continuum 2))) := by
  have hi := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hs := (tendsto_mass.const_mul 2).add
    (((hi.const_add 1).mul (hi.pow 2)).div_const 4)
  norm_num at hs
  have hp := Sine.continuum_pos 2
  refine (tendsto_const_nhds.div hs (by positivity)).congr' (Eventually.of_forall fun n ↦ ?_)
  have ht := rigidity_pos (d := 2) (n := n + 1)
  dsimp [obstruction]
  push_cast
  field_simp

private lemma squeeze (f : ℕ → ℝ)
    (hl : ∀ n : ℕ, 1 ≤ n → obstruction (n + 1) ≤ f n)
    (hu : ∀ n : ℕ, 1 ≤ n → f n ≤ threshold (n + 1)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * f n)
      atTop (𝓝 (1 / (2 * Sine.continuum 2))) := by
  have hp := Sine.continuum_pos 2
  have hv := tendsto_const_nhds (x := (1 : ℝ)) |>.div (tendsto_mass.const_mul 2)
    (by positivity)
  have hb := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul hv
  have ht := (hb.const_add 1).mul hv
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero, one_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_obstruction ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_le_mul_of_nonneg_left (hl n hn) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hu' := (hu n hn).trans (threshold_le (by omega))
    refine (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)).trans_eq ?_
    have h := rigidity_pos (d := 2) (n := n + 1)
    dsimp
    push_cast
    field_simp

/-- The scaled checkerboard threshold tends to half the inverse continuum
torsion of the square. -/
theorem tendsto_threshold :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * threshold (n + 1))
      atTop (𝓝 (1 / (2 * Sine.continuum 2))) :=
  squeeze (fun n ↦ threshold (n + 1))
    (fun n hn ↦ (bounds (m := n + 1) (by omega)).1.trans (bounds (by omega)).2)
    (fun _ _ ↦ le_rfl)

/-- **Optimal leading coefficient for the open plaquette comparison.**
The infimum allows arbitrary signed families and their full displacement
constraints. Neither component count nor reflection symmetry is fixed. -/
theorem tendsto_optimum :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * sInf (thresholds m))
      atTop (𝓝 (1 / (2 * Sine.continuum 2))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Nat.cast_add, Nat.cast_one] using squeeze (fun n ↦ sInf (thresholds (n+1)))
    (fun n hn ↦ (bounds (m := n + 1) (by omega)).1)
    (fun n hn ↦ (bounds (m := n + 1) (by omega)).2)

end TNLean.PEPS.Plaquette
