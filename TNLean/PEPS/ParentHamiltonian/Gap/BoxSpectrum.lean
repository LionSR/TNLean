/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoxTorsion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Continuum torsion as a finite bound on jointly weighted box criteria

Diagonalizing the discrete Dirichlet Laplacian identifies the leading
coefficient of the obstruction in `BoxTorsion`. A comparison of individual
sine modes bounds normalized discrete torsion from above by the continuum
series, at every box size. This gives a uniform large-box lower bound on
the threshold for any real family of weight channels.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace TNLean.PEPS.BoxWeights

variable {d n : ℕ}

namespace Sine

/-- Continuum frequency, indexing modes from zero. -/
def frequency (k : ℕ) : ℝ := (k + 1 : ℕ) * π

/-- Half the phase increment on a grid with `n` interior sites. -/
def angle (k : Fin n) : ℝ := frequency k.val / (2 * ((n : ℝ) + 1))

private lemma frequency_pos (k : ℕ) : 0 < frequency k := by
  unfold frequency
  positivity

private lemma phase (k : Fin n) :
    2 * ((n : ℝ) + 1) * angle k = frequency k.val := by
  rw [angle, mul_div_cancel₀ _ (by positivity)]

private lemma angle_bounds (k : Fin n) : 0 < angle k ∧ angle k < π / 2 := by
  have hk : (↑(k.val + 1) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
  refine ⟨div_pos (frequency_pos _) (by positivity), ?_⟩
  rw [angle, div_lt_iff₀ (by positivity), frequency]
  linarith only [mul_lt_mul_of_pos_right hk pi_pos]

private lemma angle_mono {k l : Fin n} (h : k < l) : angle k < angle l := by
  have hp : (↑(k.val + 1) : ℝ) < ↑(l.val + 1) := by exact_mod_cast Nat.succ_lt_succ h
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hp pi_pos) (by positivity)

private lemma sin_freq (k : ℕ) : sin (frequency k) = 0 := sin_nat_mul_pi _

private lemma sine_sum (n : ℕ) (x : ℝ) (hz : sin (2 * (n + 1 : ℝ) * x) = 0) :
    2 * sin x * (∑ i : Fin n, sin (2 * (i.val + 1 : ℝ) * x)) =
      (1 - cos (2 * (n + 1 : ℝ) * x)) * cos x := by
  let f (i : ℕ) := -cos ((2 * (i : ℝ) + 1) * x)
  have ht (i : ℕ) : 2 * sin x * sin (2 * (i + 1 : ℝ) * x) = f (i + 1) - f i := by
    simp only [f, Nat.cast_add, Nat.cast_one]
    rw [show (2 * ((i : ℝ) + 1) + 1) * x = 2 * (i + 1 : ℝ) * x + x by ring,
      show (2 * (i : ℝ) + 1) * x = 2 * (i + 1 : ℝ) * x - x by ring, cos_add, cos_sub]
    ring
  rw [mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ 2 * sin x * sin (2 * (i + 1 : ℝ) * x))]
  simp_rw [ht]
  rw [sum_range_sub]
  dsimp only [f]
  rw [show (2 * (n : ℝ) + 1) * x = 2 * (n + 1 : ℝ) * x - x by ring, cos_sub, hz]
  push_cast
  ring_nf

private lemma cosine_sum (n : ℕ) {x : ℝ} (hx : 0 < x) (hπ : x < π)
    (hz : sin (2 * (n + 1 : ℝ) * x) = 0) :
    ∑ i : Fin n, cos (2 * (i.val + 1 : ℝ) * x) =
      -(1 + cos (2 * (n + 1 : ℝ) * x)) / 2 := by
  let f (i : ℕ) := sin ((2 * (i : ℝ) + 1) * x)
  have ht (i : ℕ) : 2 * sin x * cos (2 * (i + 1 : ℝ) * x) = f (i + 1) - f i := by
    simp only [f, Nat.cast_add, Nat.cast_one]
    rw [show (2 * ((i : ℝ) + 1) + 1) * x = 2 * (i + 1 : ℝ) * x + x by ring,
      show (2 * (i : ℝ) + 1) * x = 2 * (i + 1 : ℝ) * x - x by ring, sin_add, sin_sub]
    ring
  apply mul_left_cancel₀ (show 2 * sin x ≠ 0 from
    (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi hx hπ)).ne')
  rw [mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ 2 * sin x * cos (2 * (i + 1 : ℝ) * x))]
  simp_rw [ht]
  rw [sum_range_sub]
  dsimp only [f]
  rw [show (2 * (n : ℝ) + 1) * x = 2 * (n + 1 : ℝ) * x - x by ring, sin_sub, hz]
  push_cast
  ring_nf

/-- Unnormalized discrete Dirichlet sine mode. -/
def mode (k i : Fin n) : ℝ := sin (2 * (i.val + 1 : ℝ) * angle k)

private lemma mode_symm (k i : Fin n) : mode k i = mode i k := by
  simp only [mode, angle, frequency, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private lemma mode_pair {k l : Fin n} (h : l < k) :
    ∑ i, mode k i * mode l i = 0 := by
  obtain ⟨hk, hk'⟩ := angle_bounds k
  obtain ⟨hl, hl'⟩ := angle_bounds l
  have hs := cosine_sum n (add_pos hk hl) (by linarith) (by
    rw [mul_add, phase, phase, sin_add, sin_freq, sin_freq]
    ring)
  have hd := cosine_sum n (sub_pos.mpr (angle_mono h)) (by linarith) (by
    rw [mul_sub, phase, phase, sin_sub, sin_freq, sin_freq]
    ring)
  rw [mul_add, phase, phase, cos_add, sin_freq, sin_freq] at hs
  rw [mul_sub, phase, phase, cos_sub, sin_freq, sin_freq] at hd
  have he : 2 * ∑ i, mode k i * mode l i =
      (∑ i : Fin n, cos (2 * (i.val + 1 : ℝ) * (angle k - angle l))) -
      ∑ i : Fin n, cos (2 * (i.val + 1 : ℝ) * (angle k + angle l)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, mul_add _ (angle k), cos_sub, cos_add]
    unfold mode
    ring
  rw [hd, hs] at he
  linarith

private lemma mode_norm (k : Fin n) :
    ∑ i, mode k i * mode k i = ((n : ℝ) + 1) / 2 := by
  obtain ⟨hk, hk'⟩ := angle_bounds k
  have hs := cosine_sum n (add_pos hk hk) (by linarith) (by
    rw [mul_add, phase, sin_add, sin_freq]
    ring)
  rw [mul_add, phase, cos_add, sin_freq] at hs
  have he : cos (frequency k.val) * cos (frequency k.val) = 1 := by
    have h := sin_sq_add_cos_sq (frequency k.val)
    rw [sin_freq] at h
    linarith
  rw [he] at hs
  have ht : 2 * ∑ i, mode k i * mode k i =
      (∑ _ : Fin n, (1 : ℝ)) -
      ∑ i : Fin n, cos (2 * (i.val + 1 : ℝ) * (angle k + angle k)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, cos_add]
    unfold mode
    linarith only [sin_sq_add_cos_sq (2 * (i.val + 1 : ℝ) * angle k)]
  rw [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  linarith

theorem orthogonal (k l : Fin n) :
    ∑ i, mode k i * mode l i = if k = l then ((n : ℝ) + 1) / 2 else 0 := by
  split
  · subst l
    exact mode_norm k
  rename_i h
  rcases lt_or_gt_of_ne h with h | h
  · simpa only [mul_comm] using mode_pair h
  · exact mode_pair h


/-- Fourier sine coefficient of a constant unit source. -/
def source (k : Fin n) : ℝ := 2 / ((n : ℝ) + 1) * ∑ i, mode k i

private lemma expand_one (i : Fin n) : ∑ k, source k * mode k i = 1 := by
  simp only [source, mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm]
  have he (j : Fin n) : ∑ k, mode k j * mode k i =
      if j = i then ((n : ℝ) + 1) / 2 else 0 := by
    simp_rw [mode_symm _ j, mode_symm _ i]
    exact orthogonal j i
  simp_rw [he]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  field_simp

/-- Eigenvalue of the positive two-neighbour Laplacian. -/
def energy (k : Fin n) : ℝ := 4 * sin (angle k) ^ 2

private lemma mode_front [NeZero n] (k i : Fin n) :
    (if i + 1 = 0 then 0 else mode k (i + 1)) =
      sin (2 * (i.val + 1 : ℝ) * angle k + 2 * angle k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  by_cases hi : i = Fin.last m
  · have hz : i + 1 = 0 := Fin.ext (by simp [hi])
    rw [ite_eq_left hz, hi, Fin.val_last,
      show 2 * (m + 1 : ℝ) * angle k + 2 * angle k =
        2 * (↑(m + 1) + (1 : ℝ)) * angle k by push_cast; ring, phase, sin_freq]
  · have hm : (i + 1).val = i.val + 1 := by rw [Fin.val_add_one, ite_eq_right hi]
    have hz : i + 1 ≠ 0 := by
      intro h
      rw [h, Fin.val_zero] at hm
      omega
    rw [ite_eq_right hz, mode, hm]
    push_cast
    congr 1
    ring

private lemma mode_back [NeZero n] (k i : Fin n) :
    (if i = 0 then 0 else mode k (i - 1)) =
      sin (2 * (i.val + 1 : ℝ) * angle k - 2 * angle k) := by
  by_cases hi : i = 0
  · simp [hi]
  have hv : 1 ≤ i.val := Fin.pos_iff_ne_zero.mpr hi
  rw [ite_eq_right hi, mode, Fin.val_sub_one_of_ne_zero hi, Nat.cast_sub hv, Nat.cast_one]
  congr 1
  ring

private lemma mode_laplace [NeZero n] (k i : Fin n) :
    2 * mode k i - (if i + 1 = 0 then 0 else mode k (i + 1)) -
      (if i = 0 then 0 else mode k (i - 1)) = energy k * mode k i := by
  rw [mode_front, mode_back, sin_add, sin_sub, cos_two_mul' (angle k)]
  unfold energy mode
  linarith only [congrArg (fun z ↦ z * sin (2 * (i.val + 1 : ℝ) * angle k))
    (sin_sq_add_cos_sq (angle k))]

/-- Tensor products of the sine modes. -/
def wave (k x : Box d n) : ℝ := ∏ j, mode (k j) (x j)

private lemma part_wave [NeZero n] (k x : Box d n) (i : Fin d) :
    part i (wave k) x = energy (k i) * wave k x := by
  let m := ∏ j ∈ univ.erase i, mode (k j) (x j)
  have he : wave k x = mode (k i) (x i) * m :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have hu (z : Fin n) : wave k (Function.update x i z) = mode (k i) z * m := by
    rw [wave, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    exact congrArg (mode (k i) z * ·) (prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (mem_erase.mp hj).1])
  simp only [part, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, step,
    LinearMap.coe_mk, AddHom.coe_mk, ite_true, Bool.false_eq_true, ite_false, Pi.add_apply,
    Pi.sub_apply, he, hu]
  have h := congrArg (· * m) (mode_laplace (k i) (x i))
  simp only [sub_mul, ite_mul, zero_mul] at h
  linarith only [h]

theorem laplace_wave [NeZero n] (k : Box d n) :
    laplace (wave k) = (∑ j, energy (k j)) • wave k := by
  funext x
  simp [laplace, LinearMap.sum_apply, part_wave, sum_mul]

private lemma waves_one (x : Box d n) :
    ∑ k : Box d n, (∏ i, source (k i)) * wave k x = 1 := by
  simp only [wave, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Fin d ↦ fun k : Fin n ↦ source k * mode k (x i))]
  simp [expand_one]


private lemma sine_pos (k : Fin n) : 0 < sin (angle k) :=
  sin_pos_of_pos_of_lt_pi (angle_bounds k).1 (by linarith [(angle_bounds k).2, pi_pos])

private lemma energy_pos [NeZero d] (k : Box d n) : 0 < ∑ j, energy (k j) :=
  sum_pos (fun i _ ↦ mul_pos (by norm_num) (pow_pos (sine_pos _) _)) univ_nonempty

/-- Solve the Dirichlet problem by separation of variables. -/
theorem torsion_eq (d n : ℕ) [NeZero d] [NeZero n] :
    torsion d n = ∑ k : Box d n, ((∏ i, source (k i)) / ∑ j, energy (k j)) • wave k := by
  refine (exists_unique_torsion d n).unique laplace_torsion ?_
  rw [map_sum]
  have he (k : Box d n) : laplace
      (((∏ i, source (k i)) / ∑ j, energy (k j)) • wave k) =
      (∏ i, source (k i)) • wave k := by
    rw [map_smul, laplace_wave, smul_smul, div_mul_cancel₀ _ (energy_pos k).ne']
  simp_rw [he]
  funext x
  simpa using waves_one x

/-- Total squared amplitude of the mode in the unit source. -/
def mass (k : Fin n) : ℝ := 2 / ((n : ℝ) + 1) * (∑ i, mode k i) ^ 2

/-- Exact formula for the discrete torsional rigidity. -/
theorem rigidity_eq (d n : ℕ) [NeZero d] [NeZero n] :
    rigidity d n = ∑ k : Box d n, (∏ i, mass (k i)) / ∑ j, energy (k j) := by
  rw [rigidity, torsion_eq]
  have he (x : Box d n) :
      (∑ k : Box d n, ((∏ i, source (k i)) / ∑ j, energy (k j)) • wave k) x =
      ∑ k : Box d n, ((∏ i, source (k i)) / ∑ j, energy (k j)) * wave k x := by simp
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sum, div_mul_eq_mul_div]
  have hw : ∑ x, wave k x = ∏ i, ∑ u, mode (k i) u :=
    (Fintype.prod_sum (fun i ↦ mode (k i))).symm
  rw [hw, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  unfold mass source
  ring


/-- Squared sine coefficient of the continuum unit source. At frequency
`(k+1)π` this is either zero or `8 / ((k+1)π)²`. -/
def probability (k : ℕ) : ℝ := 2 * ((1 - cos (frequency k)) / frequency k) ^ 2

private lemma prob_nonneg (k : ℕ) : 0 ≤ probability k := by unfold probability; positivity

private def tilt (k : Fin n) : ℝ := (angle k * cos (angle k) / sin (angle k)) ^ 2

private lemma mass_eq (k : Fin n) :
    mass k = ((n : ℝ) + 1) * probability k.val * tilt k := by
  have h := sine_sum n (angle k) (by rw [phase, sin_freq])
  rw [phase] at h
  have hx := sine_pos k
  have he : ∑ i, mode k i = (1 - cos (frequency k.val)) * cos (angle k) /
      (2 * sin (angle k)) := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact h
  rw [mass, he, probability, tilt]
  have ha := (angle_bounds k).1
  rw [← phase k]
  field_simp

private lemma energy_eq (k : Fin n) :
    energy k * ((n : ℝ) + 1) ^ 2 =
      frequency k.val ^ 2 * (sin (angle k) / angle k) ^ 2 := by
  rw [← phase k, energy]
  have h := (angle_bounds k).1
  field_simp
  ring

-- The elementary half-angle inequality x ≤ 2 tan(x/2) gives
-- (sin(x)/x)² ≥ ((1+cos(x))/2)² ≥ cos(x).
private lemma cos_le_sinc_sq {x : ℝ} (hx : 0 < x) (hp : x < π / 2) :
    cos x ≤ (sin x / x) ^ 2 := by
  have h := lt_tan (by linarith : 0 < x / 2) (by linarith : x / 2 < π / 2)
  have hc : 0 < cos (x / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at h
  have hs : cos (x / 2) ^ 2 ≤ sin x / x := by
    rw [le_div_iff₀ hx, show sin x = 2 * sin (x / 2) * cos (x / 2) by
      rw [← sin_two_mul]; ring_nf]
    linarith only [mul_lt_mul_of_pos_right h hc]
  have he := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at he
  refine le_trans ?_ (pow_le_pow_left₀ (sq_nonneg _) hs 2)
  linarith only [he, sq_nonneg (cos (x / 2) ^ 2 - 1)]

private lemma tilt_le (k : Fin n) : tilt k ≤ (sin (angle k) / angle k) ^ 2 := by
  obtain ⟨hx, hp⟩ := angle_bounds k
  have hc := cos_pos_of_mem_Ioo (x := angle k) ⟨by linarith, hp⟩
  have hs := sine_pos k
  apply pow_le_pow_left₀ (by positivity)
  have h := cos_le_sinc_sq hx hp
  rw [div_pow, le_div_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ hs hx]
  linarith only [h]

private lemma tilt_le_one (k : Fin n) : tilt k ≤ 1 := by
  have hx := (angle_bounds k).1
  have h := div_le_one_of_le₀ (Real.sin_le hx.le) hx.le
  exact (tilt_le k).trans ((pow_le_pow_left₀
    (div_pos (sine_pos k) hx).le h 2).trans_eq (one_pow _))

private lemma tilt_energy (k : Box d n) :
    (∏ i, tilt (k i)) * (∑ j, frequency (k j).val ^ 2) ≤
      (∑ j, energy (k j)) * ((n : ℝ) + 1) ^ 2 := by
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  rw [energy_eq, mul_comm, ← mul_prod_erase _ _ (mem_univ j)]
  have h : ∏ i ∈ univ.erase j, tilt (k i) ≤ 1 :=
    prod_le_one₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ tilt_le_one (k i))
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h (show 0 ≤ tilt (k j) from sq_nonneg _)).trans
      (by rw [mul_one]; exact tilt_le _)) (sq_nonneg _)

/-- Continuum sine sum with a cubical frequency cutoff. -/
def cutoff (d n : ℕ) : ℝ :=
  ∑ k : Box d n, (∏ i, probability (k i).val) / ∑ j, frequency (k j).val ^ 2

/-- Every discrete mode, with its amplitude and reciprocal eigenvalue
together, is bounded by the corresponding continuum summand. -/
theorem rigidity_le_cutoff (d n : ℕ) [NeZero d] [NeZero n] :
    rigidity d n ≤ ((n : ℝ) + 1) ^ (d + 2) * cutoff d n := by
  rw [rigidity_eq, cutoff, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hfreq : 0 < ∑ j, frequency (k j).val ^ 2 :=
    sum_pos (fun j _ ↦ pow_pos (frequency_pos _) _) univ_nonempty
  simp only [mass_eq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← mul_div_assoc, div_le_div_iff₀ (energy_pos k) hfreq, pow_add]
  have hp : 0 ≤ ∏ i, probability (k i).val := prod_nonneg fun _ _ ↦ prob_nonneg _
  have ha := mul_le_mul_of_nonneg_left (tilt_energy k)
    (show 0 ≤ ((n : ℝ) + 1) ^ d * ∏ i, probability (k i).val by positivity)
  linarith only [ha]


private lemma prob_bound (k : ℕ) : probability k ≤
    16 / π ^ 2 * (1 / (k + 1 : ℝ) - 1 / (↑(k + 1) + 1 : ℝ)) := by
  have hh : (1 - cos (frequency k)) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (cos_le_one _)) (by linarith [neg_one_le_cos (frequency k)]) 2
  rw [probability, div_pow]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (sq_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  unfold frequency
  push_cast
  field_simp
  nlinarith

private lemma sum_probability_le (n : ℕ) :
    ∑ k : Fin n, probability k.val ≤ 16 / π ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range probability]
  refine (sum_le_sum fun k _ ↦ prob_bound k).trans ?_
  rw [← mul_sum, sum_range_sub' (fun j ↦ 1 / (j + 1 : ℝ))]
  simpa using mul_le_mul_of_nonneg_left
    (show 1 - 1 / (↑n + (1 : ℝ)) ≤ 1 from sub_le_self _ (by positivity))
    (show 0 ≤ 16 / π ^ 2 by positivity)

private lemma freq_sum_ge [NeZero d] (k : Box d n) :
    π ^ 2 ≤ ∑ j, frequency (k j).val ^ 2 := by
  refine le_trans ?_ (single_le_sum (f := fun j ↦ frequency (k j).val ^ 2)
    (fun i _ ↦ sq_nonneg _) (mem_univ 0))
  apply pow_le_pow_left₀ pi_pos.le
  unfold frequency
  exact le_mul_of_one_le_left pi_pos.le (by norm_cast; omega)

private lemma cutoff_le (d n : ℕ) [NeZero d] : cutoff d n ≤ (16 / π ^ 2) ^ d / π ^ 2 := by
  unfold cutoff
  have he (k : Box d n) : 0 ≤ ∏ i, probability (k i).val :=
    prod_nonneg fun _ _ ↦ prob_nonneg _
  refine (sum_le_sum fun k _ ↦ div_le_div_of_nonneg_left (he k)
    (show 0 < π ^ 2 by positivity) (freq_sum_ge k)).trans ?_
  simp only [div_eq_mul_inv, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Fintype.prod_sum (fun _ : Fin d ↦ fun k : Fin n ↦ probability k.val),
    prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ prob_nonneg _) (sum_probability_le _) _

/-- Torsional rigidity of the continuum unit cube, defined by its positive
sine series with a cubical frequency cutoff. -/
def continuum (d : ℕ) : ℝ := sSup (Set.range (cutoff d))

theorem cutoff_le_continuum [NeZero d] (n : ℕ) :
    cutoff d n ≤ continuum d := by
  refine le_csSup ?_ (Set.mem_range_self n)
  exact ⟨_, Set.forall_mem_range.mpr (fun n ↦ cutoff_le d n)⟩

theorem continuum_pos (d : ℕ) [NeZero d] : 0 < continuum d := by
  refine lt_of_lt_of_le ?_ (cutoff_le_continuum (d := d) 1)
  have he (k : Fin 1) : 0 < probability k.val := by
    rw [Subsingleton.elim k 0]
    simp only [probability, frequency, Fin.val_zero, Nat.zero_add, Nat.cast_one, one_mul, cos_pi]
    positivity
  exact sum_pos (fun k _ ↦ div_pos (prod_pos fun _ _ ↦ he _)
    ((show 0 < π ^ 2 by positivity).trans_le (freq_sum_ge k))) univ_nonempty

/-- Nonasymptotic comparison to the positive continuum series. -/
theorem rigidity_le_continuum (d n : ℕ) [NeZero d] [NeZero n] :
    rigidity d n ≤ ((n : ℝ) + 1) ^ (d + 2) * continuum d :=
  (rigidity_le_cutoff d n).trans
    (mul_le_mul_of_nonneg_left (cutoff_le_continuum _) (by positivity))


private lemma cos_le_tilt {m : ℕ} (h : m ≤ n) (k : Fin m) :
    cos (m * π / (2 * ((n : ℝ) + 1))) ^ 2 ≤ tilt (Fin.castLE h k) := by
  have hm : (m : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le h
  have hy : (m : ℝ) * π / (2 * (n + 1)) < π / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hm pi_pos]
  have hx := angle_bounds (Fin.castLE h k)
  have hle : angle (Fin.castLE h k) ≤ m * π / (2 * ((n : ℝ) + 1)) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (↑(k.val + 1) : ℝ) ≤ m by exact_mod_cast k.isLt) pi_pos.le) (by positivity)
  have hc := cos_pos_of_mem_Ioo (x := (m : ℝ) * π / (2 * (n + 1)))
    ⟨by linarith [hx.1, pi_pos], hy⟩
  have hd := cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith [pi_pos]) hle
  apply pow_le_pow_left₀ hc.le
  rw [le_div_iff₀ (sine_pos _), mul_comm (angle _)]
  exact mul_le_mul hd (Real.sin_le hx.1.le) (sine_pos _).le (hc.le.trans hd)

private lemma energy_upper (k : Box d n) :
    (∑ j, energy (k j)) * ((n : ℝ) + 1) ^ 2 ≤ ∑ j, frequency (k j).val ^ 2 := by
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  rw [energy_eq]
  have h := (angle_bounds (k j)).1
  have hs := div_le_one_of_le₀ (Real.sin_le h.le) h.le
  exact mul_le_of_le_one_right (sq_nonneg _) ((pow_le_pow_left₀
    (div_pos (sine_pos _) h).le hs 2).trans_eq (one_pow _))

/-- A finite lower comparison from any smaller frequency cutoff. -/
theorem cutoff_le_rigidity (d : ℕ) [NeZero d] [NeZero n] {m : ℕ} (h : m ≤ n) :
    cos (m * π / (2 * ((n : ℝ) + 1))) ^ (2 * d) * cutoff d m ≤
      rigidity d n / ((n : ℝ) + 1) ^ (d + 2) := by
  let e : Box d m ↪ Box d n :=
    ⟨fun k i ↦ Fin.castLE h (k i), fun _ _ hk ↦
      funext fun i ↦ Fin.castLE_injective h (congrFun hk i)⟩
  rw [le_div_iff₀ (by positivity), cutoff, mul_sum, sum_mul, rigidity_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e)) ?_)
  · rw [sum_map]
    refine sum_le_sum fun k _ ↦ ?_
    have he : cos (m * π / (2 * ((n : ℝ) + 1))) ^ (2 * d) ≤ ∏ i, tilt (e k i) := by
      rw [pow_mul]
      simpa using! prod_le_prod₀ (s := univ) (fun _ _ ↦ sq_nonneg _)
        (fun i _ ↦ cos_le_tilt h (k i))
    have hf := (show 0 < π ^ 2 by positivity).trans_le (freq_sum_ge k)
    have hp : 0 ≤ ∏ i, probability (k i).val := prod_nonneg fun _ _ ↦ prob_nonneg _
    have hz : 0 ≤ ∏ i, tilt (e k i) := prod_nonneg fun _ _ ↦ sq_nonneg _
    have ht := mul_le_mul he (energy_upper (e k))
      (mul_nonneg (energy_pos _).le (sq_nonneg _)) hz
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ ((n : ℝ) + 1) ^ d *
      ∏ i, probability (k i).val by positivity)
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hf (energy_pos _), pow_add]
    simp only [mass_eq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have e0 (i : Fin d) : (e k i).val = (k i).val := rfl
    simp only [e0] at hh ⊢
    linarith only [hh]
  · intro k _ _
    exact div_nonneg (prod_nonneg fun _ _ ↦ by unfold mass; positivity) (energy_pos k).le

open Filter Topology

/-- The discrete torsion bound has exactly the continuum leading term. -/
theorem tendsto_rigidity (d : ℕ) [NeZero d] :
    Tendsto (fun n : ℕ ↦ rigidity d (n + 1) / ((n : ℝ) + 2) ^ (d + 2))
      atTop (𝓝 (continuum d)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_lt_csSup
      (Set.range_nonempty (cutoff d)) hb
    have hi : Tendsto (fun n : ℕ ↦ m * π / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_atTop_mono (fun n : ℕ ↦ show (n : ℝ) ≤ n + 2 by linarith)
          tendsto_natCast_atTop_atTop))
    have hc := ((Real.continuous_cos.continuousAt.tendsto.comp hi).pow
      (2 * d)).mul_const (cutoff d m)
    rw [cos_zero, one_pow, one_mul] at hc
    filter_upwards [eventually_ge_atTop m, hc.eventually_const_lt hm] with n hn h
    have hu := cutoff_le_rigidity d (Nat.le_succ_of_le hn)
    rw [Nat.cast_succ, add_assoc, one_add_one_eq_two] at hu
    exact h.trans_le hu
  · refine Eventually.of_forall fun n ↦ lt_of_le_of_lt ?_ hb
    have hu := rigidity_le_continuum d (n + 1)
    rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, mul_comm] at hu
    exact (div_le_iff₀ (by positivity)).mpr hu

end Sine


/-- A dimension-dependent finite lower bound using the continuum torsion
constant. The only size dependence is in elementary rational factors. -/
def continuumBound (d ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) / (ℓ + 2)) ^ (d + 2) /
    (2 * d * (√(Sine.continuum d) + 1 / (ℓ + 2)) ^ 2)

private lemma denominator_le (d ℓ : ℕ) [NeZero d] :
    (√(rigidity d (ℓ + 1)) + √(((ℓ : ℝ) + 1) ^ d)) ^ 2 ≤
      ((ℓ : ℝ) + 2) ^ (d + 2) * (√(Sine.continuum d) + 1 / (ℓ + 2)) ^ 2 := by
  let n : ℝ := (ℓ : ℝ) + 2
  have hn : 0 < n := by unfold n; positivity
  have ht := Sine.rigidity_le_continuum d (ℓ + 1)
  rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, pow_add,
    mul_assoc] at ht
  have he : ((ℓ : ℝ) + 1) ^ d ≤ n ^ d :=
    pow_le_pow_left₀ (by positivity) (by unfold n; linarith) d
  refine (pow_le_pow_left₀ (by positivity) (add_le_add
    (Real.sqrt_le_sqrt ht) (Real.sqrt_le_sqrt he)) 2).trans_eq ?_
  change (√(n ^ d * (n ^ 2 * Sine.continuum d)) + √(n ^ d)) ^ 2 =
    n ^ (d + 2) * (√(Sine.continuum d) + 1 / n) ^ 2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq hn.le, ← mul_add_one, mul_pow, Real.sq_sqrt (by positivity), pow_add]
  field_simp

theorem continuumBound_le (d ℓ : ℕ) [NeZero d] (hℓ : 0 < ℓ) :
    continuumBound d ℓ ≤ torsionBound d ℓ := by
  have hd := NeZero.pos d
  have hnum : (ℓ : ℝ) ^ (d + 2) ≤ (ℓ : ℝ) ^ 3 * ((ℓ : ℝ) + 1) ^ (d - 1) := by
    rw [show d + 2 = 3 + (d - 1) by omega, pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have ht := Sine.continuum_pos d
  rw [continuumBound, torsionBound, div_pow, div_div, div_le_div_iff₀
    (by positivity) (by positivity)]
  have h := mul_le_mul hnum (denominator_le d ℓ) (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) * d by positivity)]

open Filter Topology

theorem tendsto_continuumBound (d : ℕ) [NeZero d] :
    Tendsto (continuumBound d) atTop (𝓝 (1 / (2 * d * Sine.continuum d))) := by
  have hd := NeZero.pos d
  have ht := Sine.continuum_pos d
  have hi : Tendsto (fun ℓ : ℕ ↦ 1 / ((ℓ : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ ↦ show (n : ℝ) ≤ n + 2 by linarith) tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) / (ℓ + 2)) atTop (𝓝 1) := by
    have hx : Tendsto (fun ℓ : ℕ ↦ 1 - 2 * (1 / ((ℓ : ℝ) + 2))) atTop (𝓝 1) := by
      simpa using (hi.const_mul 2).const_sub 1
    exact hx.congr' (Eventually.of_forall fun ℓ ↦ by field_simp; ring)
  have hs := (hi.const_add √(Sine.continuum d)).pow 2
  rw [add_zero, Real.sq_sqrt ht.le] at hs
  simpa only [one_pow] using!
    (he.pow (d + 2)).div (hs.const_mul ((2 : ℝ) * d)) (by positivity)

/-- **Asymptotic lower bound for general joint weights.** Uniform over
all channel counts and signed arrays. A strict underestimate of the
inverse torsion coefficient works at every sufficiently large size. -/
theorem eventually_lt_scaled (d : ℕ) [NeZero d] {b : ℝ}
    (hb : b < 1 / (2 * d * Sine.continuum d)) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ {ι : Type*} [Fintype ι] (F : ι → Weights d (ℓ + 1)) {B : ℝ},
      (∀ i, ∑ a, ((F a).self i - (F a).along i) ≤ B) →
      (∀ i j, ∑ a, ((F a).self i + (F a).self j - 2 * (F a).corner i j) ≤ 2 * B) →
      ∀ i, 0 < ∑ a, (F a).meanCoefficient i →
        b < (ℓ : ℝ) ^ 2 * B / (∑ a, (F a).meanCoefficient i) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_continuumBound d).eventually
    (lt_mem_nhds hb)] with ℓ hℓ h
  intro ι _ F B hl hc i hm
  exact h.trans_le ((continuumBound_le d ℓ hℓ).trans
    (Weights.torsion_bound_family hℓ F hl hc i hm))

end TNLean.PEPS.BoxWeights
