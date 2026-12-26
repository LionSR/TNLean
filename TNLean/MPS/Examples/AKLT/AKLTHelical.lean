/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.AKLT.AKLT
public import TNLean.MPS.Examples.Spin.SpinOne
public import TNLean.MPS.Transfer.Correlation.StringOrderDefs
import TNLean.MPS.Symmetry.StringOrder.PhysicalStringPhase

/-!
# The AKLT state with a helical twist

The spin-`1` matrix product state with the matrices `Aⁱ diag(1, e^{iα})`, where `Aⁱ` are the
matrices of the AKLT state. It is the AKLT state with the site `x` rotated about the `z`-axis by an
angle proportional to `xα`. Its spin correlations at distance `r ≥ 1` are
`4/3 (-1/3)^r` times `cos rα` for `xx` and `yy`, `sin rα` for `xy`, `-sin rα` for `yx`, `1` for `zz`
and `0` otherwise. The string order parameter of the `z`-components is `-4/9` for every `α`. The
string order parameters of the `x`- and `y`-components are `-4/9 (cos α)^r` if `α` is a multiple of
`π`. That they tend to zero otherwise is proved in `AKLTHelicalGroundStates`.

**Local fix (printed values):** the source omits the factor `4/3` in the `xy`-correlation, which
also changes the helicity, and prints `1/9` for all nonzero string order parameters. With its
definition they are `-4/9`, and for odd multiples of `π` those of `x` and `y` alternate in sign.
Documented in `docs/paper-gaps/nachtergaele96_helical_states.tex`.

## References

* [Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*,
  arXiv:cond-mat/9410110, Example 3, lines 2939--3098](https://arxiv.org/abs/cond-mat/9410110)
-/

public section

open Matrix Filter MPTensor

namespace MPSTensor

/-- The AKLT matrices followed by the virtual rotation `diag(1, e^{iα})`. The rotation of the source
is `diag(e^{-iα/2}, e^{iα/2})` in this basis, which differs by a phase.
Source: arXiv:cond-mat/9410110, lines 2994--3008. -/
@[expose] noncomputable def helicalAkltTensor (α : ℝ) : MPSTensor 3 2 := fun i ↦
  akltTensor i * !![1, 0; 0, Complex.exp (α * Complex.I)]

/-- The virtual rotation multiplies the off-diagonal entries by phases. -/
private lemma twistedTransferMap_helicalAklt (α : ℝ) (w : Matrix (Fin 3) (Fin 3) ℂ) (x y z t : ℂ) :
    twistedTransferMap (helicalAkltTensor α) w !![x, y; z, t] =
      twistedTransferMap akltTensor w
        !![x, Complex.exp (-(α * Complex.I)) * y; Complex.exp (α * Complex.I) * z, t] := by
  have h : !![1, 0; 0, Complex.exp (α * Complex.I)] * !![x, y; z, t] *
      !![1, 0; 0, Complex.exp (α * Complex.I)]ᴴ =
        !![x, Complex.exp (-(α * Complex.I)) * y; Complex.exp (α * Complex.I) * z, t] := by
    rw [Matrix.eta_fin_two !![1, 0; 0, Complex.exp (α * Complex.I)]ᴴ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_comm, ← Complex.exp_conj, ← Complex.exp_add, mul_assoc]
  simp only [twistedTransferMap_apply, helicalAkltTensor, conjTranspose_mul, ← h, Matrix.mul_assoc]

/-- The transfer map of the AKLT matrices with a physical operator, in coordinates. -/
private lemma twistedTransferMap_aklt_apply (w : Matrix (Fin 3) (Fin 3) ℂ) (x y z t : ℂ) :
    twistedTransferMap akltTensor w !![x, y; z, t] =
      (1 / 3 : ℂ) • !![w 0 0 * x + 2 * w 1 1 * t + (√2 : ℝ) * (w 0 1 * z + w 1 0 * y),
        -(w 0 0 * y) - 2 * w 2 1 * z - (√2 : ℝ) * (w 0 1 * t + w 2 0 * x);
        -(w 0 0 * z) - 2 * w 1 2 * y - (√2 : ℝ) * (w 0 2 * x + w 1 0 * t),
        w 0 0 * t + 2 * w 2 2 * x + (√2 : ℝ) * (w 0 2 * y + w 2 0 * z)] := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : ((√3 : ℝ) : ℂ)⁻¹ * ((√3 : ℝ) : ℂ)⁻¹ = 1 / 3 := by
    rw [← mul_inv, one_div]
    exact congrArg (·⁻¹) (by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hc (i : Fin 3) : (akltTensor i)ᴴ =
      !![star (akltTensor i 0 0), star (akltTensor i 1 0);
        star (akltTensor i 0 1), star (akltTensor i 1 1)] := Matrix.eta_fin_two _
  rw [twistedTransferMap_apply]
  simp only [hc]
  simp only [Fin.sum_univ_three, akltTensor, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_inv]
  have hb : star ((√2 : ℝ) : ℂ) = (√2 : ℝ) := Complex.conj_ofReal _
  have hc' : star ((√3 : ℝ) : ℂ)⁻¹ = ((√3 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀]; exact congrArg _ (Complex.conj_ofReal _)
  generalize ((√2 : ℝ) : ℂ) = b at h2 hb ⊢
  generalize ((√3 : ℝ) : ℂ)⁻¹ = c at h3 hc' ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb, hc']
  · linear_combination (w 0 0 * x + b * (w 0 1 * z + w 1 0 * y) + w 1 1 * t * b * b) * h3 +
      1 / 3 * w 1 1 * t * h2
  · linear_combination -(w 0 0 * y + b * (w 0 1 * t + w 2 0 * x) + w 2 1 * z * b * b) * h3 -
      1 / 3 * w 2 1 * z * h2
  · linear_combination -(w 0 0 * z + b * (w 0 2 * x + w 1 0 * t) + w 1 2 * y * b * b) * h3 -
      1 / 3 * w 1 2 * y * h2
  · linear_combination (w 0 0 * t + b * (w 0 2 * y + w 2 0 * z) + w 2 2 * x * b * b) * h3 +
      1 / 3 * w 2 2 * x * h2

private lemma sqrt_two_mul_invSqrtTwo : ((√2 : ℝ) : ℂ) * Complex.invSqrtTwo = 1 :=
  Complex.sqrt_mul_invSqrt two_pos

section
variable (α : ℝ) (x y z t : ℂ)

local notation "q" => Complex.exp (α * Complex.I)
local notation "q'" => Complex.exp (-(α * Complex.I))

private lemma twistedTransferMap_helicalAklt_spinX :
    twistedTransferMap (helicalAkltTensor α) (spinOneOperator 0) !![x, y; z, t] =
      (1 / 3 : ℂ) • !![q' * y + q * z, -(x + t); -(x + t), q' * y + q * z] := by
  rw [twistedTransferMap_helicalAklt, twistedTransferMap_aklt_apply]
  have h := sqrt_two_mul_invSqrtTwo
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneOperator]
  · linear_combination (q' * y + q * z) * h
  · linear_combination -(x + t) * h
  · linear_combination -(x + t) * h
  · linear_combination (q' * y + q * z) * h

private lemma twistedTransferMap_helicalAklt_spinY :
    twistedTransferMap (helicalAkltTensor α) (spinOneOperator 1) !![x, y; z, t] =
      (Complex.I / 3) • !![q * z - q' * y, -(x + t); x + t, q * z - q' * y] := by
  rw [twistedTransferMap_helicalAklt, twistedTransferMap_aklt_apply]
  have h := sqrt_two_mul_invSqrtTwo
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneOperator]
  · linear_combination Complex.I / 3 * (q * z - q' * y) * h
  · linear_combination -Complex.I / 3 * (x + t) * h
  · linear_combination Complex.I / 3 * (x + t) * h
  · linear_combination Complex.I / 3 * (q * z - q' * y) * h

private lemma twistedTransferMap_helicalAklt_spinZ :
    twistedTransferMap (helicalAkltTensor α) (spinOneOperator 2) !![x, y; z, t] =
      (2 / 3 : ℂ) • !![t, 0; 0, -x] := by
  rw [twistedTransferMap_helicalAklt, twistedTransferMap_aklt_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneOperator] <;> ring

private lemma twistedTransferIter_helicalAklt_one (h : x + t = 0) (N : ℕ) :
    twistedTransferIter (helicalAkltTensor α) 1 N !![x, y; z, t] =
      (-1 / 3 : ℂ) ^ N • !![x, q' ^ N * y; q ^ N * z, t] := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  induction N with
  | zero => simp
  | succ N ih =>
    rw [twistedTransferIter, pow_succ', mul_apply_eq_comp]
    rw [twistedTransferIter] at ih
    rw [ih, map_smul, twistedTransferMap_helicalAklt, twistedTransferMap_aklt_apply, pow_succ,
      ← smul_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
end

private lemma cos_mul_eq (α : ℝ) (n : ℕ) : Complex.exp (-(α * Complex.I)) ^ n +
    Complex.exp (α * Complex.I) ^ n = 2 * Real.cos (n * α) := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, add_comm]
  congr 2 <;> ring

private lemma sin_mul_eq (α : ℝ) (n : ℕ) : Complex.exp (α * Complex.I) ^ n -
    Complex.exp (-(α * Complex.I)) ^ n = 2 * Complex.I * Real.sin (n * α) := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, Complex.ofReal_sin, Complex.sin]
  push_cast
  rw [show (n * α * Complex.I : ℂ) = n * (α * Complex.I) by ring,
    show (-(n * α) * Complex.I : ℂ) = n * -(α * Complex.I) by ring]
  linear_combination (Complex.exp (n * (α * Complex.I)) - Complex.exp (n * -(α * Complex.I))) *
    Complex.I_mul_I

/-- **Spin correlations of the helical states.** The correlation of `S^a` and `S^b` at distance
`r = N + 1` is `4/3 (-1/3)^r` times the entry `(a, b)` of the rotation by `-rα` about the `z`-axis.
Source: arXiv:cond-mat/9410110, lines 3060--3073, where the factor `4/3` of the `xy`-entry is
missing. -/
theorem helicalAklt_correlation (α : ℝ) (N : ℕ) (a b : Fin 3) :
    physicalStringOrderParam (helicalAkltTensor α) ((1 / 2 : ℂ) • 1) (spinOneOperator a)
      (spinOneOperator b) 1 N =
    (4 / 3 * (-1 / 3) ^ (N + 1) : ℂ) *
      !![(Real.cos ((N + 1) * α) : ℂ), (Real.sin ((N + 1) * α) : ℂ), 0;
        -(Real.sin ((N + 1) * α) : ℂ), (Real.cos ((N + 1) * α) : ℂ), 0; 0, 0, 1] a b := by
  have hc := cos_mul_eq α (N + 1)
  have hs := sin_mul_eq α (N + 1)
  push_cast at hc hs
  rw [pow_succ', pow_succ' (Complex.exp (α * Complex.I))] at hc
  rw [pow_succ', pow_succ' (Complex.exp (-(α * Complex.I)))] at hs
  fin_cases a <;> fin_cases b <;>
    simp only [physicalStringOrderParam, Matrix.one_fin_two, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, twistedTransferMap_helicalAklt_spinX, twistedTransferMap_helicalAklt_spinY,
      twistedTransferMap_helicalAklt_spinZ, map_smul] <;>
    rw [twistedTransferIter_helicalAklt_one _ _ _ _ _ (by norm_num)] <;>
    simp only [map_smul, twistedTransferMap_helicalAklt_spinX, twistedTransferMap_helicalAklt_spinY,
      twistedTransferMap_helicalAklt_spinZ] <;>
    simp [Matrix.trace_fin_two, pow_succ]
  · linear_combination -(2 / 9 * (-1 / 3) ^ N) * hc
  · linear_combination 2 / 9 * Complex.I * (-1 / 3) ^ N * hs +
      4 / 9 * (-1 / 3) ^ N * Complex.sin ((N + 1) * α) * Complex.I_mul_I
  · linear_combination -(2 / 9 * Complex.I * (-1 / 3) ^ N) * hs -
      4 / 9 * (-1 / 3) ^ N * Complex.sin ((N + 1) * α) * Complex.I_mul_I
  · linear_combination 2 / 9 * (-1 / 3) ^ N * Complex.I ^ 2 * hc +
      4 / 9 * (-1 / 3) ^ N * Complex.cos ((N + 1) * α) * Complex.I_mul_I
  · ring

/-- The magnetization of the helical states vanishes.
Source: arXiv:cond-mat/9410110, lines 3055--3059. -/
theorem helicalAklt_magnetization (α : ℝ) (a : Fin 3) :
    (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      twistedTransferMap (helicalAkltTensor α) (spinOneOperator a) 1).trace = 0 := by
  rw [Matrix.one_fin_two]
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, twistedTransferMap_helicalAklt_spinX,
      twistedTransferMap_helicalAklt_spinY, twistedTransferMap_helicalAklt_spinZ] <;>
    simp [Matrix.trace_fin_two]

/-- **Helicity.** The correlation of `S^x_0 S^y_r - S^y_0 S^x_r` at `r = N + 1` is
`8/3 (-1/3)^r sin rα`. So the helicity decays with the distance.
Source: arXiv:cond-mat/9410110, lines 3086--3093, where `-4/9 sin rα` is printed. -/
theorem helicalAklt_helicity (α : ℝ) (N : ℕ) :
    physicalStringOrderParam (helicalAkltTensor α) ((1 / 2 : ℂ) • 1)
        (spinOneOperator 0) (spinOneOperator 1) 1 N -
      physicalStringOrderParam (helicalAkltTensor α) ((1 / 2 : ℂ) • 1)
        (spinOneOperator 1) (spinOneOperator 0) 1 N =
      8 / 3 * (-1 / 3) ^ (N + 1) * Real.sin ((N + 1) * α) := by
  rw [helicalAklt_correlation, helicalAklt_correlation]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  ring

private lemma exp_eq_exp_neg {α : ℝ} (h : Real.sin α = 0) :
    Complex.exp (-(α * Complex.I)) = Complex.exp (α * Complex.I) := by
  linear_combination -(by simpa [h] using sin_mul_eq α 1 :
    Complex.exp (α * Complex.I) - Complex.exp (-(α * Complex.I)) = 0)

/-- The transfer map with a half turn about the `x`-axis (`s = 1`) or the `y`-axis (`s = -1`). -/
private lemma exists_twistedTransferMap_halfTurn (α : ℝ) {a : Fin 3} (ha : a ≠ 2) :
    ∃ s : ℂ, (a = 0 ∧ s = 1 ∨ a = 1 ∧ s = -1) ∧ ∀ x y z t : ℂ,
      twistedTransferMap (helicalAkltTensor α)
          (NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator a)) !![x, y; z, t] =
        (1 / 3 : ℂ) • !![-x,
            Complex.exp (-(α * Complex.I)) * y + 2 * (Complex.exp (α * Complex.I) * (s * z));
          s * (2 * (Complex.exp (-(α * Complex.I)) * y) + Complex.exp (α * Complex.I) * (s * z)),
            -t] := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp_all
  · refine ⟨1, by simp, fun x y z t ↦ ?_⟩
    rw [exp_spinOneOperator_zero, twistedTransferMap_helicalAklt, twistedTransferMap_aklt_apply]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  · refine ⟨-1, by simp, fun x y z t ↦ ?_⟩
    rw [exp_spinOneOperator_one, twistedTransferMap_helicalAklt, twistedTransferMap_aklt_apply]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma twistedTransferIter_eigen {A : MPSTensor 3 2} {u : Matrix (Fin 3) (Fin 3) ℂ}
    (X : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (h : twistedTransferMap A u X = c • X) (N : ℕ) :
    twistedTransferIter A u N X = c ^ N • X := by
  rw [twistedTransferIter]
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]

/-- **String order along the `z`-axis.** It is `-4/9` for every twist and every distance.
Source: arXiv:cond-mat/9410110, lines 3074--3085, where `1/9` is printed. -/
theorem helicalAklt_stringOrder_z (α : ℝ) (N : ℕ) :
    physicalStringOrderParam (helicalAkltTensor α) ((1 / 2 : ℂ) • 1) (spinOneOperator 2)
      (spinOneOperator 2) (NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator 2)) N =
      -4 / 9 := by
  have h : twistedTransferMap (helicalAkltTensor α) !![1, 0, 0; 0, -1, 0; 0, 0, -1]
      !![(2 / 3 : ℂ), 0; 0, -(2 / 3)] = !![(2 / 3 : ℂ), 0; 0, -(2 / 3)] := by
    rw [twistedTransferMap_helicalAklt, twistedTransferMap_aklt_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [exp_spinOneOperator_two, physicalStringOrderParam, Matrix.one_fin_two,
    twistedTransferMap_helicalAklt_spinZ,
    show (2 / 3 : ℂ) • !![(1 : ℂ), 0; 0, -1] = !![(2 / 3 : ℂ), 0; 0, -(2 / 3)] by simp,
    twistedTransferIter_eigen _ 1 (by rw [h, one_smul]) N, one_pow, one_smul,
    twistedTransferMap_helicalAklt_spinZ]
  simp [Matrix.trace_fin_two]
  norm_num

/-- **String order along the `x`- and `y`-axes, commensurate twist.** If `α` is a multiple of `π`,
the string order parameter at distance `r = N + 1` is `-4/9 (cos α)^r`. So for odd multiples it
alternates in sign and has no limit.
Source: arXiv:cond-mat/9410110, lines 3074--3085, where `1/9` is printed. -/
theorem helicalAklt_stringOrder_of_sin_eq_zero {α : ℝ} (hα : Real.sin α = 0) {a : Fin 3}
    (ha : a ≠ 2) (N : ℕ) :
    physicalStringOrderParam (helicalAkltTensor α) ((1 / 2 : ℂ) • 1) (spinOneOperator a)
      (spinOneOperator a) (NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator a)) N =
      -4 / 9 * (Real.cos α : ℂ) ^ (N + 1) := by
  have hq := exp_eq_exp_neg hα
  have h1 := cos_mul_eq α 1
  simp only [pow_one, Nat.cast_one, one_mul] at h1
  have hcos : (Real.cos α : ℂ) = Complex.exp (α * Complex.I) := by
    linear_combination -(1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * hq
  obtain ⟨s, hs, hT⟩ := exists_twistedTransferMap_halfTurn α ha
  rw [physicalStringOrderParam, Matrix.one_fin_two, hcos]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hs
  · rw [twistedTransferMap_helicalAklt_spinX, map_smul,
      twistedTransferIter_eigen _ (Complex.exp (α * Complex.I)) ?_ N, map_smul, map_smul,
      twistedTransferMap_helicalAklt_spinX, hq]
    · simp [Matrix.trace_fin_two]
      ring
    · rw [hT, hq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [twistedTransferMap_helicalAklt_spinY, map_smul,
      twistedTransferIter_eigen _ (Complex.exp (α * Complex.I)) ?_ N, map_smul, map_smul,
      twistedTransferMap_helicalAklt_spinY, hq]
    · simp [Matrix.trace_fin_two]
      linear_combination 4 / 9 * Complex.exp (α * Complex.I) ^ (N + 1) * Complex.I_mul_I
    · rw [hT, hq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring

end MPSTensor
