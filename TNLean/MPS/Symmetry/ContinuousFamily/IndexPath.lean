/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.TimeReversalIndex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
import TNLean.MPS.Symmetry.ContinuousFamily.GaugePath
import Mathlib.Topology.Algebra.Group.Units
import TNLean.MPS.Tensor.Gauge.CoisometryGauge
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness

/-!
# The signs of reflection and of time reversal along a path

If a normal tensor is mapped to a multiple of itself by reflection, up to a gauge `V`, then `V` is
symmetric or antisymmetric; if it is mapped to a multiple of itself by time reversal, then `V V̄` is
a real multiple of the identity. The sign does not depend on the gauge, which need not be unitary.
For unitary `V` both signs are the sign of `V V̄ = ±1`.

Along a continuous path of normal tensors of fixed bond dimension with the symmetry, the sign is
constant.

**Scope restriction (fixed bond dimension):** the sources separate phases of gapped Hamiltonians,
whose ground states along a path may need any bond dimension. See
`docs/paper-gaps/rmp_mixed_symmetry_path_scope.tex`.

Source: arXiv:1010.3732, `Papers/1010.3732/paper_v3.tex`, lines 2013–2055; arXiv:2011.12127,
Section III.A.
-/

public section

open MPTensor
open scoped Matrix ComplexConjugate

namespace MPSTensor

variable {α : Type*} {D : ℕ} [NeZero D]

omit [NeZero D] in
private theorem sign_const {c : unitInterval → ℝ} (hc : Continuous c) (h0 : ∀ s, c s ≠ 0) :
    0 < c 0 ↔ 0 < c 1 := by
  have h (x y : unitInterval) (hx : 0 < c x) : 0 < c y := by
    by_contra hy
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨y, not_lt.mp hy⟩ ⟨x, hx.le⟩
    exact h0 s hs
  exact ⟨h 0 1, h 1 0⟩

private theorem eq_of_pos_iff {M N : Matrix (Fin D) (Fin D) ℂ} (hM : M = 1 ∨ M = -1)
    (hN : N = 1 ∨ N = -1) {a b : ℝ} (ha : M = (a : ℂ) • 1) (hb : N = (b : ℂ) • 1)
    (hab : 0 < a ↔ 0 < b) : M = N := by
  have key {M : Matrix (Fin D) (Fin D) ℂ} (hM : M = 1 ∨ M = -1) {a : ℝ} (ha : M = (a : ℂ) • 1) :
      (M = 1 ∧ 0 < a) ∨ (M = -1 ∧ ¬ 0 < a) := by
    have h0 := congrFun (congrFun ha 0) 0
    rcases hM with rfl | rfl
    · have : a = 1 := by exact_mod_cast (by simpa using h0.symm : (a : ℂ) = 1)
      exact .inl ⟨rfl, by rw [this]; norm_num⟩
    · have : a = -1 := by exact_mod_cast (by simpa using h0.symm : (a : ℂ) = -1)
      exact .inr ⟨rfl, by rw [this]; norm_num⟩
  rcases key hM ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key hN hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h1, h3]
  · exact absurd (hab.mp h2) h4
  · exact absurd (hab.mpr h4) h2
  · rw [h1, h3]

/-- **The time-reversal index is constant along a path.** Let `A s`, `s ∈ [0,1]`, be a continuous
path of normal tensors of fixed bond dimension, each mapped by time reversal to a multiple of
itself up to a gauge. For unitary gauges `X` at `s = 0` and `Y` at `s = 1` the signs `X X̄` and
`Y Ȳ` agree. Source: arXiv:1010.3732, lines 2046–2055. -/
theorem timeReversal_index_eq_of_continuous_path [Fintype α] [DecidableEq α]
    {A : unitInterval → MPTensor α (Fin D)} (hA : Continuous A) (hN : ∀ s, Kraus.IsNormal (A s))
    {P : Matrix α α ℂ} (hP : P * P.map (starRingEnd ℂ) = 1)
    (hsym : ∀ s, ∃ (ζ : ℂˣ) (V : GL (Fin D) ℂ), ∀ i,
      ∑ j, P i j • (A s j).map (starRingEnd ℂ) = (ζ : ℂ) • (V⁻¹.val * A s i * V.val))
    (X Y : Matrix.unitaryGroup (Fin D) ℂ) {ζ ζ' : ℂ}
    (hX : ∀ i, ∑ j, P i j • (A 0 j).map (starRingEnd ℂ) = ζ • (X.valᴴ * A 0 i * X.val))
    (hY : ∀ i, ∑ j, P i j • (A 1 j).map (starRingEnd ℂ) = ζ' • (Y.valᴴ * A 1 i * Y.val)) :
    X.val * X.val.map (starRingEnd ℂ) = Y.val * Y.val.map (starRingEnd ℂ) := by
  have hB : Continuous fun s i => ∑ j, P i j • (A s j).map (starRingEnd ℂ) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp hA).matrix_map Complex.continuous_conj).const_smul (P i j)
  obtain ⟨φ, V, -, hV, h⟩ := exists_continuous_gauge_path hA hB hN hsym
  choose c hc0 hc using fun s =>
    exists_mul_map_star_eq_smul_of_timeReversal_gauge (hN s) hP (h s)
  have hcc : Continuous c := by
    have hVc := Units.continuous_val.comp hV
    refine (Complex.continuous_re.comp ((hVc.matrix_mul
      (hVc.matrix_map Complex.continuous_conj)).matrix_elem 0 0)).congr fun s => ?_
    simp [Function.comp_apply, hc]
  have hζ {s : unitInterval} {X : Matrix.unitaryGroup (Fin D) ℂ} {ζ : ℂ}
      (hX : ∀ i, ∑ j, P i j • (A s j).map (starRingEnd ℂ) = ζ • (X.valᴴ * A s i * X.val)) :
      ζ ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := exists_apply_ne_zero_of_isNormal (hN s)
    have h1 := (h s i).symm.trans (hX i)
    rw [zero_smul] at h1
    have h2 := congrArg (fun M => (V s).val * M * (V s)⁻¹.val)
      ((smul_eq_zero.mp h1).resolve_left (φ s).ne_zero)
    exact hi (by simpa [Matrix.mul_assoc] using h2)
  have hend {s : unitInterval} {X : Matrix.unitaryGroup (Fin D) ℂ} {ζ : ℂ}
      (hX : ∀ i, ∑ j, P i j • (A s j).map (starRingEnd ℂ) = ζ • (X.valᴴ * A s i * X.val)) :
      ∃ a : ℝ, X.val * X.val.map (starRingEnd ℂ) = (a : ℂ) • 1 ∧ (0 < a ↔ 0 < c s) := by
    obtain ⟨-, u, hu⟩ := gauge_phase_unique_of_isNormal (hN s) (X := unitaryGL X) (Y := V s)
      (c := ζ⁻¹ * φ s) fun i => by
        rw [mul_smul, ← h s i, hX i, smul_smul, inv_mul_cancel₀ (hζ hX), one_smul]
        rfl
    replace hu : X.val = u.val • (V s).val := hu
    refine ⟨Complex.normSq u * c s, ?_, mul_pos_iff_of_pos_left (Complex.normSq_pos.mpr u.ne_zero)⟩
    rw [hu, Matrix.map_smul', Matrix.smul_mul, Matrix.mul_smul, hc, smul_smul, smul_smul,
      Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, mul_comm (starRingEnd ℂ _)]
    simp
  obtain ⟨a, ha, ha'⟩ := hend hX
  obtain ⟨b, hb, hb'⟩ := hend hY
  exact eq_of_pos_iff (mul_map_star_eq_one_or_neg_one_of_timeReversal_gauge (hN 0) hP X hX)
    (mul_map_star_eq_one_or_neg_one_of_timeReversal_gauge (hN 1) hP Y hY) ha hb
    (ha'.trans ((sign_const hcc hc0).trans hb'.symm))

/-- **The reflection index is constant along a path.** Let `A s`, `s ∈ [0,1]`, be a continuous
path of normal tensors of fixed bond dimension, each mapped by reflection to a multiple of itself
up to a gauge. For unitary gauges `X` at `s = 0` and `Y` at `s = 1` the signs `X X̄` and `Y Ȳ`
agree. Source: arXiv:1010.3732, lines 2046–2055. -/
theorem reflection_index_eq_of_continuous_path [Finite α]
    {A : unitInterval → MPTensor α (Fin D)} (hA : Continuous A) (hN : ∀ s, Kraus.IsNormal (A s))
    (hsym : ∀ s, ∃ (ζ : ℂˣ) (V : GL (Fin D) ℂ), ∀ i,
      (A s i)ᵀ = (ζ : ℂ) • (V⁻¹.val * A s i * V.val))
    (X Y : Matrix.unitaryGroup (Fin D) ℂ) {ζ ζ' : ℂ}
    (hX : ∀ i, (A 0 i)ᵀ = ζ • (X.valᴴ * A 0 i * X.val))
    (hY : ∀ i, (A 1 i)ᵀ = ζ' • (Y.valᴴ * A 1 i * Y.val)) :
    X.val * X.val.map (starRingEnd ℂ) = Y.val * Y.val.map (starRingEnd ℂ) := by
  have hB : Continuous fun s i => (A s i)ᵀ :=
    continuous_pi fun i => ((continuous_apply i).comp hA).matrix_transpose
  obtain ⟨φ, V, -, hV, h⟩ := exists_continuous_gauge_path hA hB hN hsym
  let c (s : unitInterval) : ℝ := ((V s).valᵀ * (V s)⁻¹.val) 0 0 |>.re
  have hc (s) : (V s).valᵀ = (c s : ℂ) • (V s).val ∧ c s ≠ 0 := by
    rcases transpose_eq_or_eq_neg_of_reflection_gauge (hN s) (h s) with h1 | h1
    · have : c s = 1 := by simp [c, h1]
      rw [this, h1]; simp
    · have : c s = -1 := by simp [c, h1]
      rw [this, h1]; simp
  have hcc : Continuous c := Complex.continuous_re.comp
    (((Units.continuous_val.comp hV).matrix_transpose.matrix_mul
      (Units.continuous_val.comp hV.inv)).matrix_elem 0 0)
  have hend {s : unitInterval} {X : Matrix.unitaryGroup (Fin D) ℂ} {ζ : ℂ}
      (hX : ∀ i, (A s i)ᵀ = ζ • (X.valᴴ * A s i * X.val)) :
      X.val * X.val.map (starRingEnd ℂ) = (c s : ℂ) • 1 := by
    have hζ : ζ ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := exists_apply_ne_zero_of_isNormal (hN s)
      exact hi (Matrix.transpose_eq_zero.mp (by simpa using hX i))
    obtain ⟨-, u, hu⟩ := gauge_phase_unique_of_isNormal (hN s) (X := unitaryGL X) (Y := V s)
      (c := ζ⁻¹ * φ s) fun i => by
        rw [mul_smul, ← h s i, hX i, smul_smul, inv_mul_cancel₀ hζ, one_smul]
        rfl
    replace hu : X.val = u.val • (V s).val := hu
    have h1 : X.valᵀ = (c s : ℂ) • X.val := by
      rw [hu, Matrix.transpose_smul, (hc s).1, smul_comm]
    have h2 : X.val.map (starRingEnd ℂ) = (c s : ℂ) • X.valᴴ := by
      ext a b
      have := congrArg (starRingEnd ℂ) (congrFun (congrFun h1 b) a)
      simpa using this
    rw [h2, Matrix.mul_smul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp X.property]
  exact eq_of_pos_iff (mul_map_star_eq_one_or_neg_one_of_reflection_gauge (hN 0) X hX)
    (mul_map_star_eq_one_or_neg_one_of_reflection_gauge (hN 1) Y hY) (hend hX) (hend hY)
    (sign_const hcc fun s => (hc s).2)

end MPSTensor
