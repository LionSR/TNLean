/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Projectors
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Centering and shifts of disjoint projector counts

Use the exact patch state for the centering. The approximation is
needed only at the later extraction step.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {W : Type} [Fintype W] [LinearOrder W]
  {G : SimpleGraph W} {q R m : ℕ} {ρ : Matrix (W → Fin q) (W → Fin q) ℂ}

namespace Layer

variable (L : Layer G q R)

theorem center_eq (m : ℕ) (hρ : ρ.IsHermitian) :
    (L.center m ρ : ℂ) = (rate m • L.data.hamiltonian * ρ).trace := by
  apply Complex.conj_eq_iff_re.mp
  have h : (rate m • L.data.hamiltonian).IsHermitian :=
    (Interaction.isHermitian_hamiltonian L.measurement.hermitian).smul
      (isSelfAdjoint_iff.mpr rfl)
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, h.eq, hρ.eq, trace_mul_comm]

theorem test_centered (m : ℕ) (hρ : ρ.IsHermitian) (hu : ρ.trace = 1) :
    (L.test m ρ * ρ).trace = 0 := by
  unfold test centered
  rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul,
    hu, Complex.real_smul, Complex.real_smul, mul_one, L.center_eq m hρ, smul_mul_assoc,
    trace_smul, Complex.real_smul, LocalInteraction.hamiltonian, sub_self]

private theorem center_le (m : ℕ) (hρ : ρ.PosSemidef) (hu : ρ.trace = 1) :
    |L.center m ρ| ≤ |rate m| * Fintype.card L.K := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [trace_mul_comm]
  refine (norm_trace_mul_le_l2_opNorm_mul_traceNorm _ _).trans ?_
  rw [traceNorm_eq_re_trace_of_posSemidef hρ, hu, Complex.one_re, mul_one, norm_smul,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ L.measurement.norm i)

theorem test_norm (hρ : ρ.PosSemidef) (hu : ρ.trace = 1) (hm : 0 < m)
    (hv : Fintype.card W ≤ m ^ 2) : ‖L.test m ρ‖ ≤ 1 := by
  apply L.measurement.centered_norm
  have hk : (Fintype.card L.K : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast L.card.trans hv
  have h : |rate m| * Fintype.card L.K ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans ?_
    rw [abs_of_nonneg (rate_nonneg _)]
    unfold rate
    field_simp
    norm_num
  linarith only [h, L.center_le m hρ hu]

/-- A single layer has bandwidth at most `R/m²` with respect to
the filter of any other layer. -/
theorem test_shift (M : Layer G q R) (m : ℕ) (ρ : Matrix (W → Fin q) (W → Fin q) ℂ) :
    Shift (L.test m ρ) (M.test m ρ) ((R : ℝ) / (m : ℝ) ^ 2) := by
  apply (L.measurement.shift M.data M.support _ _ _ _).mono
  rw [abs_of_nonneg (rate_nonneg _)]
  unfold rate
  by_cases h : m = 0
  · simp [h]
  field_simp
  exact le_rfl

/-- The spectral hypotheses for every finite collection of path layers. -/
theorem tests (layers : List (Layer G q R)) (hρ : ρ.PosSemidef) (hu : ρ.trace = 1)
    (hm : 0 < m) (hv : Fintype.card W ≤ m ^ 2) :
    Tests (layers.map fun L ↦ L.test m ρ) ((R : ℝ) / (m : ℝ) ^ 2) where
  nonneg := by positivity
  hermitian A hA := by
    obtain ⟨L, -, rfl⟩ := List.mem_map.mp hA
    exact L.measurement.centered_hermitian _ _
  norm A hA := by
    obtain ⟨L, -, rfl⟩ := List.mem_map.mp hA
    exact L.test_norm hρ hu hm hv
  shift A hA B hB := by
    obtain ⟨L, -, rfl⟩ := List.mem_map.mp hA
    obtain ⟨M, -, rfl⟩ := List.mem_map.mp hB
    exact L.test_shift M m ρ

end Layer

end TNLean.PEPS.Approximation.Empirical
