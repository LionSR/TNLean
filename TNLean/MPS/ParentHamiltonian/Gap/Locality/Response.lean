/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Gap
import QICLean.ManyBody.Dynamics.CommutatorRecursion

/-!
# A support recursion for the gap

Maximize the Hilbert–Schmidt commutator over contractions on a region.
This quantity grows at most like the square root of the volume at
fixed site influences. A spectral cut imposes a recursion involving
only terms meeting the current support. A term internal to the
support does not enlarge it and can be moved to the left. These are
project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S : Finset V}
  {P A : Matrix (Config X) (Config X) ℂ}

/-- Maximal Hilbert–Schmidt commutator against a contraction on `D`. -/
def localResponse (P : Matrix (Config X) (Config X) ℂ) (D : Finset V) : ℝ :=
  sSup {x | ∃ A ∈ supportedOperators X D, ‖A‖ ≤ 1 ∧ x = hsNorm (P * A - A * P)}

theorem localResponse_le {r : ℝ} (h : ∀ A ∈ supportedOperators X D, ‖A‖ ≤ 1 →
    hsNorm (P * A - A * P) ≤ r) : localResponse P D ≤ r :=
  csSup_le ⟨_, 0, zero_mem _, by simp, rfl⟩ fun _ ⟨A, hm, hn, he⟩ ↦ he ▸ h A hm hn

theorem hsNorm_commutator_le_localResponse (P : Matrix (Config X) (Config X) ℂ)
    (hm : A ∈ supportedOperators X D) (hn : ‖A‖ ≤ 1) :
    hsNorm (P * A - A * P) ≤ localResponse P D := by
  refine le_csSup ⟨2 * influence P D, ?_⟩ ⟨A, hm, hn, rfl⟩
  rintro _ ⟨B, hB, hn, rfl⟩
  refine (hsNorm_commutator_le_influence P hB).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) hn) (influence_nonneg _ _)

theorem localResponse_nonneg (P : Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    0 ≤ localResponse P D := by
  simpa using hsNorm_commutator_le_localResponse P (D := D) (zero_mem _) (by simp)

theorem localResponse_mono (P : Matrix (Config X) (Config X) ℂ) :
    Monotone (localResponse P) := fun _ _ h ↦ localResponse_le fun _ hm hn ↦
  hsNorm_commutator_le_localResponse P (supportedOperators_mono h hm) hn

/-- The maximal response and the tracing error are equivalent with
dimension-independent constants. -/
theorem localResponse_bounds (P : Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    Real.sqrt 2 * influence P D ≤ localResponse P D ∧
      localResponse P D ≤ 2 * influence P D := by
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (influence_nonneg _ _))
      (localResponse_nonneg _ _)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    apply two_mul_hsNorm_sq_sub_regionExpectation_le
    intro U hm hu
    rw [compl_compl] at hm
    exact pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_commutator_le_localResponse P hm
      (CStarRing.norm_le_one_of_mem_unitary hu)) 2
  · refine localResponse_le fun A hm hn ↦ (hsNorm_commutator_le_influence P hm).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) hn) (influence_nonneg _ _)

/-- Regional response is controlled by the Euclidean norm of the
individual site responses. -/
theorem localResponse_sq_le_sum (P : Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    localResponse P D ^ 2 ≤ 2 * ∑ v ∈ D, localResponse P {v} ^ 2 := by
  refine (pow_le_pow_left₀ (localResponse_nonneg _ _) (localResponse_bounds P D).2 2).trans ?_
  rw [mul_pow, show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_left (influence_sq_le_sum P D) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun v _ ↦ ?_
  have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (influence_nonneg _ _))
    (localResponse_bounds P {v}).1 2
  rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h

theorem localResponse_le_sqrt_mul {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, localResponse P {v} ≤ M) (D : Finset V) {k : ℕ} (hk : #D ≤ k) :
    localResponse P D ≤ Real.sqrt (2 * k) * M := by
  apply (sq_le_sq₀ (localResponse_nonneg _ _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  refine (localResponse_sq_le_sum P D).trans <| mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ ≤ ∑ _ ∈ D, M ^ 2 := sum_le_sum fun v _ ↦
      pow_le_pow_left₀ (localResponse_nonneg _ _) (h v) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)

theorem hsNorm_commutator_le_mul_localResponse (P : Matrix (Config X) (Config X) ℂ)
    (hm : A ∈ supportedOperators X D) :
    hsNorm (P * A - A * P) ≤ ‖A‖ * localResponse P D := by
  by_cases hA : A = 0
  · simp [hA]
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hm' : ‖A‖⁻¹ • A ∈ supportedOperators X D := by
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ hm
  have hn : ‖‖A‖⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have h := hsNorm_commutator_le_localResponse P hm' hn
  rwa [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hsNorm_real_smul, abs_of_pos
    (inv_pos.mpr hp), inv_mul_le_iff₀ hp] at h

namespace Interaction

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
  {a δ : ℝ} {w : ι → ℝ}

/-- A spectral gap forces a nonzero family of regional responses.
Each must grow under enlargement by the terms meeting the region. -/
theorem exists_localResponse_recursion {hH : Φ.hamiltonian.IsHermitian}
    (h : hH.SpectralCut a δ) (hδ : 0 < δ) {c : ι → ℂ}
    (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ w i) :
    ∃ P : Matrix (Config X) (Config X) ℂ, (∃ v, 0 < localResponse P {v}) ∧
      ∀ D : Finset V, δ * localResponse P D ≤
        ∑ i with ¬Disjoint D (T i), w i * localResponse P (D ∪ T i) := by
  obtain ⟨P, ⟨B, hB⟩, hP⟩ := h.exists_commutator_bound hδ.le
  refine ⟨P, ?_, fun D ↦ ?_⟩
  · by_contra! hne
    apply hB
    apply commute_of_forall_influence_eq_zero
    intro v
    have hv := (localResponse_bounds P {v}).1.trans (hne v)
    exact (nonpos_of_mul_nonpos_right hv (by positivity)).antisymm (influence_nonneg _ _)
  rw [← le_div_iff₀' hδ]
  refine localResponse_le fun A hm hn ↦ (le_div_iff₀' hδ).mpr ((hP A).trans ?_)
  let R (i : ι) := Φ.term i * A - A * Φ.term i
  have he : Φ.hamiltonian * A - A * Φ.hamiltonian =
      ∑ i with ¬Disjoint D (T i), R i := by
    unfold LocalInteraction.hamiltonian
    rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    split
    · rfl
    · rename_i hd
      exact sub_eq_zero.mpr (commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) hm
        (not_not.mp hd).symm).eq
  rw [he, Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib]
  refine (hsNorm_sum_le _ _).trans <| sum_le_sum fun i _ ↦ ?_
  have hm' := supportedOperators_mono (subset_union_left (s₂ := T i)) hm
  have hi := supportedOperators_mono (subset_union_right (s₁ := D)) (Φ.mem i)
  have hR : R i ∈ supportedOperators X (D ∪ T i) :=
    sub_mem (mul_mem hi hm') (mul_mem hm' hi)
  refine (hsNorm_commutator_le_mul_localResponse P hR).trans
    (mul_le_mul_of_nonneg_right ?_ (localResponse_nonneg _ _))
  have hr := norm_commutator_le (Φ.term i - c i • 1) A
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, sub_sub_sub_cancel_right] at hr
  exact hr.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by norm_num : (0 : ℝ) ≤ 2) hn) (norm_nonneg _)).trans (hw i))

end Interaction

end ManyBody
