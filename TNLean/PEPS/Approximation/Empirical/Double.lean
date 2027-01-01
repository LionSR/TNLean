/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.MeasurementShift
public import TNLean.PEPS.ParentHamiltonian.Gap.DiagonalFluctuations
import QICLean.ManyBody.Dynamics.GraphGrowth
import QICLean.Analysis.Norm.Commutator

/-!
# A volume-independent double commutator estimate

For each term of the Hamiltonian, replace the empirical sum by
the blocks meeting that term in both commutators. Only interactions
touching the measured region contribute.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.Approximation.Empirical

variable {V K : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {S : K → Finset V} {P : Interaction X S} {s a : ℝ}

section

variable {ι : Type*} [Fintype ι] {H A N : Matrix ι ι ℂ}

private theorem replace_near (ha : A.IsHermitian) (hn : N.IsHermitian)
    (hc : Commute N A) (hh : Commute (A - N) H) :
    doubleCommutator H A = doubleCommutator H N := by
  have he : H * A - A * H = H * N - N * H := by
    have h := hh.eq
    rw [sub_mul, mul_sub] at h
    rw [sub_eq_iff_eq_add.mp h.symm]
    abel
  have h := (Commute.refl A).sub_left hc
  have h' := ((hh.mul_right h).sub_right (h.mul_right hh)).eq
  rw [sub_mul, mul_sub _ A N] at h'
  rw [doubleCommutator, doubleCommutator, ha.eq, hn.eq, ← he,
    sub_eq_iff_eq_add.mp h']
  abel

private theorem norm_double [DecidableEq ι] (H A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ‖doubleCommutator H A‖ ≤ 4 * ‖A‖ ^ 2 * ‖H‖ := by
  rw [doubleCommutator, hA.eq]
  refine (_root_.norm_commutator_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (_root_.norm_commutator_le H A) (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg A)).trans_eq
    (by ring)

end

variable [Fintype K] {I : Type*} [Fintype I] {T : I → Finset V}
  (Φ : Interaction X T) {J : ℝ} {k : ℕ}

private theorem double_sum (A : Matrix (Config X) (Config X) ℂ) :
    doubleCommutator Φ.hamiltonian A = ∑ i, doubleCommutator (Φ.term i) A := by
  simp only [LocalInteraction.hamiltonian, doubleCommutator, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_sub_distrib]

/-- The support `U` can be any region containing all the measured
blocks. The strength budget is per site. -/
theorem Measurement.double_bound (hP : Measurement P) (s a : ℝ)
    {U : Finset V} (hu : ∀ j, S j ⊆ U) (hk : ∀ i, (T i).card ≤ k)
    (hJ : ∀ v, ∑ i ∈ Finset.univ.filter (fun i ↦ v ∈ T i), ‖Φ.term i‖ ≤ J) :
    ‖doubleCommutator Φ.hamiltonian (centered P s a)‖ ≤
      4 * (|s| * k) ^ 2 * (U.card * J) := by
  let D := Finset.univ.filter fun i ↦ ¬Disjoint (T i) U
  have hd : ∑ i ∈ D, ‖Φ.term i‖ ≤ U.card * J :=
    sum_weight_meeting_le_card_mul_budget T _ (fun _ ↦ norm_nonneg _) J hJ U D
      (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  rw [double_sum, ← Finset.sum_subset (Finset.subset_univ D)]
  · refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hd (by positivity)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [replace_near (hP.centered_hermitian s a) (hP.near_hermitian s (T i))
      (hP.near_commute s a _) (far_commute (Φ.mem i) P s a)]
    have hn := (hP.near_norm s (T i)).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hk i)) (abs_nonneg _))
    refine (norm_double _ _ (hP.near_hermitian s (T i))).trans ?_
    gcongr
  · intro i _ hi
    have hdis : Disjoint (T i) U := by simpa [D] using hi
    have hc : Commute (Φ.term i) (centered P s a) :=
      Commute.sub_right ((Commute.sum_right _ _ _ fun j _ ↦
        commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) (P.mem j)
          (hdis.mono_right (hu j))).smul_right s) ((Commute.one_right _).smul_right _)
    simp only [doubleCommutator, hc.eq, sub_self, mul_zero, zero_mul]

end TNLean.PEPS.Approximation.Empirical
