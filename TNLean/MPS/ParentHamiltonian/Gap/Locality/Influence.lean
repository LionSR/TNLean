/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Averaging

/-!
# Hilbert–Schmidt influence of a region

The squared error from tracing out a set of sites is submodular. In
particular the influence of a region is at most the sum of the
individual influences of its sites. We allow different site dimensions.
These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S : Finset V}
  {A B : Matrix (Config X) (Config X) ℂ}

/-- Pythagoras for the normalized partial trace. -/
theorem hsNorm_sq_sub_eq_add_regionExpectation (A : Matrix (Config X) (Config X) ℂ)
    (hB : B ∈ supportedOperators X D) :
    hsNorm (A - B) ^ 2 = hsNorm (A - regionExpectation D A) ^ 2 +
      hsNorm (regionExpectation D A - B) ^ 2 := by
  have hm := sub_mem hB (regionExpectation_mem_supportedOperators D A)
  have he := hsNorm_sq_sub (A - regionExpectation D A) (B - regionExpectation D A)
  rw [sub_sub_sub_cancel_right, trace_sub_regionExpectation_mul A hm, Complex.zero_re,
    mul_zero, sub_zero, hsNorm_sq (B - _), ← frobeniusNormSq_neg,
    neg_sub, ← hsNorm_sq] at he
  exact he

theorem hsNorm_regionExpectation_le (D : Finset V) (A : Matrix (Config X) (Config X) ℂ) :
    hsNorm (regionExpectation D A) ≤ hsNorm A := by
  have h := hsNorm_sq_sub_eq_add_regionExpectation A (D := D) (zero_mem _)
  rw [sub_zero, sub_zero] at h
  exact (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
    (le_of_le_of_eq (le_add_of_nonneg_left (sq_nonneg _)) h.symm)

theorem regionExpectation_of_subset (h : D ⊆ S) (A : Matrix (Config X) (Config X) ℂ) :
    regionExpectation D (regionExpectation S A) = regionExpectation D A := by
  apply regionExpectation_eq_of_forall_trace (regionExpectation_mem_supportedOperators _ _)
  intro C hc
  rw [trace_regionExpectation_mul _ hc, trace_regionExpectation_mul _
    (supportedOperators_mono h hc)]

/-- Regional expectations commute, with product the expectation on
the intersection. -/
theorem regionExpectation_inter (D S : Finset V) (A : Matrix (Config X) (Config X) ℂ) :
    regionExpectation D (regionExpectation S A) = regionExpectation (D ∩ S) A := by
  have hm := regionExpectation_mem_inter (D := D) (regionExpectation_mem_supportedOperators S A)
  rw [← regionExpectation_of_mem_supportedOperators hm,
    regionExpectation_of_subset inter_subset_left, regionExpectation_of_subset inter_subset_right]

/-- Hilbert–Schmidt influence of the sites `T`, measured by tracing them out. -/
def influence (A : Matrix (Config X) (Config X) ℂ) (T : Finset V) : ℝ :=
  hsNorm (A - regionExpectation Tᶜ A)

theorem influence_nonneg (A : Matrix (Config X) (Config X) ℂ) (T : Finset V) :
    0 ≤ influence A T := hsNorm_nonneg _

/-- The squared influence is a submodular set function. -/
theorem influence_sq_submodular (A : Matrix (Config X) (Config X) ℂ) (S D : Finset V) :
    influence A (S ∪ D) ^ 2 + influence A (S ∩ D) ^ 2 ≤
      influence A S ^ 2 + influence A D ^ 2 := by
  unfold influence
  rw [compl_union, compl_inter]
  have h₁ := hsNorm_sq_sub_eq_add_regionExpectation A (D := Sᶜ)
    (supportedOperators_mono (inter_subset_left (s₂ := Dᶜ))
      (regionExpectation_mem_supportedOperators (Sᶜ ∩ Dᶜ) A))
  have h₂ := hsNorm_sq_sub_eq_add_regionExpectation A (D := Sᶜ ∪ Dᶜ)
    (supportedOperators_mono subset_union_right (regionExpectation_mem_supportedOperators Dᶜ A))
  have h := hsNorm_regionExpectation_le Sᶜ
    (regionExpectation (Sᶜ ∪ Dᶜ) A - regionExpectation Dᶜ A)
  rw [regionExpectation_sub, regionExpectation_of_subset subset_union_left,
    regionExpectation_inter] at h
  linarith [pow_le_pow_left₀ (hsNorm_nonneg _) h 2]

/-- The individual site contributions control every regional error. -/
theorem influence_sq_le_sum (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    influence A D ^ 2 ≤ ∑ v ∈ D, influence A {v} ^ 2 := by
  induction D using Finset.induction_on with
  | empty =>
    have h : A ∈ supportedOperators X univ := by simp
    simp [influence, regionExpectation_of_mem_supportedOperators h]
  | @insert v D hv ih =>
    rw [sum_insert hv, ← singleton_union]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((influence_sq_submodular A {v} D).trans (add_le_add_right ih _))

/-- If every single-site influence vanishes, the operator commutes
with the entire matrix algebra. -/
theorem commute_of_forall_influence_eq_zero (h : ∀ v, influence A {v} = 0)
    (B : Matrix (Config X) (Config X) ℂ) : Commute A B := by
  have he := influence_sq_le_sum A univ
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    sq_nonpos_iff] at he
  rw [influence, compl_univ, hsNorm_eq_zero_iff, sub_eq_zero] at he
  rw [he]
  exact commute_of_mem_supportedOperators_of_disjoint
    (regionExpectation_mem_supportedOperators _ _)
    (show B ∈ supportedOperators X univ by simp) (by simp)

/-- A commutator only sees the component of the observable that depends
on the support of the other factor. -/
theorem hsNorm_commutator_le_influence (A : Matrix (Config X) (Config X) ℂ)
    (hB : B ∈ supportedOperators X D) :
    hsNorm (A * B - B * A) ≤ 2 * ‖B‖ * influence A D := by
  have hm := commute_of_mem_supportedOperators_of_disjoint
    (regionExpectation_mem_supportedOperators Dᶜ A) hB disjoint_compl_left
  have h := hsNorm_commutator_le (A - regionExpectation Dᶜ A) B
  rw [Matrix.sub_mul, Matrix.mul_sub, hm.eq, sub_sub_sub_cancel_right] at h
  exact h

end ManyBody
