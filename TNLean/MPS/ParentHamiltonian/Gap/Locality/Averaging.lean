/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.HilbertSchmidt
public import QICLean.ManyBody.Sites.Twirl
public import QICLean.ManyBody.Thermal.Chain.RegionTrace

/-!
# Local unitary orbits and the Hilbert–Schmidt norm

Deleting sites by normalized partial trace is orthogonal projection in
the Hilbert–Schmidt norm. Some unitary on the deleted sites moves the
operator by at least `√2` times the projection error. We use a minimum
norm argument in a compact invariant set, avoiding any choice of local
basis or unitary design. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A lower bound on the trace pairing over a unitary orbit also holds
at some matrix commuting with the acting unitaries. -/
theorem exists_commuting_of_le_trace_orbit (S : StarSubalgebra ℂ (Matrix m m ℂ))
    {A Z : Matrix m m ℂ} {c : ℝ}
    (h : ∀ U ∈ S, U ∈ unitary (Matrix m m ℂ) → c ≤ (Zᴴ * (U * A * star U)).trace.re) :
    ∃ B : Matrix m m ℂ, c ≤ (Zᴴ * B).trace.re ∧
      ∀ U ∈ S, U ∈ unitary (Matrix m m ℂ) → Commute B U := by
  let K := {B : Matrix m m ℂ | ‖B‖ ≤ ‖A‖ ∧
    ∀ U ∈ S, U ∈ unitary (Matrix m m ℂ) → c ≤ (Zᴴ * (U * B * star U)).trace.re}
  have hk : IsCompact K := by
    refine (isCompact_closedBall (0 : Matrix m m ℂ) ‖A‖).of_isClosed_subset ?_ ?_
    · simp only [K, Set.ofPred_and, Set.ofPred_forall]
      refine (isClosed_le continuous_norm continuous_const).inter ?_
      exact isClosed_iInter fun U ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (by fun_prop)
    · intro B hB
      simpa [Metric.mem_closedBall] using hB.1
  have ha : A ∈ K := ⟨le_rfl, h⟩
  obtain ⟨B, hB, hb⟩ := hk.exists_isMinOn ⟨A, ha⟩ continuous_hsNorm_sq.continuousOn
  refine ⟨B, by simpa using hB.2 1 (one_mem _) (one_mem _), fun U hU hu ↦ ?_⟩
  let C := U * B * star U
  have hc : hsNorm C = hsNorm B := by
    rw [show C = U * B * star U from rfl, hsNorm_mul_unitary (Unitary.star_mem hu),
      hsNorm_unitary_mul hu]
  have hcK : C ∈ K := by
    refine ⟨?_, fun V hV hv ↦ ?_⟩
    · simpa only [C, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
        CStarRing.norm_mem_unitary_mul _ hu] using hB.1
    · simpa only [C, star_mul, Matrix.mul_assoc] using
        hB.2 (V * U) (mul_mem hV hU) (mul_mem hv hu)
  have hm : (1 / 2 : ℝ) • (B + C) ∈ K := by
    refine ⟨?_, fun V hV hv ↦ ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hB.1, hcK.1, norm_add_le B C]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        Complex.real_smul, Complex.re_ofReal_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
      linarith [hB.2 V hV hv, hcK.2 V hV hv]
  have hmin : hsNorm B ^ 2 ≤ hsNorm ((1 / 2 : ℝ) • (B + C)) ^ 2 := hb hm
  rw [hsNorm_real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hmin
  have he := hsNorm_parallelogram B C
  rw [hc] at he
  have hz : B - C = 0 := hsNorm_eq_zero_iff.mp (by nlinarith [sq_nonneg (hsNorm (B - C))])
  have he' := congrArg (· * U) (sub_eq_zero.mp hz)
  change B * U = U * B
  simpa only [C, Matrix.mul_assoc, Unitary.star_mul_self_of_mem hu, Matrix.mul_one]
    using he'

end Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D : Finset V}
  {A B : Matrix (Config X) (Config X) ℂ}

/-- The error in a regional expectation is orthogonal to its range. -/
theorem trace_conjTranspose_sub_regionExpectation_mul (A : Matrix (Config X) (Config X) ℂ)
    (hB : B ∈ supportedOperators X D) :
    ((A - regionExpectation D A)ᴴ * B).trace = 0 := by
  rw [conjTranspose_sub, Matrix.sub_mul, trace_sub, ← regionExpectation_conjTranspose,
    trace_regionExpectation_mul _ hB, sub_self]

/-- Membership in a regional algebra from commutation with unitaries
on the complement alone. -/
theorem mem_supportedOperators_of_commute_unitary
    (h : ∀ U ∈ supportedOperators X Dᶜ, U ∈ unitary (Matrix (Config X) (Config X) ℂ) →
      Commute A U) : A ∈ supportedOperators X D := by
  have he := norm_sub_regionExpectation_le D A 0 fun v hv U hU hu ↦ by
    have hm := supportedOperators_mono (singleton_subset_iff.mpr (mem_compl.mpr hv)) hU
    rw [(h U hm hu).eq, sub_self, norm_zero]
    rfl
  simp only [Pi.zero_apply, sum_const_zero, norm_le_zero_iff, sub_eq_zero] at he
  rw [he]
  exact regionExpectation_mem_supportedOperators _ _

/-- A uniform commutator bound implies a quadratic bound on the
Hilbert–Schmidt error, with the factor two from unitary averaging. -/
theorem two_mul_hsNorm_sq_sub_regionExpectation_le {r : ℝ}
    (h : ∀ U ∈ supportedOperators X Dᶜ, U ∈ unitary (Matrix (Config X) (Config X) ℂ) →
      hsNorm (A * U - U * A) ^ 2 ≤ r) :
    2 * hsNorm (A - regionExpectation D A) ^ 2 ≤ r := by
  let Z := A - regionExpectation D A
  have hz : ∀ U ∈ supportedOperators X Dᶜ, U ∈ unitary (Matrix (Config X) (Config X) ℂ) →
      hsNorm Z ^ 2 - r / 2 ≤ (Zᴴ * (U * Z * star U)).trace.re := by
    intro U hU hu
    have he : (Z - U * Z * star U) * U = A * U - U * A := by
      have hm := commute_of_mem_supportedOperators_of_disjoint
        (regionExpectation_mem_supportedOperators D A) hU disjoint_compl_right
      rw [Matrix.sub_mul, Matrix.mul_assoc _ (star U), Unitary.star_mul_self_of_mem hu,
        Matrix.mul_one]
      unfold Z
      rw [Matrix.sub_mul, Matrix.mul_sub, hm.eq]
      abel
    have hl := h U hU hu
    rw [← he, hsNorm_mul_unitary hu, hsNorm_sq_sub, hsNorm_mul_unitary (Unitary.star_mem hu),
      hsNorm_unitary_mul hu] at hl
    linarith
  obtain ⟨B, hB, hb⟩ := exists_commuting_of_le_trace_orbit _ hz
  have hzero : (Zᴴ * B).trace = 0 :=
    trace_conjTranspose_sub_regionExpectation_mul A (mem_supportedOperators_of_commute_unitary hb)
  rw [hzero, Complex.zero_re] at hB
  change 2 * hsNorm Z ^ 2 ≤ r
  linarith

end ManyBody
