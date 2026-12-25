/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import TNLean.Algebra.InstanceShortcuts

/-!
# Zero-parameter species of the multi-species PVBS model

A species with vanishing parameter never hops. A bond whose right label has zero parameter keeps the
amplitude, so configurations with such a bond have energy at least one. On the remaining
configurations the Hamiltonian acts as that of the nonzero-parameter species.

## Main declarations

* `MPSTensor.pvbsLocalStep_of_right_zero`, `MPSTensor.pvbsLocalStep_of_left_zero`: the local bond
  projector when one of the two labels has zero parameter.
* `MPSTensor.pvbsNonzeroLift`: the inclusion of the labels of the nonzero-parameter species, with
  `MPSTensor.pvbsLocalStep_pvbsNonzeroLift` comparing the two bond projectors.
* `MPSTensor.sum_card_mul_norm_sq_le_re_inner`, `MPSTensor.norm_sq_le_re_inner_of_support`: lower
  bounds on the energy of a sum of projections that keep given amplitudes.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509-544 (2014), arXiv:1212.3718, Theorem 3.1.
-/

@[expose] public section

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder PVBS
open Matrix (toEuclideanLin)
open Finset (univ)

variable {n : ℕ}

/-- When the left-site label has zero extended parameter (`extP q a = 0`) and the right-site label
is nonzero (`extP q b ≠ 0`), the local PVBS bond projector vanishes identically. -/
theorem pvbsLocalStep_of_left_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {a b : Fin (n + 1)} (ha : extP q a = 0) (hb : extP q b ≠ 0) (x y : ℂ) :
    pvbsLocalStep q η a b x y = 0 := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hd : ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.mpr hb; positivity
  rw [pvbsLocalStep, ite_eq_right hab, ite_eq_right hd]; simp [ha]

/-- The inclusion of the labels of the nonzero-parameter species into all labels, with the vacuum
label `0` fixed. -/
def pvbsNonzeroLift {q : Fin n → ℂ} {m : ℕ} (e : Fin m ≃ {i : Fin n // q i ≠ 0}) :
    Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 fun j => (e j).val.succ

section NonzeroLift

variable {q : Fin n → ℂ} {m : ℕ} (e : Fin m ≃ {i : Fin n // q i ≠ 0})

/-- Distinct nonzero-parameter labels have distinct lifts. -/
theorem pvbsNonzeroLift_injective : Function.Injective (pvbsNonzeroLift e) := by
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
  · rfl
  · exact absurd hab (Fin.succ_ne_zero _).symm
  · exact absurd hab (Fin.succ_ne_zero _)
  · exact congrArg Fin.succ (e.injective (Subtype.ext (Fin.succ_injective n hab)))

/-- The extended parameter of a lifted label is that of the nonzero-parameter species. -/
theorem extParam_pvbsNonzeroLift (a : Fin (m + 1)) :
    extP q (pvbsNonzeroLift e a) = extP (fun j => q (e j).val) a :=
  Fin.cases (by simp [pvbsNonzeroLift, pvbsMultiExtParam])
    (fun j => by simp [pvbsNonzeroLift, pvbsMultiExtParam]) a

/-- The local bond projector on lifted labels is that of the nonzero-parameter species. -/
theorem pvbsLocalStep_pvbsNonzeroLift (η : Fin n → Fin n → ℂ) (a b : Fin (m + 1)) (x y : ℂ) :
    pvbsLocalStep q η (pvbsNonzeroLift e a) (pvbsNonzeroLift e b) x y =
      pvbsLocalStep (fun j => q (e j).val) (fun j k => η (e j).val (e k).val) a b x y := by
  have h0 : (pvbsNonzeroLift e a = 0) ↔ (a = 0) :=
    Fin.cases (by simp [pvbsNonzeroLift]) (fun j => by simp [pvbsNonzeroLift]) a
  have hE (a b : Fin (m + 1)) : extE η (pvbsNonzeroLift e a) (pvbsNonzeroLift e b) =
      extE (fun j k => η (e j).val (e k).val) a b :=
    Fin.cases (by simp [pvbsNonzeroLift, pvbsMultiExtPhase]) (fun i =>
      Fin.cases (by simp [pvbsNonzeroLift, pvbsMultiExtPhase])
        (fun j => by simp [pvbsNonzeroLift, pvbsMultiExtPhase]) b) a
  simp only [pvbsLocalStep, (pvbsNonzeroLift_injective e).eq_iff, extParam_pvbsNonzeroLift, hE, h0]

/-- Every label with nonzero extended parameter is a lift. -/
theorem exists_pvbsNonzeroLift_eq (c : Fin (n + 1)) (hc : extP q c ≠ 0) :
    ∃ a : Fin (m + 1), pvbsNonzeroLift e a = c := by
  revert hc
  exact Fin.cases (fun _ => ⟨0, rfl⟩) (fun i hc =>
    ⟨(e.symm ⟨i, by simpa [pvbsMultiExtParam] using hc⟩).succ, by simp [pvbsNonzeroLift]⟩) c

end NonzeroLift

/-! ### Energy of a sum of projections -/

/-- Let `h k` be orthogonal projections. If `h k` keeps the amplitude of `v` at every configuration
in `S k`, then the energy of `v` is at least the sum over configurations `σ` of `‖v σ‖²` times the
number of `k` with `σ ∈ S k`. -/
theorem sum_card_mul_norm_sq_le_re_inner {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq C]
    {h : ι → Matrix C C ℂ} (hh : ∀ k, IsStarProjection (h k)) (S : ι → C → Prop)
    [∀ k σ, Decidable (S k σ)] (v : EuclideanSpace ℂ C)
    (hS : ∀ k σ, S k σ → toEuclideanLin (h k) v σ = v σ) :
    ∑ σ, ((univ.filter fun k => S k σ).card : ℝ) * ‖v σ‖ ^ 2 ≤
      (⟪v, toEuclideanLin (∑ k, h k) v⟫_ℂ).re := by
  have hterm (k : ι) : (∑ σ, if S k σ then ‖v σ‖ ^ 2 else 0) ≤
      (⟪v, toEuclideanLin (h k) v⟫_ℂ).re := by
    have h1 : ⟪v, toEuclideanLin (h k) v⟫_ℂ =
        ⟪toEuclideanLin (h k) v, toEuclideanLin (h k) v⟫_ℂ := by
      rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr (hh k).isSelfAdjoint) v,
        ← LinearMap.comp_apply, ← Matrix.toEuclideanLin_mul, (hh k).isIdempotentElem.eq]
    rw [h1, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs with hσ
    · rw [hS k σ hσ]
    · positivity
  rw [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ => hterm k)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- If moreover every configuration with `v σ ≠ 0` lies in some `S k`, the energy of `v` is at least
`‖v‖²`. -/
theorem norm_sq_le_re_inner_of_support {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq C]
    {h : ι → Matrix C C ℂ} (hh : ∀ k, IsStarProjection (h k)) (S : ι → C → Prop)
    (v : EuclideanSpace ℂ C) (hS : ∀ k σ, S k σ → toEuclideanLin (h k) v σ = v σ)
    (hv : ∀ σ, (∀ k, ¬S k σ) → v σ = 0) :
    ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin (∑ k, h k) v⟫_ℂ).re := by
  classical
  refine le_trans ?_ (sum_card_mul_norm_sq_le_re_inner hh S v hS)
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hσ : ∀ k, ¬S k σ
  · simp [hv σ hσ]
  · push Not at hσ
    obtain ⟨k, hk⟩ := hσ
    exact le_mul_of_one_le_left (sq_nonneg _) (by
      exact_mod_cast Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)

/-- An eigenvalue of a positive semidefinite matrix is at least one if its eigenvector has energy at
least its squared norm. -/
theorem one_le_of_norm_sq_le_re_inner {C : Type*} [Fintype C] [DecidableEq C] {H : Matrix C C ℂ}
    (hH : H.PosSemidef) {v : EuclideanSpace ℂ C} (hv : v ≠ 0) {μ : ℂ}
    (hμ : toEuclideanLin H v = μ • v) (h : ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re) :
    1 ≤ μ := by
  have hpos : (0 : ℝ) < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv; positivity
  have h0 := (Matrix.isPositive_toEuclideanLin_iff.mpr hH).inner_nonneg_right v
  rw [hμ, inner_smul_right, inner_self_eq_norm_sq_to_K] at h h0
  norm_cast at h h0
  rw [Complex.le_def] at h0 ⊢
  simp only [Complex.coe_algebraMap, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
    Complex.zero_im, Complex.one_re, Complex.one_im] at h h0 ⊢
  exact ⟨by nlinarith, by nlinarith [mul_eq_zero.mp h0.2.symm |>.resolve_right hpos.ne']⟩

end MPSTensor
