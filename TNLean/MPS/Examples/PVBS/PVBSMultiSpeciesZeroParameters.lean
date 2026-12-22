/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies

/-!
# Zero-parameter species of the multi-species PVBS model

A species with vanishing parameter never hops, so the open-chain Hamiltonian of the `n`-species
model with arbitrary parameters reduces to that of its nonzero-parameter species.

## Main declarations

* `MPSTensor.pvbsLocalStep_of_right_zero`, `MPSTensor.pvbsLocalStep_of_left_zero`: the local bond
  projector when one of the two labels has zero parameter.
* `MPSTensor.pvbsNonzeroLift`: the inclusion of the labels of the nonzero-parameter species, with
  `MPSTensor.pvbsLocalStep_pvbsNonzeroLift` comparing the two bond projectors.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509-544 (2014), arXiv:1212.3718, Theorem 3.1.
-/

noncomputable section

namespace MPSTensor

local notation "extP" => pvbsMultiExtParam
local notation "extE" => pvbsMultiExtPhase

variable {n : ℕ}

/-- When the right-site label has zero extended parameter (`extP q b = 0`), the local PVBS bond
projector acts as the identity (`pvbsLocalStep q η a b x y = x`), with zero hopping amplitude. -/
theorem pvbsLocalStep_of_right_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {a b : Fin (n + 1)} (hb : extP q b = 0) (x y : ℂ) :
    pvbsLocalStep q η a b x y = x := by
  have hb0 : b ≠ 0 := fun h => by simp [h, pvbsMultiExtParam] at hb
  unfold pvbsLocalStep
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_right (hab ▸ hb0)]
  · rw [ite_eq_right hab]
    by_cases hd : ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 = 0
    · exact ite_eq_left hd
    · rw [ite_eq_right hd]; simp only [hb, norm_zero, sq, mul_zero, add_zero, zero_mul, sub_zero]
      have hne : ((‖extP q a‖ * ‖extP q a‖ : ℝ) : ℂ) ≠ 0 := by
        simp only [hb, norm_zero, sq, mul_zero, add_zero] at hd; exact_mod_cast hd
      rw [mul_div_cancel_left₀ x hne]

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

end MPSTensor
