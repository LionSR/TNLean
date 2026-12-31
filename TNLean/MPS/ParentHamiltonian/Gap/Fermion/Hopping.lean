/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.JordanWigner
import QICLean.Algebra.Kronecker.PiKroneckerRange

/-!
# Spin hopping and Jordan--Wigner strings

Nearest-neighbour hopping agrees with fermionic hopping on an ordered
chain. Hopping between the two endpoints has the extra factor of minus
fermion parity. These identities are independent of the bond strengths.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V]

section Spins

variable [DecidableEq V]

/-- Lowering the occupation at one site without a parity string. -/
def spinLower (i : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  piKronecker (Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i qubitLowering)

private theorem spinLower_adjoint (i : V) :
    (spinLower i)ᴴ = piKronecker
      (Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i qubitLoweringᴴ) := by
  rw [spinLower, conjTranspose_piKronecker]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem spinLower_mulVec (i : V) (x : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    (spinLower i *ᵥ x) σ = if σ i = 0 then x (Function.update σ i 1) else 0 := by
  rw [spinLower, piKronecker_update_one_mulVec_apply, Fin.sum_univ_two]
  generalize σ i = b
  fin_cases b <;> simp [qubitLowering]

theorem spinRaise_mulVec (i : V) (x : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    ((spinLower i)ᴴ *ᵥ x) σ = if σ i = 1 then x (Function.update σ i 0) else 0 := by
  rw [spinLower_adjoint, piKronecker_update_one_mulVec_apply, Fin.sum_univ_two]
  generalize σ i = b
  fin_cases b <;> simp [qubitLowering]

/-- On-site number in the computational basis. -/
theorem spinNumber_mulVec (i : V) (x : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    (((spinLower i)ᴴ * spinLower i) *ᵥ x) σ = (σ i).val * x σ := by
  rw [← mulVec_mulVec, spinRaise_mulVec, spinLower_mulVec, Function.update_self,
    Function.update_idem]
  rcases show σ i = 0 ∨ σ i = 1 by omega with h | h
  · simp [h]
  · rw [← h, Function.update_eq_self]
    simp [h]

/-- The hop from `b` to `a` contributes exactly on occupations `10`. -/
theorem spinHop_mulVec {a b : V} (hab : a ≠ b) (x : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    (((spinLower a)ᴴ * spinLower b) *ᵥ x) σ =
      if σ a = 1 ∧ σ b = 0 then x (σ ∘ Equiv.swap a b) else 0 := by
  rw [← mulVec_mulVec, spinRaise_mulVec, spinLower_mulVec, Function.update_of_ne hab.symm,
    Equiv.swap_comm, Equiv.comp_swap_eq_update]
  split_ifs <;> simp_all

end Spins

variable [LinearOrder V]

private theorem raise_mul_sign : qubitLoweringᴴ * fermionSign = qubitLoweringᴴ := by
  rw [conjTranspose_qubitLowering]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fermionSign]

private theorem sign_mul_lower : fermionSign * qubitLowering = qubitLowering := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fermionSign, qubitLowering]

/-- The Jordan--Wigner strings cancel in a number operator. -/
theorem number_eq_spinNumber (i : V) :
    (annihilation i)ᴴ * annihilation i = (spinLower i)ᴴ * spinLower i := by
  rw [conjTranspose_annihilation, annihilation, spinLower_adjoint, spinLower,
    piKronecker_mul, piKronecker_mul]
  congr 1
  funext j
  rcases lt_trichotomy j i with h | rfl | h
  · simp [jordanWignerFactor, h, h.ne, conjTranspose_fermionSign, fermionSign_mul_self]
  · simp [jordanWignerFactor]
  · simp [jordanWignerFactor, not_lt_of_gt h, h.ne']

/-- A hop between consecutive sites has no parity string. -/
theorem hopping_eq_spinHop {a b : V} (h : a ⋖ b) :
    (annihilation a)ᴴ * annihilation b = (spinLower a)ᴴ * spinLower b := by
  rw [conjTranspose_annihilation, annihilation, spinLower_adjoint, spinLower,
    piKronecker_mul, piKronecker_mul]
  congr 1
  funext j
  rcases lt_trichotomy j a with hja | rfl | hja
  · have hjb := hja.trans h.lt
    simp [jordanWignerFactor, hja, hja.ne, hjb, hjb.ne, conjTranspose_fermionSign,
      fermionSign_mul_self]
  · simp [jordanWignerFactor, h.lt, h.ne, raise_mul_sign]
  · rcases lt_or_eq_of_le (le_of_not_gt (h.2 hja)) with hj | rfl
    · simp [jordanWignerFactor, not_lt_of_gt hja, hja.ne', not_lt_of_gt hj, hj.ne']
    · simp [jordanWignerFactor, not_lt_of_gt hja, hja.ne']

/-- A fermionic bilinear preserves parity. -/
theorem hopping_commute_parity (a b : V) :
    Commute ((annihilation a)ᴴ * annihilation b) fermionParity := by
  change _ * fermionParity = fermionParity * _
  rw [← Matrix.mul_assoc, fermionParity_mul_creation, neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, fermionParity_mul_annihilation, Matrix.mul_neg, neg_neg]

/-- The boundary hop has the opposite sign on even occupations and the
same sign on odd occupations. -/
theorem hopping_mul_parity_eq_neg_spinHop {a b : V} (hab : a < b)
    (ha : ∀ j, a ≤ j) (hb : ∀ j, j ≤ b) :
    (annihilation a)ᴴ * annihilation b * fermionParity = -((spinLower a)ᴴ * spinLower b) := by
  let c : V → ℂ := fun k ↦ if k = b then -1 else 1
  have hc : ∏ k, c k = -1 := by simp [c]
  rw [conjTranspose_annihilation, annihilation, spinLower_adjoint, spinLower, fermionParity,
    piKronecker_mul, piKronecker_mul, piKronecker_mul, ← neg_one_smul ℂ, ← hc,
    ← piKronecker_pi_smul]
  congr 1
  funext k
  rcases (ha k).eq_or_lt with rfl | hak
  · simp [c, jordanWignerFactor, hab, hab.ne, raise_mul_sign]
  rcases (hb k).eq_or_lt with rfl | hkb
  · simp [c, jordanWignerFactor, not_lt_of_gt hak, hak.ne',
      ← neg_eq_iff_eq_neg.mpr fermionSign_mul_qubitLowering, sign_mul_lower]
  · simp [c, jordanWignerFactor, not_lt_of_gt hak, hak.ne', hkb, hkb.ne,
      fermionSign_mul_self]

end ManyBody.Fermion
