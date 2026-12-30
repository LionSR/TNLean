/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Windows
public import TNLean.Algebra.IntervalCosine
public import TNLean.Algebra.RealQuadraticForm

/-!
# Sine test vector on unordered pairs

The first antiperiodic sine becomes symmetric in the two sites
when evaluated on their directed distance modulo the ring. We
normalize it by a direct sum over ordered pairs.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion Real
open scoped ComplexOrder MatrixOrder

namespace ManyBody.Fermion

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Pass from spin configurations to labelled pairs by summing the two
orientations in each nonempty fibre. -/
theorem sum_pairAmplitude_mul (F : V → V → ℝ) (h : ∀ i, F i i = 0)
    (g : (V → Fin 2) → ℝ) :
    2 * (∑ σ, pairAmplitude F σ * g σ) = ∑ i, ∑ j, F i j * g (pairConfig i j) := by
  let G (i j : V) (σ : V → Fin 2) := if pairConfig i j = σ then F i j else 0
  have he (σ : V → Fin 2) : 2 * pairAmplitude F σ = ∑ i, ∑ j, G i j σ := by
    by_cases hs : (occupied σ).card = 2
    · rw [pairAmplitude, ite_eq_left hs, mul_div_cancel₀ _ two_ne_zero]
      have hz (i j : V) (hi : i ∉ occupied σ ∨ j ∉ occupied σ) : G i j σ = 0 := by
        have hn : pairConfig i j ≠ σ := by
          rintro rfl
          simp [occupied_pairConfig] at hi
        simp [G, hn]
      rw [← sum_subset (subset_univ (occupied σ)) (f := fun i ↦ ∑ j, G i j σ)
        (fun i _ hi ↦ sum_eq_zero fun j _ ↦ hz _ _ (.inl hi))]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← sum_subset (subset_univ (occupied σ)) (f := fun j ↦ G i j σ)
        (fun j _ hj ↦ hz _ _ (.inr hj))]
      refine sum_congr rfl fun j hj ↦ ?_
      by_cases hij : i = j
      · subst j
        simp [G, h]
      have hp : pairConfig i j = σ := by
        apply occupiedEquiv.injective
        change occupied (pairConfig i j) = occupied σ
        rw [occupied_pairConfig]
        exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
          (by rw [card_pair hij, hs])
      simp [G, hp, hij]
    rw [pairAmplitude_eq_zero _ hs, mul_zero]
    symm
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst j; simp [G, h]
    have hn : pairConfig i j ≠ σ := by
      rintro rfl
      exact hs (by rw [occupied_pairConfig, card_pair hij])
    simp [G, hn]
  simp_rw [mul_sum, ← mul_assoc, he, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp [G]

/-- Symmetric two-site amplitudes vanishing at a collision are recovered
on every labelled pair. -/
theorem pairAmplitude_pairConfig_of_self {F : V → V → ℝ} (hf : ∀ i j, F i j = F j i)
    (hz : ∀ i, F i i = 0) (x y : V) : pairAmplitude F (pairConfig x y) = F x y := by
  rw [pairAmplitude_pairConfig hf]
  split
  · next he => rw [he, hz]
  rfl

end ManyBody.Fermion

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

/-- Sine of the directed separation in half-turn units. -/
def pairSine (x y : Fin N) : ℝ := sin (π / N * (x - y).val)

@[simp] theorem pairSine_self (x : Fin N) : pairSine x x = 0 := by simp [pairSine]

theorem pairSine_comm (x y : Fin N) : pairSine x y = pairSine y x := by
  by_cases h : x = y
  · exact h ▸ rfl
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [pairSine, pairSine, ← neg_sub x y, Fin.val_neg, ite_eq_right (sub_ne_zero.mpr h),
    Nat.cast_sub (x - y).isLt.le, mul_sub, div_mul_cancel₀ _ hn.ne', sin_pi_sub]

theorem sum_pairSine_sq (hN : 2 ≤ N) (x : Fin N) :
    ∑ y, pairSine x y ^ 2 = (N : ℝ) / 2 := by
  simp_rw [pairSine_comm x, pairSine]
  refine (Equiv.sum_comp (Equiv.subRight x) (fun z ↦ sin (π / N * z.val) ^ 2)).trans ?_
  simpa [mul_neg] using sum_sin_sq hN 0

/-- The two-particle trial vector in spin coordinates. -/
def sineTrial (N : ℕ) [NeZero N] : (Fin N → Fin 2) → ℝ := pairAmplitude pairSine

theorem sineTrial_pairConfig (x y : Fin N) :
    sineTrial N (pairConfig x y) = pairSine x y := by
  exact pairAmplitude_pairConfig_of_self pairSine_comm pairSine_self x y

theorem sum_sineTrial_mul (g : (Fin N → Fin 2) → ℝ) :
    2 * (∑ σ, sineTrial N σ * g σ) = ∑ x, ∑ y, pairSine x y * g (pairConfig x y) :=
  sum_pairAmplitude_mul _ pairSine_self g

theorem sum_sineTrial_sq (hN : 2 ≤ N) :
    ∑ σ, sineTrial N σ ^ 2 = (N : ℝ) ^ 2 / 4 := by
  have he := sum_sineTrial_mul (sineTrial N)
  simp only [sineTrial_pairConfig, ← sq, sum_pairSine_sq hN, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at he
  linarith

omit [NeZero N] in
theorem realForm_stateProjection_pairAmplitude (F : Fin N → Fin N → ℝ) :
    (stateProjection (Fin N) 1).realForm (pairAmplitude F) = 0 := by
  rw [realForm_eq_sum]
  refine sum_eq_zero fun σ _ ↦ sum_eq_zero fun τ _ ↦ ?_
  by_cases hs : weight σ = 1
  · have hk : (occupied σ).card ≠ 2 := by change weight σ ≠ 2; omega
    rw [pairAmplitude_eq_zero _ hk, zero_mul, zero_mul]
  simp [stateProjection_apply, hs]

theorem realForm_stateProjection_sineTrial :
    (stateProjection (Fin N) 1).realForm (sineTrial N) = 0 :=
  realForm_stateProjection_pairAmplitude _

end MPSTensor.WState
