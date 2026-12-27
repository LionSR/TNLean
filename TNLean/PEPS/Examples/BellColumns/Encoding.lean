/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import QICLean.Analysis.Real.ComplexSqrt
public import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Antisymmetric states on a rung

Each rung consists of two qutrits. The hole and the two colours occupy
the three antisymmetric states indexed by strictly increasing pairs.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder

namespace BellColumns

/-- Two qutrits on a horizontal rung. -/
abbrev Spin := Fin 3 × Fin 3

/-- The empty rung. -/
def hole : Spin := (0, 1)

/-- The three labels for the hole and the two colours. -/
abbrev allowed (s : Spin) : Prop := s.1 < s.2

@[simp] theorem allowed_hole : allowed hole := by decide

/-- Increasing labels encode antisymmetric pairs. The reverse labels encode
symmetric pairs, and equal labels are fixed. -/
noncomputable def U : Matrix Spin Spin ℂ := Matrix.of fun s t ↦
  if t.1 = t.2 then (if s = t then 1 else 0)
  else (if s = t then invSqrtTwo else 0) +
    (if s = t.swap then (if allowed t then -invSqrtTwo else invSqrtTwo) else 0)

/-- The hole is the normalized singlet in the first two levels. -/
theorem U_hole (s : Spin) :
    U s hole = (if s = (0, 1) then invSqrtTwo else 0) +
      (if s = (1, 0) then -invSqrtTwo else 0) := by
  simp [U, hole, allowed]

private theorem star_U_mulVec (s : Spin) (v : Spin → ℂ) :
    (star U *ᵥ v) s =
      if s.1 = s.2 then v s else invSqrtTwo * v s +
        (if allowed s then -invSqrtTwo else invSqrtTwo) * v s.swap := by
  by_cases h : s.1 = s.2
  · simp [mulVec, dotProduct, U, h, apply_ite (star : ℂ → ℂ), ite_mul]
  · by_cases ha : allowed s <;>
      simp [mulVec, dotProduct, U, h, ha, apply_ite (star : ℂ → ℂ), ite_mul, add_mul,
        Finset.sum_add_distrib]

/-- The two columns corresponding to either order of distinct indices
are a normalized antisymmetric pair and a normalized symmetric pair. -/
theorem U_mem_unitaryGroup : U ∈ Matrix.unitaryGroup Spin ℂ := by
  rw [mem_unitaryGroup_iff']
  ext s t
  change (star U *ᵥ fun u ↦ U u t) s = _
  rw [star_U_mulVec, Matrix.one_apply]
  by_cases h : s = t
  · subst t
    obtain ⟨i, j⟩ := s
    rcases lt_trichotomy i j with hij | hij | hij
    · norm_num [U, allowed, hij, hij.ne, hij.ne', invSqrtTwo_mul_self]
    · simp [hij, U]
    · norm_num [U, allowed, hij.not_gt, hij.ne, hij.ne', invSqrtTwo_mul_self]
  by_cases hs : s.swap = t
  · subst t
    obtain ⟨i, j⟩ := s
    rcases lt_or_gt_of_ne (show i ≠ j from fun e ↦ h (by simp [e])) with hij | hij <;>
      simp [U, allowed, hij, hij.ne, hij.ne', hij.not_gt]
  have z (x : Spin) (hx : x ≠ t) (hx' : x.swap ≠ t) : U x t = 0 := by
    have e : x ≠ t.swap := fun e ↦ hx' (by rw [e]; rfl)
    simp [U, hx, e]
  simp [z s h hs, z s.swap hs h, h]

/-- Every allowed superposition is antisymmetric on the two physical qutrits. -/
theorem U_mulVec_swap {v : Spin → ℂ} (hv : ∀ s, ¬ allowed s → v s = 0) (i j : Fin 3) :
    (U *ᵥ v) (j, i) = -(U *ᵥ v) (i, j) := by
  simp only [mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : allowed s
  · have h : U (j, i) s = - U (i, j) s := by
      obtain ⟨k, l⟩ := s
      change k < l at hs
      simp [U, allowed, hs, hs.ne, and_comm (a := j = k), and_comm (a := j = l)]
      split_ifs <;> ring
    rw [h, neg_mul]
  · simp [hv s hs]

/-- No nonzero allowed superposition is a product over the two sites. -/
theorem eq_zero_of_product {v : Spin → ℂ} (hv : ∀ s, ¬ allowed s → v s = 0)
    {a b : Fin 3 → ℂ} (hprod : ∀ i j, (U *ᵥ v) (i, j) = a i * b j) : v = 0 := by
  have anti (i j) : a j * b i = -(a i * b j) := by
    simpa only [hprod] using U_mulVec_swap hv i j
  have zero : U *ᵥ v = 0 := by
    funext ⟨i, j⟩
    rw [hprod, Pi.zero_apply]
    rcases mul_eq_zero.mp (CharZero.eq_neg_self_iff.mp (anti i i)) with h | h
    · simp [h]
    · simpa [h] using anti j i
  have h := congrArg (star U *ᵥ ·) zero
  simpa only [mulVec_mulVec, mem_unitaryGroup_iff'.mp U_mem_unitaryGroup, one_mulVec,
    mulVec_zero] using h

/-- Tracing out one qutrit of the encoded hole leaves two equal nonzero eigenvalues. -/
theorem entropy_hole :
    let v : Spin → ℂ := fun s ↦ U s hole
    vonNeumannEntropy (partialTraceRight (vecMulVec v (star v)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian = Real.log 2 := by
  intro v
  let d : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 2⁻¹
  have h : partialTraceRight (vecMulVec v (star v)) = diagonal (fun i ↦ (d i : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [partialTraceRight_apply, vecMulVec_apply, v, U_hole, d, Fin.sum_univ_succ,
        diagonal_apply, invSqrtTwo_mul_self]
  have hd : (diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
    rw [← h]
    exact (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian
  rw [vonNeumannEntropy_congr h _ hd, vonNeumannEntropy_diagonal]
  norm_num [Fin.sum_univ_succ, d, Real.negMulLog, Real.log_div]
  ring

end BellColumns
