/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ProperIntervalMarkov
import QICLean.Channel.KrausMap.KrausCPTP

/-!
# Classical copies with distinct weights

Give physical letter `i` exactly `i.val + 1` virtual copies. The trace
closure has weight `i.val + 1` on the corresponding constant word at every
positive length. Partial trace and copying an orthonormal basis are the two
channels for arbitrary virtual insertions.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, classical copy sectors.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor.WeightedCopy

variable {d N : ℕ}

/-- The virtual dimension is the total number of copies. -/
abbrev dim (d : ℕ) := Fintype.card (Σ i : Fin d, Fin (i.val + 1))

/-- Physical label of one virtual basis element. -/
noncomputable def letter (k : Fin (dim d)) : Fin d :=
  ((Fintype.equivFin (Σ i : Fin d, Fin (i.val + 1))).symm k).1

/-- A diagonal tensor recording the letter of the virtual register. -/
noncomputable def tensor (d : ℕ) : MPOTensor d (dim d) :=
  fun p ↦ Matrix.diagonal fun k ↦ if p.1 = letter k ∧ p.2 = letter k then 1 else 0

private theorem mul_tensor (i j k l : Fin d) :
    tensor d (i, j) * tensor d (k, l) =
      if i = k ∧ j = l then tensor d (i, j) else 0 := by
  simp only [tensor, Matrix.diagonal_mul_diagonal]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    congr 1
    funext a
    split <;> simp
  · rw [← Matrix.diagonal_zero]
    congr 1
    funext a
    split_ifs <;> simp
    grind

private noncomputable def copyIsometry (d : ℕ) : Matrix (Fin d × Fin d) (Fin d) ℂ :=
  Matrix.of fun p i ↦ if p = (i, i) then 1 else 0

private theorem copy_isometry (d : ℕ) : (copyIsometry d)ᴴ * copyIsometry d = 1 := by
  ext i j
  simp [copyIsometry, Matrix.mul_apply, Matrix.one_apply, eq_comm]

private theorem copy_apply (X : Matrix (Fin d) (Fin d) ℂ) (i j k l : Fin d) :
    singleKrausMap (copyIsometry d) X (i,k) (j,l) =
      if i = k ∧ j = l then X i j else 0 := by
  simp only [copyIsometry, singleKrausMap_apply, Matrix.mul_apply, of_apply, Prod.mk.injEq,
    ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    conjTranspose_apply, RCLike.star_def, apply_ite (starRingEnd ℂ), map_one, map_zero,
    mul_ite, mul_one, mul_zero]
  split_ifs <;> first | rfl | grind

/-- The two channels work even when the input insertion is not positive. -/
theorem isRFPViaTS (d : ℕ) : IsRFPViaTS (tensor d) := by
  refine ⟨Matrix.partialTraceRightLM, singleKrausMap (copyIsometry d),
    Matrix.partialTraceRightLM_isChannel, singleKrausMap_isChannel _ (copy_isometry d), ?_, ?_⟩
  · intro X
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.partialTraceRightLM, Matrix.partialTraceRight_apply, mul_tensor,
        ite_mul, apply_ite Matrix.trace]
    · have hzero : tensor d (i, j) = 0 := by
        ext a b
        simp only [tensor, Matrix.diagonal_apply, Matrix.zero_apply]
        split_ifs <;> grind
      simp [Matrix.partialTraceRightLM, Matrix.partialTraceRight_apply, hzero]
  · intro X
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [copy_apply, physClose2_apply, physClose1_apply, mul_tensor]
    split <;> simp

private theorem transfer (d : ℕ) : physTraceTransfer (tensor d) = 1 := by
  ext k l
  simp [physTraceTransfer, tensor, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- Each periodic contraction has trace equal to the virtual dimension. -/
theorem trace_mpo (d N : ℕ) : (mpo (tensor d) N).trace = dim d := by
  rw [trace_mpo_eq_trace_physTraceTransfer_pow, transfer, one_pow, Matrix.trace_one,
    Fintype.card_fin]

private theorem word (x y : Fin N → Fin d) :
    evalWord (tensor d) (List.ofFn x) (List.ofFn y) =
      Matrix.diagonal fun k ↦ if (∀ i, x i = letter k ∧ y i = letter k) then 1 else 0 := by
  induction N with
  | zero => simp [Matrix.diagonal_one]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, evalWord_cons, ih, tensor, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    simp only [Fin.forall_fin_succ]
    split_ifs <;> simp_all

private theorem entry (x y : Fin N → Fin d) :
    mpo (tensor d) N x y =
      ∑ i : Fin d, if x = (fun _ ↦ i) ∧ y = (fun _ ↦ i) then (i.val + 1 : ℂ) else 0 := by
  rw [mpo_apply, mpoMatrixEntry, word, Matrix.trace_diagonal,
    ← (Fintype.equivFin (Σ i : Fin d, Fin (i.val + 1))).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp [letter, forall_and, funext_iff]

/-- Raw weight of a word in the diagonal density operator. -/
noncomputable def weight (x : Fin N → Fin d) : ℝ :=
  ∑ i : Fin d, if x = (fun _ ↦ i) then (i.val + 1 : ℝ) else 0

/-- The state vanishes off the constant-word subspace. -/
theorem mpo_eq_diagonal (d N : ℕ) :
    mpo (tensor d) N = diagonal (fun x ↦ (weight x : ℂ)) := by
  ext x y
  rw [entry, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp [weight, apply_ite Complex.ofReal]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
    exact fun e ↦ h (e.1.trans e.2.symm)

/-- All positive-length periodic operators are positive semidefinite. -/
theorem isMPDO (d : ℕ) : IsMPDO (tensor d) := by
  intro N _
  rw [mpo_eq_diagonal]
  apply PosSemidef.diagonal
  intro x
  have hw : 0 ≤ weight x := Finset.sum_nonneg fun i _ ↦ by split <;> positivity
  change 0 ≤ (weight x : ℂ)
  exact_mod_cast hw

theorem dim_pos (hd : 0 < d) : 0 < dim d :=
  Fintype.card_pos_iff.mpr ⟨⟨⟨0, hd⟩, ⟨0, Nat.succ_pos _⟩⟩⟩

/-- This tensor meets the nonzero trace hypothesis of the decomposition. -/
theorem trace_ne_zero (hd : 0 < d) (N : ℕ) : (mpo (tensor d) N).trace ≠ 0 := by
  rw [trace_mpo]
  exact_mod_cast (dim_pos hd).ne'

/-- The normalized weight of the constant word with letter i. -/
noncomputable def probability (i : Fin d) : ℝ := (dim d : ℝ)⁻¹ * (i.val + 1 : ℝ)

theorem probability_pos (i : Fin d) : 0 < probability i := by
  have h := dim_pos (Nat.zero_lt_of_lt i.isLt)
  unfold probability
  positivity

theorem probability_injective (d : ℕ) : Function.Injective (probability (d := d)) := by
  intro i j h
  have hd : (dim d : ℝ) ≠ 0 := by exact_mod_cast (dim_pos (Nat.zero_lt_of_lt i.isLt)).ne'
  exact Fin.ext (by exact_mod_cast add_right_cancel (mul_left_cancel₀ (inv_ne_zero hd) h))

/-- The positive eigenvalue of any constant word has multiplicity one. -/
theorem weight_eq_iff (hN : 0 < N) (i : Fin d) (x : Fin N → Fin d) :
    (dim d : ℝ)⁻¹ * weight x = probability i ↔ x = (fun _ ↦ i) := by
  by_cases hx : ∃ j, x = fun _ ↦ j
  · obtain ⟨j, rfl⟩ := hx
    have hc (a b : Fin d) :
        (fun _ : Fin N ↦ a) = (fun _ ↦ b) ↔ a = b :=
      ⟨fun h ↦ congrFun h ⟨0, hN⟩, fun h ↦ by rw [h]⟩
    rw [hc, ← (probability_injective d).eq_iff]
    simp [weight, hc, probability]
  · have hw : weight x = 0 := Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun e ↦ hx ⟨j, e⟩
    simp [hw, (probability_pos i).ne, show x ≠ (fun _ ↦ i) from fun e ↦ hx ⟨i, e⟩]

/-- Divide the diagonal weights by the fixed total multiplicity. -/
theorem normalized_eq_diagonal (d N : ℕ) :
    normalizedMPO (tensor d) N =
      diagonal (fun x ↦ (((dim d : ℝ)⁻¹ * weight x : ℝ) : ℂ)) := by
  rw [normalizedMPO, trace_mpo, mpo_eq_diagonal]
  ext x y
  simp [Matrix.diagonal_apply, mul_ite]

end MPOTensor.WeightedCopy
