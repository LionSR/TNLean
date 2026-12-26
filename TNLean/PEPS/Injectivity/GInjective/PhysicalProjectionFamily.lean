/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
import QICLean.Algebra.Hermitian.BinaryProjectionFamily

/-!
# Physical measurements induced by virtual projections

Let `T` be a matrix from a virtual to a physical space whose Gram matrix is a positive multiple
of a projection `P` with `T P = T`. A complete family of orthogonal virtual projections commuting
with `P` is carried by `T` to orthogonal physical projections; the complement of their sum
completes the measurement (`TNLean.PEPS.exists_physicalProjectionFamily`). For the projections
onto the level sets of a label of the virtual basis states, commuting with `P` means that `P` has
no matrix element between states of different labels
(`TNLean.PEPS.exists_physicalLabelMeasurement`).

Source: the local physical isometry argument in arXiv:1001.3807, proof of Theorem 6.15, lines
2217–2267, and charge detection, lines 2464–2486; auxiliary finite-dimensional form.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TNLean.PEPS

/-- A complete commuting virtual projection family induces a complete physical
measurement through a supported scaled isometry. The extra outcome is the
orthogonal complement of the physical image. Source: the local physical
isometry argument in SCP10, lines 2464–2486; auxiliary finite-dimensional form. -/
theorem exists_physicalProjectionFamily {H K L : Type*}
    [Fintype H] [Fintype K] [Fintype L]
    [DecidableEq H] [DecidableEq K] [DecidableEq L]
    (T : Matrix H K ℂ) (P : Matrix K K ℂ) (D : L → Matrix K K ℂ)
    (c : ℝ) (hc : 0 < c)
    (hGram : T.conjTranspose * T = (c : ℂ) • P) (hTP : T * P = T)
    (hDh : ∀ l, (D l).IsHermitian)
    (hDD : ∀ l m, D l * D m = if l = m then D l else 0)
    (hDP : ∀ l, Commute (D l) P) (hDsum : ∑ l, D l = 1) :
    ∃ Q : Option L → Matrix H H ℂ,
      (∀ l, (Q l).IsHermitian ∧ (Q l).PosSemidef) ∧
      (∀ l m, Q l * Q m = if l = m then Q l else 0) ∧
      (∑ l, Q l = 1) ∧ (Q none*T = 0) ∧
      ∀ l, Q (some l)*T = T*D l := by
  classical
  let F : L → Matrix H H ℂ := fun l => (c : ℂ)⁻¹ • (T*D l*T.conjTranspose)
  have hF (l : L) : (F l).IsHermitian ∧ (F l).PosSemidef ∧
      F l*F l = F l ∧ F l*T = T*D l :=
    Matrix.scaledProjectionTransport_properties T P (D l) c hc hGram hTP (hDP l).eq
      (hDh l) (by simpa using hDD l l)
  have hFF (l m : L) : F l*F m = if l=m then F l else 0 := by
    change F l*((c : ℂ)⁻¹ • (T*D m*T.conjTranspose)) = _
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hF l).2.2.2,
      Matrix.mul_assoc T (D l) (D m), hDD]
    split_ifs <;> simp [F]
  let S : Matrix H H ℂ := ∑ l, F l
  have hSh : S.IsHermitian := by
    change (∑ l, F l).conjTranspose = ∑ l, F l
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun l _ => (hF l).1.eq
  have hFS (l : L) : F l*S = F l := by
    simp only [S, Matrix.mul_sum, hFF]
    simp
  have hSF (l : L) : S*F l = F l := by
    simp only [S, Matrix.sum_mul, hFF]
    simp
  have hSI : S*S = S := by
    simp only [S, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun l _ => hFS l
  have hST : S*T = T := by
    simp only [S, Matrix.sum_mul]
    simp_rw [(hF _).2.2.2]
    rw [← Matrix.mul_sum, hDsum, Matrix.mul_one]
  let C : Matrix H H ℂ := 1-S
  have hCh : C.IsHermitian := Matrix.isHermitian_one.sub hSh
  have hCI : C*C=C := by
    simp only [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      hSI, sub_self, sub_zero]
  have hCp : C.PosSemidef := by
    simpa only [hCh.eq, hCI] using Matrix.posSemidef_self_mul_conjTranspose C
  let Q : Option L → Matrix H H ℂ := fun l => l.elim C F
  refine ⟨Q, ?_, ?_, ?_, ?_, fun l => (hF l).2.2.2⟩
  · rintro (_ | l)
    · exact ⟨hCh, hCp⟩
    · exact ⟨(hF l).1, (hF l).2.1⟩
  · rintro (_ | l) (_ | m)
    · exact hCI
    · simp [Q, C, Matrix.sub_mul, hSF]
    · simp [Q, C, Matrix.mul_sub, hFS]
    · simpa [Q] using hFF l m
  · simp [Q, C, S]
  · simp [Q, C, Matrix.sub_mul, hST]

/-- The measurement of a label `f` of the virtual basis states, carried to the physical space by a
scaled isometry on the support of `P`: if `P` has no matrix element between states of different
labels, there is a complete physical measurement with one outcome for each label and one for the
complement of the physical image. Source: the measurement of `a b⁻¹ = x g x⁻¹` in
arXiv:1001.3807, proof of Theorem 6.15, lines 2217–2267; auxiliary finite-dimensional form. -/
theorem exists_physicalLabelMeasurement {H K L : Type*}
    [Fintype H] [Fintype K] [Fintype L]
    [DecidableEq H] [DecidableEq K] [DecidableEq L]
    (T : Matrix H K ℂ) (P : Matrix K K ℂ) (f : K → L)
    (c : ℝ) (hc : 0 < c)
    (hGram : T.conjTranspose * T = (c : ℂ) • P) (hTP : T * P = T)
    (hPf : ∀ k k', f k ≠ f k' → P k k' = 0) :
    ∃ Q : Option L → Matrix H H ℂ,
      (∀ l, (Q l).IsHermitian ∧ (Q l).PosSemidef) ∧
      (∀ l m, Q l * Q m = if l = m then Q l else 0) ∧
      (∑ l, Q l = 1) ∧ (Q none * T = 0) ∧
      ∀ l, Q (some l) * T = T * Matrix.diagonal fun k => if f k = l then (1 : ℂ) else 0 := by
  refine exists_physicalProjectionFamily T P _ c hc hGram hTP
    (fun l => Matrix.isHermitian_diagonal_iff.mpr fun k => ?_) (fun l m => ?_) (fun l => ?_) ?_
  · split_ifs <;> simp
  · ext k k'
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  · ext k k'
    by_cases h : f k = f k'
    · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h, mul_comm]
    · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hPf k k' h]
  · ext k k'
    simp [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- A left multiplication that fixes a nonzero matrix and annihilates another one separates their
normalized Gram matrices: an outcome that is certain for one physical cut and impossible for the
other distinguishes the reduced densities. Source: arXiv:1001.3807, proof of Theorem 6.15, lines
2217–2267; auxiliary finite-dimensional form. -/
theorem normalized_gram_ne_of_left_action {H K : Type*} [Fintype H] [Fintype K]
    (M N : Matrix H K ℂ) (L : Matrix H H ℂ)
    (hM : M ≠ 0) (hLM : L * M = M) (hLN : L * N = 0) :
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) ≠
      (N * N.conjTranspose).trace⁻¹ • (N * N.conjTranspose) := by
  intro he
  have h := congrArg (fun K => L * K) he
  rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLM, hLN,
    Matrix.zero_mul, smul_zero] at h
  exact hM (Matrix.self_mul_conjTranspose_eq_zero.mp ((smul_eq_zero.mp h).resolve_left
    (inv_ne_zero (mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hM))))

end TNLean.PEPS
