/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.LocalizedSupport
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Intertwiner
public import TNLean.MPS.FundamentalTheorem.Compression.StationarySplitting
public import TNLean.MPS.FundamentalTheorem.Compression.Splitting
public import TNLean.MPS.FundamentalTheorem.Compression.FusionTensors
public import TNLean.MPS.Operator.PairAlphabet
public import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
import TNLean.Algebra.TracePowers

/-!
# Removing the singular ends of a stationary tensor

Let `X,Y` be right and left stationary positive forms for a tensor `A`. Compression
between their supports gives a tensor with faithful stationary forms. If long words of
`A` vanish on the kernel of `Y` and take values in the range of `X`, this compression
preserves all positive word traces and splits between any two long words.

## References

Inamura, arXiv:2602.12053v3, §V.A, (V.2)–(V.3) and Outlook Question 1.
-/

@[expose] public section

open MPTensor MPSTensor Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] {D r : ℕ} {A : MPTensor α (Fin D)}
  {X Y : Matrix (Fin D) (Fin D) ℂ} {δ : ℂ}

/-- The stationary quotient uses the pairing of the two positive forms. The conditions
on the words are intertwinings modulo their kernels. -/
structure StationaryCut (A : MPTensor α (Fin D)) (X Y : Matrix (Fin D) (Fin D) ℂ)
    (r : ℕ) where
  /-- Coordinates on the quotient. -/
  L : Matrix (Fin r) (Fin D) ℂ
  /-- Representatives in the original bond. -/
  R : Matrix (Fin D) (Fin r) ℂ
  /-- The compressed tensor. -/
  C : MPTensor α (Fin r)
  dual : L = Rᴴ * Y
  left_inv : L * R = 1
  insert : Y * R * L * X = Y * X
  faithful : (L * X * Lᴴ).PosDef
  push : ∀ w, Y * Kraus.evalWord A w * R = Y * R * Kraus.evalWord C w
  pull : ∀ w, L * Kraus.evalWord A w * X = Kraus.evalWord C w * L * X

/-- The adjoint version of invariance of the kernel of a stationary form. -/
private theorem mul_right_zero (hX : X.PosSemidef)
    (hAX : ∑ p, A p * X * (A p)ᴴ = δ • X)
    {M : Matrix (Fin r) (Fin D) ℂ} (hM : M * X = 0) (p : α) :
    M * A p * X = 0 := by
  have h := hX.mul_mul_eq_zero (U := fun i => (A i)ᴴ) (δ := δ)
    (by simpa only [conjTranspose_conjTranspose] using hAX) (M := Mᴴ)
    (by simpa only [conjTranspose_mul, hX.isHermitian.eq, conjTranspose_zero]
      using congrArg Matrix.conjTranspose hM) p
  simpa only [conjTranspose_mul, hX.isHermitian.eq, conjTranspose_zero,
    conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose h

/-- Existence of the stationary quotient, allowing either boundary form to be singular. -/
theorem exists_stationaryCut (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hAX : ∑ p, A p * X * (A p)ᴴ = δ • X) (hAY : ∑ p, (A p)ᴴ * Y * A p = δ • Y) :
    ∃ r, Nonempty (StationaryCut A X Y r) := by
  obtain ⟨r, U, L, hL, hLR, hYX, hF⟩ := exists_support_coordinates hX hY
  let R := X * U
  let C : MPTensor α (Fin r) := fun i => L * A i * R
  have h1 (i : α) : Y * (A i * R) = Y * (R * C i) := by
    have h := mul_right_zero hX hAX (M := Y - Y * R * L)
      (by rw [Matrix.sub_mul, hYX, sub_self]) i
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_zero] at h
    simpa only [C, R, Matrix.mul_assoc] using congrArg (· * U) h
  have h2 (i : α) : L * A i * X = C i * L * X := by
    have hz : Y * (X - R * L * X) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYX, sub_self]
    have h := hY.mul_mul_eq_zero hAY hz i
    rw [Matrix.mul_sub, Matrix.mul_sub, sub_eq_zero] at h
    simpa only [C, hL, R, Matrix.mul_assoc] using congrArg (Rᴴ * ·) h
  refine ⟨r, ⟨L, R, C, hL, hLR, hYX, hF, hY.mul_evalWord_mul_eq hAY h1, ?_⟩⟩
  intro w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    have h := mul_right_zero hX hAX (M := L * Kraus.evalWord A w - Kraus.evalWord C w * L)
      (by rw [Matrix.sub_mul, ih, sub_self]) i
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc (Kraus.evalWord C w),
      Matrix.mul_assoc (Kraus.evalWord C w), h2] at h
    simp only [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one]
    simpa only [Matrix.mul_assoc] using h

namespace StationaryCut

variable (P : StationaryCut A X Y r)

omit [Fintype α] in
theorem reduction (w : List α) : P.L * Kraus.evalWord A w * P.R = Kraus.evalWord P.C w := by
  have h := congrArg (P.Rᴴ * ·) (P.push w)
  simp only [← Matrix.mul_assoc, ← P.dual, P.left_inv, Matrix.one_mul] at h
  exact h

/-- Pull a Gram contraction through any intertwiner modulo a stationary kernel. -/
theorem gram_pull {M : Matrix (Fin r) (Fin D) ℂ}
    {V : Matrix (Fin D) (Fin D) ℂ} {C : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) (h : M * V * X = C * M * X) :
    M * (V * X * Vᴴ) * Mᴴ = C * (M * X * Mᴴ) * Cᴴ := by
  have h' := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul, hX.eq] at h'
  calc
    _ = M * V * X * (Vᴴ * Mᴴ) := by simp only [Matrix.mul_assoc]
    _ = C * M * (X * (Vᴴ * Mᴴ)) := by rw [h, Matrix.mul_assoc (C * M)]
    _ = _ := by rw [h']; simp only [Matrix.mul_assoc]

theorem left_fixed (hY : Y.IsHermitian) (hAY : ∑ p, (A p)ᴴ * Y * A p = δ • Y) :
    ∑ i, (P.C i)ᴴ * P.C i = δ • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have h1 : P.Rᴴ * Y * P.R = 1 := by rw [← P.dual, P.left_inv]
  calc
    _ = P.Rᴴ * (∑ i, (A i)ᴴ * Y * A i) * P.R := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := congrArg Matrix.conjTranspose (P.push [i])
      simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
        conjTranspose_mul, hY.eq, ← Matrix.mul_assoc] at h
      simpa only [conjTranspose_conjTranspose, h1, Matrix.mul_one] using (gram_pull hY h).symm
    _ = _ := by rw [hAY, Matrix.mul_smul, Matrix.smul_mul, h1]

theorem right_fixed (hX : X.IsHermitian) (hAX : ∑ p, A p * X * (A p)ᴴ = δ • X) :
    ∑ i, P.C i * (P.L * X * P.Lᴴ) * (P.C i)ᴴ = δ • (P.L * X * P.Lᴴ) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hAX, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := P.pull [i]
  simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at h
  exact (gram_pull hX h).symm

variable {d : ℕ}

/-- Faithful stationarity on the quotient gives invariant complements. The normalization
here only rescales the compressed letters. -/
theorem projectorClosure [NeZero d] (hY : Y.IsHermitian) (hX : X.IsHermitian)
    (hAX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X)
    (hAY : ∑ p, (A p)ᴴ * Y * A p = (d : ℂ) • Y) :
    HasInvariantProjectorClosure P.C := by
  let a : ℂ := (Real.sqrt d : ℂ)⁻¹
  have hstar : star a = a := by simp [a]
  have hsq : a * a * (d : ℂ) = 1 := by
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
    dsimp [a]
    rw [← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast, inv_mul_cancel₀ hd]
  have ha : a ≠ 0 := by
    intro h
    simp [h] at hsq
  let B : MPTensor α (Fin r) := fun p => a • P.C p
  have hB : MPTensor.IsLeftCanonical B := by
    simp only [MPTensor.IsLeftCanonical, Kraus.IsTP, B, conjTranspose_smul, hstar,
      Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, P.left_fixed hY hAY, smul_smul,
      hsq, one_smul]
  have hfix : Kraus.map B (P.L * X * P.Lᴴ) = P.L * X * P.Lᴴ := by
    simp only [Kraus.map, B, conjTranspose_smul, hstar,
      Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, P.right_fixed hX hAX, smul_smul,
      hsq, one_smul]
  intro Q hQ hleft i
  have h := hasInvariantProjectorClosure_of_leftCanonical_of_posDef_fixedPoint B hB
    P.faithful hfix Q hQ (fun j => by
      simp only [B, Matrix.mul_smul, Matrix.smul_mul, ← hleft j]) i
  simpa only [B, Matrix.smul_mul, Matrix.mul_smul, smul_right_inj ha] using h

end StationaryCut

/-- Long words begin in the range of `X` and vanish on the kernel of `Y`.
These two implications use test matrices of any finite width. -/
structure IsSupportedAfter (A : MPTensor α (Fin D))
    (X Y : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) : Prop where
  left : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin D) ℂ), M * X = 0 →
    ∀ w : List α, k ≤ w.length → M * Kraus.evalWord A w = 0
  right : ∀ {m : ℕ} (M : Matrix (Fin D) (Fin m) ℂ), Y * M = 0 →
    ∀ w : List α, k ≤ w.length → Kraus.evalWord A w * M = 0

namespace StationaryCut

variable (P : StationaryCut A X Y r) {k : ℕ}

omit [Fintype α] in
theorem between (h : IsSupportedAfter A X Y k) (u v : List α)
    (hu : k ≤ u.length) (hv : k ≤ v.length) :
    Kraus.evalWord A u * (P.R * P.L) * Kraus.evalWord A v =
      Kraus.evalWord A u * Kraus.evalWord A v := by
  have h1 := h.left (Y * P.R * P.L - Y) (by rw [Matrix.sub_mul, P.insert, sub_self]) v hv
  have h2 := h.right (P.R * P.L * Kraus.evalWord A v - Kraus.evalWord A v)
    (by simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h1) u hu
  rwa [Matrix.mul_sub, ← Matrix.mul_assoc, sub_eq_zero] at h2

omit [Fintype α] in
private theorem repeat_word {n : ℕ} (A : MPTensor α (Fin D)) (w : List α) :
    Kraus.evalWord A (List.replicate n w).flatten = Kraus.evalWord A w ^ n ∧
    (List.replicate n w).flatten.length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, Kraus.evalWord_append, ih.1,
      pow_succ', List.length_append, ih.2, Nat.succ_mul, Nat.add_comm]
    exact ⟨rfl, rfl⟩

omit [Fintype α] in
/-- A cut supported by long words preserves the positive word character, even for
words shorter than the support length. -/
theorem trace_eq (h : IsSupportedAfter A X Y k) (w : List α) (hw : w ≠ []) :
    (Kraus.evalWord P.C w).trace = (Kraus.evalWord A w).trace := by
  refine Matrix.trace_eq_of_forall_le_trace_pow_eq _ _ k fun n hn => ?_
  obtain ⟨he, hl⟩ := repeat_word (n := n) A w
  obtain ⟨he', _⟩ := repeat_word (n := n) P.C w
  have hk : k ≤ (List.replicate n w).flatten.length := by
    rw [hl]
    exact hn.trans (Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr hw))
  set B := Kraus.evalWord A (List.replicate n w).flatten
  have hn' : IsNilpotent (B * (P.R * P.L) - B) := by
    have h1 : B * (P.R * P.L) * B = B * B := P.between h _ _ hk hk
    have h2 : (B * (P.R * P.L) - B) * B = 0 := by rw [Matrix.sub_mul, h1, sub_self]
    exact ⟨2, by rw [sq, Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.zero_mul, sub_zero]⟩
  have h3 := (Matrix.isNilpotent_trace_of_isNilpotent hn').eq_zero
  rw [← he', ← he, ← P.reduction, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [Matrix.trace_sub, sub_eq_zero, ← Matrix.mul_assoc] at h3
  exact h3

variable {ι : Type*} [DecidableEq ι] {dim : ι → ℕ}

/-- The asymmetric fundamental theorem splits the stationary quotient into the
prescribed labelled channels, including every repeated copy. The stationary
left form excludes an extra summand on which all letters vanish. -/
theorem exists_split {d : ℕ} [NeZero d] (h : IsSupportedAfter A X Y k)
    (hY : Y.IsHermitian) (hX : X.IsHermitian)
    (hAX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X)
    (hAY : ∑ p, (A p)ᴴ * Y * A p = (d : ℂ) • Y)
    (S : Finset ι) (Z : ∀ s, MPTensor α (Fin (dim s)))
    (hZ : ∀ s ∈ S, IsAdmissible (Z s))
    (htr : ∀ w : List α, w ≠ [] →
      (Kraus.evalWord A w).trace = ∑ s ∈ S, (Kraus.evalWord (Z s) w).trace) :
    ∃ F : MultiBlockCompression P.C S Z, F.remainder = 0 ∧
      ∑ s, F.right s * F.left s = 1 := by
  have := isSemisimpleModule_wordModule_of_hasInvariantProjectorClosure P.C
    (P.projectorClosure hY hX hAX hAY)
  obtain ⟨G⟩ := (nonempty_multiBlockCompression_iff (B := P.C) hZ).mpr
    (fun w hw => (P.trace_eq h w hw).trans (htr w hw))
  obtain ⟨F, hF⟩ := G.toFlagData.exists_multiBlockCompression_remainder_eq_zero
  refine ⟨F, hF, ?_⟩
  let Q := ∑ s, F.right s * F.left s
  have he (i : α) : P.C i * Q = P.C i := by
    unfold Q
    rw [Matrix.mul_sum]
    conv_rhs => rw [F.eq_sum_right_mul_mul_left hF]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← Matrix.mul_assoc, F.mul_right_eq_right_mul hF]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hm := congrArg (· * Q) (P.left_fixed hY hAY)
  simp only [Matrix.sum_mul, Matrix.mul_assoc, he, Matrix.smul_mul, Matrix.one_mul] at hm
  rw [P.left_fixed hY hAY] at hm
  exact (smul_right_inj hd).mp hm.symm

end StationaryCut
end MPOTensor
