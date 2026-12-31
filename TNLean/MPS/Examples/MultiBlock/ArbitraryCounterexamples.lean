/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.MultiBlock.Worked
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.Algebra.ComplexOfInt

/-!
# Counterexamples for the fundamental theorem for arbitrary tensors

Two examples show that hypotheses of the theorem for arbitrary tensors and of its companions
cannot be dropped or weakened.

**Proportional states with a constant not of the form `λ^N`.** Let `C` be the normal tensor with
letters `C¹ = [[1, 1], [0, 2]]`, `C² = [[0, 0], [1, 0]]`, and let `A = C ⊕ 2C`, `B = C ⊕ 3C`. Then
`V_N(A) = (1 + 2^N) V_N(C)` and `V_N(B) = (1 + 3^N) V_N(C)`, so the states are proportional at every
length with the nonzero constant `c_N = (1 + 2^N)/(1 + 3^N)`, but `c_2 = 1/2 ≠ 9/16 = c_1²`: no
scalar `μ` gives `V_N(A) = μ^N V_N(B)`. The composition factors `{C, 2C}` and `{C, 3C}` differ, so
for proportional states with an arbitrary length-dependent constant only the classes of the
factors up to scalars can be compared; the factor-by-factor comparison needs `c_N = λ^N`.

**The long-word identity needs the block to be last in both reductions.** In the worked example of
*The asymmetric fundamental theorem of matrix product states* (Example 6.16,
`TNLean.MPS.Examples.MultiBlock.Worked`), the block `C₂` occurs once up to gauge and is the last
slot of the reduction `g = g₀`, in the order `(C₁, 0, C₂)`, but is followed by `C₁` in the second
reduction, here `ĝ' = diag(1, 1, Y⁻¹) ĝ` onto the same family `(C₁, C₂)` in the order
`(0, C₂, C₁)`. The reading maps `W_{C₂} = (0, -1, 0, 1)` and `Ŵ_{C₂} = (-2, -3, -1, 1)` are not
proportional, and `Ŵ_{C₂} B^w` is not proportional to `W_{C₂} B^w` for the word
`w = 1 ⋯ 1` of any length. All hypotheses of
`MPSTensor.MultiBlockCompression.exists_left_eq_smul_of_last` and
`MPSTensor.MultiBlockCompression.exists_left_mul_evalWord_eq_smul_of_last`
other than "last in the second reduction" hold.

## Main results

* `MPSTensor.not_exists_pow_of_nonzeroProportionalMPV₂_example`: proportional states whose
  constant is not `μ^N`.
* `MultiBlockExamples.Worked.not_exists_left_mul_evalWord_eq_smul_of_last_in_one_reduction`:
  for a block that is last in only one reduction.

## References

*The asymmetric fundamental theorem of matrix product states*, Example 6.16.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

/-! ### Proportional states with a constant not of the form `λ^N` -/

namespace ArbitraryExamples

/-- The normal tensor `C = ([[1, 1], [0, 2]], [[0, 0], [1, 0]])`. -/
noncomputable def propC : MPSTensor 2 2 := ![!![1, 1; 0, 2], !![0, 0; 1, 0]]

/-- `A = C ⊕ 2C`. -/
noncomputable def propA : MPSTensor 2 (∑ _k : Fin 2, 2) :=
  toTensorFromBlocks (α := Fin 2) (dim := fun _ => 2) ![1, 2] fun _ => propC

/-- `B = C ⊕ 3C`. -/
noncomputable def propB : MPSTensor 2 (∑ _k : Fin 2, 2) :=
  toTensorFromBlocks (α := Fin 2) (dim := fun _ => 2) ![1, 3] fun _ => propC

theorem mpv_propA {N : ℕ} (σ : Fin N → Fin 2) : mpv propA σ = (1 + 2 ^ N) * mpv propC σ := by
  rw [propA, mpv_toTensorFromBlocks_eq_sum, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, smul_eq_mul]
  ring

theorem mpv_propB {N : ℕ} (σ : Fin N → Fin 2) : mpv propB σ = (1 + 3 ^ N) * mpv propC σ := by
  rw [propB, mpv_toTensorFromBlocks_eq_sum, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, smul_eq_mul]
  ring

theorem mpv_propC_one : mpv propC (fun _ : Fin 1 => (0 : Fin 2)) = 3 := by
  simp [propC, Matrix.trace_fin_two]
  norm_num

theorem mpv_propC_two : mpv propC (fun _ : Fin 2 => (0 : Fin 2)) = 5 := by
  simp [propC, Matrix.trace_fin_two]
  norm_num

end ArbitraryExamples

open ArbitraryExamples in
/-- **Proportional states with a constant not of the form `μ^N`.** `A = C ⊕ 2C`
and `B = C ⊕ 3C` have `V_N(A) = c_N V_N(B)` with `c_N = (1 + 2^N)/(1 + 3^N) ≠ 0` at every positive
length, but no `μ` gives `V_N(A) = μ^N V_N(B)`, since `c_1 = 3/4` and `c_2 = 1/2 ≠ c_1²`. For
proportional states with an arbitrary constant only the classes of the composition factors up to
scalars can be compared; the factor-by-factor comparison needs `c_N = λ^N`. -/
theorem not_exists_pow_of_nonzeroProportionalMPV₂_example :
    NonzeroProportionalMPV₂ propA propB ∧
      ¬ ∃ μ : ℂ, ∀ N, 0 < N → ∀ σ : Fin N → Fin 2, mpv propA σ = μ ^ N * mpv propB σ := by
  refine ⟨fun N _ => ?_, ?_⟩
  · have h2 : (1 + 2 ^ N : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 + 2 ^ N : ℕ) ≠ 0 by positivity)
    have h3 : (1 + 3 ^ N : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 + 3 ^ N : ℕ) ≠ 0 by positivity)
    refine ⟨(1 + 2 ^ N) / (1 + 3 ^ N), div_ne_zero h2 h3, fun σ => ?_⟩
    rw [mpv_propA, mpv_propB, ← mul_assoc, div_mul_cancel₀ _ h3]
  · rintro ⟨μ, hμ⟩
    have h1 := hμ 1 one_pos fun _ => 0
    have h2 := hμ 2 two_pos fun _ => 0
    rw [mpv_propA, mpv_propB, mpv_propC_one] at h1
    rw [mpv_propA, mpv_propB, mpv_propC_two] at h2
    have h : (-25 / 8 : ℂ) = 0 := by
      linear_combination h2 - (50 / 144 * (12 * μ + 9)) * h1
    norm_num at h

end MPSTensor

/-! ### The long-word identity needs the block to be last in both reductions -/

namespace MultiBlockExamples

namespace Worked

open MPSTensor

/-- `ĝ' = diag(1, 1, Y⁻¹) ĝ`: the second reduction of the worked example, with its `C₁'` rows
multiplied by `Y⁻¹`, so that it reduces onto the first family `(C₁, C₂)`. -/
def gtOneInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3, 2, 2, 3; -2, -3, -1, 1; 2, 2, 1, 1; 0, 0, 0, 1]

/-- `ĝ'⁻¹ = ĝ⁻¹ diag(1, 1, Y)`. -/
def gtOneInvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 2, 4, -3; 0, -1, -1, 2; 2, -2, -5, 1; 0, 0, 0, 1]

/-- `ĝ' B¹ ĝ'⁻¹`, `ĝ' B² ĝ'⁻¹`: block upper triangular in the order `(0, C₂, C₁)`. -/
def conjGtOne : Fin 2 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![0, 2, 2, -1; 0, 1, 2, -2; 0, 0, 0, 1; 0, 0, 1, 0],
    !![0, 2, 3, -2; 0, 2, 1, -2; 0, 0, 1, 0; 0, 0, 0, 0]]

theorem conjGtOne_eq (i : Fin 2) : gtOneInt * tensorBInt i * gtOneInvInt = conjGtOne i := by
  fin_cases i <;> decide +kernel

/-- **The reduction `ĝ' = diag(1, 1, Y⁻¹) h P g₀`** of the worked example in the order
`(0, C₂, C₁)`, onto the same family `(C₁, C₂)` as `redG`. -/
noncomputable def redGtOne : MultiBlockCompression tensorB labels blocks :=
  MultiBlockCompression.ofRing (Int.castRingHom ℂ) ordGt tauGt
    (gaugeOfRingMatrix (Int.castRingHom ℂ) tauGt gtOneInt gtOneInvInt
      (by decide +kernel) (by decide +kernel))
    conjGtOne
    (fun i => by
      rw [conjMatrix_gaugeOfRingMatrix (Int.castRingHom ℂ) tauGt (by decide +kernel)
        (by decide +kernel) (tensorB_eq_complexOfRing i), conjGtOne_eq])
    blocksInt blocks_eq_complexOfRing (fun i x y h => by revert i x y; decide +kernel)
    (fun i s p q => by
      obtain ⟨s, hs⟩ := s
      obtain rfl : hs = Finset.mem_univ s := rfl
      revert p q
      fin_cases s <;> fin_cases i <;> intro p q <;> fin_cases p <;> fin_cases q <;> decide +kernel)
    (by decide +kernel)

theorem gauge_redGtOne :
    redGtOne.gauge = gaugeOfMatrix tauGt (MPSTensor.complexOfInt gtOneInt) (MPSTensor.complexOfInt
        gtOneInvInt)
      (Matrix.complexOfRing_mul_eq_one _ (by decide +kernel))
      (Matrix.complexOfRing_mul_eq_one _ (by decide +kernel)) :=
  rfl

theorem leftRow_redGtOne (b : BlockIndex labels 1) :
    redGtOne.leftRow b = MPSTensor.complexOfInt (gtOneInt.submatrix (fun i => tauGt ⟨b, i⟩) id) :=
        by
  rw [leftRow_gaugeOfMatrix redGtOne gauge_redGtOne b]
  rfl

/-- The reading map of `C₂` in the reduction `ĝ'` is the `C₂` row of `ĝ`. -/
theorem left_redGtOne_slotC2 : redGtOne.left slotC2 = MPSTensor.complexOfInt !![-2, -3, -1, 1] :=
  (leftRow_redGtOne (Sum.inl slotC2)).trans (congrArg MPSTensor.complexOfInt
    (Matrix.ext fun i j => by fin_cases i; fin_cases j <;> decide))

theorem left_redG_slotC2 : redG.left slotC2 = MPSTensor.complexOfInt !![0, -1, 0, 1] :=
  redG_spec.2.2.2.2.2.2.2.2.1

/-- The hypotheses of the two long-word theorems that hold: the blocks are admissible, `C₂`
occurs once up to gauge, and `C₂` is the last slot of `g = g₀`. -/
theorem hypotheses_slotC2 :
    (∀ s ∈ labels, IsAdmissible (blocks s)) ∧
      (∀ t ∈ labels, IsGaugeRelated (blocks slotC2.val) (blocks t) → t = slotC2.val) ∧
      ∀ b, redG.ord b ≤ redG.ord (Sum.inl slotC2) := by
  refine ⟨fun s hs => .of_isNormal (isNormal_blocks s hs) (dims_pos s hs), fun t _ h => ?_,
    fun b => ?_⟩
  · fin_cases t
    · exact absurd h.dim_eq (by decide)
    · rfl
  · change ordG b ≤ ordG (Sum.inl slotC2)
    revert b
    decide

/-- **No long-word identity for `C₂` at any length** (*The asymmetric fundamental theorem of matrix
product states*, Example 6.16): for every `n` and every `c`,
`Ŵ_{C₂} B^w ≠ c W_{C₂} B^w` for the word `w = 1 ⋯ 1` of length `n`, since
`W_{C₂} B^w V_{C₁} = 0` while `Ŵ_{C₂} B^w V_{C₁} = (-1, 1) C₁^w` and `C₁¹ = σ_x` is invertible. -/
theorem left_mul_evalWord_replicate_ne_smul (n : ℕ) (c : ℂ) :
    redGtOne.left slotC2 * Kraus.evalWord tensorB (List.replicate n 0) ≠
      c • (redG.left slotC2 * Kraus.evalWord tensorB (List.replicate n 0)) := by
  set V : Matrix (Fin 4) (Fin 2) ℂ := MPSTensor.complexOfInt !![1, -1; 0, 1; -1, -1; 0, 1] with hV
  set sx : Matrix (Fin 2) (Fin 2) ℂ := MPSTensor.complexOfInt !![0, 1; 1, 0] with hsx
  have hBV : tensorB 0 * V = V * sx := by
    rw [hV, hsx, tensorB_eq_complexOfRing, ← Matrix.complexOfRing_mul, ← Matrix.complexOfRing_mul]
    exact congrArg MPSTensor.complexOfInt (by decide +kernel)
  have hpow : ∀ n, Kraus.evalWord tensorB (List.replicate n 0) * V = V * sx ^ n := by
    intro n
    induction n with
    | zero => rw [List.replicate_zero, Kraus.evalWord_nil, pow_zero, Matrix.one_mul,
        Matrix.mul_one]
    | succ n ih =>
      rw [List.replicate_succ, Kraus.evalWord_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
        hBV, Matrix.mul_assoc, pow_succ']
  have hsx2 : sx * sx = 1 := by
    rw [hsx, ← Matrix.complexOfRing_mul, show (!![0, 1; 1, 0] * !![0, 1; 1, 0] :
      Matrix (Fin 2) (Fin 2) ℤ) = 1 by decide +kernel, Matrix.complexOfRing_one]
  have hsxn : sx ^ n * sx ^ n = 1 := by
    rw [← (Commute.refl sx).mul_pow, hsx2, one_pow]
  have hWV : redGtOne.left slotC2 * V = MPSTensor.complexOfInt !![-1, 1] := by
    rw [left_redGtOne_slotC2, hV]
    change (MPSTensor.complexOfInt !![(-2 : ℤ), -3, -1, 1] : Matrix (Fin 1) (Fin 4) ℂ) *
      MPSTensor.complexOfInt !![(1 : ℤ), -1; 0, 1; -1, -1; 0, 1] =
          (MPSTensor.complexOfInt !![(-1 : ℤ), 1] : Matrix (Fin 1) (Fin 2) ℂ)
    rw [← Matrix.complexOfRing_mul]
    exact congrArg MPSTensor.complexOfInt (by decide +kernel)
  have hW0V : redG.left slotC2 * V = 0 := by
    rw [left_redG_slotC2, hV]
    change (MPSTensor.complexOfInt !![(0 : ℤ), -1, 0, 1] : Matrix (Fin 1) (Fin 4) ℂ) *
      MPSTensor.complexOfInt !![(1 : ℤ), -1; 0, 1; -1, -1; 0, 1] = (0 : Matrix (Fin 1) (Fin 2) ℂ)
    rw [← Matrix.complexOfRing_mul,
      show (!![0, -1, 0, 1] * !![1, -1; 0, 1; -1, -1; 0, 1] : Matrix (Fin 1) (Fin 2) ℤ) = 0 by
        decide +kernel]
    exact Matrix.map_zero _ (map_zero _)
  intro h
  have h' : redGtOne.left slotC2 * Kraus.evalWord tensorB (List.replicate n 0) * V =
      c • (redG.left slotC2 * Kraus.evalWord tensorB (List.replicate n 0) * V) := by
    rw [h, Matrix.smul_mul]
  rw [Matrix.mul_assoc, hpow, ← Matrix.mul_assoc, hWV, Matrix.mul_assoc
    (redG.left slotC2), hpow, ← Matrix.mul_assoc, hW0V, Matrix.zero_mul, smul_zero] at h'
  have h4 : (MPSTensor.complexOfInt !![(-1 : ℤ), 1] : Matrix (Fin 1) (Fin 2) ℂ) * sx ^ n = 0 := h'
  have h3 : (MPSTensor.complexOfInt !![(-1 : ℤ), 1] : Matrix (Fin 1) (Fin 2) ℂ) = 0 := by
    rw [← Matrix.mul_one (MPSTensor.complexOfInt !![(-1 : ℤ), 1]), ← hsxn, ← Matrix.mul_assoc, h4,
      Matrix.zero_mul]
  have h00 := congrFun (congrFun h3 0) 0
  simp at h00

/-- **Long words do not restore proportionality for a block last in only one reduction**
(*The asymmetric fundamental
theorem of matrix product states*, Example 6.16): in the worked example all
hypotheses of
`MPSTensor.MultiBlockCompression.exists_left_mul_evalWord_eq_smul_of_last`
for `P = g₀`, `Q = ĝ'` and the block `C₂` hold (with `C₂` even the last slot of `P`) except that
`C₂` is not the last block slot of `Q`, and no nonzero `c` gives
`Ŵ_{C₂} B^w = c W_{C₂} B^w` for all
words with `|w| ≥ z = 1`. -/
theorem not_exists_left_mul_evalWord_eq_smul_of_last_in_one_reduction :
    (∀ s ∈ labels, IsAdmissible (blocks s)) ∧
      (∀ t ∈ labels, IsGaugeRelated (blocks slotC2.val) (blocks t) → t = slotC2.val) ∧
      (∀ b, redG.ord b ≤ redG.ord (Sum.inl slotC2)) ∧
      ¬ ∃ c : ℂ, c ≠ 0 ∧ ∀ w : List (Fin 2), redG.z ≤ w.length →
        redGtOne.left slotC2 * Kraus.evalWord tensorB w =
          c • (redG.left slotC2 * Kraus.evalWord tensorB w) := by
  refine ⟨hypotheses_slotC2.1, hypotheses_slotC2.2.1, hypotheses_slotC2.2.2, ?_⟩
  rintro ⟨c, -, hc⟩
  exact left_mul_evalWord_replicate_ne_smul redG.z c (hc _ (List.length_replicate ..).ge)

end Worked

end MultiBlockExamples
