/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.CanonicalForm.StandardFormParityCounterexample
public import TNLean.MPS.MPU.Equivalence.Equivalence
import TNLean.MPS.MPU.Symmetry.Phases.LevelTriangularReduction
import TNLean.MPS.MPU.Symmetry.Phases.SymmetryPathCriterion
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.MPU.Simple.VirtualSandwichBlocking
import TNLean.MPS.MPU.Symmetry.Phases.StandardFormPathContinuity
import TNLean.MPS.Tensor.Words.CyclicTrace
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Range-three diagonal MPU path and path-fixing symmetry

This file constructs the continuous bond-eight diagonal range-three matrix product unitary path
`rangeThreeDiagonalPath` joining the simple bond-one canonical-form-II tensors
`parityIdentityTensor` (`I`) and `pauliZTensor` (`Z`) on `ℂ²`, together with the continuous,
unitary-preserving symmetry `rangeThreePathSymmetry` acting at all positive lengths whose fixed
points among nonzero operators are precisely the operators along that path.

At `p = 0` and `p = 1`, the distance-three interaction vanishes and `rangeThreeDiagonalPath p`
reduces to a three-bit shift register. Conjugating the bond by the `8 × 8` Walsh-Hadamard matrix
makes the shift register level-triangular with level-diagonal part equal to `padBond I 8` or
`padBond Z 8`, joining both endpoints inside `SameMPOSet` (`LevelTriangularReduction`) and giving
strict equivalence under `rangeThreePathSymmetry` and under `rangeThreePathSymmetry.block 2`.

Used by `SymmetryPathCriterionCounterexample.lean` to refute the unblocked forward direction of
arXiv:1703.09188, Lemma `lem:equivalent-symmetry` (lines 1369--1379) for general finite-chain
symmetries; see `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.

## Main results

* `MPOTensor.pauliZTensor`, `MPOTensor.isMPUSimple_pauliZTensor`,
  `MPOTensor.pauliZTensor_exists_canonicalFormII`: the bond-one Pauli-`Z` endpoint.
* `MPOTensor.rangeThreeDiagonalPath`, `MPOTensor.mpo_rangeThreeDiagonalPath_apply`,
  `MPOTensor.isMPU_rangeThreeDiagonalPath`: continuous range-three diagonal MPU path.
* `MPOTensor.rangeThreePathSymmetry`, `MPOTensor.continuous_rangeThreePathSymmetry_action`,
  `MPOTensor.rangeThreePathSymmetry_mem_unitaryGroup`,
  `MPOTensor.rangeThreePathSymmetry_fixed_iff_of_ne_zero`: continuous unitary-preserving symmetry.
* `MPOTensor.strictlyEquivalentUnderSymmetry_rangeThreePathSymmetry`,
  `MPOTensor.strictlyEquivalentUnderSymmetry_blockOp_two_rangeThreePathSymmetry`: strict
  equivalence of `parityIdentityTensor` and `pauliZTensor` (and their two-site blocks).
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

/-! ### The bond-one Pauli-`Z` endpoint -/

/-- The bond-one Pauli-`Z` MPO tensor on `ℂ²`. -/
def pauliZTensor : MPOTensor 2 1 :=
  fun (i, j) _ _ ↦ if i = j then (if i = 0 then 1 else -1) else 0

theorem pauliZTensor_apply (i j : Fin 2) (a b : Fin 1) :
    pauliZTensor (i, j) a b = if i = j then (if i = 0 then 1 else -1) else 0 := rfl

theorem mpo_pauliZTensor_apply (N : ℕ) (σ τ : Fin N → Fin 2) :
    mpo pauliZTensor N σ τ =
      if σ = τ then ∏ x : Fin N, (if σ x = 0 then (1 : ℂ) else -1) else 0 := by
  have hev : ∀ (is js : List (Fin 2)),
      evalWord pauliZTensor is js 0 0 =
        if is = js then (is.map fun i ↦ if i = 0 then (1 : ℂ) else -1).prod else 0 := by
    intro is
    induction is with
    | nil =>
      intro js
      cases js <;> simp [evalWord]
    | cons i is ih =>
      intro js
      cases js with
      | nil => simp [evalWord]
      | cons j js =>
        rw [evalWord_cons, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, pauliZTensor_apply, ih js]
        by_cases hij : i = j
        · by_cases hjs : is = js
          · simp [hij, hjs]
          · simp [hij, hjs]
        · simp [hij]
  rw [mpo_apply, mpoMatrixEntry, Matrix.trace, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.diag_apply, hev]
  have hiff : List.ofFn σ = List.ofFn τ ↔ σ = τ :=
    ⟨fun h ↦ List.ofFn_injective h, fun h ↦ h ▸ rfl⟩
  simp only [hiff]
  by_cases hστ : σ = τ
  · simp [hστ, List.map_ofFn, List.prod_ofFn]
  · simp [hστ]

private theorem doubleLayerTensor_pauliZTensor :
    doubleLayerTensor pauliZTensor = doubleLayerTensor parityIdentityTensor := by
  funext ⟨i, k⟩
  rw [doubleLayerTensor_apply, doubleLayerTensor_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  obtain rfl : a₁ = 0 := Subsingleton.elim a₁ 0
  obtain rfl : a₂ = 0 := Subsingleton.elim a₂ 0
  obtain rfl : b₁ = 0 := Subsingleton.elim b₁ 0
  obtain rfl : b₂ = 0 := Subsingleton.elim b₂ 0
  simp only [Matrix.kroneckerMap_apply, physicalAdjointTensor_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pauliZTensor_apply, parityIdentityTensor_apply]

/-- The bond-one Pauli-`Z` tensor is a simple matrix product unitary. -/
theorem isMPUSimple_pauliZTensor : IsMPUSimple pauliZTensor := by
  obtain ⟨a, b, h₁, h₂⟩ := isMPUSimple_parityIdentityTensor
  exact ⟨a, b, by simpa only [doubleLayerTensor_pauliZTensor] using h₁,
    by simpa only [doubleLayerTensor_pauliZTensor] using h₂⟩

/-- The bond-one Pauli-`Z` tensor is in canonical form II with fixed matrix `ρ = 1`. -/
theorem pauliZTensor_exists_canonicalFormII :
    ∃ h : IsMPUCanonicalFormII pauliZTensor, h.ρ = 1 := by
  have hU := isMPUSimple_pauliZTensor.isMPU
  refine hU.exists_canonicalFormII_of_supplied_transfer_power 1 Matrix.PosDef.one (by simp) 1 ?_
  rw [pow_one, hU.normalized_transfer_matrix_eq_one_fin_one]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i; fin_cases j; fin_cases k; fin_cases l
  simp [Matrix.vecMulVec_apply]

/-! ### Three-bit shift register and range-three diagonal MPU path -/

/-- Most significant bit of a three-bit bond index. -/
def bondBit0 (a : Fin 8) : Fin 2 := ⟨a.val / 4, by omega⟩

/-- Middle bit of a three-bit bond index. -/
def bondBit1 (a : Fin 8) : Fin 2 := ⟨(a.val / 2) % 2, by omega⟩

/-- Least significant bit of a three-bit bond index. -/
def bondBit2 (a : Fin 8) : Fin 2 := ⟨a.val % 2, by omega⟩

/-- Pack three bits into a bond index in `Fin 8`. -/
def packBondBits (b₀ b₁ b₂ : Fin 2) : Fin 8 := ⟨4 * b₀.val + 2 * b₁.val + b₂.val, by omega⟩

/-- The bond label after one step of a range-three diagonal chain: forget the oldest bit and append
`i`. -/
def shiftBond (a : Fin 8) (i : Fin 2) : Fin 8 := ⟨2 * (a.val % 4) + i.val, by omega⟩

theorem bondBit0_packBondBits (b₀ b₁ b₂ : Fin 2) : bondBit0 (packBondBits b₀ b₁ b₂) = b₀ := by
  ext; dsimp [bondBit0, packBondBits]; omega

private theorem bondBit1_packBondBits (b₀ b₁ b₂ : Fin 2) :
    bondBit1 (packBondBits b₀ b₁ b₂) = b₁ := by
  ext; dsimp [bondBit1, packBondBits]; omega

private theorem bondBit2_packBondBits (b₀ b₁ b₂ : Fin 2) :
    bondBit2 (packBondBits b₀ b₁ b₂) = b₂ := by
  ext; dsimp [bondBit2, packBondBits]; omega

private theorem packBondBits_bits (a : Fin 8) :
    packBondBits (bondBit0 a) (bondBit1 a) (bondBit2 a) = a := by
  ext; dsimp [packBondBits, bondBit0, bondBit1, bondBit2]; omega

private theorem bondBit0_shiftBond (a : Fin 8) (i : Fin 2) :
    bondBit0 (shiftBond a i) = bondBit1 a := by
  ext; dsimp [bondBit0, bondBit1, shiftBond]; omega

private theorem bondBit1_shiftBond (a : Fin 8) (i : Fin 2) :
    bondBit1 (shiftBond a i) = bondBit2 a := by
  ext; dsimp [bondBit1, bondBit2, shiftBond]; omega

private theorem bondBit2_shiftBond (a : Fin 8) (i : Fin 2) :
    bondBit2 (shiftBond a i) = i := by
  ext; dsimp [bondBit2, shiftBond]; omega

private theorem shiftBond_packBondBits (b₀ b₁ b₂ i : Fin 2) :
    shiftBond (packBondBits b₀ b₁ b₂) i = packBondBits b₁ b₂ i := by
  ext; dsimp [shiftBond, packBondBits]; omega

/-- Local unimodular phase factor along the range-three diagonal path. -/
noncomputable def rangeThreePhase (p : unitInterval) (a : Fin 8) (i : Fin 2) : ℂ :=
  Complex.exp (Complex.I *
    (((if i = 1 then Real.pi * (p : ℝ) else 0) +
      (if bondBit0 a = 1 ∧ i = 1 then (Real.pi / 2) * Real.sin (Real.pi * (p : ℝ)) else 0) : ℝ) :
      ℂ))

private theorem star_mul_rangeThreePhase (p : unitInterval) (a : Fin 8) (i : Fin 2) :
    star (rangeThreePhase p a i) * rangeThreePhase p a i = 1 := by
  rw [rangeThreePhase, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero]

private theorem rangeThreePhase_zero (a : Fin 8) (i : Fin 2) :
    rangeThreePhase 0 a i = 1 := by
  simp [rangeThreePhase]

private theorem rangeThreePhase_one (a : Fin 8) (i : Fin 2) :
    rangeThreePhase 1 a i = if i = 0 then 1 else -1 := by
  fin_cases i
  · simp [rangeThreePhase]
  · have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    simp only [h1, rangeThreePhase, Set.Icc.coe_one, mul_one, Real.sin_pi, mul_zero, ite_self,
      add_zero, ↓reduceIte, Fin.isValue]
    change Complex.exp (Complex.I * (Real.pi : ℂ)) = -1
    rw [show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

/-- Continuous bond-eight path of range-three diagonal MPUs connecting `I` (`p = 0`) to
`Z` (`p = 1`) through genuine range-three interactions for `p ∈ (0, 1)`. -/
noncomputable def rangeThreeDiagonalPath (p : unitInterval) : MPOTensor 2 8 :=
  fun (i, j) a b ↦
    if i = j ∧ b = shiftBond a i then rangeThreePhase p a i else 0

theorem continuous_rangeThreeDiagonalPath : Continuous rangeThreeDiagonalPath := by
  refine continuous_pi fun ⟨i, j⟩ ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  dsimp only [rangeThreeDiagonalPath]
  by_cases h : i = j ∧ b = shiftBond a i
  · simp only [h, and_self, ↓reduceIte, rangeThreePhase]
    split_ifs <;> fun_prop
  · simp only [h, ↓reduceIte]
    exact continuous_const

/-- Exact periodic operator entries of `rangeThreeDiagonalPath p` at every positive length. -/
theorem mpo_rangeThreeDiagonalPath_apply (p : unitInterval) {N : ℕ} [NeZero N]
    (σ τ : Fin N → Fin 2) :
    mpo (rangeThreeDiagonalPath p) N σ τ =
      if σ = τ then
        ∏ x : Fin N, rangeThreePhase p
          (packBondBits (σ (x - 1 - 1 - 1)) (σ (x - 1 - 1)) (σ (x - 1))) (σ x)
      else 0 := by
  rw [mpo_apply, mpoMatrixEntry, evalWord_ofFn]
  have hcyc := MPSTensor.trace_evalWord_eq_sum_cyclic (rangeThreeDiagonalPath p)
    (fun x ↦ (σ x, τ x))
  rw [MPSTensor.evalWord_ofFn_eq_prod] at hcyc
  rw [hcyc]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [↓reduceIte]
    let g₀ : Fin N → Fin 8 := fun x ↦
      packBondBits (σ (x - 1 - 1 - 1)) (σ (x - 1 - 1)) (σ (x - 1))
    rw [Finset.sum_eq_single g₀]
    · refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hstep : g₀ (x + 1) = shiftBond (g₀ x) (σ x) := by
        dsimp only [g₀]
        rw [shiftBond_packBondBits]
        have h1 : x + 1 - 1 = x := add_sub_cancel_right x 1
        rw [h1]
      simp [rangeThreeDiagonalPath, hstep, g₀]
    · intro g _ hg
      have hbad : ∃ x : Fin N, g (x + 1) ≠ shiftBond (g x) (σ x) := by
        by_contra hall
        push Not at hall
        apply hg
        funext y
        have h2 : ∀ z : Fin N, bondBit2 (g z) = σ (z - 1) := fun z ↦ by
          have := congrArg bondBit2 (hall (z - 1))
          rw [sub_add_cancel, bondBit2_shiftBond] at this
          exact this
        have h1 : ∀ z : Fin N, bondBit1 (g z) = σ (z - 1 - 1) := fun z ↦ by
          have := congrArg bondBit1 (hall (z - 1))
          rw [sub_add_cancel, bondBit1_shiftBond, h2] at this
          exact this
        have h0 : ∀ z : Fin N, bondBit0 (g z) = σ (z - 1 - 1 - 1) := fun z ↦ by
          have := congrArg bondBit0 (hall (z - 1))
          rw [sub_add_cancel, bondBit0_shiftBond, h1] at this
          exact this
        rw [← packBondBits_bits (g y), h0, h1, h2]
      obtain ⟨x, hx⟩ := hbad
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [rangeThreeDiagonalPath, hx])
    · intro h
      exact absurd (Finset.mem_univ g₀) h
  · simp only [hστ, ↓reduceIte]
    obtain ⟨x, hx⟩ : ∃ x : Fin N, σ x ≠ τ x := by
      by_contra hall
      push Not at hall
      exact hστ (funext hall)
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [rangeThreeDiagonalPath, hx])

/-- Every tensor along `rangeThreeDiagonalPath` is a matrix product unitary. -/
theorem isMPU_rangeThreeDiagonalPath (p : unitInterval) :
    IsMPU (rangeThreeDiagonalPath p) := by
  intro N hN
  let _ : NeZero N := ⟨by omega⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext σ τ
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single σ]
  · rw [Matrix.conjTranspose_apply, mpo_rangeThreeDiagonalPath_apply,
      mpo_rangeThreeDiagonalPath_apply]
    by_cases hστ : σ = τ
    · subst hστ
      rw [ite_eq_left rfl, ite_eq_left rfl, star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun x _ ↦ star_mul_rangeThreePhase p _ _
    · simp [hστ]
  · intro ρ _ hρ
    rw [Matrix.conjTranspose_apply, mpo_rangeThreeDiagonalPath_apply, ite_eq_right hρ,
      star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem mpo_rangeThreeDiagonalPath_zero {N : ℕ} (hN : 0 < N) :
    mpo (rangeThreeDiagonalPath 0) N = mpo parityIdentityTensor N := by
  let _ : NeZero N := ⟨hN.ne'⟩
  rw [parityIdentityTensor, mpo_idTensor]
  ext σ τ
  rw [mpo_rangeThreeDiagonalPath_apply, Matrix.one_apply]
  by_cases hστ : σ = τ
  · simp [hστ, rangeThreePhase_zero]
  · simp [hστ]

theorem mpo_rangeThreeDiagonalPath_one {N : ℕ} (hN : 0 < N) :
    mpo (rangeThreeDiagonalPath 1) N = mpo pauliZTensor N := by
  let _ : NeZero N := ⟨hN.ne'⟩
  ext σ τ
  rw [mpo_rangeThreeDiagonalPath_apply, mpo_pauliZTensor_apply]
  by_cases hστ : σ = τ
  · simp [hστ, rangeThreePhase_one]
  · simp [hστ]

/-! ### Walsh-Hadamard level-triangular reduction at the endpoints -/

private def walshSign (c a : Fin 8) : ℂ :=
  (-1 : ℂ) ^
    ((bondBit0 c).val * (bondBit0 a).val + (bondBit1 c).val * (bondBit1 a).val +
      (bondBit2 c).val * (bondBit2 a).val)

private def walshHadamard8 : Matrix (Fin 8) (Fin 8) ℂ :=
  fun c a ↦ walshSign c a

private def shiftMatrix8 (i : Fin 2) : Matrix (Fin 8) (Fin 8) ℂ :=
  fun a b ↦ if b = shiftBond a i then 1 else 0

private theorem sum_fin8_eq_bits (f : Fin 8 → ℂ) :
    ∑ a : Fin 8, f a =
      ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, f (packBondBits a₀ a₁ a₂) := by
  let e : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
    { toFun := fun ⟨a₀, a₁, a₂⟩ ↦ packBondBits a₀ a₁ a₂
      invFun := fun a ↦ (bondBit0 a, bondBit1 a, bondBit2 a)
      left_inv := fun ⟨a₀, a₁, a₂⟩ ↦ by
        simp [bondBit0_packBondBits, bondBit1_packBondBits, bondBit2_packBondBits]
      right_inv := packBondBits_bits }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private theorem walshHadamard8_mul_inv :
    walshHadamard8 * ((8 : ℂ)⁻¹ • walshHadamard8) = 1 := by
  ext c d
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, walshHadamard8, walshSign]
  have hfac : ∀ a₀ a₁ a₂ : Fin 2,
      ((-1 : ℂ) ^ ((bondBit0 c).val * a₀.val + (bondBit1 c).val * a₁.val +
          (bondBit2 c).val * a₂.val)) *
        ((8 : ℂ)⁻¹ *
          (-1 : ℂ) ^ (a₀.val * (bondBit0 d).val + a₁.val * (bondBit1 d).val +
            a₂.val * (bondBit2 d).val)) =
      (8 : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (((bondBit0 c).val + (bondBit0 d).val) * a₀.val) *
         (-1 : ℂ) ^ (((bondBit1 c).val + (bondBit1 d).val) * a₁.val) *
         (-1 : ℂ) ^ (((bondBit2 c).val + (bondBit2 d).val) * a₂.val)) := by
    intro a₀ a₁ a₂
    have hpow : ∀ x y z : ℕ, (-1 : ℂ) ^ (x + y + z) = (-1) ^ x * (-1) ^ y * (-1) ^ z := by
      intro x y z; rw [pow_add, pow_add]
    have hmul : ∀ u v w : ℕ, (-1 : ℂ) ^ ((u + v) * w) = (-1) ^ (u * w) * (-1) ^ (v * w) := by
      intro u v w; rw [add_mul, pow_add]
    simp only [hpow, hmul, mul_comm (a₀.val), mul_comm (a₁.val), mul_comm (a₂.val)]
    ring
  rw [sum_fin8_eq_bits]
  simp only [bondBit0_packBondBits, bondBit1_packBondBits, bondBit2_packBondBits, hfac,
    ← Finset.mul_sum, ← Finset.sum_mul]
  have hbit : ∀ x y : Fin 2, (∑ a : Fin 2, (-1 : ℂ) ^ ((x.val + y.val) * a.val)) =
      if x = y then 2 else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_two]
  rw [hbit (bondBit2 c) (bondBit2 d), hbit (bondBit1 c) (bondBit1 d),
    hbit (bondBit0 c) (bondBit0 d)]
  by_cases hcd : c = d
  · subst hcd; norm_num
  · have hne : bondBit0 c ≠ bondBit0 d ∨ bondBit1 c ≠ bondBit1 d ∨ bondBit2 c ≠ bondBit2 d := by
      by_contra hall
      push Not at hall
      apply hcd
      rw [← packBondBits_bits c, ← packBondBits_bits d, hall.1, hall.2.1, hall.2.2]
    simp only [hcd, ↓reduceIte]
    rcases hne with h | h | h <;> simp [h]

private theorem isUnit_det_walshHadamard8 : IsUnit walshHadamard8.det := by
  have hinv : ((8 : ℂ)⁻¹ • walshHadamard8) * walshHadamard8 = 1 :=
    mul_eq_one_comm.mp walshHadamard8_mul_inv
  exact (Matrix.isUnit_iff_isUnit_det walshHadamard8).mp
    ⟨⟨walshHadamard8, (8 : ℂ)⁻¹ • walshHadamard8, walshHadamard8_mul_inv, hinv⟩, rfl⟩

private theorem walshHadamard8_inv_eq : walshHadamard8⁻¹ = (8 : ℂ)⁻¹ • walshHadamard8 :=
  Matrix.inv_eq_right_inv walshHadamard8_mul_inv

private theorem walshHadamard8_conj_shift (i : Fin 2) (c d : Fin 8) :
    (walshHadamard8 * shiftMatrix8 i * walshHadamard8⁻¹) c d =
      if bondBit0 c = 0 ∧ bondBit1 c = bondBit0 d ∧ bondBit2 c = bondBit1 d then
        (-1 : ℂ) ^ ((bondBit2 d).val * i.val)
      else 0 := by
  rw [walshHadamard8_inv_eq, Matrix.mul_apply]
  have hinner : ∀ a : Fin 8,
      (walshHadamard8 * shiftMatrix8 i) c a =
        ∑ x : Fin 8, if a = shiftBond x i then walshSign c x else 0 := by
    intro a
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : a = shiftBond x i <;> simp [h, walshHadamard8, shiftMatrix8]
  simp_rw [hinner, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcol : ∀ x : Fin 8,
      (∑ a : Fin 8, (if a = shiftBond x i then walshSign c x else 0) *
        ((8 : ℂ)⁻¹ * walshHadamard8 a d)) =
      (8 : ℂ)⁻¹ * (walshSign c x * walshSign (shiftBond x i) d) := by
    intro x
    rw [Finset.sum_eq_single (shiftBond x i)]
    · simp only [↓reduceIte, walshHadamard8]; ring
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcol]
  rw [sum_fin8_eq_bits]
  have hfac : ∀ a₀ a₁ a₂ : Fin 2,
      (8 : ℂ)⁻¹ * (walshSign c (packBondBits a₀ a₁ a₂) *
        walshSign (shiftBond (packBondBits a₀ a₁ a₂) i) d) =
      (8 : ℂ)⁻¹ * (-1 : ℂ) ^ ((bondBit2 d).val * i.val) *
        ((-1 : ℂ) ^ ((bondBit0 c).val * a₀.val) *
         (-1 : ℂ) ^ (((bondBit1 c).val + (bondBit0 d).val) * a₁.val) *
         (-1 : ℂ) ^ (((bondBit2 c).val + (bondBit1 d).val) * a₂.val)) := by
    intro a₀ a₁ a₂
    rw [shiftBond_packBondBits]
    simp only [walshSign, bondBit0_packBondBits, bondBit1_packBondBits, bondBit2_packBondBits]
    have hpow : ∀ x y z : ℕ, (-1 : ℂ) ^ (x + y + z) = (-1) ^ x * (-1) ^ y * (-1) ^ z := by
      intro x y z; rw [pow_add, pow_add]
    have hmul : ∀ u v w : ℕ, (-1 : ℂ) ^ ((u + v) * w) = (-1) ^ (u * w) * (-1) ^ (v * w) := by
      intro u v w; rw [add_mul, pow_add]
    simp only [hpow, hmul, mul_comm (a₁.val), mul_comm (a₂.val), mul_comm (i.val)]
    ring
  simp_rw [hfac, ← Finset.mul_sum]
  have hbit : ∀ x y : Fin 2, (∑ a : Fin 2, (-1 : ℂ) ^ ((x.val + y.val) * a.val)) =
      if x = y then 2 else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_two]
  have hbit0 : (∑ a : Fin 2, (-1 : ℂ) ^ ((bondBit0 c).val * a.val)) =
      if bondBit0 c = 0 then 2 else 0 := by
    simpa using hbit (bondBit0 c) 0
  simp_rw [hbit (bondBit2 c) (bondBit1 d), ← Finset.sum_mul, ← Finset.mul_sum,
    hbit (bondBit1 c) (bondBit0 d), ← Finset.sum_mul, hbit0]
  by_cases h0 : bondBit0 c = 0
  · by_cases h1 : bondBit1 c = bondBit0 d
    · by_cases h2 : bondBit2 c = bondBit1 d
      · simp [h0, h1, h2]; ring
      · simp [h0, h1, h2]
    · simp [h0, h1]
  · simp [h0]

private theorem walsh_level_reduction (f : Fin 2 → ℂ) :
    let W : MPOTensor 2 8 := fun (i, j) a b ↦
      if i = j ∧ b = shiftBond a i then f i else 0
    let A : MPOTensor 2 1 := fun (i, j) _ _ ↦ if i = j then f i else 0
    JoinedIn (SameMPOSet W) (padBond A 8 (by decide)) W := by
  intro W A
  set V := MPOTensor.virtualSandwich walshHadamard8 W walshHadamard8⁻¹
  let w : Fin 8 → ℕ := fun c ↦ 7 - c.val
  have hV : ∀ i j c d, V (i, j) c d =
      if i = j then
        f i * (if bondBit0 c = 0 ∧ bondBit1 c = bondBit0 d ∧ bondBit2 c = bondBit1 d then
          (-1 : ℂ) ^ ((bondBit2 d).val * i.val) else 0)
      else 0 := by
    intro i j c d
    change (walshHadamard8 * W (i, j) * walshHadamard8⁻¹) c d = _
    by_cases hij : i = j
    · subst hij
      have hW : W (i, i) = f i • shiftMatrix8 i := by
        ext a b
        by_cases h : b = shiftBond a i <;> simp [W, shiftMatrix8, h]
      rw [hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        walshHadamard8_conj_shift]
      simp
    · have hW : W (i, j) = 0 := by ext a b; simp [W, hij]
      simp [hW, hij]
  have htri : IsLevelTriangular w V := by
    intro i j c d hlt
    rw [hV]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have hnot : ¬ (bondBit0 c = 0 ∧ bondBit1 c = bondBit0 d ∧ bondBit2 c = bondBit1 d) := by
        rintro ⟨h0, h1, h2⟩
        have hc : c.val = 4 * (bondBit0 c).val + 2 * (bondBit1 c).val + (bondBit2 c).val := by
          have := congrArg Fin.val (packBondBits_bits c); simpa [packBondBits] using this.symm
        have hd : d.val = 4 * (bondBit0 d).val + 2 * (bondBit1 d).val + (bondBit2 d).val := by
          have := congrArg Fin.val (packBondBits_bits d); simpa [packBondBits] using this.symm
        have h0' : (bondBit0 c).val = 0 := congrArg Fin.val h0
        have h1' : (bondBit1 c).val = (bondBit0 d).val := congrArg Fin.val h1
        have h2' : (bondBit2 c).val = (bondBit1 d).val := congrArg Fin.val h2
        dsimp only [w] at hlt
        omega
      simp [hnot]
    · simp [hij]
  have hdiag : levelDiag w V = padBond A 8 (by decide) := by
    funext ⟨i, j⟩
    ext c d
    rw [levelDiag, padBond_apply, hV]
    by_cases hcd : c = d
    · subst hcd
      simp only [↓reduceIte]
      by_cases hc0 : c = 0
      · subst hc0
        have h0 : bondBit0 0 = 0 := rfl
        have h1 : bondBit1 0 = 0 := rfl
        have h2 : bondBit2 0 = 0 := rfl
        by_cases hij : i = j <;> simp [A, h0, h1, h2, hij]
      · have hnotlt : ¬ (c : ℕ) < 1 := by
          intro h
          exact hc0 (Fin.ext (by omega))
        have hnot : ¬ (bondBit0 c = 0 ∧ bondBit1 c = bondBit0 c ∧ bondBit2 c = bondBit1 c) := by
          rintro ⟨h0, h1, h2⟩
          apply hc0
          rw [← packBondBits_bits c, h2, h1, h0]
          rfl
        simp [hnotlt, hnot]
    · have hwne : w c ≠ w d := by
        dsimp only [w]
        intro h
        exact hcd (Fin.ext (by omega))
      simp only [hwne, ↓reduceIte]
      by_cases hc1 : (c : ℕ) < 1
      · have hd1 : ¬ (d : ℕ) < 1 := by
          intro h
          exact hcd (Fin.ext (by omega))
        simp [hc1, hd1]
      · simp [hc1]
  have h1 : JoinedIn (SameMPOSet W) W V :=
    joinedIn_sameMPOSet_virtualSandwich W isUnit_det_walshHadamard8
  have h2 : JoinedIn (SameMPOSet V) V (padBond A 8 (by decide)) :=
    joinedIn_sameMPOSet_padBond_of_levelDiag_eq htri (by decide) hdiag
  have hVmem : SameMPOSet V = SameMPOSet W := by
    ext X
    have hVW : ∀ N, mpo V N = mpo W N := fun N ↦
      mpo_virtualSandwich walshHadamard8 W walshHadamard8⁻¹
        (Matrix.nonsing_inv_mul walshHadamard8 isUnit_det_walshHadamard8) N
    constructor <;> intro h N hN
    · rw [h N hN, hVW N]
    · rw [h N hN, ← hVW N]
  rw [hVmem] at h2
  exact (h1.trans h2).symm

private theorem joinedIn_sameMPOSet_rangeThreeDiagonalPath_zero :
    JoinedIn (SameMPOSet (rangeThreeDiagonalPath 0))
      (padBond parityIdentityTensor 8 (by decide)) (rangeThreeDiagonalPath 0) := by
  have h := walsh_level_reduction (fun _ ↦ 1)
  have hW : (fun (p : Fin 2 × Fin 2) (a b : Fin 8) ↦
      if p.1 = p.2 ∧ b = shiftBond a p.1 then (1 : ℂ) else 0) = rangeThreeDiagonalPath 0 := by
    funext ⟨i, j⟩
    ext a b
    simp [rangeThreeDiagonalPath, rangeThreePhase_zero]
  have hA : (fun (p : Fin 2 × Fin 2) (_ _ : Fin 1) ↦ if p.1 = p.2 then (1 : ℂ) else 0) =
      parityIdentityTensor := by
    funext ⟨i, j⟩
    ext a b
    exact (parityIdentityTensor_apply i j a b).symm
  simpa only [hW, hA] using h

private theorem joinedIn_sameMPOSet_rangeThreeDiagonalPath_one :
    JoinedIn (SameMPOSet (rangeThreeDiagonalPath 1))
      (rangeThreeDiagonalPath 1) (padBond pauliZTensor 8 (by decide)) := by
  have h := walsh_level_reduction (fun i ↦ if i = 0 then 1 else -1)
  have hW : (fun (p : Fin 2 × Fin 2) (a b : Fin 8) ↦
      if p.1 = p.2 ∧ b = shiftBond a p.1 then (if p.1 = 0 then (1 : ℂ) else -1) else 0) =
      rangeThreeDiagonalPath 1 := by
    funext ⟨i, j⟩
    ext a b
    simp [rangeThreeDiagonalPath, rangeThreePhase_one]
  have hA : (fun (p : Fin 2 × Fin 2) (_ _ : Fin 1) ↦
      if p.1 = p.2 then (if p.1 = 0 then (1 : ℂ) else -1) else 0) = pauliZTensor := rfl
  simpa only [hW, hA] using h.symm

/-! ### Continuous unitary-preserving symmetry fixing the path -/

/-- Image of the range-three diagonal path inside the length-`N` matrix space. -/
noncomputable def rangeThreePathImage (N : ℕ) :
    Set (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :=
  Set.range fun p : unitInterval ↦ mpo (rangeThreeDiagonalPath p) N

/-- View a length-`N` matrix as a function on pairs of configurations so `Pi.metricSpace` supplies
a canonical metric agreeing with the product topology. -/
def matToFun {N : ℕ} (X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (Fin N → Fin 2) → (Fin N → Fin 2) → ℂ :=
  fun σ τ ↦ X σ τ

private theorem continuous_matToFun (N : ℕ) :
    Continuous (@matToFun N) :=
  continuous_pi fun σ ↦ continuous_pi fun τ ↦ continuous_id.matrix_elem σ τ

private theorem matToFun_injective (N : ℕ) : Function.Injective (@matToFun N) := by
  intro X Y h
  ext σ τ
  exact congrFun (congrFun h σ) τ

/-- The operators of the range-three path as functions of two configurations. -/
noncomputable def rangeThreePathFunImage (N : ℕ) :
    Set ((Fin N → Fin 2) → (Fin N → Fin 2) → ℂ) :=
  matToFun '' rangeThreePathImage N

private theorem isClosed_rangeThreePathFunImage (N : ℕ) :
    IsClosed (rangeThreePathFunImage N) := by
  have hcomp : IsCompact (rangeThreePathImage N) :=
    isCompact_range ((continuous_mpo N).comp continuous_rangeThreeDiagonalPath)
  exact (hcomp.image (continuous_matToFun N)).isClosed

private theorem nonempty_rangeThreePathFunImage (N : ℕ) :
    (rangeThreePathFunImage N).Nonempty :=
  ⟨matToFun (mpo (rangeThreeDiagonalPath 0) N), ⟨mpo (rangeThreeDiagonalPath 0) N, ⟨0, rfl⟩, rfl⟩⟩

/-- A continuous, unitary-preserving finite-chain operator symmetry acting at all positive lengths
whose fixed points among nonzero operators are exactly the operators along
`rangeThreeDiagonalPath`. -/
noncomputable def rangeThreePathSymmetry : FiniteChainOperatorSymmetry (Fin 2) where
  applicable := {N | 0 < N}
  action := fun {N} X ↦
    let d : ℝ := Metric.infDist (matToFun X) (rangeThreePathFunImage N)
    Complex.exp (Complex.I * ((d / (1 + d) : ℝ) : ℂ)) • X

/-- The action of `rangeThreePathSymmetry` is continuous at every chain length. -/
theorem continuous_rangeThreePathSymmetry_action (N : ℕ) :
    Continuous (@rangeThreePathSymmetry.action N) := by
  have hd : Continuous fun X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ ↦
      Metric.infDist (matToFun X) (rangeThreePathFunImage N) :=
    (Metric.continuous_infDist_pt (rangeThreePathFunImage N)).comp (continuous_matToFun N)
  have hden : ∀ X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ,
      1 + Metric.infDist (matToFun X) (rangeThreePathFunImage N) ≠ 0 := fun X ↦
    ne_of_gt (by linarith [Metric.infDist_nonneg (x := matToFun X) (s := rangeThreePathFunImage N)])
  have hphi : Continuous fun X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ ↦
      Metric.infDist (matToFun X) (rangeThreePathFunImage N) /
        (1 + Metric.infDist (matToFun X) (rangeThreePathFunImage N)) :=
    hd.div (continuous_const.add hd) hden
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hphi))).smul continuous_id

/-- The action of `rangeThreePathSymmetry` preserves the unitary group at every length. -/
theorem rangeThreePathSymmetry_mem_unitaryGroup (N : ℕ)
    {X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hX : X ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ) :
    rangeThreePathSymmetry.action X ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hX ⊢
  dsimp only [rangeThreePathSymmetry]
  set r : ℝ := Metric.infDist (matToFun X) (rangeThreePathFunImage N) /
    (1 + Metric.infDist (matToFun X) (rangeThreePathFunImage N))
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hX]
  have hphase : star (Complex.exp (Complex.I * (r : ℂ))) *
      Complex.exp (Complex.I * (r : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero]
  rw [hphase, one_smul]

/-- Among nonzero operators, `rangeThreePathSymmetry` fixes exactly the operators on
`rangeThreeDiagonalPath`. -/
theorem rangeThreePathSymmetry_fixed_iff_of_ne_zero (N : ℕ)
    {X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hX : X ≠ 0) :
    rangeThreePathSymmetry.action X = X ↔ X ∈ rangeThreePathImage N := by
  dsimp only [rangeThreePathSymmetry]
  set d : ℝ := Metric.infDist (matToFun X) (rangeThreePathFunImage N)
  have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
  have hden_pos : 0 < 1 + d := by linarith
  set r : ℝ := d / (1 + d)
  have hr_nonneg : 0 ≤ r := div_nonneg hd_nonneg hden_pos.le
  have hr_lt_one : r < 1 := (div_lt_one hden_pos).mpr (by linarith)
  constructor
  · intro hfix
    have hscale : Complex.exp (Complex.I * (r : ℂ)) = 1 := by
      have hsub : (Complex.exp (Complex.I * (r : ℂ)) - 1) • X = 0 := by
        rw [sub_smul, one_smul, hfix, sub_self]
      rcases smul_eq_zero.mp hsub with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hX
    have hexp : Complex.exp ((r : ℂ) * Complex.I) = 1 := by rwa [mul_comm]
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk_eq : (r : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc] using hk
    have hr_eq : r = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast hk_eq
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    have hr0 : r = 0 := by rw [hr_eq, hk0]; simp
    have hd0 : d = 0 := (div_eq_zero_iff.mp hr0).resolve_right hden_pos.ne'
    have hmem : matToFun X ∈ rangeThreePathFunImage N :=
      ((isClosed_rangeThreePathFunImage N).mem_iff_infDist_zero
        (nonempty_rangeThreePathFunImage N)).mpr hd0
    rcases hmem with ⟨Y, hY, hXY⟩
    rwa [← matToFun_injective N hXY]
  · intro hmem
    have hmem' : matToFun X ∈ rangeThreePathFunImage N := ⟨X, hmem, rfl⟩
    have hd0 : d = 0 := Metric.infDist_zero_of_mem hmem'
    simp [r, hd0]

theorem isInvariantUnderSymmetry_rangeThreeDiagonalPath (p : unitInterval) :
    IsInvariantUnderSymmetry rangeThreePathSymmetry (rangeThreeDiagonalPath p) := by
  intro N _
  have hmem : matToFun (mpo (rangeThreeDiagonalPath p) N) ∈ rangeThreePathFunImage N :=
    ⟨mpo (rangeThreeDiagonalPath p) N, ⟨p, rfl⟩, rfl⟩
  dsimp only [rangeThreePathSymmetry]
  rw [Metric.infDist_zero_of_mem hmem]
  simp

/-- `parityIdentityTensor` and `pauliZTensor` are strictly equivalent under
`rangeThreePathSymmetry`. -/
theorem strictlyEquivalentUnderSymmetry_rangeThreePathSymmetry :
    StrictlyEquivalentUnderSymmetry rangeThreePathSymmetry
      parityIdentityTensor pauliZTensor (Equiv.refl _) := by
  obtain ⟨hcf₁, -⟩ := parityIdentityTensor_exists_canonicalFormII
  obtain ⟨hcf₂, -⟩ := pauliZTensor_exists_canonicalFormII
  refine ⟨hcf₁.isMPUCanonicalForm, hcf₂.isMPUCanonicalForm, 8, by decide, by decide, ?_⟩
  have hre : reindexPhysical (Equiv.refl (Fin 2)).symm
      (padBond parityIdentityTensor 8 (by decide)) =
      padBond parityIdentityTensor 8 (by decide) := rfl
  rw [hre]
  have hleg0 : JoinedIn {W : MPOTensor 2 8 |
        IsMPU W ∧ IsInvariantUnderSymmetry rangeThreePathSymmetry W}
      (padBond parityIdentityTensor 8 (by decide)) (rangeThreeDiagonalPath 0) :=
    joinedIn_sameMPOSet_rangeThreeDiagonalPath_zero.mono fun X hX ↦
      isMPU_and_isInvariant_of_mpo_eq (fun _ hN ↦ hN) hX
        (isMPU_rangeThreeDiagonalPath 0) (isInvariantUnderSymmetry_rangeThreeDiagonalPath 0)
  have hmid : JoinedIn {W : MPOTensor 2 8 |
        IsMPU W ∧ IsInvariantUnderSymmetry rangeThreePathSymmetry W}
      (rangeThreeDiagonalPath 0) (rangeThreeDiagonalPath 1) :=
    ⟨⟨⟨rangeThreeDiagonalPath, continuous_rangeThreeDiagonalPath⟩, rfl, rfl⟩,
      fun p ↦ ⟨isMPU_rangeThreeDiagonalPath p, isInvariantUnderSymmetry_rangeThreeDiagonalPath p⟩⟩
  have hleg1 : JoinedIn {W : MPOTensor 2 8 |
        IsMPU W ∧ IsInvariantUnderSymmetry rangeThreePathSymmetry W}
      (rangeThreeDiagonalPath 1) (padBond pauliZTensor 8 (by decide)) :=
    joinedIn_sameMPOSet_rangeThreeDiagonalPath_one.mono fun X hX ↦
      isMPU_and_isInvariant_of_mpo_eq (fun _ hN ↦ hN) hX
        (isMPU_rangeThreeDiagonalPath 1) (isInvariantUnderSymmetry_rangeThreeDiagonalPath 1)
  exact hleg0.trans (hmid.trans hleg1)

/-- Their two-site blocks are also strictly equivalent under `rangeThreePathSymmetry.block 2`. -/
theorem strictlyEquivalentUnderSymmetry_blockOp_two_rangeThreePathSymmetry :
    StrictlyEquivalentUnderSymmetry (rangeThreePathSymmetry.block 2)
      (parityIdentityTensor.blockOp 2) (pauliZTensor.blockOp 2) (Equiv.refl _) := by
  obtain ⟨hcf₁, -⟩ := parityIdentityTensor_exists_canonicalFormII
  obtain ⟨hcf₂, -⟩ := pauliZTensor_exists_canonicalFormII
  obtain ⟨-, -, D', ha, hb, ⟨γ, hγ⟩⟩ := strictlyEquivalentUnderSymmetry_rangeThreePathSymmetry
  refine ⟨(hcf₁.blockOp 2 (by decide)).isMPUCanonicalForm,
    (hcf₂.blockOp 2 (by decide)).isMPUCanonicalForm, D', ha, hb, ?_⟩
  have hcont : Continuous fun t : unitInterval ↦ (γ t).blockOp 2 :=
    (MPTensor.continuous_blockOp 2).comp γ.continuous
  have hpad : ∀ {D₀ : ℕ} (W : MPOTensor 2 D₀) (h : D₀ ≤ D'),
      (padBond W D' h).blockOp 2 = padBond (W.blockOp 2) D' h := by
    intro D₀ W h
    funext ⟨i, j⟩
    simp only [MPTensor.blockOp_apply]
    have hmul : ∀ (l : List (Fin 2 × Fin 2)), l ≠ [] →
        Kraus.evalWord (padBond W D' h) l =
          bondInclusion D₀ D' h * Kraus.evalWord W l * (bondInclusion D₀ D' h)ᴴ := by
      intro l hl
      induction l with
      | nil => exact absurd rfl hl
      | cons a l ih =>
        cases l with
        | nil =>
          simp [Kraus.evalWord, padBond]
        | cons b bs =>
          nth_rewrite 1 [Kraus.evalWord_cons]
          nth_rewrite 2 [Kraus.evalWord_cons]
          rw [ih (List.cons_ne_nil b bs)]
          simp only [padBond, Matrix.mul_assoc]
          have hB : (bondInclusion D₀ D' h)ᴴ * bondInclusion D₀ D' h = 1 :=
            bondInclusion_conjTranspose_mul h
          rw [← Matrix.mul_assoc (bondInclusion D₀ D' h)ᴴ (bondInclusion D₀ D' h), hB,
            Matrix.one_mul]
    have hne : (List.ofFn fun k : Fin 2 ↦ (i k, j k)) ≠ [] := by simp
    exact hmul _ hne
  have hsrc : (γ 0).blockOp 2 =
      reindexPhysical (Equiv.refl (Fin 2 → Fin 2)).symm
        (padBond (parityIdentityTensor.blockOp 2) D' ha) := by
    rw [γ.source]
    exact hpad parityIdentityTensor ha
  have htgt : (γ 1).blockOp 2 = padBond (pauliZTensor.blockOp 2) D' hb := by
    rw [γ.target]
    exact hpad pauliZTensor hb
  exact ⟨⟨⟨fun t ↦ (γ t).blockOp 2, hcont⟩, hsrc, htgt⟩,
    fun t ↦ ⟨(hγ t).1.blockOp 2 (by decide), (hγ t).2.blockOp 2⟩⟩

end MPOTensor
