/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Ising.IsingFusion
public import TNLean.MPS.Examples.KramersWannier.KramersWannierBimodule
public import TNLean.MPS.Examples.KramersWannier.KramersWannierSource
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TranslationFusion

/-!
# The Kramers–Wannier duality as an Ising symmetry that mixes with translations

On a chain of qubits the identity, the global spin flip `η` and the normalized duality kernel
`D = 2^{-L/2} K` have the Ising fusion rules up to translations: `D² = T⁻¹ (1 + η)` and
`D† = T D`, where `T` moves the chain by one site. The Ising rule `σ × σ = 1 + ψ` has the
dimension `d_σ = √2`, whose square is an integer, in accordance with weak integrality.

## Main results

* `KWExample.isMPOFusionUpToTranslation_kw`.
* `KWExample.shiftIndex_kwBlock_two`: the duality has index `-1/2`.
* `KWExample.two_dvd_of_isingFusion`: Ising symmetries require an even on-site dimension.
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor

open scoped Matrix

namespace KWExample

/-- The bond dimensions of the identity, the spin flip and the duality. -/
def kwDim : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2

/-- The tensors of the identity, the spin flip and the normalized duality. -/
def kwBlock : (a : Fin 3) → MPOTensor 2 (kwDim a)
  | 0 => z2Tensor 0
  | 1 => z2Tensor 1
  | 2 => (Real.sqrt 2 : ℂ)⁻¹ • kwTensor

/-- The number of sites by which the channels of `O_a O_b` are translated. -/
def kwShift (a b : Fin 3) : ℤ := if a = 2 ∧ b = 2 then -1 else 0

/-- The number of sites by which the adjoint of `O_a` is translated. -/
def kwAdjointShift (a : Fin 3) : ℤ := if a = 2 then 1 else 0

theorem translate_eq_translation {L : ℕ} [NeZero L] : translate L = translation 2 L (-1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [← conjTranspose_translation]
  ext c b
  have h := translation_natCast_mul_apply 1
    (1 : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ) b c
  rw [Matrix.mul_one, Nat.cast_one, Matrix.one_apply] at h
  rw [Matrix.conjTranspose_apply, h, translate, apply_ite star, star_one, star_zero]
  refine if_congr ?_ rfl rfl
  rw [eq_comm]
  refine Eq.congr_left (funext fun j => ?_)
  simp [finRotate_apply]

theorem kwBlock_two_mpo {L : ℕ} [NeZero L] :
    mpo (kwBlock 2) L = ((Real.sqrt 2 : ℂ)⁻¹) ^ L • mpo kwTensor L :=
  mpo_smul _ _ _

theorem isFusionRing_isingFusion : IsFusionRing IsingTwist.isingFusion 0 id where
  assoc := by decide +kernel
  isFusionUnit := IsingTwist.isFusionUnit_isingFusion
  dual_dual _ := rfl
  apply_unit := by decide +kernel
  dual_anti := by decide +kernel

/-- **The Kramers–Wannier symmetry.** The identity, the spin flip and the normalized duality
kernel form an Ising symmetry whose fusion involves the translation by one site. -/
theorem isMPOFusionUpToTranslation_kw :
    IsMPOFusionUpToTranslation kwBlock IsingTwist.isingFusion 0 id
      (fun a b _ _ => kwShift a b) kwAdjointShift where
  isFusionRing := isFusionRing_isingFusion
  isAdmissible a := by
    fin_cases a
    · exact .of_isNormal (z2Tensor_isNormal 0) one_pos
    · exact .of_isNormal (z2Tensor_isNormal 1) one_pos
    · have h := MPTensor.IsAdmissible.of_isNormal kwTensor_isNormal two_pos
      have h2 : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by simp
      obtain ⟨i, hi⟩ := h.exists_ne_zero
      exact ⟨isIrreducibleAction_smul h.isIrreducibleAction h2, i, smul_ne_zero h2 hi⟩
  mpo_unit L hL := mpo_z2Tensor_zero
  mpo_mul_mpo a b L hL := by
    have : NeZero L := ⟨hL.ne'⟩
    have hsum : ∑ c, ∑ _j : Fin (IsingTwist.isingFusion a b c),
        translation 2 L (kwShift a b) * mpo (kwBlock c) L =
        translation 2 L (kwShift a b) *
          ∑ c, (IsingTwist.isingFusion a b c : ℂ) • mpo (kwBlock c) L := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        Matrix.mul_smul]
    rw [hsum]
    have h0 : mpo (kwBlock 0) L = 1 := mpo_z2Tensor_zero
    have h1 : mpo (kwBlock 1) L = spinFlip L := mpo_z2Tensor_one
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.sum_univ_three, IsingTwist.isingFusion,
        TNLean.Algebra.IsingCrossing.Label.ofFin, TNLean.Algebra.IsingCrossing.fusionMultiplicity,
        kwShift, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, reduceCtorEq, ↓reduceIte,
        Fin.reduceEq, Nat.cast_one, Nat.cast_zero, one_smul, zero_smul, add_zero, zero_add,
        and_true, and_false, and_self, h0, h1, kwBlock_two_mpo, translation_zero, Matrix.one_mul,
        Matrix.mul_one,
        spinFlip_mul_self, Matrix.mul_smul, Matrix.smul_mul, spinFlip_mul_kwTensor_mpo,
        kwTensor_mpo_mul_spinFlip]
    have hK : mpo kwTensor L * mpo kwTensor L =
        translate L * ((2 : ℂ) ^ L • (1 + spinFlip L)) := by
      rw [← kwTensor_mpo_transpose_mul, kwTensor_mpo_transpose_eq_transpose_translate_mul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, translate_mul_transpose, Matrix.one_mul]
    rw [hK, translate_eq_translation, Matrix.mul_smul, smul_smul, smul_smul, ← mul_pow, ← mul_pow,
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    simp
  conjTranspose_mpo a L hL := by
    have : NeZero L := ⟨hL.ne'⟩
    fin_cases a
    · change (mpo (z2Tensor 0) L)ᴴ = translation 2 L 0 * mpo (z2Tensor 0) L
      rw [mpo_z2Tensor_zero, translation_zero, Matrix.mul_one, Matrix.conjTranspose_one]
    · change (mpo (z2Tensor 1) L)ᴴ = translation 2 L 0 * mpo (z2Tensor 1) L
      rw [mpo_z2Tensor_one, translation_zero, Matrix.one_mul]
      ext a b
      simp only [Matrix.conjTranspose_apply, spinFlip, apply_ite star, star_one, star_zero]
      exact if_congr (by rw [eq_comm, flipConfig_eq_iff]) rfl rfl
    · change (mpo (kwBlock 2) L)ᴴ = translation 2 L 1 * mpo (kwBlock 2) L
      rw [kwBlock_two_mpo, Matrix.conjTranspose_smul, kwTensor_mpo_conjTranspose,
        kwTensor_mpo_transpose_eq_transpose_translate_mul, Matrix.mul_smul]
      congr 1
      · simp [← Complex.ofReal_inv]
      · have h : translate L * translation 2 L 1 = 1 := by
          rw [translate_eq_translation, translation_neg_mul_self]
        rw [← Matrix.mul_one (translate L)ᵀ, ← h, ← Matrix.mul_assoc (translate L)ᵀ,
          transpose_translate_mul, Matrix.one_mul]

/-- **The index of the Kramers–Wannier duality.** The duality has index `-1/2`: it is half a lattice
translation. -/
theorem shiftIndex_kwBlock_two : shiftIndex (kwBlock 2) = -1 / 2 := by
  have h0 := isMPOFusionUpToTranslation_kw.shift_add_shiftIndex one_lt_two
    (a := 0) (b := 0) (c := 0) ⟨0, by decide⟩
  have h2 := isMPOFusionUpToTranslation_kw.shift_add_shiftIndex one_lt_two
    (a := 2) (b := 2) (c := 0) ⟨0, by decide⟩
  norm_num [kwShift] at h0 h2
  linarith

/-- The square of the dimension of the noninvertible Ising label. -/
theorem sq_perronFrobeniusDim_ising :
    perronFrobeniusDim IsingTwist.isingFusion 2 ^ 2 = (↑(2 : ℕ) : ℝ) := by
  have hχ := isFusionRing_isingFusion.isFusionCharacter_perronFrobeniusDim
  have h1 := hχ.2 1 1
  have h2 := hχ.2 2 2
  simp only [Fin.sum_univ_three, isFusionRing_isingFusion.perronFrobeniusDim_unit,
    show IsingTwist.isingFusion 1 1 0 = 1 by decide,
    show IsingTwist.isingFusion 1 1 1 = 0 by decide,
    show IsingTwist.isingFusion 1 1 2 = 0 by decide,
    show IsingTwist.isingFusion 2 2 0 = 1 by decide,
    show IsingTwist.isingFusion 2 2 1 = 1 by decide,
    show IsingTwist.isingFusion 2 2 2 = 0 by decide,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at h1 h2
  have h3 : perronFrobeniusDim IsingTwist.isingFusion 1 = 1 := by
    nlinarith [isFusionRing_isingFusion.perronFrobeniusDim_pos 1]
  rw [sq, h2, h3]
  norm_num

/-- **The local dimension of the Ising symmetry.** If the Ising fusion rules are realized by matrix
product operators, up to arbitrary quantum cellular automata, then the on-site dimension is even. In
particular chains of qutrits have no Kramers–Wannier duality. -/
theorem two_dvd_of_isingFusion {d : ℕ} [NeZero d] {χ : Fin 3 → ℕ} {O : ∀ a, MPOTensor d (χ a)}
    {χU : ∀ a b c, Fin (IsingTwist.isingFusion a b c) → ℕ}
    {U : ∀ a b c j, MPOTensor d (χU a b c j)} {χV : Fin 3 → ℕ} {V : ∀ a, MPOTensor d (χV a)}
    (h : IsMPOFusionUpToQCA O IsingTwist.isingFusion 0 id U V) : 2 ∣ d := by
  exact h.dvd_of_odd_multiplicity sq_perronFrobeniusDim_ising Nat.prime_two (by simp)

end KWExample
