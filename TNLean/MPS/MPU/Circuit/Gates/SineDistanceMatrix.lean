/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import TNLean.MPS.MPU.Circuit.Gates.RankTwoSchmidtSectors
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The sine matrix of a positive defect

The cosine of a difference gives a diagonal operator whose positive defect
has sine entries. A second difference of the sine rows isolates a single
coordinate, and the two boundary rows give the endpoint coordinates.
The resulting sine coefficient matrix has full rank.

Source: "Positive defects and signed completions" in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix

namespace MPUCircuit

private theorem sin_abs_second_difference (h z : ℝ) (hz : z = 0 ∨ 1 ≤ |z|) :
    Real.sin (h * |z - 1|) + Real.sin (h * |z + 1|) -
        (2 * Real.cos h) * Real.sin (h * |z|) =
      if z = 0 then 2 * Real.sin h else 0 := by
  rcases hz with rfl | hz
  · simp [two_mul]
  · by_cases hpos : 0 ≤ z
    · have h₁ : 1 ≤ z := by simpa [abs_of_nonneg hpos] using hz
      rw [abs_of_nonneg hpos, abs_of_nonneg (by linarith : 0 ≤ z - 1),
        abs_of_nonneg (by linarith : 0 ≤ z + 1), mul_sub, mul_add, mul_one,
        Real.sin_sub, Real.sin_add, ite_eq_right (by linarith)]
      ring
    · have h₁ : z ≤ -1 := by
        rw [abs_of_neg (lt_of_not_ge hpos)] at hz
        linarith
      rw [abs_of_nonpos (by linarith : z ≤ 0), abs_of_nonpos (by linarith : z - 1 ≤ 0),
        abs_of_nonpos (by linarith : z + 1 ≤ 0), ite_eq_right (by linarith)]
      rw [show h * -(z - 1) = h * (-z) + h by ring,
        show h * -(z + 1) = h * (-z) - h by ring, Real.sin_add, Real.sin_sub]
      ring

/-- The matrix of sines of scaled distances between consecutive indices. -/
noncomputable def sineDistanceMatrix (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ Real.sin (h * |(i.val : ℝ) - (j.val : ℝ)|)

private theorem sineDistanceMatrix_row_difference {n : ℕ} (h : ℝ) (i j : Fin n)
    (hi : 0 < i.val) (hin : i.val + 1 < n) :
    sineDistanceMatrix n h ⟨i.val - 1, by omega⟩ j +
        sineDistanceMatrix n h ⟨i.val + 1, hin⟩ j -
      (2 * Real.cos h) * sineDistanceMatrix n h i j =
      if i = j then 2 * Real.sin h else 0 := by
  have hsep : (i.val : ℝ) - j.val = 0 ∨ 1 ≤ |(i.val : ℝ) - j.val| := by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · right
      have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · left
      simp [heq]
    · right
      have h : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hsub : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hi
  have hzero : (i.val : ℝ) - j.val = 0 ↔ i = j := by
    constructor
    · intro heq
      exact Fin.ext (by exact_mod_cast sub_eq_zero.mp heq)
    · rintro rfl
      exact sub_self _
  change Real.sin (h * |((i.val - 1 : ℕ) : ℝ) - j.val|) +
      Real.sin (h * |((i.val + 1 : ℕ) : ℝ) - j.val|) -
      (2 * Real.cos h) * Real.sin (h * |(i.val : ℝ) - j.val|) = _
  rw [hsub, Nat.cast_add, Nat.cast_one, sub_right_comm (i.val : ℝ) 1 j.val,
    show (i.val : ℝ) + 1 - j.val = ((i.val : ℝ) - j.val) + 1 by ring]
  simpa only [hzero] using sin_abs_second_difference h ((i.val : ℝ) - j.val) hsep

/-- The sine matrix is invertible when the step and end-to-end sines are nonzero. -/
theorem sineDistanceMatrix_isUnit (n : ℕ) (h : ℝ) (hs : Real.sin h ≠ 0)
    (hEnd : Real.sin (h * (n + 1)) ≠ 0) : IsUnit (sineDistanceMatrix (n + 2) h) := by
  let K := sineDistanceMatrix (n + 2) h
  change IsUnit K
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective K.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  have hmid (i : Fin (n + 2)) (hi : 0 < i.val) (hin : i.val + 1 < n + 2) :
      v i = 0 := by
    let l : Fin (n + 2) := ⟨i.val - 1, by omega⟩
    let r : Fin (n + 2) := ⟨i.val + 1, hin⟩
    have hadd : ∑ j, (K l j + K r j - (2 * Real.cos h) * K i j) * v j = 0 := by
      simp only [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      change (K *ᵥ v) l + (K *ᵥ v) r - 2 * (Real.cos h * (K *ᵥ v) i) = 0
      simp [hv]
    have hentry (j : Fin (n + 2)) :
        K l j + K r j - (2 * Real.cos h) * K i j =
          if i = j then 2 * Real.sin h else 0 :=
      sineDistanceMatrix_row_difference h i j hi hin
    simp_rw [hentry, ite_mul, zero_mul] at hadd
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)] at hadd
    exact (mul_eq_zero.mp hadd).resolve_left (mul_ne_zero (by norm_num) hs)
  have hendpoint (i j : Fin (n + 2)) (hij : K i j ≠ 0)
      (hother : ∀ l : Fin (n + 2), l ≠ i → l ≠ j → v l = 0) : v j = 0 := by
    have he := congrFun hv i
    change ∑ l, K i l * v l = 0 at he
    rw [Finset.sum_eq_single j] at he
    · exact (mul_eq_zero.mp he).resolve_left hij
    · intro l _ hlj
      by_cases hli : l = i
      · subst l
        simp [K, sineDistanceMatrix]
      · simp [hother l hli hlj]
    · simp
  let r := Fin.last (n + 1)
  have hother (l : Fin (n + 2)) (h0 : l ≠ 0) (hr : l ≠ r) : v l = 0 := by
    have hpos : 0 < l.val := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
    have hne : l.val ≠ n + 1 := fun he ↦ hr (Fin.ext he)
    exact hmid l hpos (by omega)
  have he : K 0 r = Real.sin (h * (n + 1)) := by
    simp only [K, sineDistanceMatrix, r, Fin.val_zero, Fin.val_last, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  have he' : K r 0 = K 0 r := by
    simp only [K, sineDistanceMatrix, abs_sub_comm]
  have hvR : v r = 0 := hendpoint 0 r (he.symm ▸ hEnd) hother
  have hv0 : v 0 = 0 :=
    hendpoint r 0 (he'.symm ▸ he.symm ▸ hEnd) fun l hr h0 ↦ hother l h0 hr
  funext l
  rcases eq_or_ne l 0 with rfl | h0
  · exact hv0
  rcases eq_or_ne l r with rfl | hr
  · exact hvR
  · exact hother l h0 hr

/-- Invertibility for step size `π / (2q)` on a grid of size `q = n + 2`. -/
theorem sineDistanceMatrix_pi_over_two_size_isUnit (n : ℕ) :
    IsUnit (sineDistanceMatrix (n + 2) (Real.pi / (2 * (n + 2)))) := by
  let h := Real.pi / (2 * (n + 2))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnπ : (0 : ℝ) ≤ n * Real.pi := mul_nonneg hn Real.pi_pos.le
  have hdenom : (0 : ℝ) < 2 * (n + 2) := by positivity
  have hpos : 0 < h := div_pos Real.pi_pos hdenom
  have hlt : h < Real.pi := (div_lt_iff₀ hdenom).mpr (by linarith [Real.pi_pos])
  have hend_pos : 0 < h * (n + 1) := by positivity
  have hend_lt : h * (n + 1) < Real.pi := by
    change Real.pi / (2 * (n + 2)) * (n + 1) < Real.pi
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    linarith [Real.pi_pos]
  exact sineDistanceMatrix_isUnit n h
    (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    (Real.sin_pos_of_pos_of_lt_pi hend_pos hend_lt).ne'

/-- On the nonnegative sine arc, the sine entry equals the positive cosine defect. -/
theorem sin_mul_abs_eq_sqrt_defect {h t : ℝ} (hh : 0 ≤ h)
    (ht : h * |t| ≤ Real.pi) :
    Real.sin (h * |t|) = Real.sqrt (1 - Real.cos (h * t) ^ 2) := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hh (abs_nonneg t)) ht
  have hcos : Real.cos (h * |t|) = Real.cos (h * t) := by
    conv_lhs => rw [← abs_of_nonneg hh, ← abs_mul, Real.cos_abs]
  rw [← hcos, ← Real.sin_sq, Real.sqrt_sq hsin]

/-- The coefficient matrix of the sine defect retains full rank over `ℂ`. -/
theorem rank_ofReal_sineDistanceMatrix_pi_over_two_size (n : ℕ) :
    Matrix.rank ((sineDistanceMatrix (n + 2) (Real.pi / (2 * (n + 2)))).map Complex.ofReal) =
      n + 2 := by
  let M := sineDistanceMatrix (n + 2) (Real.pi / (2 * (n + 2)))
  have hM : IsUnit M := sineDistanceMatrix_pi_over_two_size_isUnit n
  have hdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hc : IsUnit (M.map Complex.ofReal) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (Complex.ofRealHom.mapMatrix M).det ≠ 0
    rw [← Complex.ofRealHom.map_det M]
    exact Complex.ofReal_ne_zero.mpr hdet
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit (M.map Complex.ofReal) hc

/-- The diagonal positive defect of the cosine difference has full operator
Schmidt rank across the two grid coordinates. The grid has size `q = n + 2`
and step `π / (2q)`, as in "Positive defects and signed completions" in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem operatorSchmidtRank_diagonal_cosineDefect (n : ℕ) :
    let h : ℝ := Real.pi / (2 * (n + 2))
    Matrix.operatorSchmidtRank (Matrix.diagonal (fun p : Fin (n + 2) × Fin (n + 2) ↦
      (Real.sqrt (1 - Real.cos (h * ((p.1.val : ℝ) - p.2.val)) ^ 2) : ℂ))) = n + 2 := by
  intro h
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.of fun i j ↦
    (Real.sqrt (1 - Real.cos (h * ((i.val : ℝ) - j.val)) ^ 2) : ℂ)
  change Matrix.operatorSchmidtRank (Matrix.diagonal fun p ↦ M p.1 p.2) = n + 2
  rw [Matrix.operatorSchmidtRank_diagonal_prod M]
  have hdenom : (0 : ℝ) < 2 * (n + 2) := by positivity
  have hnonneg : 0 ≤ h := (div_pos Real.pi_pos hdenom).le
  have hend : h * (n + 1) ≤ Real.pi := by
    change Real.pi / (2 * (n + 2)) * (n + 1) ≤ Real.pi
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
    linarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le]
  have hM : M = (sineDistanceMatrix (n + 2) h).map Complex.ofReal := by
    ext i j
    have hi : (i.val : ℝ) ≤ n + 1 := by exact_mod_cast (show i.val ≤ n + 1 by omega)
    have hj : (j.val : ℝ) ≤ n + 1 := by exact_mod_cast (show j.val ≤ n + 1 by omega)
    have hi₀ : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj₀ : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have habs : |(i.val : ℝ) - j.val| ≤ n + 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    have hangle := (mul_le_mul_of_nonneg_left habs hnonneg).trans hend
    exact congrArg Complex.ofReal (sin_mul_abs_eq_sqrt_defect hnonneg hangle).symm
  rw [hM]
  exact rank_ofReal_sineDistanceMatrix_pi_over_two_size n

/-- The diagonal cosine of a difference has Schmidt rank two when the first two angles differ
by a step with nonzero sine. See "Positive defects and signed completions" in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem operatorSchmidtRank_diagonal_cosineDifference (n : ℕ) {h : ℝ} (hs : Real.sin h ≠ 0) :
    Matrix.operatorSchmidtRank (Matrix.diagonal (fun p : Fin (n + 2) × Fin (n + 2) ↦
      (Real.cos (h * ((p.1.val : ℝ) - p.2.val)) : ℂ))) = 2 := by
  let C : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.of fun i j ↦
    (Real.cos (h * ((i.val : ℝ) - j.val)) : ℂ)
  change Matrix.operatorSchmidtRank (Matrix.diagonal fun p ↦ C p.1 p.2) = 2
  rw [Matrix.operatorSchmidtRank_diagonal_prod C]
  let L : Matrix (Fin (n + 2)) (Fin 2) ℂ :=
    fun i ↦ ![(Real.cos (h * (i.val : ℝ)) : ℂ), (Real.sin (h * (i.val : ℝ)) : ℂ)]
  have hC : C = L * Lᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (↑(Real.cos (h * ((i.val : ℝ) - j.val))) : ℂ) =
      (↑(Real.cos (h * (i.val : ℝ))) : ℂ) * ↑(Real.cos (h * (j.val : ℝ))) +
      (↑(Real.sin (h * (i.val : ℝ))) : ℂ) * ↑(Real.sin (h * (j.val : ℝ)))
    rw [mul_sub]
    exact_mod_cast Real.cos_sub (h * (i.val : ℝ)) (h * (j.val : ℝ))
  apply le_antisymm
  · rw [hC]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width L)
  let e : Fin 2 → Fin (n + 2) := Fin.castLE (by omega)
  let B := C.submatrix e e
  have hdet : B.det = (Real.sin h : ℂ) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [B, C, e, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, Real.cos_zero,
      Complex.ofReal_one, mul_one, zero_sub, mul_neg, Real.cos_neg, sub_zero, ← pow_two]
    have h1 : ((1 : ℂ) - (Real.cos h : ℂ) ^ 2) = ((1 - Real.cos h ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [one_pow, h1, ← Real.sin_sq h]
    push_cast; rfl
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr (hdet ▸ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs)))
  have hB_le := Matrix.rank_submatrix_le_of_finite_width C e e
  change B.rank ≤ C.rank at hB_le
  rwa [Matrix.rank_of_isUnit B hB, Fintype.card_fin] at hB_le

/-- The signed completion from the cosine and sine of the same diagonal angle is unitary.
See "Positive defects and signed completions" in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem fromBlocks_diagonal_cos_sin_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) :
    let E := Matrix.diagonal (fun i ↦ (Real.cos (θ i) : ℂ))
    let F := Matrix.diagonal (fun i ↦ (Real.sin (θ i) : ℂ))
    Matrix.fromBlocks E (-F) F E ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ := by
  intro E F
  have hE : Eᴴ = E := by
    dsimp only [E]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hF : Fᴴ = F := by
    dsimp only [F]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hcomm : E * F = F * E := by
    simp only [E, F, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hsq : E * E + F * F = 1 := by
    dsimp only [E, F]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    let c : ι → ℂ := fun i ↦ (Real.cos (θ i) : ℂ) * Real.cos (θ i)
    let s : ι → ℂ := fun i ↦ (Real.sin (θ i) : ℂ) * Real.sin (θ i)
    change Matrix.diagonal c + Matrix.diagonal s = 1
    rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1
    funext i
    dsimp only [c, s]
    exact_mod_cast (by simpa only [pow_two] using Real.cos_sq_add_sin_sq (θ i))
  have hsq' : F * F + E * E = 1 := (add_comm _ _).trans hsq
  apply Matrix.mem_unitaryGroup_iff.mpr
  change Matrix.fromBlocks E (-F) F E * (Matrix.fromBlocks E (-F) F E)ᴴ = 1
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg, hE, hF,
    Matrix.fromBlocks_multiply]
  simp [mul_neg, neg_mul, hcomm, hsq, hsq', Matrix.fromBlocks_one]

end MPUCircuit
