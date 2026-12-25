/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.SO3ProjectiveCohomology
import QICLean.Representation.TensorPower.Rpow

/-!
# Half-integer spins are projective representations of `SO(3)`

The representation of `SU(2)` of spin `n / 2` acts on the symmetric vectors in the `n`-th tensor
power of `ℂ²`. In the orthonormal basis of the normalized symmetric sums of the words with `k`
letters equal to one, `k = 0, …, n`, it is a continuous homomorphism from `SU(2)` to the unitary
matrices of size `n + 1`. Rotations about the third axis are diagonal with the weights
`n / 2 - k`, and only the scalar matrices commute with all of its values.

Since `-1` acts by `(-1) ^ n`, the representation gives a projective representation of `SO(3)`. Its
sign is `(-1) ^ n`: for integer spin it comes from a linear representation of `SO(3)`, and for
half-integer spin it does not.

The construction belongs in QICLean, next to `SpinCover.so3ProjectiveSign`.

* `SpinCover.spinRep`: the representation of spin `n / 2`.
* `SpinCover.so3ProjectiveSign_spinSO3Rep`: its sign as a projective representation of `SO(3)`.

Source: arXiv:2011.12127, Section III.A, `Papers/2011.12127/TN-Review-main.tex`, line 1106.
-/

public section

noncomputable section

open Matrix Finset TensorPower
open scoped Matrix

namespace SpinCover

local notation "SU(" D ")" => Matrix.specialUnitaryGroup (Fin D) ℂ
local notation "UGroup(" D ")" => Matrix.unitaryGroup (Fin D) ℂ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "PU(" D ")" => ProjectiveUnitaryGroup D

variable {n : ℕ}

/-- The number of letters equal to one. -/
private def weight (s : Fin n → Fin 2) : ℕ := #{j | s j = 1}

private theorem weight_lt (s : Fin n → Fin 2) : weight s < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

private theorem card_weight (k : ℕ) : #{s : Fin n → Fin 2 | weight s = k} = n.choose k := by
  rw [show n.choose k = #(powersetCard k (univ : Finset (Fin n))) by
    rw [card_powersetCard, card_univ, Fintype.card_fin]]
  refine card_bij' (fun s _ => ({j | s j = 1} : Finset (Fin n)))
    (fun T _ j => if j ∈ T then 1 else 0) ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hs).2⟩
  · intro T hT
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [weight] using (mem_powersetCard.mp hT).2
  · intro s _
    funext j
    have h : s j = 0 ∨ s j = 1 := by omega
    rcases h with h | h <;> simp [h]
  · intro T _
    ext j
    simp

/-- The normalized symmetric sums, as the columns of a matrix. -/
private def symBasis (n : ℕ) : Matrix (Fin n → Fin 2) (Fin (n + 1)) ℂ :=
  Matrix.of fun s k => if weight s = k then ((√(n.choose k : ℝ))⁻¹ : ℝ) else 0

private theorem inv_sqrt_choose_mul (k : Fin (n + 1)) :
    (n.choose k : ℂ) * ((((√(n.choose k : ℝ))⁻¹ : ℝ) : ℂ) * (((√(n.choose k : ℝ))⁻¹ : ℝ) : ℂ)) =
      1 := by
  have h : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h.le]
  push_cast
  exact mul_inv_cancel₀ (by exact_mod_cast h.ne')

private theorem symBasis_conjTranspose_mul_self : (symBasis n)ᴴ * symBasis n = 1 := by
  ext k l
  simp only [Matrix.mul_apply, conjTranspose_apply, symBasis, of_apply, Matrix.one_apply,
    apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal, ite_mul, zero_mul, mul_ite,
    mul_zero]
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true, ← ite_and, and_self]
    rw [← sum_filter, sum_const, card_weight, nsmul_eq_mul, inv_sqrt_choose_mul]
  · rw [ite_eq_right hkl]
    refine sum_eq_zero fun s _ => ?_
    split_ifs with h1 h2 <;> first | rfl | exact absurd (Fin.ext (h2.symm.trans h1)) hkl

/-- The number of ones determines a product over a word. -/
private theorem prod_word (v : Fin 2 → ℂ) (s : Fin n → Fin 2) :
    ∏ j, v (s j) = v 0 ^ (n - weight s) * v 1 ^ weight s := by
  have h1 (j) : v (s j) = if s j = 1 then v 1 else v 0 := by
    have h : s j = 0 ∨ s j = 1 := by omega
    rcases h with h | h <;> simp [h]
  simp only [h1]
  rw [prod_ite, prod_const, prod_const, mul_comm]
  congr 2
  have := card_filter_add_card_filter_not (s := univ) (fun j => s j = 1)
  rw [card_univ, Fintype.card_fin] at this
  rw [weight]
  omega

/-- The symmetric vectors are preserved by tensor powers. -/
private theorem symBasis_mul_conjTranspose_mul_tensorPow_mul (U : Matrix (Fin 2) (Fin 2) ℂ) :
    symBasis n * ((symBasis n)ᴴ * (tensorPow U * symBasis n)) = tensorPow U * symBasis n := by
  have hperm (π : Equiv.Perm (Fin n)) (s : Fin n → Fin 2) : weight (s ∘ π) = weight s :=
    card_equiv π fun j => by simp
  have hinv (π : Equiv.Perm (Fin n)) (s : Fin n → Fin 2) (l) :
      (tensorPow U * symBasis n : Matrix _ _ ℂ) (s ∘ π) l =
        (tensorPow U * symBasis n : Matrix _ _ ℂ) s l := by
    simp only [Matrix.mul_apply]
    refine Fintype.sum_equiv (π.symm.arrowCongr (Equiv.refl _)).symm _ _ fun t => ?_
    have h1 : (π.symm.arrowCongr (Equiv.refl (Fin 2))).symm t = t ∘ π.symm := by
      ext j; simp
    have h2 : symBasis n (t ∘ π.symm) l = symBasis n t l := by
      simp only [symBasis, of_apply, hperm]
    rw [h1, h2]
    congr 1
    simp only [tensorPow_apply]
    exact Fintype.prod_equiv π _ _ fun j => by simp
  have hconst (s t : Fin n → Fin 2) (l) (h : weight s = weight t) :
      (tensorPow U * symBasis n : Matrix _ _ ℂ) s l =
        (tensorPow U * symBasis n : Matrix _ _ ℂ) t l := by
    have e : ∀ c, {j // s j = c} ≃ {j // t j = c} := fun c => Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have h0 (r : Fin n → Fin 2) : #{j | r j = 0} + weight r = n := by
        have := card_filter_add_card_filter_not (s := univ) (fun j => r j = 0)
        rw [card_univ, Fintype.card_fin] at this
        rw [weight, show (univ.filter fun j => r j = 1) = univ.filter fun j => ¬ r j = 0 from
          filter_congr fun j _ => by omega]
        exact this
      have hs := h0 s
      have ht := h0 t
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · omega
      · exact h)
    have h1 : t ∘ Equiv.ofFiberEquiv e = s := funext fun j => Equiv.ofFiberEquiv_map e j
    rw [← h1, hinv]
  ext s l
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  have hP (t : Fin n → Fin 2) : (symBasis n * (symBasis n)ᴴ) s t =
      if weight t = weight s then ((((√(n.choose (weight s) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((√(n.choose (weight s) : ℝ))⁻¹ : ℝ) : ℂ)) else 0 := by
    rw [Matrix.mul_apply, sum_eq_single (⟨weight s, weight_lt s⟩ : Fin (n + 1))]
    · by_cases h : weight t = weight s <;> simp [symBasis, h]
    · intro k _ hk
      have : weight s ≠ k := fun h => hk (Fin.ext h.symm)
      simp [symBasis, this]
    · simp
  simp only [hP, ite_mul, zero_mul]
  rw [← sum_filter, sum_congr rfl (g := fun _ => ((((√(n.choose (weight s) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((√(n.choose (weight s) : ℝ))⁻¹ : ℝ) : ℂ)) * (tensorPow U * symBasis n : Matrix _ _ ℂ) s l)
        fun t ht => by rw [hconst t s l (mem_filter.mp ht).2], sum_const, card_weight, nsmul_eq_mul,
        ← mul_assoc, inv_sqrt_choose_mul ⟨weight s, weight_lt s⟩, one_mul]

/-- The matrix of a `2 × 2` matrix on the symmetric vectors. -/
private def symPower (n : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (symBasis n)ᴴ * (tensorPow U * symBasis n)

private theorem symPower_mul (U W : Matrix (Fin 2) (Fin 2) ℂ) :
    symPower n (U * W) = symPower n U * symPower n W := by
  conv_rhs => rw [symPower, symPower, Matrix.mul_assoc, Matrix.mul_assoc,
    symBasis_mul_conjTranspose_mul_tensorPow_mul]
  rw [symPower, tensorPow_mul, Matrix.mul_assoc]

/-- A diagonal matrix acts diagonally, with the entry `a ^ (n - k) * b ^ k`. -/
private theorem symPower_diagonal (a b : ℂ) :
    symPower n (diagonal ![a, b]) =
      diagonal fun k : Fin (n + 1) => a ^ (n - k : ℕ) * b ^ (k : ℕ) := by
  have h2 : diagonal (fun s : Fin n → Fin 2 => ∏ j, (![a, b] : Fin 2 → ℂ) (s j)) * symBasis n =
      symBasis n * diagonal fun k : Fin (n + 1) => a ^ (n - k : ℕ) * b ^ (k : ℕ) := by
    ext s k
    rw [diagonal_mul, mul_diagonal, prod_word, symBasis, of_apply]
    split_ifs with hk
    · rw [hk, mul_comm]
      rfl
    · simp
  rw [symPower, tensorPow_diagonal, h2, ← Matrix.mul_assoc, symBasis_conjTranspose_mul_self,
    Matrix.one_mul]

private theorem symPower_smul_one (c : ℂ) : symPower n (c • 1) = c ^ n • 1 := by
  have h : (c • 1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![c, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, symPower_diagonal, smul_one_eq_diagonal]
  congr 1
  funext k
  rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.isLt)]

private theorem symPower_conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (symPower n U)ᴴ = symPower n Uᴴ := by
  rw [symPower, symPower, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_tensorPow, Matrix.mul_assoc]

private theorem continuous_symPower : Continuous (symPower n) := by
  refine continuous_const.matrix_mul (Continuous.matrix_mul ?_ continuous_const)
  refine continuous_pi fun s => continuous_pi fun t => ?_
  simp only [tensorPow_apply]
  exact continuous_finsetProd _ fun j _ => continuous_id.matrix_elem _ _

/-- **The representation of `SU(2)` of spin `n / 2`**, on the symmetric vectors of the `n`-th tensor
power of `ℂ²`. Source: arXiv:2011.12127, line 1106. -/
def spinRep (n : ℕ) : SU(2) →* UGroup(n + 1) where
  toFun U := ⟨symPower n U.val, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, symPower_conjTranspose, ← symPower_mul,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp U.property.1]
    simpa using symPower_smul_one (n := n) 1⟩
  map_one' := Subtype.ext (by simpa using symPower_smul_one (n := n) 1)
  map_mul' U W := Subtype.ext (symPower_mul U.val W.val)

theorem continuous_spinRep (n : ℕ) : Continuous (spinRep n) :=
  Continuous.subtype_mk (continuous_symPower.comp continuous_subtypeVal) _

/-- The matrix `-1` acts by `(-1) ^ n`. -/
theorem spinRep_negOneSU2 (n : ℕ) :
    (spinRep n negOneSU2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = (-1 : ℂ) ^ n • 1 := by
  rw [← symPower_smul_one]
  change symPower n (-1) = _
  rw [neg_one_smul]

/-- **Weights.** The rotation `diag(e^{iθ/2}, e^{-iθ/2})` acts diagonally, with the weights
`n / 2 - k` for `k = 0, …, n`. -/
theorem spinRep_diagonal (n : ℕ) (θ : ℝ) {U : SU(2)}
    (hU : U.val = diagonal ![Complex.exp (Complex.I * θ / 2), Complex.exp (-(Complex.I * θ / 2))]) :
    (spinRep n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      diagonal fun k : Fin (n + 1) => Complex.exp (Complex.I * θ * (n / 2 - (k : ℕ))) := by
  change symPower n U.val = _
  rw [hU, symPower_diagonal]
  congr 1
  funext k
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
    Nat.cast_sub (Nat.lt_succ_iff.mp k.isLt)]
  congr 1
  ring

/-- **Irreducibility.** A matrix that commutes with all values of the representation of spin `n / 2`
is a scalar. -/
theorem eq_smul_one_of_forall_commute_spinRep {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hM : ∀ U, M * (spinRep n U).val = (spinRep n U).val * M) : M = M 0 0 • 1 := by
  have hoff (k l : Fin (n + 1)) (hkl : k ≠ l) : M k l = 0 := by
    have hlk : ((l : ℕ) : ℂ) - (k : ℕ) ≠ 0 := sub_ne_zero.mpr fun h =>
      hkl (Fin.ext (by exact_mod_cast h.symm))
    let θ : ℝ := Real.pi / ((l : ℕ) - (k : ℕ))
    let z : ℂ := Complex.exp (Complex.I * θ / 2)
    let W : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![z, Complex.exp (-(Complex.I * θ / 2))]
    have hz : star z = Complex.exp (-(Complex.I * θ / 2)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [map_ofNat, neg_div]
    have hzz : z * star z = 1 := by rw [hz, ← Complex.exp_add]; simp
    have hW : W ∈ specialUnitaryGroup (Fin 2) ℂ := by
      refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext i
        fin_cases i
        · simpa using hzz
        · have : star (Complex.exp (-(Complex.I * θ / 2))) = z := by rw [← hz, star_star]
          simpa [this, ← hz, mul_comm] using hzz
      · rw [det_diagonal, Fin.prod_univ_two]
        simpa [← hz] using hzz
    have h := congrFun (congrFun (hM ⟨W, hW⟩) k) l
    rw [spinRep_diagonal n θ rfl, mul_diagonal, diagonal_mul] at h
    have he : Complex.exp (Complex.I * θ * (n / 2 - (k : ℕ))) =
        -Complex.exp (Complex.I * θ * (n / 2 - (l : ℕ))) := by
      rw [show Complex.I * θ * (n / 2 - (k : ℕ)) =
        Complex.I * θ * (n / 2 - (l : ℕ)) + Real.pi * Complex.I by
          simp only [θ]
          push_cast
          field_simp
          ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [he, neg_mul, mul_comm (Complex.exp _), eq_neg_iff_add_eq_zero, ← two_mul] at h
    simpa [Complex.exp_ne_zero] using h
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]
  have hR : R ∈ specialUnitaryGroup (Fin 2) ℂ := by
    refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
    · simp only [R, det_fin_two_of]
      norm_num
  have hcol (k : Fin (n + 1)) : (spinRep n ⟨R, hR⟩).val k 0 ≠ 0 := by
    have h1 (s : Fin n → Fin 2) : (tensorPow R * symBasis n : Matrix _ _ ℂ) s 0 =
        (3 / 5 : ℂ) ^ (n - weight s) * (4 / 5 : ℂ) ^ weight s := by
      rw [Matrix.mul_apply, sum_eq_single (fun _ => 0)]
      · have h0 : weight (fun _ : Fin n => (0 : Fin 2)) = 0 := by simp [weight]
        rw [tensorPow_apply, prod_word (fun a => R a 0), symBasis, of_apply, h0]
        simp [R]
      · intro t _ ht
        have h0 : weight t ≠ 0 := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
          have hj1 : t j = 1 := by omega
          exact card_ne_zero_of_mem (mem_filter.mpr ⟨mem_univ j, hj1⟩)
        simp [symBasis, h0]
      · simp
    have h2 : (spinRep n ⟨R, hR⟩).val k 0 = (n.choose k : ℂ) * ((((√(n.choose k : ℝ))⁻¹ : ℝ) : ℂ) *
        ((3 / 5 : ℂ) ^ (n - k : ℕ) * (4 / 5 : ℂ) ^ (k : ℕ))) := by
      change ((symBasis n)ᴴ * (tensorPow R * symBasis n) : Matrix _ _ ℂ) k 0 = _
      rw [Matrix.mul_apply, ← card_weight, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      rw [h1, conjTranspose_apply, symBasis, of_apply]
      split_ifs with hs
      · rw [hs, Complex.star_def, Complex.conj_ofReal, card_weight]
      · simp
    have h : 0 < n.choose k := Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)
    have h' : (0 : ℝ) < √(n.choose k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h)
    rw [h2]
    refine mul_ne_zero (by exact_mod_cast h.ne') (mul_ne_zero ?_ (by positivity))
    exact_mod_cast (inv_pos.mpr h').ne'
  ext k l
  rw [Matrix.smul_apply, Matrix.one_apply]
  split_ifs with hkl
  · subst hkl
    have h := congrFun (congrFun (hM ⟨R, hR⟩) k) 0
    rw [Matrix.mul_apply, Matrix.mul_apply,
      sum_eq_single k (fun m _ hm => by rw [hoff k m hm.symm, zero_mul]) (by simp),
      sum_eq_single 0 (fun m _ hm => by rw [hoff m 0 hm, mul_zero]) (by simp), mul_comm] at h
    simpa using mul_left_cancel₀ (hcol k) h
  · simpa using hoff k l hkl

private theorem mk_spinRep_negOneSU2 (n : ℕ) :
    ((QuotientGroup.mk' (Subgroup.center (UGroup(n + 1)))).comp (spinRep n)) negOneSU2 = 1 := by
  change (QuotientGroup.mk (spinRep n negOneSU2) : PU(n + 1)) = 1
  rw [QuotientGroup.eq_one_iff, mem_center_unitaryGroup_iff]
  exact ⟨(-1 : Circle) ^ n, by rw [spinRep_negOneSU2]; simp⟩

/-- **The projective representation of `SO(3)` of spin `n / 2`.**
Source: arXiv:2011.12127, line 1106. -/
def spinSO3Rep (n : ℕ) : SO3 →* PU(n + 1) :=
  descendFromSU2 _ (mk_spinRep_negOneSU2 n)

theorem spinSO3Rep_spinHalfCoverSO3 (n : ℕ) (U : SU(2)) :
    spinSO3Rep n (spinHalfCoverSO3 U) = QuotientGroup.mk (spinRep n U) :=
  descendFromSU2_comp _ _ U

theorem continuous_spinSO3Rep (n : ℕ) : Continuous (spinSO3Rep n) :=
  continuous_descendFromSU2 _ _ (QuotientGroup.continuous_mk.comp (continuous_spinRep n))

/-- **Half-integer spins are projective.** The projective representation of `SO(3)` of spin `n / 2`
has sign `(-1) ^ n`. By `so3ProjectiveSign_eq_one_iff_exists_continuous_unitary_lift` it comes from
a continuous linear representation of `SO(3)` exactly if the spin is an integer.
Source: arXiv:2011.12127, line 1106. -/
theorem so3ProjectiveSign_spinSO3Rep (n : ℕ) :
    so3ProjectiveSign (spinSO3Rep n) (continuous_spinSO3Rep n) = (-1) ^ n := by
  let χ : SU(2) →* Circle :=
    { toFun := fun U => ⟨(spinRep n U).val.det, mem_sphere_zero_iff_norm.mpr
        (CStarRing.norm_of_mem_unitary (det_of_mem_unitary (spinRep n U).prop))⟩
      map_one' := Circle.ext (by simp)
      map_mul' := fun U W => Circle.ext (by
        rw [map_mul]
        exact det_mul _ _) }
  have hdet (U : SU(2)) : (spinRep n U).val.det = 1 := congrArg Subtype.val
    (su2_continuous_circle_hom_trivial χ (Continuous.subtype_mk
      (continuous_subtypeVal.comp (continuous_spinRep n)).matrix_det _) U)
  let F : SU(2) →* SU(n + 1) :=
    { toFun := fun U => ⟨(spinRep n U).val, (spinRep n U).prop, hdet U⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun U W => Subtype.ext (by simp) }
  have hF := so3ProjectiveLift_unique (spinSO3Rep n) (continuous_spinSO3Rep n) (F := F)
    (Continuous.subtype_mk (continuous_subtypeVal.comp (continuous_spinRep n)) _)
    fun U => (spinSO3Rep_spinHalfCoverSO3 n U).symm
  refine so3ProjectiveSign_eq_of_lift_negOne _ _ _ ?_
  rw [← hF]
  exact (spinRep_negOneSU2 n).trans (by simp)

end SpinCover
