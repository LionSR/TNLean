/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Homogeneity
public import TNLean.MPS.FundamentalTheorem.Arbitrary.RankDensity
public import TNLean.MPS.CanonicalForm.SimpleMPU.GroupRepresentation
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Regular operator tensors and the homogeneity of the index

An irreducible operator tensor `A` is *regular* if its periodic operators are bounded and of
nonvanishing Hilbert–Schmidt density, and `O_L(A) O_L(A)†` and `O_L(A)† O_L(A)` are sums of
operators of irreducible tensors of nonvanishing density. The tensors of a noninvertible symmetry
are regular, and regularity is preserved by multiplication with matrix product unitaries.

For a regular tensor let `ρ(A)` and `λ(A)` be the rank densities of `A` and of the adjoint tensor.
If `A`, `B` and a constituent `c` of the product `A B` are regular, then

`ρ(c) λ(A) λ(B) = λ(c) ρ(A) ρ(B)`:

the index `ρ / λ` is the same for all fusion channels and multiplicative.

## Main definitions

* `MPOTensor.HasRegularBlocks`, `MPOTensor.IsRegular`.

## Main results

* `MPOTensor.IsRegular.exists_stringEnds`.
* `MPOTensor.IsRegular.rankDensity_mul_eq`: homogeneity of the index.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Matrix

open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor

variable {d D D₁ D₂ D₃ : ℕ}

/-! ### The zigzag constant does not vanish -/

theorem IsZigzag.ne_zero [NeZero d] [NeZero D] {A : MPOTensor d D}
    {X Y : Matrix (Fin D) (Fin D) ℂ} {κ : ℂ} (h : IsZigzag A X Y κ)
    (hX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X) (hXY : (X * Y).trace ≠ 0) : κ ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk⟩ := h
  set M := openGram A X k * (Y ⊗ₖ 1) with hM
  have h1 : M * openGram A X k = 0 := by
    rw [openGram, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk k le_rfl, zero_smul, Matrix.zero_mul,
      Matrix.zero_mul]
  have h2 : IsNilpotent M := ⟨2, by
    rw [sq]
    conv_lhs => rw [hM, ← hM, ← Matrix.mul_assoc, h1, Matrix.zero_mul]⟩
  have h3 := (Matrix.isNilpotent_trace_of_isNilpotent h2).eq_zero
  rw [trace_openGram_mul A hX] at h3
  exact mul_ne_zero (pow_ne_zero k (by exact_mod_cast NeZero.ne d)) hXY h3

/-! ### Regular tensors -/

/-- The operators `M_L` are sums of the periodic operators of irreducible tensors of nonvanishing
density. -/
def HasRegularBlocks (M : ∀ L, Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) : Prop :=
  ∃ (r : ℕ) (D' : Fin r → ℕ) (C : ∀ s, MPOTensor d (D' s)),
    (∀ s, (C s).IsAdmissible) ∧ (∀ s, ¬ HasVanishingDensity (C s)) ∧
      ∀ L, 0 < L → M L = ∑ s, mpo (C s) L

open scoped Matrix.Norms.L2Operator in
/-- **Regular operator tensors.** -/
structure IsRegular (A : MPOTensor d D) : Prop where
  isAdmissible : A.IsAdmissible
  exists_norm_le : ∃ K : ℝ, ∀ L, 0 < L → ‖mpo A L‖ ≤ K
  not_hasVanishingDensity : ¬ HasVanishingDensity A
  left : HasRegularBlocks fun L => mpo A L * (mpo A L)ᴴ
  right : HasRegularBlocks fun L => (mpo A L)ᴴ * mpo A L

theorem HasVanishingDensity.physicalAdjointTensor {A : MPOTensor d D}
    (h : HasVanishingDensity (physicalAdjointTensor A)) : HasVanishingDensity A := by
  refine h.congr fun L => ?_
  rw [Finset.sum_comm]
  simp only [mpo_physicalAdjointTensor, norm_star]

/-- The adjoint of a regular tensor is regular. -/
theorem IsRegular.physicalAdjointTensor {A : MPOTensor d D} (h : IsRegular A) :
    IsRegular (physicalAdjointTensor A) where
  isAdmissible := h.isAdmissible.physicalAdjointTensor
  exists_norm_le := by
    simpa only [mpo_physicalAdjointTensor_eq_conjTranspose,
      Matrix.l2_opNorm_conjTranspose] using h.exists_norm_le
  not_hasVanishingDensity h0 := h.not_hasVanishingDensity h0.physicalAdjointTensor
  left := by
    simpa only [mpo_physicalAdjointTensor_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose] using h.right
  right := by
    simpa only [mpo_physicalAdjointTensor_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose] using h.left

namespace IsRegular

variable {A : MPOTensor d D}

theorem isBounded (h : IsRegular A) : IsBounded A := by
  obtain ⟨K, hK⟩ := h.exists_norm_le
  exact exists_opNorm_openOp_le h.isAdmissible hK

variable [NeZero d]

theorem isTight (h : IsRegular A) : IsTight (mulTensor A (MPOTensor.physicalAdjointTensor A)) ∧
    IsTight (bondTranspose (mulTensor A (MPOTensor.physicalAdjointTensor A))) := by
  obtain ⟨r, D', C, hC, hd, hsum⟩ := h.left
  exact isTight_of_forall_mpo_eq_sum hC hd fun L hL => by
    rw [mpo_mulTensor, mpo_physicalAdjointTensor_eq_conjTranspose, ← hsum L hL]

theorem isLeftLocalized (h : IsRegular A) {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X) : IsLeftLocalized A X := by
  obtain ⟨c, hc⟩ := h.isBounded
  exact MPOTensor.isLeftLocalized hc h.isTight.1 hX

theorem isLeftLocalized_daggerTensor (h : IsRegular A) {Y : Matrix (Fin D) (Fin D) ℂ}
    (hY : ∑ p, (A p)ᴴ * Y * A p = (d : ℂ) • Y) : IsLeftLocalized (daggerTensor A) Y := by
  obtain ⟨c, hc⟩ := h.isBounded
  refine MPOTensor.isLeftLocalized (fun n => (norm_openOp_daggerTensor A n).trans (hc n)) ?_
    ((sum_daggerTensor_mul_mul A Y).trans hY)
  have h1 := h.physicalAdjointTensor.isTight.2
  rw [physicalAdjointTensor_physicalAdjointTensor] at h1
  convert h1 using 1
  ext ⟨i, j⟩ a b
  simp [daggerTensor, bondTranspose, mulTensor_apply, Matrix.sum_apply]

open scoped Matrix.Norms.L2Operator in
theorem exists_fixed (h : IsRegular A) : ∃ X Y : Matrix (Fin D) (Fin D) ℂ, X.PosDef ∧ Y.PosDef ∧
    ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X ∧ ∑ p, (A p)ᴴ * Y * A p = (d : ℂ) • Y := by
  obtain ⟨K, hK⟩ := h.exists_norm_le
  have hK' : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 ≤ K ^ 2 * (d : ℝ) ^ L := fun L hL =>
    (sum_norm_sq_apply_le (hK L hL)).trans (by simp)
  obtain ⟨X, hX, hX'⟩ := exists_posDef_sum_mul_mul_conjTranspose h.isAdmissible hK'
    h.not_hasVanishingDensity
  obtain ⟨Y, hY, hY'⟩ := exists_posDef_sum_conjTranspose_mul_mul h.isAdmissible hK'
    h.not_hasVanishingDensity
  exact ⟨X, Y, hX, hY, hX', hY'⟩

/-- **String ends of a regular tensor.** The constants satisfy `κ ρ(A) = κ' λ(A) = tr (X Y)`. -/
theorem exists_stringEnds (h : IsRegular A) : ∃ S : StringEnds A,
    ∑ p, A p * S.X * (A p)ᴴ = (d : ℂ) • S.X ∧ ∑ p, (A p)ᴴ * S.Y * A p = (d : ℂ) • S.Y ∧
      S.κ ≠ 0 ∧ S.κ' ≠ 0 ∧ 0 < rankDensity A ∧
      S.κ * rankDensity A = S.κ' * rankDensity (MPOTensor.physicalAdjointTensor A) := by
  have : NeZero D := ⟨(dim_pos_of_exists_ne_zero h.isAdmissible.exists_ne_zero).ne'⟩
  obtain ⟨X, Y, hX, hY, hX', hY'⟩ := h.exists_fixed
  have cX : ∑ p, MPOTensor.physicalAdjointTensor A p * conjMat X *
      (MPOTensor.physicalAdjointTensor A p)ᴴ = (d : ℂ) • conjMat X := by
    rw [← sum_gramEnd, sum_gramEnd_physicalAdjointTensor, sum_gramEnd, hX']
    ext; simp
  have cY : ∑ p, (MPOTensor.physicalAdjointTensor A p)ᴴ * conjMat Y *
      MPOTensor.physicalAdjointTensor A p = (d : ℂ) • conjMat Y := by
    rw [← sum_gramEnd_daggerTensor, daggerTensor_physicalAdjointTensor,
      sum_gramEnd_physicalAdjointTensor, sum_gramEnd_daggerTensor, hY']
    ext; simp
  obtain ⟨κ, hκ⟩ := exists_isZigzag h.isAdmissible (h.isLeftLocalized hX')
    (h.isLeftLocalized_daggerTensor hY').isRightLocalized
  obtain ⟨κ', hκ'⟩ := exists_isZigzag h.physicalAdjointTensor.isAdmissible
    (h.physicalAdjointTensor.isLeftLocalized cX)
    (h.physicalAdjointTensor.isLeftLocalized_daggerTensor cY).isRightLocalized
  have htr : 0 < (X * Y).trace :=
    hX.trace_mul_pos_of_posSemidef_of_ne_zero hY.posSemidef fun h0 => by
      simpa [h0] using hY.isUnit
  have htr' : (conjMat X * conjMat Y).trace = (X * Y).trace := by
    rw [← conjMat_mul]
    exact (AddMonoidHom.map_trace (starRingEnd ℂ) (X * Y)).symm.trans
      (Complex.conj_eq_iff_im.2 (Complex.pos_iff.1 htr).2.symm)
  have h1 := hκ.ne_zero hX' htr.ne'
  have h2 := hκ'.ne_zero cX (htr' ▸ htr.ne')
  have e1 := hκ.mul_rankDensity h1 hX'
  have e2 := hκ'.mul_rankDensity h2 cX
  refine ⟨⟨X, Y, κ, κ', h.isBounded, hX, hY, h.isLeftLocalized hX',
    h.isLeftLocalized_daggerTensor hY', hκ, h.physicalAdjointTensor.isLeftLocalized cX,
    h.physicalAdjointTensor.isLeftLocalized_daggerTensor cY, hκ'⟩, hX', hY', h1, h2, ?_, ?_⟩
  · refine lt_of_le_of_ne (rankDensity_nonneg A) fun h0 => htr.ne' ?_
    rw [← e1, ← h0, Complex.ofReal_zero, mul_zero]
  · rw [e1, e2, htr']

theorem rankDensity_pos (h : IsRegular A) : 0 < rankDensity A := by
  obtain ⟨-, -, -, -, -, h, -⟩ := h.exists_stringEnds
  exact h

/-- The rank density of a regular tensor is an integer divided by a power of the on-site
dimension. -/
theorem exists_rankDensity_eq_div (h : IsRegular A) :
    ∃ m k : ℕ, rankDensity A = (m : ℝ) / (d : ℝ) ^ k := by
  obtain ⟨X, -, hX, -, hX', -⟩ := h.exists_fixed
  obtain ⟨c, hc⟩ := h.isBounded
  obtain ⟨k, hk⟩ := exists_forall_rank_openOp_succ hc h.isTight.1 hX hX'
  exact ⟨_, k, rankDensity_eq_of_forall_rank hk⟩

/-- **Homogeneity of the index.** Let `A`, `B` and an irreducible block `c` of the product `A B` be
regular. Then `ρ(c) λ(A) λ(B) = λ(c) ρ(A) ρ(B)`. -/
theorem rankDensity_mul_eq {A : MPOTensor d D₁} {B : MPOTensor d D₂} {c : MPOTensor d D₃}
    (hA : IsRegular A) (hB : IsRegular B) (hc : IsRegular c)
    {L : Matrix (Fin D₃) (Fin (D₁ * D₂)) ℂ} {R : Matrix (Fin (D₁ * D₂)) (Fin D₃) ℂ}
    (h : ∀ w, L * Kraus.evalWord (mulTensor A B) w * R = Kraus.evalWord c w) :
    rankDensity c * (rankDensity (MPOTensor.physicalAdjointTensor A) *
        rankDensity (MPOTensor.physicalAdjointTensor B)) =
      rankDensity (MPOTensor.physicalAdjointTensor c) * (rankDensity A * rankDensity B) := by
  obtain ⟨S, -, -, hS, hS', -, eS⟩ := hA.exists_stringEnds
  obtain ⟨T, -, -, hT, hT', -, eT⟩ := hB.exists_stringEnds
  obtain ⟨U, hUX, hUY, hU, hU', -, eU⟩ := hc.exists_stringEnds
  have key : S.κ * T.κ * U.κ' = T.κ' * S.κ' * U.κ :=
    (S.mulTensor T).κ_mul_κ'_eq U hc.isAdmissible (mul_ne_zero hS hT) hUX hUY h
  apply Complex.ofReal_injective
  push_cast
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hS' hT') hU) ?_
  calc _ = U.κ * rankDensity c *
        (S.κ' * rankDensity (MPOTensor.physicalAdjointTensor A)) *
        (T.κ' * rankDensity (MPOTensor.physicalAdjointTensor B)) := by ring
    _ = S.κ * T.κ * U.κ' * (rankDensity (MPOTensor.physicalAdjointTensor c) *
        (rankDensity A * rankDensity B)) := by rw [← eS, ← eT, eU]; ring
    _ = _ := by rw [key]; ring

end IsRegular

/-! ### Multiplication by matrix product unitaries -/

section Dressing

theorem IsMPUPos.conjTranspose_mul_self {U : MPOTensor d D} (hU : IsMPUPos U) {L : ℕ}
    (hL : 0 < L) : (mpo U L)ᴴ * mpo U L = 1 := (Unitary.mem_iff.1 (hU L hL)).1

theorem IsMPUPos.mul_conjTranspose_self {U : MPOTensor d D} (hU : IsMPUPos U) {L : ℕ}
    (hL : 0 < L) : mpo U L * (mpo U L)ᴴ = 1 := (Unitary.mem_iff.1 (hU L hL)).2

theorem IsMPUPos.physicalAdjointTensor {U : MPOTensor d D} (hU : IsMPUPos U) :
    IsMPUPos (physicalAdjointTensor U) := fun L hL => by
  rw [mpo_physicalAdjointTensor_eq_conjTranspose]
  exact Unitary.star_mem (hU L hL)

variable [NeZero d]

/-- The rank densities of a matrix product unitary and of its adjoint are inverse to each other. -/
theorem IsMPUPos.rankDensity_mul_eq_one {U : MPOTensor d D} (hU : IsMPUPos U) :
    rankDensity U * rankDensity (MPOTensor.physicalAdjointTensor U) = 1 :=
  MPOTensor.rankDensity_mul_eq_one fun L hL => by
    rw [mpo_physicalAdjointTensor_eq_conjTranspose, hU.mul_conjTranspose_self hL]

/-- The operators `U_L O_L(A) V_L`, with matrix product unitaries `U` and `V`, are the operators of
an admissible tensor if `A` is admissible. -/
theorem exists_isAdmissible_mpo_eq_mul_mul {A : MPOTensor d D} (hA : A.IsAdmissible)
    {U : MPOTensor d D₁} {V : MPOTensor d D₂} (hU : IsMPUPos U) (hV : IsMPUPos V) :
    ∃ (D' : ℕ) (C : MPOTensor d D'), C.IsAdmissible ∧
      ∀ L, 0 < L → mpo C L = mpo U L * mpo A L * mpo V L := by
  obtain ⟨D', C, hC, h⟩ := exists_isAdmissible_forall_mpo_eq (M := mulTensor (mulTensor U A) V) hA
    (U := physicalAdjointTensor U) (U' := U) (V := physicalAdjointTensor V) (V' := V)
    (fun L hL => by
      rw [mpo_physicalAdjointTensor_eq_conjTranspose]; exact hU.mul_conjTranspose_self hL)
    (fun L hL => by
      rw [mpo_physicalAdjointTensor_eq_conjTranspose]; exact hV.conjTranspose_mul_self hL)
    fun L hL => by
      rw [mpo_physicalAdjointTensor_eq_conjTranspose, mpo_physicalAdjointTensor_eq_conjTranspose,
        mpo_mulTensor, mpo_mulTensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hU.conjTranspose_mul_self hL, Matrix.one_mul, Matrix.mul_assoc,
        hV.mul_conjTranspose_self hL, Matrix.mul_one]
  exact ⟨D', C, hC, fun L hL => by rw [h L hL, mpo_mulTensor, mpo_mulTensor]⟩

omit [NeZero d] in
theorem HasVanishingDensity.of_mpo_eq_mul_mul {A : MPOTensor d D} {C : MPOTensor d D₃}
    {U : MPOTensor d D₁} {V : MPOTensor d D₂} (hU : IsMPUPos U) (hV : IsMPUPos V)
    (hC : ∀ L, 0 < L → mpo C L = mpo U L * mpo A L * mpo V L) (h : HasVanishingDensity C) :
    HasVanishingDensity A := by
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [hC L hL, sum_norm_sq_mul_mul (hU L hL) (hV L hL)]

/-- A sum of operators `U_s O_L(A_s) V_s` has regular blocks. -/
theorem HasRegularBlocks.of_sum {κ : Type*} [Fintype κ] {DA DU DV : κ → ℕ}
    {A : ∀ s, MPOTensor d (DA s)} (hA : ∀ s, (A s).IsAdmissible)
    (hd : ∀ s, ¬ HasVanishingDensity (A s)) {U : ∀ s, MPOTensor d (DU s)}
    {V : ∀ s, MPOTensor d (DV s)} (hU : ∀ s, IsMPUPos (U s)) (hV : ∀ s, IsMPUPos (V s))
    {M : ∀ L, Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ}
    (hM : ∀ L, 0 < L → M L = ∑ s, mpo (U s) L * mpo (A s) L * mpo (V s) L) :
    HasRegularBlocks M := by
  choose D' C hC hCA using fun s => exists_isAdmissible_mpo_eq_mul_mul (hA s) (hU s) (hV s)
  let f := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun s => D' (f s), fun s => C (f s), fun s => hC _,
    fun s h => hd _ (h.of_mpo_eq_mul_mul (hU _) (hV _) (hCA _)), fun L hL => ?_⟩
  rw [hM L hL, ← f.sum_comp]
  exact Finset.sum_congr rfl fun s _ => (hCA _ L hL).symm

theorem HasRegularBlocks.mul_mul {M : ∀ L, Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ}
    (h : HasRegularBlocks M) {U : MPOTensor d D₁} {V : MPOTensor d D₂} (hU : IsMPUPos U)
    (hV : IsMPUPos V) : HasRegularBlocks fun L => mpo U L * M L * mpo V L := by
  obtain ⟨r, D', C, hC, hd, hsum⟩ := h
  refine .of_sum hC hd (fun _ => hU) (fun _ => hV) fun L hL => ?_
  rw [hsum L hL, Finset.mul_sum, Finset.sum_mul]

open scoped Matrix.Norms.L2Operator in
/-- **Dressing.** Multiplication by matrix product unitaries preserves regularity. -/
theorem IsRegular.exists_mpo_eq_mul_mul {A : MPOTensor d D} (hA : IsRegular A)
    {U : MPOTensor d D₁} {V : MPOTensor d D₂} (hU : IsMPUPos U) (hV : IsMPUPos V) :
    ∃ (D' : ℕ) (C : MPOTensor d D'), IsRegular C ∧
      ∀ L, 0 < L → mpo C L = mpo U L * mpo A L * mpo V L := by
  obtain ⟨D', C, hC, h⟩ := exists_isAdmissible_mpo_eq_mul_mul hA.isAdmissible hU hV
  refine ⟨D', C, ⟨hC, ?_, fun h0 => hA.not_hasVanishingDensity (h0.of_mpo_eq_mul_mul hU hV h),
    ?_, ?_⟩, h⟩
  · obtain ⟨K, hK⟩ := hA.exists_norm_le
    exact ⟨K, fun L hL => by
      rw [h L hL, CStarRing.norm_mul_mem_unitary _ (hV L hL),
        CStarRing.norm_mem_unitary_mul _ (hU L hL)]
      exact hK L hL⟩
  · obtain ⟨r, D', C', hC', hd, hsum⟩ := hA.left.mul_mul hU hU.physicalAdjointTensor
    refine ⟨r, D', C', hC', hd, fun L hL => ?_⟩
    rw [← hsum L hL]
    beta_reduce
    rw [h L hL, mpo_physicalAdjointTensor_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc _ (mpo V L), ← Matrix.mul_assoc (mpo V L),
      hV.mul_conjTranspose_self hL, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  · obtain ⟨r, D', C', hC', hd, hsum⟩ := hA.right.mul_mul hV.physicalAdjointTensor hV
    refine ⟨r, D', C', hC', hd, fun L hL => ?_⟩
    rw [← hsum L hL]
    beta_reduce
    rw [h L hL, mpo_physicalAdjointTensor_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc (mpo U L), Matrix.mul_assoc _ (_ * _),
      Matrix.mul_assoc _ _ (mpo U L * _), ← Matrix.mul_assoc _ (mpo U L),
      hU.conjTranspose_mul_self hL, Matrix.one_mul]
    simp only [Matrix.mul_assoc]

end Dressing

end MPOTensor
