/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.CorrelatedFlip.FlipWeights
public import TNLean.MPS.Examples.CorrelatedFlip.Operator
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
import TNLean.MPS.MPDO.Entropy.SourceZCLMarginal
import TNLean.MPS.MPDO.Purification.LocalPurificationRFP
import TNLean.MPS.Operator.DensityOperator.MutualInfoMonotone
import TNLean.MPS.Tensor.Words.CyclicTrace
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# Reduced states of corrected CPSV16 Example 4.10

The corrected tensor with flip probability `p` is a mixture of products of Bell states. A flip
configuration on the four spins determines the cyclic difference pattern on the four bonds, and
the corresponding sixteen Bell-network vectors form an orthonormal family. Successive prefix
partial traces give the one-, two-, and three-site states from this four-site decomposition.

**Local fix (left-right correlated flip):** CPSV16 lines 901--902 repeat the left-qubit label.
This module uses the left-right flip of `TNLean.MPS.Examples.CorrelatedFlip.Operator`. See
`docs/paper-gaps/cpsv16_examples_4_10_4_11_entropy.tex`.

## Main results

* `exists_isometry_reducedBlockState_one`, `..._two`, `..._three`, `..._four`: the state of one to
  four consecutive spins is `V diag(w) V†`, with `V` an isometry and `w` the window weights.

## Reference

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Example 4.10,
  lines 897--905.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section

namespace MPOTensor.CPSVExample410Spectrum
open MPOTensor MPOTensor.CPSVExample410Operator CPSVExample410CorrelatedFlip

private lemma single_mul_single_eq_if {a b c : Type*} [Fintype b]
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (i : a) (j k : b) (l : c) (x y : ℂ) :
    Matrix.single i j x * Matrix.single k l y =
      if j = k then Matrix.single i l (x * y) else 0 := by
  split_ifs with h
  · subst k
    exact Matrix.single_mul_single_same x i j l y
  · exact Matrix.single_mul_single_of_ne x i j k h y

private lemma trace_single_eq_if {a : Type*} [Fintype a] [DecidableEq a]
    (i j : a) (x : ℂ) :
    Matrix.trace (Matrix.single i j x) = if i = j then x else 0 := by
  split_ifs with h
  · subst j
    exact Matrix.trace_single_eq_same i x
  · exact Matrix.trace_single_eq_of_ne i j x h

private lemma trace_ite {a : Type*} [Fintype a] (p : Prop) [Decidable p]
    (A B : Matrix a a ℂ) :
    Matrix.trace (if p then A else B) = if p then Matrix.trace A else Matrix.trace B := by
  split_ifs <;> rfl

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

private def toggle (k x : Fin 2) : Fin 2 := if k = 0 then x else 1 - x

private lemma toggle_eq_iff_xor_eq (k l x y : Fin 2) :
    toggle k x = toggle l y ↔
      xor (finTwoEquiv x) (finTwoEquiv y) = xor (finTwoEquiv k) (finTwoEquiv l) := by
  fin_cases k <;> fin_cases l <;> fin_cases x <;> fin_cases y <;> decide

private lemma purifier_eq_single (i : Fin 4) (k : Fin 2) :
    purifier p i k = Matrix.single (toggle k (pairEquiv i).1) (toggle k (pairEquiv i).2)
      (channelCoeff p k / Real.sqrt 2) := by
  fin_cases k <;>
    simp [purifier, correlatedFlip, toggle, Matrix.smul_single, smul_eq_mul]

private def boolOfFin (x : Fin 2) : Bool := finTwoEquiv x

private def flipTuple (κ : Fin 4 → Fin 2) : Bool × Bool × Bool × Bool :=
  (boolOfFin (κ 0), boolOfFin (κ 1), boolOfFin (κ 2), boolOfFin (κ 3))

private def physicalBondPattern (σ : Fin 4 → Fin 4) : Bool × Bool × Bool × Bool :=
  (xor (finTwoEquiv (pairEquiv (σ 0)).2) (finTwoEquiv (pairEquiv (σ 1)).1),
   xor (finTwoEquiv (pairEquiv (σ 1)).2) (finTwoEquiv (pairEquiv (σ 2)).1),
   xor (finTwoEquiv (pairEquiv (σ 2)).2) (finTwoEquiv (pairEquiv (σ 3)).1),
   xor (finTwoEquiv (pairEquiv (σ 3)).2) (finTwoEquiv (pairEquiv (σ 0)).1))

private def bellEmbedding : Matrix (Fin 2 × Fin 2) Bool ℂ := fun x u =>
  if xor (finTwoEquiv x.1) (finTwoEquiv x.2) = u then (Real.sqrt 2 : ℂ)⁻¹ else 0

private def rawFour : Matrix
    ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))))
    (Bool × Bool × Bool × Bool) ℂ :=
  bellEmbedding ⊗ₖ (bellEmbedding ⊗ₖ (bellEmbedding ⊗ₖ bellEmbedding))

private def rowFourEquiv :
    ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))) ≃
      (Fin 4 → Fin 4) where
  toFun x n := if n = 0 then pairEquiv.symm (x.2.2.2.2, x.1.1)
    else if n = 1 then pairEquiv.symm (x.1.2, x.2.1.1)
    else if n = 2 then pairEquiv.symm (x.2.1.2, x.2.2.1.1)
    else pairEquiv.symm (x.2.2.1.2, x.2.2.2.1)
  invFun σ := (
    ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1),
    (((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1),
      (((pairEquiv (σ 2)).2, (pairEquiv (σ 3)).1),
        ((pairEquiv (σ 3)).2, (pairEquiv (σ 0)).1))))
  left_inv x := by
    rcases x with ⟨⟨r0, l1⟩, ⟨⟨r1, l2⟩, ⟨⟨r2, l3⟩, ⟨r3, l0⟩⟩⟩⟩
    simp
  right_inv σ := by
    funext n
    fin_cases n <;> simp

private def VFour : Matrix (Fin 4 → Fin 4) (Bool × Bool × Bool × Bool) ℂ :=
  Matrix.reindex rowFourEquiv (Equiv.refl _) rawFour

private lemma inv_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  norm_num

/-- Four Bell amplitudes multiply to one quarter. -/
private lemma inv_sqrt_two_pow_four :
    (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)) =
      1 / 4 := by
  rw [inv_sqrt_two_mul_self, ← mul_assoc, inv_sqrt_two_mul_self]
  norm_num

private lemma VFour_apply (σ : Fin 4 → Fin 4) (t : Bool × Bool × Bool × Bool) :
    VFour σ t = if physicalBondPattern σ = t then 1 / 4 else 0 := by
  change bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) t.1 *
    (bellEmbedding ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1) t.2.1 *
      (bellEmbedding ((pairEquiv (σ 2)).2, (pairEquiv (σ 3)).1) t.2.2.1 *
        bellEmbedding ((pairEquiv (σ 3)).2, (pairEquiv (σ 0)).1) t.2.2.2)) = _
  simp only [bellEmbedding, ite_zero_mul_ite_zero, inv_sqrt_two_pow_four, physicalBondPattern,
    Prod.ext_iff]

private lemma bellEmbedding_isometry : bellEmbeddingᴴ * bellEmbedding = 1 := by
  ext u v
  rcases u <;> rcases v <;>
    simp [bellEmbedding, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, finTwoEquiv, inv_sqrt_two_mul_self] <;>
    norm_num

private lemma rawFour_isometry : rawFourᴴ * rawFour = 1 := by
  apply Matrix.IsIsometry.kronecker bellEmbedding _ bellEmbedding_isometry
  apply Matrix.IsIsometry.kronecker bellEmbedding _ bellEmbedding_isometry
  exact Matrix.IsIsometry.kronecker bellEmbedding bellEmbedding bellEmbedding_isometry
    bellEmbedding_isometry

private theorem VFour_isometry : VFourᴴ * VFour = 1 :=
  Matrix.IsIsometry.reindex rawFour rawFour_isometry rowFourEquiv (Equiv.refl _)

private theorem amplitude (κ : Fin 4 → Fin 2) (σ : Fin 4 → Fin 4) :
    Matrix.trace ((List.ofFn fun l => purifier p (σ l) (κ l)).prod) =
      (∏ n, channelCoeff p (κ n)) * VFour σ
        (bondPattern (flipTuple κ)) := by
  rw [VFour_apply]
  simp only [purifier_eq_single, List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    single_mul_single_eq_if, mul_ite, mul_zero, one_div]
  simp only [trace_ite, Matrix.trace_zero, trace_single_eq_if,
    toggle_eq_iff_xor_eq, ← ite_and]
  refine if_congr ?_ ?_ rfl
  · simp only [physicalBondPattern, flipTuple, boolOfFin,
      bondPattern, Prod.mk.injEq]
    rw [Bool.xor_comm (finTwoEquiv (pairEquiv (σ 0)).1), Bool.xor_comm (finTwoEquiv (κ 0))
      (finTwoEquiv (κ 3))]
    tauto
  · rw [Fin.prod_univ_four, ← one_div, ← inv_sqrt_two_pow_four]
    ring

private def flipConfigEquiv : (Fin 4 → Fin 2) ≃ (Bool × Bool × Bool × Bool) where
  toFun := flipTuple
  invFun s n := if n = 0 then finTwoEquiv.symm s.1
    else if n = 1 then finTwoEquiv.symm s.2.1
    else if n = 2 then finTwoEquiv.symm s.2.2.1
    else finTwoEquiv.symm s.2.2.2
  left_inv κ := by
    funext n
    fin_cases n <;> simp [flipTuple, boolOfFin]
  right_inv s := by
    rcases s with ⟨s0, s1, s2, s3⟩
    simp [flipTuple, boolOfFin]

include hp0 hp1 in
private lemma channelCoeff_normSq (k : Fin 2) :
    channelCoeff p k * (starRingEnd ℂ) (channelCoeff p k) =
      (flipWeight p (boolOfFin k) : ℂ) := by
  have h0 : finTwoEquiv (0 : Fin 2) = false := by decide
  have h1 : finTwoEquiv (1 : Fin 2) = true := by decide
  rw [channelCoeff_mul_conj hp0 hp1]
  fin_cases k <;> simp [boolOfFin, flipWeight, h0, h1]

include hp0 hp1 in
private lemma channelCoeff_prod_normSq (κ : Fin 4 → Fin 2) :
    (∏ n, channelCoeff p (κ n)) * (starRingEnd ℂ) (∏ n, channelCoeff p (κ n)) =
      (flipProb p (flipTuple κ) : ℂ) := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  simp only [channelCoeff_normSq hp0 hp1, Fin.prod_univ_four, flipProb, flipTuple,
    Complex.ofReal_mul]

private lemma star_VFour (σ : Fin 4 → Fin 4) (t : Bool × Bool × Bool × Bool) :
    (starRingEnd ℂ) (VFour σ t) = VFour σ t := by
  rw [VFour_apply]
  split_ifs <;> norm_num [map_ofNat]

private lemma mul_mul_star_mul_of_real (a b c d : ℂ)
    (hc : (starRingEnd ℂ) c = c) (ha : a * (starRingEnd ℂ) a = d) :
    a * b * (starRingEnd ℂ) (a * c) = d * b * c := by
  rw [map_mul, hc]
  calc
    a * b * ((starRingEnd ℂ) a * c) =
        (a * (starRingEnd ℂ) a) * b * c := by ring
    _ = d * b * c := by rw [ha]

private lemma singleKrausMap_diagonal_apply_of_real
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (V : Matrix β α ℂ) (w : α → ℂ)
    (hV : ∀ i t, (starRingEnd ℂ) (V i t) = V i t) (i j : β) :
    singleKrausMap V (Matrix.diagonal w) i j = ∑ t, w t * V i t * V j t := by
  rw [singleKrausMap_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_eq_single t]
  · simp only [Matrix.diagonal_apply, ite_true]
    change V i t * w t * (starRingEnd ℂ) (V j t) = _
    rw [hV]
    ring
  · intro u _ hut
    simp [hut]
  · simp

private lemma sum_bondWeight_mul (f : (Bool × Bool × Bool × Bool) → ℂ) :
    ∑ t, (bondWeight p t : ℂ) * f t =
      ∑ s, (flipProb p s : ℂ) *
        f (bondPattern s) := by
  simp only [bondWeight, Complex.ofReal_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (bondPattern s)]
  · rw [ite_eq_left rfl]
  · intro t _ ht
    rw [ite_eq_right ht.symm, Complex.ofReal_zero, zero_mul]
  · simp

private theorem mpo_four_eq_purification :
    mpo (M p) 4 = ∑ κ : Fin 4 → Fin 2,
      Matrix.vecMulVec
        (fun σ => Matrix.trace ((List.ofFn fun l => purifier p (σ l) (κ l)).prod))
        (star (fun σ => Matrix.trace ((List.ofFn fun l => purifier p (σ l) (κ l)).prod))) := by
  rw [mpo_eq_purificationDensity (M := M p) (purifier p) pairEquiv
    (fun _ _ => rfl) 4]
  ext σ τ
  simp only [purificationDensity, Matrix.of_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  simp_rw [MPTensor.mpv_eq, MPTensor.coeff_eq,
    MPSTensor.evalWord_ofFn_eq_prod]
  simp only [purificationTensor, MPSTensor.finProdFinEquiv_divNat,
    MPSTensor.finProdFinEquiv_modNat]


include hp0 hp1 in
private theorem mpo_four_eq_bellDiagonal :
    mpo (M p) 4 = singleKrausMap VFour
      (Matrix.diagonal fun t =>
        (bondWeight p t : ℂ)) := by
  rw [mpo_four_eq_purification]
  ext σ τ
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  simp_rw [amplitude]
  have hsummand (κ : Fin 4 → Fin 2) :
      (∏ n, channelCoeff p (κ n)) *
          VFour σ (bondPattern (flipTuple κ)) *
        (starRingEnd ℂ) ((∏ n, channelCoeff p (κ n)) *
          VFour τ (bondPattern (flipTuple κ))) =
      (flipProb p (flipTuple κ) : ℂ) *
        VFour σ (bondPattern (flipTuple κ)) *
        VFour τ (bondPattern (flipTuple κ)) := by
    exact mul_mul_star_mul_of_real _ _ _ _
      (star_VFour τ (bondPattern (flipTuple κ)))
      (channelCoeff_prod_normSq hp0 hp1 κ)
  have hsumκ :
      (∑ κ : Fin 4 → Fin 2,
        (∏ n, channelCoeff p (κ n)) *
            VFour σ (bondPattern (flipTuple κ)) *
          star ((∏ n, channelCoeff p (κ n)) *
            VFour τ (bondPattern (flipTuple κ)))) =
      ∑ κ : Fin 4 → Fin 2,
        (flipProb p (flipTuple κ) : ℂ) *
          VFour σ (bondPattern (flipTuple κ)) *
          VFour τ (bondPattern (flipTuple κ)) := by
    apply Finset.sum_congr rfl
    intro κ _
    change (∏ n, channelCoeff p (κ n)) *
        VFour σ (bondPattern (flipTuple κ)) *
      (starRingEnd ℂ) ((∏ n, channelCoeff p (κ n)) *
        VFour τ (bondPattern (flipTuple κ))) = _
    exact hsummand κ
  rw [hsumκ]
  let g : (Bool × Bool × Bool × Bool) → ℂ := fun s ↦
    (flipProb p s : ℂ) *
      VFour σ (bondPattern s) *
      VFour τ (bondPattern s)
  have hsum : (∑ x, g (flipConfigEquiv x)) = ∑ s, g s := flipConfigEquiv.sum_comp g
  change (∑ x, g (flipConfigEquiv x)) = _
  rw [hsum]
  dsimp only [g]
  rw [singleKrausMap_diagonal_apply_of_real VFour _ star_VFour]
  simpa only [mul_assoc] using
    (sum_bondWeight_mul (fun t ↦ VFour σ t * VFour τ t)).symm

include hp0 hp1 in
private theorem trace_mpo_four : (mpo (M p) 4).trace = 1 := by
  rw [trace_mpo_eq_trace_physTraceTransfer_pow,
    physTraceTransfer_M hp0 hp1]
  have hp : traceProjector ^ 4 = traceProjector := by
    calc
      traceProjector ^ 4 = traceProjector ^ 2 * traceProjector ^ 2 := by noncomm_ring
      _ = traceProjector := by simp only [pow_two, traceProjector_sq]
  rw [hp, Matrix.trace, Fin.sum_univ_four]
  change (1 / 2 : ℂ) + 0 + 0 + 1 / 2 = 1
  norm_num

include hp0 hp1 in
private theorem reduced_four_eq_bellDiagonal :
    reducedBlockState (M p) 4 4 (by omega) = singleKrausMap VFour
      (Matrix.diagonal fun t =>
        (bondWeight p t : ℂ)) := by
  ext σ τ
  rw [reducedBlockState_apply_eq_trace_evalWord_mul_physTraceTransfer_pow,
    trace_mpo_four hp0 hp1]
  simp only [inv_one, one_mul, Nat.sub_self, pow_zero, Matrix.mul_one]
  change mpo (M p) 4 σ τ = _
  rw [mpo_four_eq_bellDiagonal hp0 hp1]

private lemma VFour_apply_bell (σ : Fin 4 → Fin 4)
    (t : Bool × Bool × Bool × Bool) :
    VFour σ t =
      bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) t.1 *
        (bellEmbedding ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1) t.2.1 *
          (bellEmbedding ((pairEquiv (σ 2)).2, (pairEquiv (σ 3)).1) t.2.2.1 *
            bellEmbedding ((pairEquiv (σ 3)).2, (pairEquiv (σ 0)).1) t.2.2.2)) := by
  rfl

private def bitEmbedding : Matrix (Fin 2) Bool ℂ := fun i b =>
  if finTwoEquiv i = b then 1 else 0

private lemma bitEmbedding_isometry : bitEmbeddingᴴ * bitEmbedding = 1 := by
  ext b c
  rcases b <;> rcases c <;>
    norm_num [bitEmbedding, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, finTwoEquiv]

private def rawThree : Matrix
    (Fin 2 × ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × Fin 2)))
    (Bool × Bool × Bool × Bool) ℂ :=
  bitEmbedding ⊗ₖ (bellEmbedding ⊗ₖ (bellEmbedding ⊗ₖ bitEmbedding))

private def rowThreeEquiv :
    (Fin 2 × ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × Fin 2))) ≃
      (Fin 3 → Fin 4) where
  toFun x n := if n = 0 then pairEquiv.symm (x.1, x.2.1.1)
    else if n = 1 then pairEquiv.symm (x.2.1.2, x.2.2.1.1)
    else pairEquiv.symm (x.2.2.1.2, x.2.2.2)
  invFun σ := ((pairEquiv (σ 0)).1,
    (((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1),
      ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1), (pairEquiv (σ 2)).2))
  left_inv x := by rcases x with ⟨l0, ⟨⟨r0, l1⟩, ⟨⟨r1, l2⟩, r2⟩⟩⟩; simp
  right_inv σ := by funext n; fin_cases n <;> simp

private def VThree : Matrix (Fin 3 → Fin 4) (Bool × Bool × Bool × Bool) ℂ :=
  Matrix.reindex rowThreeEquiv (Equiv.refl _) rawThree

private lemma VThree_apply (σ : Fin 3 → Fin 4) (x : Bool × Bool × Bool × Bool) :
    VThree σ x =
      bitEmbedding (pairEquiv (σ 0)).1 x.1 *
        (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) x.2.1 *
          (bellEmbedding ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1) x.2.2.1 *
            bitEmbedding (pairEquiv (σ 2)).2 x.2.2.2)) := by
  rfl

private lemma VThree_isometry : VThreeᴴ * VThree = 1 := by
  apply Matrix.IsIsometry.reindex rawThree _ rowThreeEquiv (Equiv.refl _)
  apply Matrix.IsIsometry.kronecker bitEmbedding _ bitEmbedding_isometry
  apply Matrix.IsIsometry.kronecker bellEmbedding _ bellEmbedding_isometry
  exact Matrix.IsIsometry.kronecker bellEmbedding bitEmbedding bellEmbedding_isometry
    bitEmbedding_isometry

private def rawTwo : Matrix
    (Fin 2 × ((Fin 2 × Fin 2) × Fin 2)) (Bool × Bool × Bool) ℂ :=
  bitEmbedding ⊗ₖ (bellEmbedding ⊗ₖ bitEmbedding)

private def rowTwoEquiv :
    (Fin 2 × ((Fin 2 × Fin 2) × Fin 2)) ≃ (Fin 2 → Fin 4) where
  toFun x n := if n = 0 then pairEquiv.symm (x.1, x.2.1.1)
    else pairEquiv.symm (x.2.1.2, x.2.2)
  invFun σ := ((pairEquiv (σ 0)).1,
    ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1), (pairEquiv (σ 1)).2)
  left_inv x := by rcases x with ⟨l0, ⟨⟨r0, l1⟩, r1⟩⟩; simp
  right_inv σ := by funext n; fin_cases n <;> simp

private def VTwo : Matrix (Fin 2 → Fin 4) (Bool × Bool × Bool) ℂ :=
  Matrix.reindex rowTwoEquiv (Equiv.refl _) rawTwo

private lemma VTwo_apply (σ : Fin 2 → Fin 4) (x : Bool × Bool × Bool) :
    VTwo σ x = bitEmbedding (pairEquiv (σ 0)).1 x.1 *
      (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) x.2.1 *
        bitEmbedding (pairEquiv (σ 1)).2 x.2.2) := by
  rfl

private lemma VTwo_isometry : VTwoᴴ * VTwo = 1 := by
  apply Matrix.IsIsometry.reindex rawTwo _ rowTwoEquiv (Equiv.refl _)
  apply Matrix.IsIsometry.kronecker bitEmbedding _ bitEmbedding_isometry
  exact Matrix.IsIsometry.kronecker bellEmbedding bitEmbedding bellEmbedding_isometry
    bitEmbedding_isometry

private def rawOne : Matrix (Fin 2 × Fin 2) (Bool × Bool) ℂ :=
  bitEmbedding ⊗ₖ bitEmbedding

private def rowOneEquiv : (Fin 2 × Fin 2) ≃ (Fin 1 → Fin 4) where
  toFun x _ := pairEquiv.symm x
  invFun σ := pairEquiv (σ 0)
  left_inv x := by simp
  right_inv σ := by funext n; fin_cases n; simp

private def VOne : Matrix (Fin 1 → Fin 4) (Bool × Bool) ℂ :=
  Matrix.reindex rowOneEquiv (Equiv.refl _) rawOne

private lemma VOne_apply (σ : Fin 1 → Fin 4) (x : Bool × Bool) :
    VOne σ x = bitEmbedding (pairEquiv (σ 0)).1 x.1 *
      bitEmbedding (pairEquiv (σ 0)).2 x.2 := by
  rfl

private lemma VOne_isometry : VOneᴴ * VOne = 1 := by
  apply Matrix.IsIsometry.reindex rawOne _ rowOneEquiv (Equiv.refl _)
  exact Matrix.IsIsometry.kronecker bitEmbedding bitEmbedding bitEmbedding_isometry
    bitEmbedding_isometry

private lemma bellEmbedding_partial_right (a b : Fin 2) (u : Bool) :
    ∑ z : Fin 2, bellEmbedding (a, z) u * bellEmbedding (b, z) u =
      if a = b then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;> rcases u <;>
    simp [bellEmbedding, Fin.sum_univ_two, finTwoEquiv, inv_sqrt_two_mul_self]

private lemma bellEmbedding_partial_left (a b : Fin 2) (u : Bool) :
    ∑ z : Fin 2, bellEmbedding (z, a) u * bellEmbedding (z, b) u =
      if a = b then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;> rcases u <;>
    simp [bellEmbedding, Fin.sum_univ_two, finTwoEquiv, inv_sqrt_two_mul_self]

private lemma star_bitEmbedding (i : Fin 2) (b : Bool) :
    star (bitEmbedding i b) = bitEmbedding i b := by
  simp [bitEmbedding]

private lemma star_bellEmbedding (a b : Fin 2) (u : Bool) :
    star (bellEmbedding (a, b) u) = bellEmbedding (a, b) u := by
  simp only [RCLike.star_def]
  simp [bellEmbedding]
  split_ifs <;> norm_num

private lemma star_mul_of_fixed (a b : ℂ) (ha : star a = a) (hb : star b = b) :
    star (a * b) = a * b := by
  change (starRingEnd ℂ) a = a at ha
  change (starRingEnd ℂ) b = b at hb
  change (starRingEnd ℂ) (a * b) = a * b
  rw [map_mul, ha, hb]

private lemma star_VThree (σ : Fin 3 → Fin 4) (x : Bool × Bool × Bool × Bool) :
    star (VThree σ x) = VThree σ x := by
  rw [VThree_apply]
  exact star_mul_of_fixed _ _ (star_bitEmbedding _ _)
    (star_mul_of_fixed _ _ (star_bellEmbedding _ _ _)
      (star_mul_of_fixed _ _ (star_bellEmbedding _ _ _) (star_bitEmbedding _ _)))

private lemma star_VTwo (σ : Fin 2 → Fin 4) (x : Bool × Bool × Bool) :
    star (VTwo σ x) = VTwo σ x := by
  rw [VTwo_apply]
  exact star_mul_of_fixed _ _ (star_bitEmbedding _ _)
    (star_mul_of_fixed _ _ (star_bellEmbedding _ _ _) (star_bitEmbedding _ _))

private lemma star_VOne (σ : Fin 1 → Fin 4) (x : Bool × Bool) :
    star (VOne σ x) = VOne σ x := by
  rw [VOne_apply]
  exact star_mul_of_fixed _ _ (star_bitEmbedding _ _) (star_bitEmbedding _ _)

private lemma VFour_append_one (σ : Fin 3 → Fin 4) (q : Fin 2 × Fin 2)
    (t : Bool × Bool × Bool × Bool) :
    VFour (Fin.append σ (rowOneEquiv q)) t =
      bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) t.1 *
        (bellEmbedding ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1) t.2.1 *
          (bellEmbedding ((pairEquiv (σ 2)).2, q.1) t.2.2.1 *
            bellEmbedding (q.2, (pairEquiv (σ 0)).1) t.2.2.2)) := by
  rw [VFour_apply_bell]
  have h0 : Fin.append σ (rowOneEquiv q) 0 = σ 0 := rfl
  have h1 : Fin.append σ (rowOneEquiv q) 1 = σ 1 := rfl
  have h2 : Fin.append σ (rowOneEquiv q) 2 = σ 2 := rfl
  have h3 : Fin.append σ (rowOneEquiv q) 3 = pairEquiv.symm q := rfl
  rw [h0, h1, h2, h3]
  simp

private lemma sum_two_four_factors {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ℂ) (f : ι → ℂ) (g : κ → ℂ) :
    (∑ l, ∑ r, a * b * f l * g r) = a * b * (∑ l, f l) * ∑ r, g r := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]

private lemma VFour_collapse_one (σ τ : Fin 3 → Fin 4)
    (t : Bool × Bool × Bool × Bool) :
    ∑ z : Fin 1 → Fin 4, VFour (Fin.append σ z) t * VFour (Fin.append τ z) t =
      (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) t.1 *
        bellEmbedding ((pairEquiv (τ 0)).2, (pairEquiv (τ 1)).1) t.1) *
      (bellEmbedding ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1) t.2.1 *
        bellEmbedding ((pairEquiv (τ 1)).2, (pairEquiv (τ 2)).1) t.2.1) *
      (if (pairEquiv (σ 2)).2 = (pairEquiv (τ 2)).2 then 1 / 2 else 0) *
      (if (pairEquiv (σ 0)).1 = (pairEquiv (τ 0)).1 then 1 / 2 else 0) := by
  rw [← rowOneEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [VFour_append_one]
  simp_rw [show ∀ (l r : Fin 2),
      (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) t.1 *
        (bellEmbedding ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1) t.2.1 *
          (bellEmbedding ((pairEquiv (σ 2)).2, l) t.2.2.1 *
            bellEmbedding (r, (pairEquiv (σ 0)).1) t.2.2.2))) *
      (bellEmbedding ((pairEquiv (τ 0)).2, (pairEquiv (τ 1)).1) t.1 *
        (bellEmbedding ((pairEquiv (τ 1)).2, (pairEquiv (τ 2)).1) t.2.1 *
          (bellEmbedding ((pairEquiv (τ 2)).2, l) t.2.2.1 *
            bellEmbedding (r, (pairEquiv (τ 0)).1) t.2.2.2))) =
      (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) t.1 *
        bellEmbedding ((pairEquiv (τ 0)).2, (pairEquiv (τ 1)).1) t.1) *
      (bellEmbedding ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1) t.2.1 *
        bellEmbedding ((pairEquiv (τ 1)).2, (pairEquiv (τ 2)).1) t.2.1) *
      (bellEmbedding ((pairEquiv (σ 2)).2, l) t.2.2.1 *
        bellEmbedding ((pairEquiv (τ 2)).2, l) t.2.2.1) *
      (bellEmbedding (r, (pairEquiv (σ 0)).1) t.2.2.2 *
        bellEmbedding (r, (pairEquiv (τ 0)).1) t.2.2.2) by intros; ring]
  rw [sum_two_four_factors]
  rw [bellEmbedding_partial_right, bellEmbedding_partial_left]

private def collapseThreeEntry (σ τ : Fin 3 → Fin 4)
    (t : Bool × Bool × Bool × Bool) : ℂ :=
  (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) t.1 *
    bellEmbedding ((pairEquiv (τ 0)).2, (pairEquiv (τ 1)).1) t.1) *
  (bellEmbedding ((pairEquiv (σ 1)).2, (pairEquiv (σ 2)).1) t.2.1 *
    bellEmbedding ((pairEquiv (τ 1)).2, (pairEquiv (τ 2)).1) t.2.1) *
  (if (pairEquiv (σ 2)).2 = (pairEquiv (τ 2)).2 then 1 / 2 else 0) *
  (if (pairEquiv (σ 0)).1 = (pairEquiv (τ 0)).1 then 1 / 2 else 0)

private lemma weighted_collapse_one {n : ℕ} {β : Type*}
    (V : Matrix (Fin (n + 1) → Fin 4) β ℂ) (w : β → ℂ)
    (entry : (Fin n → Fin 4) → (Fin n → Fin 4) → β → ℂ)
    (hcollapse : ∀ σ τ t,
      ∑ z : Fin 1 → Fin 4, V (Fin.append σ z) t * V (Fin.append τ z) t = entry σ τ t)
    (σ τ : Fin n → Fin 4) (t : β) :
    (∑ z : Fin 1 → Fin 4, w t * V (Fin.append σ z) t * V (Fin.append τ z) t) =
      w t * entry σ τ t := by
  simpa only [Finset.mul_sum, mul_assoc] using congrArg (w t * ·) (hcollapse σ τ t)

private lemma bitEmbedding_norm (b : Bool) :
    ∑ i : Fin 2, bitEmbedding i b * bitEmbedding i b = 1 := by
  rcases b <;> norm_num [bitEmbedding, Fin.sum_univ_two, finTwoEquiv]

/-- Summing out a boundary bit forces its two values to agree. -/
private lemma half_ite_eq_bitEmbedding (a b : Fin 2) :
    (if a = b then 1 / 2 else 0 : ℂ) =
      (bitEmbedding a true * bitEmbedding b true +
        bitEmbedding a false * bitEmbedding b false) / 2 := by
  fin_cases a <;> fin_cases b <;> simp [bitEmbedding, finTwoEquiv]

/-- The distribution of one bond label is the marginal of that of two. -/
private lemma oneBondWeight_eq_add (u : Bool) :
    oneBondWeight p u = twoBondWeight p u true + twoBondWeight p u false := by
  rw [← (marginals_twoBondWeight p).1, Matrix.rowMarginal, Fintype.sum_bool]

private lemma VThree_append_one (σ : Fin 2 → Fin 4) (q : Fin 2 × Fin 2)
    (x : Bool × Bool × Bool × Bool) :
    VThree (Fin.append σ (rowOneEquiv q)) x =
      bitEmbedding (pairEquiv (σ 0)).1 x.1 *
        (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) x.2.1 *
          (bellEmbedding ((pairEquiv (σ 1)).2, q.1) x.2.2.1 *
            bitEmbedding q.2 x.2.2.2)) := by
  rw [VThree_apply]
  have h0 : Fin.append σ (rowOneEquiv q) 0 = σ 0 := rfl
  have h1 : Fin.append σ (rowOneEquiv q) 1 = σ 1 := rfl
  have h2 : Fin.append σ (rowOneEquiv q) 2 = pairEquiv.symm q := rfl
  rw [h0, h1, h2]
  simp

private lemma VThree_collapse_one (σ τ : Fin 2 → Fin 4)
    (x : Bool × Bool × Bool × Bool) :
    ∑ z : Fin 1 → Fin 4, VThree (Fin.append σ z) x * VThree (Fin.append τ z) x =
      (bitEmbedding (pairEquiv (σ 0)).1 x.1 * bitEmbedding (pairEquiv (τ 0)).1 x.1) *
      (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) x.2.1 *
        bellEmbedding ((pairEquiv (τ 0)).2, (pairEquiv (τ 1)).1) x.2.1) *
      (if (pairEquiv (σ 1)).2 = (pairEquiv (τ 1)).2 then 1 / 2 else 0) := by
  rw [← rowOneEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [VThree_append_one]
  simp_rw [show ∀ (l r : Fin 2),
      (bitEmbedding (pairEquiv (σ 0)).1 x.1 *
        (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) x.2.1 *
          (bellEmbedding ((pairEquiv (σ 1)).2, l) x.2.2.1 * bitEmbedding r x.2.2.2))) *
      (bitEmbedding (pairEquiv (τ 0)).1 x.1 *
        (bellEmbedding ((pairEquiv (τ 0)).2, (pairEquiv (τ 1)).1) x.2.1 *
          (bellEmbedding ((pairEquiv (τ 1)).2, l) x.2.2.1 * bitEmbedding r x.2.2.2))) =
      (bitEmbedding (pairEquiv (σ 0)).1 x.1 * bitEmbedding (pairEquiv (τ 0)).1 x.1) *
      (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) x.2.1 *
        bellEmbedding ((pairEquiv (τ 0)).2, (pairEquiv (τ 1)).1) x.2.1) *
      (bellEmbedding ((pairEquiv (σ 1)).2, l) x.2.2.1 *
        bellEmbedding ((pairEquiv (τ 1)).2, l) x.2.2.1) *
      (bitEmbedding r x.2.2.2 * bitEmbedding r x.2.2.2) by intros; ring]
  rw [sum_two_four_factors, bellEmbedding_partial_right, bitEmbedding_norm]
  ring

private lemma VTwo_append_one (σ : Fin 1 → Fin 4) (q : Fin 2 × Fin 2)
    (x : Bool × Bool × Bool) :
    VTwo (Fin.append σ (rowOneEquiv q)) x =
      bitEmbedding (pairEquiv (σ 0)).1 x.1 *
        (bellEmbedding ((pairEquiv (σ 0)).2, q.1) x.2.1 * bitEmbedding q.2 x.2.2) := by
  rw [VTwo_apply]
  have h0 : Fin.append σ (rowOneEquiv q) 0 = σ 0 := rfl
  have h1 : Fin.append σ (rowOneEquiv q) 1 = pairEquiv.symm q := rfl
  rw [h0, h1]
  simp

private lemma VTwo_collapse_one (σ τ : Fin 1 → Fin 4) (x : Bool × Bool × Bool) :
    ∑ z : Fin 1 → Fin 4, VTwo (Fin.append σ z) x * VTwo (Fin.append τ z) x =
      (bitEmbedding (pairEquiv (σ 0)).1 x.1 * bitEmbedding (pairEquiv (τ 0)).1 x.1) *
      (if (pairEquiv (σ 0)).2 = (pairEquiv (τ 0)).2 then 1 / 2 else 0) := by
  rw [← rowOneEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [VTwo_append_one]
  simp_rw [show ∀ (l r : Fin 2),
      (bitEmbedding (pairEquiv (σ 0)).1 x.1 *
        (bellEmbedding ((pairEquiv (σ 0)).2, l) x.2.1 * bitEmbedding r x.2.2)) *
      (bitEmbedding (pairEquiv (τ 0)).1 x.1 *
        (bellEmbedding ((pairEquiv (τ 0)).2, l) x.2.1 * bitEmbedding r x.2.2)) =
      (bitEmbedding (pairEquiv (σ 0)).1 x.1 * bitEmbedding (pairEquiv (τ 0)).1 x.1) *
      (bellEmbedding ((pairEquiv (σ 0)).2, l) x.2.1 *
        bellEmbedding ((pairEquiv (τ 0)).2, l) x.2.1) *
      (bitEmbedding r x.2.2 * bitEmbedding r x.2.2) by intros; ring]
  simp_rw [← Finset.mul_sum, bitEmbedding_norm, mul_one]
  trans (bitEmbedding (pairEquiv (σ 0)).1 x.1 *
      bitEmbedding (pairEquiv (τ 0)).1 x.1) *
    ∑ l, bellEmbedding ((pairEquiv (σ 0)).2, l) x.2.1 *
      bellEmbedding ((pairEquiv (τ 0)).2, l) x.2.1
  · rw [Finset.mul_sum]
  · rw [bellEmbedding_partial_right]

private def collapseTwoEntry (σ τ : Fin 2 → Fin 4)
    (x : Bool × Bool × Bool × Bool) : ℂ :=
  (bitEmbedding (pairEquiv (σ 0)).1 x.1 * bitEmbedding (pairEquiv (τ 0)).1 x.1) *
  (bellEmbedding ((pairEquiv (σ 0)).2, (pairEquiv (σ 1)).1) x.2.1 *
    bellEmbedding ((pairEquiv (τ 0)).2, (pairEquiv (τ 1)).1) x.2.1) *
  (if (pairEquiv (σ 1)).2 = (pairEquiv (τ 1)).2 then 1 / 2 else 0)

private def collapseOneEntry (σ τ : Fin 1 → Fin 4) (x : Bool × Bool × Bool) : ℂ :=
  (bitEmbedding (pairEquiv (σ 0)).1 x.1 * bitEmbedding (pairEquiv (τ 0)).1 x.1) *
  (if (pairEquiv (σ 0)).2 = (pairEquiv (τ 0)).2 then 1 / 2 else 0)

include hp0 hp1 in
private theorem reduced_three_eq_bellDiagonal :
    reducedBlockState (M p) 4 3 (by omega) = singleKrausMap VThree
      (Matrix.diagonal fun x =>
        (windowWeightThree p x : ℂ)) := by
  ext σ τ
  have hcollapse := collapse_last (M p) (N := 4) (a := 3) (b := 0) (c := 1)
    (by omega) σ τ
  change (∑ z : Fin 1 → Fin 4,
      reducedBlockState (M p) 4 4 (by omega) (Fin.append σ z) (Fin.append τ z)) = _
    at hcollapse
  rw [← hcollapse]
  simp_rw [reduced_four_eq_bellDiagonal hp0 hp1]
  simp only [singleKrausMap_diagonal_apply_of_real VFour _ star_VFour]
  rw [singleKrausMap_diagonal_apply_of_real VThree _ star_VThree]
  rw [Finset.sum_comm]
  trans ∑ t, (bondWeight p t : ℂ) *
    collapseThreeEntry σ τ t
  · apply Finset.sum_congr rfl
    intro t _
    exact weighted_collapse_one VFour
      (fun t => (bondWeight p t : ℂ))
      collapseThreeEntry VFour_collapse_one σ τ t
  · simp only [windowWeightThree,
      twoBondWeight_eq_marginal, collapseThreeEntry, VThree_apply,
      half_ite_eq_bitEmbedding, Fintype.sum_prod_type, Fintype.sum_bool, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_ofNat]
    ring

include hp0 hp1 in
private theorem reduced_two_eq_bellDiagonal :
    reducedBlockState (M p) 4 2 (by omega) = singleKrausMap VTwo
      (Matrix.diagonal fun x =>
        (windowWeightTwo p x : ℂ)) := by
  ext σ τ
  have hcollapse := collapse_last (M p) (N := 4) (a := 2) (b := 0) (c := 1)
    (by omega) σ τ
  change (∑ z : Fin 1 → Fin 4,
      reducedBlockState (M p) 4 3 (by omega) (Fin.append σ z) (Fin.append τ z)) = _
    at hcollapse
  rw [← hcollapse]
  simp_rw [reduced_three_eq_bellDiagonal hp0 hp1]
  simp only [singleKrausMap_diagonal_apply_of_real VThree _ star_VThree]
  rw [singleKrausMap_diagonal_apply_of_real VTwo _ star_VTwo, Finset.sum_comm]
  trans ∑ x, (windowWeightThree p x : ℂ) *
    collapseTwoEntry σ τ x
  · apply Finset.sum_congr rfl
    intro x _
    exact weighted_collapse_one VThree
      (fun x => (windowWeightThree p x : ℂ))
      collapseTwoEntry VThree_collapse_one σ τ x
  · simp only [windowWeightThree,
      windowWeightTwo, oneBondWeight_eq_add, collapseTwoEntry,
      VTwo_apply, half_ite_eq_bitEmbedding, Fintype.sum_prod_type, Fintype.sum_bool,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    ring

include hp0 hp1 in
private theorem reduced_one_eq_bellDiagonal :
    reducedBlockState (M p) 4 1 (by omega) = singleKrausMap VOne
      (Matrix.diagonal fun x =>
        (windowWeightOne x : ℂ)) := by
  ext σ τ
  have hcollapse := collapse_last (M p) (N := 4) (a := 1) (b := 0) (c := 1)
    (by omega) σ τ
  change (∑ z : Fin 1 → Fin 4,
      reducedBlockState (M p) 4 2 (by omega) (Fin.append σ z) (Fin.append τ z)) = _
    at hcollapse
  rw [← hcollapse]
  simp_rw [reduced_two_eq_bellDiagonal hp0 hp1]
  simp only [singleKrausMap_diagonal_apply_of_real VTwo _ star_VTwo]
  rw [singleKrausMap_diagonal_apply_of_real VOne _ star_VOne, Finset.sum_comm]
  trans ∑ x, (windowWeightTwo p x : ℂ) *
    collapseOneEntry σ τ x
  · apply Finset.sum_congr rfl
    intro x _
    exact weighted_collapse_one VTwo
      (fun x => (windowWeightTwo p x : ℂ))
      collapseOneEntry VTwo_collapse_one σ τ x
  · have hsum : (oneBondWeight p true : ℂ) + oneBondWeight p false = 1 := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_one]
      congr 1
      simp only [oneBondWeight, ite_true, Bool.false_eq_true, ite_false]
      ring
    simp only [windowWeightTwo, windowWeightOne, collapseOneEntry, VOne_apply,
      half_ite_eq_bitEmbedding, Fintype.sum_prod_type, Fintype.sum_bool, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    linear_combination (1 / 4 : ℂ) *
      (bitEmbedding (pairEquiv (σ 0)).1 true * bitEmbedding (pairEquiv (τ 0)).1 true +
        bitEmbedding (pairEquiv (σ 0)).1 false * bitEmbedding (pairEquiv (τ 0)).1 false) *
      (bitEmbedding (pairEquiv (σ 0)).2 true * bitEmbedding (pairEquiv (τ 0)).2 true +
        bitEmbedding (pairEquiv (σ 0)).2 false * bitEmbedding (pairEquiv (τ 0)).2 false) * hsum

include hp0 hp1

/-- The one-site state is `V diag(w) V†` with `V` an isometry and `w` the one-spin window weights,
the uniform distribution on four labels. -/
theorem exists_isometry_reducedBlockState_one :
    ∃ V : Matrix (Fin 1 → Fin 4) (Bool × Bool) ℂ, Vᴴ * V = 1 ∧
      reducedBlockState (M p) 4 1 (by omega) =
        singleKrausMap V (Matrix.diagonal fun x => (windowWeightOne x : ℂ)) :=
  ⟨VOne, VOne_isometry, reduced_one_eq_bellDiagonal hp0 hp1⟩

/-- The two-site state is `V diag(w) V†` with `V` an isometry and `w` the two-spin window
weights. Its nonzero eigenvalues are `(p² + (1 - p)²) / 4` and `p (1 - p) / 2`, each four times. -/
theorem exists_isometry_reducedBlockState_two :
    ∃ V : Matrix (Fin 2 → Fin 4) (Bool × Bool × Bool) ℂ, Vᴴ * V = 1 ∧
      reducedBlockState (M p) 4 2 (by omega) =
        singleKrausMap V (Matrix.diagonal fun x => (windowWeightTwo p x : ℂ)) :=
  ⟨VTwo, VTwo_isometry, reduced_two_eq_bellDiagonal hp0 hp1⟩

/-- The three-site state is `V diag(w) V†` with `V` an isometry and `w` the three-spin window
weights. Its nonzero eigenvalues are `(p³ + (1 - p)³) / 4`, four times, and `p (1 - p) / 4`, twelve
times. -/
theorem exists_isometry_reducedBlockState_three :
    ∃ V : Matrix (Fin 3 → Fin 4) (Bool × Bool × Bool × Bool) ℂ, Vᴴ * V = 1 ∧
      reducedBlockState (M p) 4 3 (by omega) =
        singleKrausMap V (Matrix.diagonal fun x => (windowWeightThree p x : ℂ)) :=
  ⟨VThree, VThree_isometry, reduced_three_eq_bellDiagonal hp0 hp1⟩

/-- The four-site state is `V diag(w) V†` with `V` an isometry and `w` the distribution of the
bond patterns, whose values are listed in `bondWeightValue`. -/
theorem exists_isometry_reducedBlockState_four :
    ∃ V : Matrix (Fin 4 → Fin 4) (Bool × Bool × Bool × Bool) ℂ, Vᴴ * V = 1 ∧
      reducedBlockState (M p) 4 4 (by omega) =
        singleKrausMap V (Matrix.diagonal fun t => (bondWeight p t : ℂ)) :=
  ⟨VFour, VFour_isometry, reduced_four_eq_bellDiagonal hp0 hp1⟩

end MPOTensor.CPSVExample410Spectrum
