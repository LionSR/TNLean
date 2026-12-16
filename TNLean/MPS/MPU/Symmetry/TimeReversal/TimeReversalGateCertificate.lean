/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGates
import TNLean.MPS.MPU.StandardForm.SourceFactorChoiceGates
import TNLean.MPS.MPU.StandardForm.StandardFormDoubling
import TNLean.MPS.MPU.StandardForm.ConjugationSymmetry
import TNLean.MPS.Operator.DensityOperator.AreaLaw
import TNLean.MPS.Operator.Unitary.StaircaseGates
import QICLean.Analysis.Isometry.UnitPhaseScalar

/-!
# Local gate certificate for time reversal and transposition, without canonical form

Parameterizes both matrix anti-involutions (`isConj = true` for `ᴴ` with `σ = ±1`,
`isConj = false` for `ᵀ` with `‖c‖ = 1`) for the gate-level sufficiency proofs of
arXiv:1703.09188, `PropChiral` (lines 1201--1252) and `prop:local-char-transposition`
(lines 1258--1288). No canonical form or source factors are used.
-/

open scoped Matrix Kronecker
open Matrix

namespace MPOTensor

section AntiInvolutionAlgebra

/-- Matrix anti-involution: `ᴴ` (`isConj = true`) or `ᵀ` (`isConj = false`).
Source: arXiv:1703.09188, lines 1201--1288. -/
def applyAntiInvolution (isConj : Bool) {m n : Type*} (M : Matrix m n ℂ) : Matrix n m ℂ :=
  match isConj with | true => Mᴴ | false => Mᵀ

/-- Underlying scalar ring involution (`starRingEnd ℂ` for `true`, `RingHom.id ℂ` for `false`). -/
def antiInvScalar (isConj : Bool) : ℂ →+* ℂ :=
  match isConj with | true => starRingEnd ℂ | false => RingHom.id ℂ

/-- Companion operation `M ↦ J(Mᴴ)`: identity for `true`, entrywise conjugation for `false`. -/
def antiInvConj (isConj : Bool) {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℂ :=
  match isConj with | true => M | false => M.map (starRingEnd ℂ)

/-- Allowed local scalar constraint: `c = 1 ∨ c = -1` (`true`) or `‖c‖ = 1` (`false`).
Source: arXiv:1703.09188, `UUdaggertrick` and `UUtransposetrick`, lines 1214--1288. -/
def AntiInvPhase (isConj : Bool) (c : ℂ) : Prop :=
  match isConj with | true => c = 1 ∨ c = -1 | false => ‖c‖ = 1

variable (isConj : Bool) {m n p q m' n' : Type*}

@[simp] theorem applyAntiInvolution_apply (M : Matrix m n ℂ) (i : n) (j : m) :
    applyAntiInvolution isConj M i j = antiInvScalar isConj (M j i) := by cases isConj <;> rfl

@[simp] theorem applyAntiInvolution_applyAntiInvolution (M : Matrix m n ℂ) :
    applyAntiInvolution isConj (applyAntiInvolution isConj M) = M := by
  cases isConj <;> simp [applyAntiInvolution]

theorem applyAntiInvolution_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    applyAntiInvolution isConj (A * B) =
      applyAntiInvolution isConj B * applyAntiInvolution isConj A := by
  cases isConj <;> simp [applyAntiInvolution]

theorem applyAntiInvolution_smul (c : ℂ) (M : Matrix m n ℂ) :
    applyAntiInvolution isConj (c • M) =
      antiInvScalar isConj c • applyAntiInvolution isConj M := by
  cases isConj <;> simp [applyAntiInvolution, antiInvScalar]

theorem applyAntiInvolution_kronecker (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    applyAntiInvolution isConj (A ⊗ₖ B) =
      applyAntiInvolution isConj A ⊗ₖ applyAntiInvolution isConj B := by
  cases isConj with
  | true => exact Matrix.conjTranspose_kronecker A B
  | false => exact (Matrix.kroneckerMap_transpose (· * ·) A B).symm

theorem applyAntiInvolution_reindex (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℂ) :
    applyAntiInvolution isConj (Matrix.reindex e₁ e₂ M) =
      Matrix.reindex e₂ e₁ (applyAntiInvolution isConj M) := by
  cases isConj <;> simp [applyAntiInvolution]

theorem applyAntiInvolution_conjTranspose (M : Matrix m n ℂ) :
    applyAntiInvolution isConj Mᴴ = antiInvConj isConj M := by
  cases isConj with | true => exact M.conjTranspose_conjTranspose | false => rfl

theorem conjTranspose_applyAntiInvolution (M : Matrix m n ℂ) :
    (applyAntiInvolution isConj M)ᴴ = antiInvConj isConj M := by
  cases isConj with | true => exact M.conjTranspose_conjTranspose | false => rfl

theorem conjTranspose_antiInvConj (M : Matrix m n ℂ) :
    (antiInvConj isConj M)ᴴ = applyAntiInvolution isConj M := by
  cases isConj with
  | true => rfl
  | false => rw [← conjTranspose_applyAntiInvolution false M, Matrix.conjTranspose_conjTranspose]

theorem applyAntiInvolution_antiInvConj (M : Matrix m n ℂ) :
    applyAntiInvolution isConj (antiInvConj isConj M) = Mᴴ := by cases isConj <;> rfl

theorem antiInvConj_isUnitaryBetween [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix m n ℂ} (hM : M.IsUnitaryBetween) : (antiInvConj isConj M).IsUnitaryBetween := by
  cases isConj with | true => exact hM | false => exact hM.map_star

theorem applyAntiInvolution_isUnitaryBetween [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix m n ℂ} (hM : M.IsUnitaryBetween) :
    (applyAntiInvolution isConj M).IsUnitaryBetween := by
  have hC := antiInvConj_isUnitaryBetween isConj hM
  rw [← conjTranspose_antiInvConj isConj M]
  exact ⟨by simpa only [Matrix.IsIsometry, Matrix.IsCoisometry,
      Matrix.conjTranspose_conjTranspose] using hC.right,
    by simpa only [Matrix.IsIsometry, Matrix.IsCoisometry,
      Matrix.conjTranspose_conjTranspose] using hC.left⟩

theorem AntiInvPhase.norm_eq_one {isConj : Bool} {c : ℂ} (hc : AntiInvPhase isConj c) :
    ‖c‖ = 1 := by cases isConj with | true => rcases hc with rfl | rfl <;> simp | false => exact hc

theorem AntiInvPhase.antiInvScalar_eq {isConj : Bool} {c : ℂ} (hc : AntiInvPhase isConj c) :
    antiInvScalar isConj c = c := by
  cases isConj with | true => rcases hc with rfl | rfl <;> simp [antiInvScalar] | false => rfl

/-- Coordinate relabeling preserves the local anti-involution gate certificate
`A = c • (x ⊗ₖ J(x)) * J(B)`. Source: arXiv:1703.09188, lines 1214--1288. -/
theorem reindex_antiInv_certificate
    {ι₁ ι₂ κ₁ κ₂ P Q : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (eL : ι₁ ≃ κ₁) (eR : ι₂ ≃ κ₂) (eP : P ≃ Q)
    {A : Matrix (ι₁ × ι₂) P ℂ} {B : Matrix P (ι₂ × ι₁) ℂ} {x : Matrix ι₁ ι₂ ℂ} {c : ℂ}
    (h : A = c • (x ⊗ₖ applyAntiInvolution isConj x) * applyAntiInvolution isConj B) :
    Matrix.reindex (eL.prodCongr eR) eP A =
      c • (Matrix.reindex eL eR x ⊗ₖ
          applyAntiInvolution isConj (Matrix.reindex eL eR x)) *
        applyAntiInvolution isConj (Matrix.reindex eP (eR.prodCongr eL) B) := by
  let pL := eL.prodCongr eR; let pL' := eR.prodCongr eL
  have h' := congrArg (Matrix.reindexLinearEquiv ℂ ℂ pL eP) h
  rw [Matrix.smul_mul] at h'
  conv_rhs at h' => rw [map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ pL pL' eP]
  have hx : Matrix.reindexLinearEquiv ℂ ℂ pL pL' (x ⊗ₖ applyAntiInvolution isConj x) =
      Matrix.reindex eL eR x ⊗ₖ applyAntiInvolution isConj (Matrix.reindex eL eR x) := by
    rw [Matrix.coe_reindexLinearEquiv, applyAntiInvolution_reindex]
    exact (Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b) eL eR eR eL x _).symm
  rwa [hx, Matrix.coe_reindexLinearEquiv, Matrix.coe_reindexLinearEquiv,
    ← applyAntiInvolution_reindex, ← Matrix.smul_mul] at h'

end AntiInvolutionAlgebra

variable {d ℓ r N : ℕ}

/-- A local anti-involution equation `A = c • (x ⊗ₖ J(x)) * J(B)` yields gate gauges
`X, Y` with `J(B) = (X ⊗ₖ Y) * A` and `J(A) = B * (Y† ⊗ₖ X†)`.
Source: CPSV17, lines 1214--1237 and 1277--1282. -/
theorem antiInv_gate_gauges_of_local_phase (isConj : Bool)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Type*}
    (A : Matrix (ι × ι) P ℂ) (B : Matrix P (ι × ι) ℂ)
    (c : ℂ) (hc : AntiInvPhase isConj c) (x : Matrix.unitaryGroup ι ℂ)
    (hlocal : A = c • ((x : Matrix ι ι ℂ) ⊗ₖ
        applyAntiInvolution isConj (x : Matrix ι ι ℂ)) * applyAntiInvolution isConj B) :
    ∃ X Y : Matrix.unitaryGroup ι ℂ,
      applyAntiInvolution isConj B = ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A ∧
      applyAntiInvolution isConj A = B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ) := by
  have hcc : c * star c = 1 := Complex.mul_star_self_of_norm_eq_one hc.norm_eq_one
  have hcc' : star c * c = 1 := Complex.star_mul_self_of_norm_eq_one hc.norm_eq_one
  let xC := antiInvConj isConj (x : Matrix ι ι ℂ)
  have hxC := antiInvConj_isUnitaryBetween isConj (Matrix.isUnitaryBetween_coe_unitaryGroup x)
  let Y : Matrix.unitaryGroup ι ℂ := ⟨star c • xC, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (star c • xC)ᴴ * (star c • xC) = 1
    rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hcc, one_smul]
    exact hxC.left⟩
  let K := (x : Matrix ι ι ℂ) ⊗ₖ applyAntiInvolution isConj (x : Matrix ι ι ℂ)
  have hK : Kᴴ * K = 1 := ((Matrix.isUnitaryBetween_coe_unitaryGroup x).kronecker _ _
    (applyAntiInvolution_isUnitaryBetween isConj (Matrix.isUnitaryBetween_coe_unitaryGroup x))).left
  refine ⟨star x, Y, ?_, ?_⟩
  · have hXY : ((star x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ) =
        star c • Kᴴ := by
      change (x : Matrix ι ι ℂ)ᴴ ⊗ₖ (star c • xC) = _
      simp only [K, Matrix.kronecker_smul, Matrix.conjTranspose_kronecker,
        conjTranspose_applyAntiInvolution, xC]
    rw [hXY, hlocal]
    change applyAntiInvolution isConj B = (star c • Kᴴ) * ((c • K) * applyAntiInvolution isConj B)
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc, hK, Matrix.one_mul, hcc', one_smul]
  · have hYX : (Y : Matrix ι ι ℂ)ᴴ ⊗ₖ ((star x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ =
        c • (applyAntiInvolution isConj (x : Matrix ι ι ℂ) ⊗ₖ (x : Matrix ι ι ℂ)) := by
      change (star c • xC)ᴴ ⊗ₖ (x : Matrix ι ι ℂ)ᴴᴴ = _
      rw [Matrix.conjTranspose_smul, star_star, conjTranspose_antiInvConj,
        Matrix.conjTranspose_conjTranspose, Matrix.smul_kronecker]
    have h := congrArg (applyAntiInvolution isConj) hlocal
    rw [applyAntiInvolution_mul, applyAntiInvolution_smul, hc.antiInvScalar_eq,
      applyAntiInvolution_kronecker, applyAntiInvolution_applyAntiInvolution,
      applyAntiInvolution_applyAntiInvolution] at h
    simpa only [hYX] using h

/-- Local sign equation `A = σ (x ⊗ x†) B†` yields adjoint gate gauges `X, Y`.
Source: CPSV17, `PropChiral`, `UUdaggertrick` and `eq:dagger-sym-cond`, lines 1214--1236. -/
theorem adjoint_gate_gauges_of_local_sign
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Type*} (A : Matrix (ι × ι) P ℂ)
    (B : Matrix P (ι × ι) ℂ)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) (x : Matrix.unitaryGroup ι ℂ)
    (hlocal : A = σ • ((x : Matrix ι ι ℂ) ⊗ₖ (x : Matrix ι ι ℂ)ᴴ) * Bᴴ) :
    ∃ X Y : Matrix.unitaryGroup ι ℂ,
      Bᴴ = ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A ∧
      Aᴴ = B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ) :=
  antiInv_gate_gauges_of_local_phase true A B σ hσ x hlocal

/-- **Anti-involution of a standard-form circuit.** Source: arXiv:1703.09188,
lines 1214--1226 and 1277--1282. -/
theorem twoSiteCircuit_antiInv (isConj : Bool) {α : Type*} [NeZero N]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    applyAntiInvolution isConj
        (twoSiteShiftedLayer (N := N) v * twoSiteUnshiftedLayer (N := N) u) =
      (twoSiteShiftedLayer (N := N) (applyAntiInvolution isConj u) *
        twoSiteUnshiftedLayer (N := N) (applyAntiInvolution isConj v)).submatrix
          (twoSiteShiftedPairEquiv (β := α) (γ := α))
          (twoSiteShiftedPairEquiv (β := α) (γ := α)) := by
  ext a b
  simp only [applyAntiInvolution_apply, Matrix.mul_apply, map_sum, map_mul, submatrix_apply]
  rw [← (twoSiteShiftedPairEquiv (N := N) (β := Fin ℓ) (γ := Fin r)).symm.sum_comp]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_comm]
  congr 1
  · simp only [twoSiteShiftedLayer, twoSiteUnshiftedLayer, applyAntiInvolution_apply, map_prod]
    exact (Fintype.prod_equiv (Equiv.addRight 1) _ _ fun x ↦ by simp [twoSiteShiftedPairEquiv]).symm
  · simp only [twoSiteShiftedLayer, twoSiteUnshiftedLayer, applyAntiInvolution_apply, map_prod]
    exact Finset.prod_congr rfl fun x _ ↦ by simp [twoSiteShiftedPairEquiv]

/-- **The adjoint of a standard-form circuit.** Source: arXiv:1703.09188,
`UUdaggertrick`, lines 1214--1226. -/
theorem twoSiteCircuit_conjTranspose {α : Type*} [NeZero N]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    (twoSiteShiftedLayer (N := N) v * twoSiteUnshiftedLayer (N := N) u)ᴴ =
      (twoSiteShiftedLayer (N := N) uᴴ * twoSiteUnshiftedLayer (N := N) vᴴ).submatrix
        (twoSiteShiftedPairEquiv (β := α) (γ := α))
        (twoSiteShiftedPairEquiv (β := α) (γ := α)) :=
  twoSiteCircuit_antiInv true u v

/-- The `2N` spins of a configuration of `N` physical pairs, in chain order. -/
def pairConfigFlat {α : Type*} (a : Fin N → α × α) : Fin (N * 2) → α := fun k ↦
  let p := finProdFinEquiv.symm k; if p.snd = 0 then (a p.fst).fst else (a p.fst).snd

private theorem evalWord_blockOp_two_ofFn {α : Type*} {D : ℕ}
    (V : MPTensor (α × α) (Fin D)) (a b : Fin N → α × α) :
    evalWord (V.blockOp 2) (List.ofFn fun x ↦ (finTwoArrowEquiv α).symm (a x))
        (List.ofFn fun x ↦ (finTwoArrowEquiv α).symm (b x)) =
      evalWord V (List.ofFn (pairConfigFlat a)) (List.ofFn (pairConfigFlat b)) := by
  rw [evalWord_ofFn, evalWord_ofFn, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 1; refine List.ofFn_inj.mpr (funext fun x ↦ ?_)
  have h0 : (⟨x * 2, by omega⟩ : Fin (N * 2)) = finProdFinEquiv (x, 0) := by
    ext; simp [finProdFinEquiv_apply_val]; ring
  have h1 : (⟨x * 2 + 1, by omega⟩ : Fin (N * 2)) = finProdFinEquiv (x, 1) := by
    ext; simp [finProdFinEquiv_apply_val]; ring
  simp [List.ofFn_succ, MPTensor.blockOp_apply, finTwoArrowEquiv_symm_apply, pairConfigFlat, h0, h1]

private theorem ofFn_pairConfigFlat_shifted {α : Type*} [NeZero N] (a : Fin N → α × α) :
    List.ofFn (pairConfigFlat (twoSiteShiftedPairEquiv (β := α) (γ := α) a)) =
      (List.ofFn (pairConfigFlat a)).rotate 1 := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
  simp only [List.length_ofFn] at h₁
  rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.length_ofFn]
  obtain ⟨⟨x, j⟩, hk⟩ := finProdFinEquiv.surjective (⟨k, h₁⟩ : Fin (N * 2))
  have hkv : k = j + 2 * x := by
    have := congrArg Fin.val hk; simpa [finProdFinEquiv_apply_val] using this.symm
  rw [show (⟨k, h₁⟩ : Fin (N * 2)) = finProdFinEquiv (x, j) from hk.symm]
  fin_cases j
  · have hidx : (⟨(k + 1) % (N * 2), Nat.mod_lt _ (by omega)⟩ : Fin (N * 2)) =
        finProdFinEquiv (x, 1) := by
      ext; simp only [finProdFinEquiv_apply_val, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by simp at hkv; omega)]; simp at hkv; omega
    rw [hidx]; simp [pairConfigFlat, twoSiteShiftedPairEquiv]
  · have hidx : (⟨(k + 1) % (N * 2), Nat.mod_lt _ (by omega)⟩ : Fin (N * 2)) =
        finProdFinEquiv (x + 1, 0) := by
      ext; simp only [finProdFinEquiv_apply_val, Fin.val_zero, zero_add, Fin.val_add]
      simp only at hkv
      rw [hkv, show 1 + 2 * (x : ℕ) + 1 = 2 * ((x : ℕ) + 1) by ring, mul_comm N 2,
        Nat.mul_mod_mul_left]
      congr 1; rw [Fin.val_one', Nat.add_mod_mod]
    rw [hidx]; simp [pairConfigFlat, twoSiteShiftedPairEquiv]

private theorem evalWord_append_singleton_tensor {α : Type*} {D : ℕ}
    (M : MPTensor (α × α) (Fin D)) :
    ∀ (u v : List α), u.length = v.length → ∀ (a b : α),
      evalWord M (u ++ [a]) (v ++ [b]) = evalWord M u v * M (a, b)
  | [], [], _, a, b => by simp [evalWord]
  | x :: u, y :: v, h, a, b => by
    simp only [List.cons_append, evalWord_cons,
      evalWord_append_singleton_tensor M u v (Nat.succ.inj h) a b, Matrix.mul_assoc]

private theorem trace_evalWord_rotate_one_tensor {α : Type*} {D : ℕ}
    (M : MPTensor (α × α) (Fin D)) :
    ∀ (u v : List α), u.length = v.length →
      (evalWord M (u.rotate 1) (v.rotate 1)).trace = (evalWord M u v).trace
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    simp only [List.rotate_cons_succ, List.rotate_zero, evalWord_cons,
      evalWord_append_singleton_tensor M u v (Nat.succ.inj h) a b]
    exact Matrix.trace_mul_comm _ _

/-- The periodic operator of a two-site block, read in pair coordinates, is invariant under
translation of the chain by one site of the original tensor. -/
theorem mpo_blockOp_two_submatrix_shifted {α : Type*} [NeZero N] {D : ℕ}
    (V : MPTensor (α × α) (Fin D)) :
    (Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
        (mpo (V.blockOp 2) N)).submatrix (twoSiteShiftedPairEquiv (β := α) (γ := α))
        (twoSiteShiftedPairEquiv (β := α) (γ := α)) =
      Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
        (mpo (V.blockOp 2) N) := by
  ext a b
  simp only [submatrix_apply, reindex_apply, Equiv.symm_symm, mpo_apply, mpoMatrixEntry]
  change trace (evalWord (V.blockOp 2)
      (List.ofFn fun x ↦
        (finTwoArrowEquiv α).symm (twoSiteShiftedPairEquiv (β := α) (γ := α) a x))
      (List.ofFn fun x ↦
        (finTwoArrowEquiv α).symm (twoSiteShiftedPairEquiv (β := α) (γ := α) b x))) =
    trace (evalWord (V.blockOp 2) (List.ofFn fun x ↦ (finTwoArrowEquiv α).symm (a x))
      (List.ofFn fun x ↦ (finTwoArrowEquiv α).symm (b x)))
  rw [evalWord_blockOp_two_ofFn, evalWord_blockOp_two_ofFn, ofFn_pairConfigFlat_shifted,
    ofFn_pairConfigFlat_shifted, trace_evalWord_rotate_one_tensor V _ _ (by simp)]

/-- **Gate-level local certificate for anti-involution symmetry.** No canonical form
or source factors are used. Source: arXiv:1703.09188, lines 1214--1236 and 1266--1282. -/
theorem TwoSiteStandardFormData.mpo_blockOp_two_eq_antiInv_of_local_phase
    (isConj : Bool) {α : Type*} [Fintype α] [DecidableEq α] {D q : ℕ}
    {V : MPTensor (α × α) (Fin D)} {A : Matrix (Fin q × Fin q) (α × α) ℂ}
    {B : Matrix (α × α) (Fin q × Fin q) ℂ} (S : TwoSiteStandardFormData (V.blockOp 2) A B)
    (c : ℂ) (hc : AntiInvPhase isConj c) (x : Matrix.unitaryGroup (Fin q) ℂ)
    (hlocal : A = c • ((x : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
        applyAntiInvolution isConj (x : Matrix (Fin q) (Fin q) ℂ)) * applyAntiInvolution isConj B)
    (N : ℕ) [NeZero N] :
    mpo (V.blockOp 2) N = applyAntiInvolution isConj (mpo (V.blockOp 2) N) := by
  have hS := S.mpo_eq_shifted_mul_unshifted (N := N) _ A B
  obtain ⟨X, Y, h₁, h₂⟩ := antiInv_gate_gauges_of_local_phase isConj A B c hc x hlocal
  have hC : applyAntiInvolution isConj
      (twoSiteShiftedLayer (N := N) B * twoSiteUnshiftedLayer (N := N) A) =
      twoSiteShiftedLayer (N := N) B * twoSiteUnshiftedLayer (N := N) A := by
    rw [twoSiteCircuit_antiInv, h₁, h₂, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, twoSiteCircuit_eq_of_gate_gauges, ← hS,
      mpo_blockOp_two_submatrix_shifted]
  apply (Matrix.reindex (twoSitePairConfigEquiv α N).symm
    (twoSitePairConfigEquiv α N).symm).injective
  rw [← applyAntiInvolution_reindex, hS, hC]

/-- **Local certificate for time reversal.** Source: arXiv:1703.09188, `PropChiral`,
`UUdaggertrick` and `eq:dagger-sym-cond`, lines 1214--1236. -/
theorem TwoSiteStandardFormData.mpo_blockOp_two_eq_conjTranspose_of_local_sign
    {α : Type*} [Fintype α] [DecidableEq α] {D q : ℕ}
    {V : MPTensor (α × α) (Fin D)} {A : Matrix (Fin q × Fin q) (α × α) ℂ}
    {B : Matrix (α × α) (Fin q × Fin q) ℂ} (S : TwoSiteStandardFormData (V.blockOp 2) A B)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) (x : Matrix.unitaryGroup (Fin q) ℂ)
    (hlocal : A = σ • ((x : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (x : Matrix (Fin q) (Fin q) ℂ)ᴴ) * Bᴴ)
    (N : ℕ) [NeZero N] : mpo (V.blockOp 2) N = (mpo (V.blockOp 2) N)ᴴ :=
  S.mpo_blockOp_two_eq_antiInv_of_local_phase true σ hσ x hlocal N

/-- Anti-involution invariance of the two-site block on `m` sites gives the same symmetry
of the original operator on `2m` sites. -/
theorem mpo_even_eq_antiInv_of_blockOp_two (isConj : Bool) {α : Type*} {D : ℕ}
    {V : MPTensor (α × α) (Fin D)} {m : ℕ}
    (h : mpo (V.blockOp 2) m = applyAntiInvolution isConj (mpo (V.blockOp 2) m)) :
    mpo V (m + m) = applyAntiInvolution isConj (mpo V (m + m)) := by
  rw [mpo_blockOp, applyAntiInvolution_reindex] at h
  have h' := (Matrix.reindex _ _).injective h
  rwa [Nat.mul_two] at h'

/-- Self-adjointness of the two-site block on `m` sites is self-adjointness on `2m` sites. -/
theorem mpo_even_eq_conjTranspose_of_blockOp_two {α : Type*} {D : ℕ}
    {V : MPTensor (α × α) (Fin D)} {m : ℕ} (h : mpo (V.blockOp 2) m = (mpo (V.blockOp 2) m)ᴴ) :
    mpo V (m + m) = (mpo V (m + m))ᴴ :=
  mpo_even_eq_antiInv_of_blockOp_two true h

/-- For square gates, the doubled unshifted gate is the four-spin gate `v₂₃ u₁₂ u₃₄`. -/
theorem doubledU_eq_reindex_staircase (u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    doubledU u v = Matrix.reindex
      (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin (Fin d))).trans finProdFinEquiv)
        ((Equiv.prodCongr (Fintype.equivFin (Fin d)) (Equiv.refl (Fin d))).trans finProdFinEquiv))
      (Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm)
      (staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  obtain ⟨⟨i₁, i₂'⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨i₂, rfl⟩ := (Fintype.equivFin (Fin d)).surjective i₂'
  obtain ⟨⟨j₁', j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨j₁, rfl⟩ := (Fintype.equivFin (Fin d)).surjective j₁'
  obtain ⟨⟨k₁, k₂⟩, rfl⟩ := (finTwoArrowEquiv (Fin d)).symm.surjective k
  obtain ⟨⟨l₁, l₂⟩, rfl⟩ := (finTwoArrowEquiv (Fin d)).symm.surjective l
  rw [doubledU_apply]
  simp [staircaseMiddle, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Finset.sum_ite_eq, finTwoArrowEquiv_symm_apply]

/-- For square gates, the doubled shifted gate is the middle gate `v₂₃`. -/
theorem doubledV_eq_reindex_staircase (v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    doubledV v = Matrix.reindex
      (Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm)
      (Equiv.prodCongr
        ((Equiv.prodCongr (Fintype.equivFin (Fin d)) (Equiv.refl (Fin d))).trans finProdFinEquiv)
        ((Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin (Fin d))).trans finProdFinEquiv))
      (staircaseMiddle (A := Fin d) (E := Fin d) v) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (finTwoArrowEquiv (Fin d)).symm.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (finTwoArrowEquiv (Fin d)).symm.surjective j
  obtain ⟨⟨k₁', k₂⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨k₁, rfl⟩ := (Fintype.equivFin (Fin d)).surjective k₁'
  obtain ⟨⟨l₁, l₂'⟩, rfl⟩ := finProdFinEquiv.surjective l
  obtain ⟨l₂, rfl⟩ := (Fintype.equivFin (Fin d)).surjective l₂'
  rw [doubledV_apply]
  simp [staircaseMiddle, kroneckerMap_apply, Matrix.one_apply, finTwoArrowEquiv_symm_apply]

end MPOTensor
