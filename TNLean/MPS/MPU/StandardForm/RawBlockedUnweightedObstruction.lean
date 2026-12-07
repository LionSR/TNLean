/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Real.ComplexSqrt
import TNLean.MPS.MPU.Index.IdentityIndex
import TNLean.MPS.MPU.Simple.SourceFactorChoice
import TNLean.MPS.Transfer.Scaling

/-!
# Sharp obstruction to one-sided unweighted source factors

When an arbitrary (possibly nonminimal) matrix product unitary tensor is blocked past
its virtual transient, its stabilized normalized transfer map takes the rank-one form
$X \mapsto \operatorname{tr}(L X)\,R$ with $L, R \succeq 0$.  One might hope that
whenever the right fixed matrix $R$ is strictly positive definite ($R > 0$), the
one-sided $R$-normalized source factors of `SourceFactors.lean` (which weight the first
cut by $I \otimes R$ and leave the second cut unweighted, $X_2 = V_2^\dagger$) already
yield unitary gates after blocking $k \ge 3 D^2$ or $k = D^4$ sites.

This module refutes that expectation sharply.  The bond-$2$ nilpotent-bordered qubit
identity tensor
$$
  A^{(i,j)} = \begin{pmatrix} \delta_{i,j} & 0 \\ \delta_{i,0}\delta_{j,0} & 0 \end{pmatrix}
$$
generates the identity unitary $I_{2^N}$ at every positive length $N$, has stabilized
normalized transfer map $E_{A_k}(X) = \operatorname{tr}(L X)\,R$ for every $k \ge 1$
with singular $L = \operatorname{diag}(1, 0) \succeq 0$ and **strictly positive definite**
$R = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1/2 \end{pmatrix} > 0$, and already achieves the
exact canonical-form-II source ranks $r[A_k] = \ell[A_k] = 2^k$ at every $k \ge 1$.
Nevertheless, for every $k \ge 1$ (including all $k \ge 3 \cdot 2^2$ and $k = 2^4$),
every choice of compact SVDs of `sourceCutM₁ (A.blockOp k)` and `sourceCutM₂ (A.blockOp k)`,
and every scalar $c \in \mathbb{C}$, the literal one-sided unweighted source gates satisfy
$u^\dagger u \neq c I$ and $v v^\dagger \neq c I$, so neither $c u$ nor $c v$ is unitary.

Thus two-sided $(L, R)$-normalization (developed in `TwoSidedSourceFactors.lean` and
`RawBlockedSourceFactorTransport.lean`) is strictly necessary whenever $L$ is not a
scalar multiple of the identity, even if $R > 0$ and the raw source ranks have stabilized.

## Main results

* `MPOTensor.exists_isMPU_posDef_rightFixed_unweighted_sourceGates_not_proportional_unitary`:
  all-length ($k \ge 1$), all-SVD, all-scalar no-go for one-sided unweighted gates.
* `MPOTensor.exists_isMPU_posDef_rightFixed_selected_unweighted_gates_not_unitary_of_three_sq_le`:
  blocking past $3 D^2$ does not rescue the selected one-sided unweighted gates.
* `MPOTensor.exists_isMPU_posDef_rightFixed_selected_unweighted_gates_not_unitary_pow_four`:
  the same obstruction at CPSV17's blocking length $k = D^4$.

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Section III--IV.
* `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

open scoped Matrix BigOperators ComplexOrder Kronecker
open Matrix

namespace MPOTensor

/-! ### Bond-2 nilpotent-bordered qubit identity witness -/

/-- The bond-2 nilpotent-bordered qubit identity tensor
`A(i, j) = [[δ_{i,j}, 0], [δ_{i,0} δ_{j,0}, 0]]`. -/
private def leftSingularBorderedIdentity : MPOTensor 2 2 :=
  fun (i, j) a b =>
    (if a = 0 ∧ b = 0 ∧ i = j then (1 : ℂ) else 0) +
    (if a = 1 ∧ b = 0 ∧ i = 0 ∧ j = 0 then 1 else 0)

/-- The singular left fixed matrix `L = diag(1, 0)`. -/
private def witnessLeftFixed : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), 0], ![0, 0]]

/-- The strictly positive-definite right fixed matrix `R = [[1, 1/2], [1/2, 1/2]]`. -/
private noncomputable def witnessRightFixed : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), (1 / 2 : ℂ)], ![(1 / 2 : ℂ), (1 / 2 : ℂ)]]

private def headTailEquiv (n : ℕ) : (Fin 2 × (Fin n → Fin 2)) ≃ (Fin (n + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun σ := (σ 0, σ ∘ Fin.succ)
  left_inv := fun ⟨a, f⟩ => by
    ext
    · rfl
    · rfl
  right_inv σ := by
    ext i
    refine Fin.cases rfl (fun j => rfl) i

private theorem fin_two_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem leftSingularBorderedIdentity_blockOp_succ_apply (n : ℕ)
    (σ τ : Fin (n + 1) → Fin 2) (a b : Fin 2) :
    leftSingularBorderedIdentity.blockOp (n + 1) (σ, τ) a b =
      (if a = 0 ∧ b = 0 ∧ σ = τ then (1 : ℂ) else 0) +
      (if a = 1 ∧ b = 0 ∧ σ = τ ∧ σ 0 = 0 then 1 else 0) := by
  induction n generalizing a b with
  | zero =>
      rw [MPTensor.blockOp_one]
      have hστ : σ = τ ↔ σ 0 = τ 0 :=
        ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
      by_cases h2 : σ 0 = 0
      · by_cases h3 : τ 0 = 0
        · fin_cases a <;> fin_cases b <;> simp [leftSingularBorderedIdentity, hστ, h2, h3]
        · have h3' := fin_two_eq_one_of_ne_zero h3
          fin_cases a <;> fin_cases b <;> simp [leftSingularBorderedIdentity, hστ, h2, h3']
      · have h2' := fin_two_eq_one_of_ne_zero h2
        by_cases h3 : τ 0 = 0
        · fin_cases a <;> fin_cases b <;> simp [leftSingularBorderedIdentity, hστ, h2', h3]
        · have h3' := fin_two_eq_one_of_ne_zero h3
          fin_cases a <;> fin_cases b <;> simp [leftSingularBorderedIdentity, hστ, h2', h3']
  | succ n ih =>
      rw [MPTensor.blockOp_succ_apply, Matrix.mul_apply, Fin.sum_univ_two]
      have hcol1 : leftSingularBorderedIdentity (σ 0, τ 0) a 1 = 0 := by
        simp [leftSingularBorderedIdentity]
      rw [hcol1, zero_mul, add_zero, ih (σ ∘ Fin.succ) (τ ∘ Fin.succ) 0 b]
      have hστ : σ = τ ↔ σ 0 = τ 0 ∧ σ ∘ Fin.succ = τ ∘ Fin.succ :=
        ⟨fun h => ⟨congrFun h 0, congrArg (· ∘ Fin.succ) h⟩,
         fun ⟨h0, hs⟩ => funext fun i => Fin.cases h0 (fun j => congrFun hs j) i⟩
      by_cases h2 : σ 0 = 0
      · by_cases h3 : τ 0 = 0
        · fin_cases a <;> fin_cases b <;> by_cases hs : σ ∘ Fin.succ = τ ∘ Fin.succ <;>
            simp [leftSingularBorderedIdentity, hστ, h2, h3, hs]
        · have h3' := fin_two_eq_one_of_ne_zero h3
          fin_cases a <;> fin_cases b <;> by_cases hs : σ ∘ Fin.succ = τ ∘ Fin.succ <;>
            simp [leftSingularBorderedIdentity, hστ, h2, h3', hs]
      · have h2' := fin_two_eq_one_of_ne_zero h2
        by_cases h3 : τ 0 = 0
        · fin_cases a <;> fin_cases b <;> by_cases hs : σ ∘ Fin.succ = τ ∘ Fin.succ <;>
            simp [leftSingularBorderedIdentity, hστ, h2', h3, hs]
        · have h3' := fin_two_eq_one_of_ne_zero h3
          fin_cases a <;> fin_cases b <;> by_cases hs : σ ∘ Fin.succ = τ ∘ Fin.succ <;>
            simp [leftSingularBorderedIdentity, hστ, h2', h3', hs]

private theorem mpo_leftSingularBorderedIdentity (N : ℕ) (hN : 0 < N) :
    mpo leftSingularBorderedIdentity N = mpo (identityMPUTensor 2) N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  ext σ τ
  rw [mpo_apply, mpoMatrixEntry, ← blockOp_apply_eq_evalWord, Matrix.trace,
    mpo_identityMPUTensor, Matrix.one_apply, Fin.sum_univ_two]
  change leftSingularBorderedIdentity.blockOp (n + 1) (σ, τ) 0 0 +
      leftSingularBorderedIdentity.blockOp (n + 1) (σ, τ) 1 1 = _
  rw [leftSingularBorderedIdentity_blockOp_succ_apply,
    leftSingularBorderedIdentity_blockOp_succ_apply]
  simp

private theorem leftSingularBorderedIdentity_isMPU : IsMPU leftSingularBorderedIdentity := by
  intro N hN
  rw [mpo_leftSingularBorderedIdentity N (by omega)]
  exact identityMPUTensor_isMPU 2 N hN

private theorem witnessLeftFixed_posSemidef : witnessLeftFixed.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [witnessLeftFixed]
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessLeftFixed, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.star_apply, zero_mul, add_zero, one_mul, mul_zero]
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

private theorem witnessLeftFixed_not_posDef : ¬ witnessLeftFixed.PosDef := by
  intro hpd
  let v : Fin 2 → ℂ := ![0, 1]
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [v] at h1
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
  have hzero : star v ⬝ᵥ witnessLeftFixed *ᵥ v = 0 := by
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessLeftFixed]
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

private theorem witnessRightFixed_posDef : witnessRightFixed.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [witnessRightFixed]
  · have hquad : star x ⬝ᵥ witnessRightFixed *ᵥ x =
        ((1 / 2 : ℝ) : ℂ) * (star (x 0) * x 0) +
          ((1 / 2 : ℝ) : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessRightFixed, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.star_apply, star_add]
      push_cast
      ring
    rw [hquad]
    have hnorm : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hnorm, hnorm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hrealPos : 0 < (1 / 2 : ℝ) * Complex.normSq (x 0) +
        (1 / 2 : ℝ) * Complex.normSq (x 0 + x 1) := by
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := by
          intro h1
          apply hx
          ext i
          fin_cases i
          · exact h0
          · exact h1
        have hsq : 0 < Complex.normSq (x 0 + x 1) := by
          rw [h0, zero_add]
          exact Complex.normSq_pos.mpr h1
        have h0nonneg : 0 ≤ Complex.normSq (x 0) := Complex.normSq_nonneg _
        nlinarith
      · have hsq : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr h0
        have h1nonneg : 0 ≤ Complex.normSq (x 0 + x 1) := Complex.normSq_nonneg _
        nlinarith
    exact Complex.zero_lt_real.mpr hrealPos

private theorem transferMap_leftSingularBorderedIdentity_blockOp (n : ℕ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Kraus.transferMap (normalizedFlattening (leftSingularBorderedIdentity.blockOp (n + 1))) X =
      Matrix.trace (witnessLeftFixed * X) • witnessRightFixed := by
  have hflat : normalizedFlattening (leftSingularBorderedIdentity.blockOp (n + 1)) =
      fun p => ((Real.sqrt (Fintype.card (Fin (n + 1) → Fin 2)) : ℂ)⁻¹) •
        leftSingularBorderedIdentity.blockOp (n + 1) p := by
    funext p
    simp [normalizedFlattening]
  rw [hflat, MPSTensor.transferMap_smul]
  have hcard : Fintype.card (Fin (n + 1) → Fin 2) = 2 ^ (n + 1) := by simp
  have hinv : ((Real.sqrt (Fintype.card (Fin (n + 1) → Fin 2)) : ℂ)⁻¹) *
      (starRingEnd ℂ) ((Real.sqrt (Fintype.card (Fin (n + 1) → Fin 2)) : ℂ)⁻¹) =
      ((2 ^ (n + 1) : ℂ)⁻¹) := by
    rw [hcard, map_inv₀, Complex.conj_ofReal]
    have hsq := Complex.ofReal_sqrt_inv_mul_self (2 ^ (n + 1) : ℝ) (by positivity)
    simpa [Nat.cast_pow] using hsq
  rw [hinv]
  have hraw : Kraus.transferMap (leftSingularBorderedIdentity.blockOp (n + 1)) X =
      ((2 ^ (n + 1) : ℂ) * X 0 0) • witnessRightFixed := by
    rw [Kraus.transferMap_apply, Fintype.sum_prod_type]
    have hdiag : ∀ σ : Fin (n + 1) → Fin 2,
        (∑ τ : Fin (n + 1) → Fin 2,
          leftSingularBorderedIdentity.blockOp (n + 1) (σ, τ) * X *
            (leftSingularBorderedIdentity.blockOp (n + 1) (σ, τ))ᴴ) =
          leftSingularBorderedIdentity.blockOp (n + 1) (σ, σ) * X *
            (leftSingularBorderedIdentity.blockOp (n + 1) (σ, σ))ᴴ := fun σ => by
      refine Fintype.sum_eq_single σ fun τ hτ => ?_
      have hzero : leftSingularBorderedIdentity.blockOp (n + 1) (σ, τ) = 0 := by
        ext a b
        rw [leftSingularBorderedIdentity_blockOp_succ_apply]
        simp [hτ.symm]
      rw [hzero, Matrix.zero_mul, Matrix.zero_mul]
    simp_rw [hdiag]
    have hterm : ∀ σ : Fin (n + 1) → Fin 2,
        leftSingularBorderedIdentity.blockOp (n + 1) (σ, σ) * X *
            (leftSingularBorderedIdentity.blockOp (n + 1) (σ, σ))ᴴ =
          if σ 0 = 0 then X 0 0 • Matrix.of ![![(1 : ℂ), 1], ![1, 1]]
          else X 0 0 • Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := fun σ => by
      have hmat : leftSingularBorderedIdentity.blockOp (n + 1) (σ, σ) =
          if σ 0 = 0 then Matrix.of ![![(1 : ℂ), 0], ![1, 0]]
          else Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := by
        ext a b
        rw [leftSingularBorderedIdentity_blockOp_succ_apply]
        by_cases h0 : σ 0 = 0 <;> fin_cases a <;> fin_cases b <;> simp [h0]
      rw [hmat]
      by_cases h0 : σ 0 = 0
      · simp only [h0, ite_true]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · simp only [h0, ite_false]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    simp_rw [hterm]
    rw [← (headTailEquiv n).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [headTailEquiv, Equiv.coe_fn_mk, Fin.cons_zero, ite_true,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [witnessRightFixed, pow_succ] <;> ring
  rw [hraw, smul_smul]
  have h2ne : (2 ^ (n + 1) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have htr : Matrix.trace (witnessLeftFixed * X) = X 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.vecMul, dotProduct, witnessLeftFixed]
  rw [htr, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-! ### Explicit compact SVDs and exact unweighted source gates -/

private noncomputable def wordEquiv (n : ℕ) :
    (Fin (n + 1) → Fin 2) ≃ Fin (2 ^ (n + 1)) :=
  (Fintype.equivFin (Fin (n + 1) → Fin 2)).trans
    (finCongr (by simp : Fintype.card (Fin (n + 1) → Fin 2) = 2 ^ (n + 1)))

private noncomputable def explicitSingVal (n : ℕ) (q : Fin (2 ^ (n + 1))) : ℝ :=
  if ((wordEquiv n).symm q) 0 = 0 then Real.sqrt 2 else 1

private theorem explicitSingVal_pos (n : ℕ) (q : Fin (2 ^ (n + 1))) :
    0 < explicitSingVal n q := by
  dsimp [explicitSingVal]; split_ifs <;> positivity

private noncomputable def explicitV₁ (n : ℕ) :
    Matrix (Fin (2 ^ (n + 1))) ((Fin (n + 1) → Fin 2) × Fin 2) ℂ :=
  fun q (σ, b) => if (wordEquiv n).symm q = σ ∧ b = 0 then 1 else 0

private noncomputable def explicitU₁ (n : ℕ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin 2 × (Fin (n + 1) → Fin 2)) ℂ :=
  fun q (a, τ) =>
    if (wordEquiv n).symm q = τ then
      (if τ 0 = 0 then (Real.sqrt 2 : ℂ)⁻¹ else (if a = 0 then 1 else 0))
    else 0

private noncomputable def explicitV₂ (n : ℕ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin 2 × (Fin (n + 1) → Fin 2)) ℂ :=
  explicitU₁ n

private noncomputable def explicitU₂ (n : ℕ) :
    Matrix (Fin (2 ^ (n + 1))) ((Fin (n + 1) → Fin 2) × Fin 2) ℂ :=
  explicitV₁ n

private noncomputable def explicitDiag (n : ℕ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.diagonal fun q => (explicitSingVal n q : ℂ)

private noncomputable def explicitInvDiag (n : ℕ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.diagonal fun q => (((explicitSingVal n q)⁻¹ : ℝ) : ℂ)

private theorem explicitV₁_isCoisometry (n : ℕ) : (explicitV₁ n).IsCoisometry := by
  change explicitV₁ n * (explicitV₁ n)ᴴ = 1
  ext q q'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Fintype.sum_eq_single ((wordEquiv n).symm q)]
  · rw [Fin.sum_univ_two]
    by_cases hq : q = q'
    · subst hq; simp [explicitV₁]
    · have hne : (wordEquiv n).symm q' ≠ (wordEquiv n).symm q :=
        fun h => hq ((wordEquiv n).symm.injective h).symm
      simp [explicitV₁, hq, hne]
  · intro σ hσ
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [explicitV₁, Ne.symm hσ]

private theorem explicitU₁_isCoisometry (n : ℕ) : (explicitU₁ n).IsCoisometry := by
  change explicitU₁ n * (explicitU₁ n)ᴴ = 1
  ext q q'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_comm,
    Fintype.sum_eq_single ((wordEquiv n).symm q)]
  · rw [Fin.sum_univ_two]
    by_cases hq : q = q'
    · subst hq
      by_cases h0 : ((wordEquiv n).symm q) 0 = 0
      · simp only [explicitU₁, Matrix.conjTranspose_apply, ite_true, h0,
          Complex.star_def, map_inv₀, Complex.conj_ofReal]
        have hsq := Complex.ofReal_sqrt_inv_mul_self 2 zero_le_two
        rw [hsq]
        norm_num
      · simp [explicitU₁, h0]
    · have hne : (wordEquiv n).symm q' ≠ (wordEquiv n).symm q :=
        fun h => hq ((wordEquiv n).symm.injective h).symm
      simp [explicitU₁, hq, hne]
  · intro τ hτ
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [explicitU₁, Ne.symm hτ]

private theorem explicitDiag_mul_invDiag (n : ℕ) : explicitDiag n * explicitInvDiag n = 1 := by
  ext q q'
  by_cases hq : q = q'
  · subst hq
    have hne : (explicitSingVal n q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (explicitSingVal_pos n q).ne'
    simp [explicitDiag, explicitInvDiag, hne]
  · simp [explicitDiag, explicitInvDiag, hq]

private noncomputable def explicitSVD₁ (n : ℕ) :
    SourceCutSVD (sourceCutM₁ (leftSingularBorderedIdentity.blockOp (n + 1))) (2 ^ (n + 1)) where
  V := explicitV₁ n
  U := explicitU₁ n
  diagonal := explicitDiag n
  inverseDiagonal := explicitInvDiag n
  factorization := by
    ext ⟨σ, b⟩ ⟨a, τ⟩
    rw [sourceCutM₁_apply, leftSingularBorderedIdentity_blockOp_succ_apply, Matrix.mul_assoc,
      Matrix.mul_apply, Fintype.sum_eq_single (wordEquiv n σ)]
    · have hsqrtNe : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      simp only [Matrix.conjTranspose_apply, explicitV₁, explicitDiag, explicitU₁, explicitSingVal,
        Matrix.diagonal_mul, Equiv.symm_apply_apply, true_and]
      by_cases hb : b = 0
      · subst hb
        by_cases hστ : σ = τ
        · subst hστ
          by_cases h0 : σ 0 = 0
          · fin_cases a <;> simp [h0, hsqrtNe]
          · fin_cases a <;> simp [h0]
        · simp [hστ]
      · simp [hb]
    · intro q hq
      have hne : (wordEquiv n).symm q ≠ σ :=
        fun h => hq ((wordEquiv n).symm.injective (by simpa using h))
      simp [explicitV₁, hne]
  V_coisometry := explicitV₁_isCoisometry n
  U_coisometry := explicitU₁_isCoisometry n
  diagonal_isDiag := Matrix.isDiag_diagonal _
  diagonal_posDef :=
    Matrix.posDef_diagonal_iff.mpr fun q => Complex.zero_lt_real.mpr (explicitSingVal_pos n q)
  inverseDiagonal_isDiag := Matrix.isDiag_diagonal _
  inverseDiagonal_posDef := Matrix.posDef_diagonal_iff.mpr fun q =>
    Complex.zero_lt_real.mpr (inv_pos.mpr (explicitSingVal_pos n q))
  diagonal_mul_inverseDiagonal := explicitDiag_mul_invDiag n

private noncomputable def explicitSVD₂ (n : ℕ) :
    SourceCutSVD (sourceCutM₂ (leftSingularBorderedIdentity.blockOp (n + 1))) (2 ^ (n + 1)) where
  V := explicitV₂ n
  U := explicitU₂ n
  diagonal := explicitDiag n
  inverseDiagonal := explicitInvDiag n
  factorization := by
    ext ⟨a, σ⟩ ⟨τ, b⟩
    rw [sourceCutM₂_apply, leftSingularBorderedIdentity_blockOp_succ_apply, Matrix.mul_assoc,
      Matrix.mul_apply, Fintype.sum_eq_single (wordEquiv n σ)]
    · have hsqrtNe : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      simp only [Matrix.conjTranspose_apply, explicitV₂, explicitU₂, explicitV₁, explicitDiag,
        explicitU₁, explicitSingVal, Matrix.diagonal_mul, Equiv.symm_apply_apply, ite_true]
      by_cases hb : b = 0
      · subst hb
        by_cases hστ : σ = τ
        · subst hστ
          by_cases h0 : σ 0 = 0
          · fin_cases a <;> simp [h0, hsqrtNe]
          · fin_cases a <;> simp [h0]
        · simp [hστ]
      · simp [hb]
    · intro q hq
      have hne : (wordEquiv n).symm q ≠ σ :=
        fun h => hq ((wordEquiv n).symm.injective (by simpa using h))
      simp [explicitV₂, explicitU₁, hne]
  V_coisometry := explicitU₁_isCoisometry n
  U_coisometry := explicitV₁_isCoisometry n
  diagonal_isDiag := Matrix.isDiag_diagonal _
  diagonal_posDef :=
    Matrix.posDef_diagonal_iff.mpr fun q => Complex.zero_lt_real.mpr (explicitSingVal_pos n q)
  inverseDiagonal_isDiag := Matrix.isDiag_diagonal _
  inverseDiagonal_posDef := Matrix.posDef_diagonal_iff.mpr fun q =>
    Complex.zero_lt_real.mpr (inv_pos.mpr (explicitSingVal_pos n q))
  diagonal_mul_inverseDiagonal := explicitDiag_mul_invDiag n

private theorem rank_eq_of_sourceCutSVD {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℂ} {r : ℕ} (S : SourceCutSVD M r) : M.rank = r := by
  have hfac : M = S.Vᴴ * S.diagonal * S.U := S.factorization
  have hle : M.rank ≤ r := by
    calc
      M.rank = (S.Vᴴ * (S.diagonal * S.U)).rank := by rw [← Matrix.mul_assoc]; exact congrArg _ hfac
      _ ≤ S.Vᴴ.rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := by simpa [Fintype.card_fin] using Matrix.rank_le_card_width S.Vᴴ
  have hge : r ≤ M.rank := by
    have hdiag : S.V * M * S.Uᴴ = S.diagonal := by
      calc
        S.V * M * S.Uᴴ = S.V * (S.Vᴴ * S.diagonal * S.U) * S.Uᴴ :=
          congrArg (fun X => S.V * X * S.Uᴴ) hfac
        _ = (S.V * S.Vᴴ) * S.diagonal * (S.U * S.Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = S.diagonal := by rw [S.V_coisometry, S.U_coisometry, Matrix.one_mul, Matrix.mul_one]
    calc
      r = (1 : Matrix (Fin r) (Fin r) ℂ).rank := by simp
      _ = (S.diagonal * S.inverseDiagonal).rank := by rw [S.diagonal_mul_inverseDiagonal]
      _ ≤ S.diagonal.rank := Matrix.rank_mul_le_left _ _
      _ = (S.V * M * S.Uᴴ).rank := by rw [hdiag]
      _ ≤ (S.V * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

private theorem sourceRanks_leftSingularBorderedIdentity_blockOp (n : ℕ) :
    r[leftSingularBorderedIdentity.blockOp (n + 1)] = 2 ^ (n + 1) ∧
      ℓ[leftSingularBorderedIdentity.blockOp (n + 1)] = 2 ^ (n + 1) :=
  ⟨rank_eq_of_sourceCutSVD (explicitSVD₁ n), rank_eq_of_sourceCutSVD (explicitSVD₂ n)⟩

private theorem explicit_unweighted_grams (n : ℕ) :
    let hr := (sourceRanks_leftSingularBorderedIdentity_blockOp n).1
    let hℓ := (sourceRanks_leftSingularBorderedIdentity_blockOp n).2
    let S₁ : SourceCutSVD (sourceCutM₁ (leftSingularBorderedIdentity.blockOp (n + 1)))
        r[leftSingularBorderedIdentity.blockOp (n + 1)] := hr ▸ explicitSVD₁ n
    let S₂ : SourceCutSVD (sourceCutM₂ (leftSingularBorderedIdentity.blockOp (n + 1)))
        ℓ[leftSingularBorderedIdentity.blockOp (n + 1)] := hℓ ▸ explicitSVD₂ n
    let F := sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef
    let u := SourceFactors.sourceU (leftSingularBorderedIdentity.blockOp (n + 1)) F
    let v := SourceFactors.sourceV (leftSingularBorderedIdentity.blockOp (n + 1)) F
    (uᴴ * u) (fun _ => 0, fun _ => 0) (fun _ => 0, fun _ => 0) = 2 ∧
    (uᴴ * u) (fun _ => 1, fun _ => 0) (fun _ => 1, fun _ => 0) = 1 ∧
    (v * vᴴ) (fun _ => 0, fun _ => 0) (fun _ => 0, fun _ => 0) = (2 : ℂ)⁻¹ ∧
    (v * vᴴ) (fun _ => 0, fun _ => 1) (fun _ => 0, fun _ => 1) = 1 := by
  dsimp only
  let U := leftSingularBorderedIdentity.blockOp (n + 1)
  have hr : r[U] = 2 ^ (n + 1) := (sourceRanks_leftSingularBorderedIdentity_blockOp n).1
  have hℓ : ℓ[U] = 2 ^ (n + 1) := (sourceRanks_leftSingularBorderedIdentity_blockOp n).2
  set S₁ : SourceCutSVD (sourceCutM₁ U) r[U] := hr ▸ explicitSVD₁ n
  set S₂ : SourceCutSVD (sourceCutM₂ U) ℓ[U] := hℓ ▸ explicitSVD₂ n
  let er : Fin (2 ^ (n + 1)) ≃ Fin r[U] := finCongr hr.symm
  let el : Fin (2 ^ (n + 1)) ≃ Fin ℓ[U] := finCongr hℓ.symm
  have hG₁ : sourceGramOf S₁ witnessRightFixed = 1 := by
    have hG₁' : explicitV₁ n * sourceWeight (α := Fin (n + 1) → Fin 2) witnessRightFixed *
        (explicitV₁ n)ᴴ = 1 := by
      have hrow : ∀ q (σ' : Fin (n + 1) → Fin 2) (b' : Fin 2),
          (explicitV₁ n * sourceWeight (α := Fin (n + 1) → Fin 2) witnessRightFixed) q (σ', b') =
            if (wordEquiv n).symm q = σ' then witnessRightFixed 0 b' else 0 := fun q σ' b' => by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single ((wordEquiv n).symm q)]
        · rw [Fin.sum_univ_two]
          by_cases hσ' : (wordEquiv n).symm q = σ' <;>
            simp [explicitV₁, sourceWeight, hσ', eq_comm]
        · intro σ hσ
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [explicitV₁, Ne.symm hσ]
      ext q q'
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
        Fintype.sum_eq_single ((wordEquiv n).symm q)]
      · rw [Fin.sum_univ_two, hrow, hrow]
        by_cases hq : q = q'
        · subst hq; simp [explicitV₁, witnessRightFixed]
        · have hne : (wordEquiv n).symm q' ≠ (wordEquiv n).symm q :=
            fun h => hq ((wordEquiv n).symm.injective h).symm
          simp [explicitV₁, hq, hne]
      · intro σ' hσ'
        refine Finset.sum_eq_zero fun b' _ => ?_
        rw [hrow]
        simp [Ne.symm hσ']
    have hGeq : ∀ {m : ℕ} (hm : m = 2 ^ (n + 1))
        (T : SourceCutSVD (sourceCutM₁ U) (2 ^ (n + 1))),
        T.V * sourceWeight (α := Fin (n + 1) → Fin 2) witnessRightFixed * T.Vᴴ = 1 →
        (hm ▸ T : SourceCutSVD (sourceCutM₁ U) m).V *
          sourceWeight (α := Fin (n + 1) → Fin 2) witnessRightFixed *
          (hm ▸ T : SourceCutSVD (sourceCutM₁ U) m).Vᴴ = 1 := by
      intro m hm T hT; subst hm; exact hT
    exact hGeq hr (explicitSVD₁ n) hG₁'
  have hcfc : (sourceGramOf_posDef S₁ witnessRightFixed_posDef).isHermitian.cfc Real.sqrt = 1 := by
    have h1 : (Matrix.isHermitian_one (n := Fin r[U]) (α := ℂ)).cfc Real.sqrt = 1 := by
      rw [← (Matrix.isHermitian_one (n := Fin r[U]) (α := ℂ)).cfc_eq]
      simp [Real.sqrt_one]
    have hcongr : ∀ {A B : Matrix (Fin r[U]) (Fin r[U]) ℂ}
        (hA : A.IsHermitian) (hB : B.IsHermitian),
        A = B → hA.cfc Real.sqrt = hB.cfc Real.sqrt := by
      intro A B hA hB h; subst h; rfl
    exact (hcongr _ Matrix.isHermitian_one hG₁).trans h1
  have hinv : (sourceGramOf_posDef S₁ witnessRightFixed_posDef).posSemidef.supportInvSqrt = 1 := by
    have h :=
      (sourceGramOf_posDef S₁ witnessRightFixed_posDef).posSemidef.supportInvSqrt_mul_cfc_sqrt
    rw [hcfc, Matrix.mul_one,
      (sourceGramOf_posDef S₁ witnessRightFixed_posDef).supportProj_eq_one] at h
    exact h
  have huEntry : ∀ (q₂ q₁ : Fin (2 ^ (n + 1))) (τ₁ τ₂ : Fin (n + 1) → Fin 2),
      SourceFactors.sourceU U (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef)
          (el q₂, er q₁) (τ₁, τ₂) =
        if (wordEquiv n).symm q₂ = τ₁ ∧ (wordEquiv n).symm q₁ = τ₂ then
          (if τ₁ 0 = 0 then (Real.sqrt 2 : ℂ) else 1)
        else 0 := by
    intro q₂ q₁ τ₁ τ₂
    simp only [SourceFactors.sourceU_apply, sourceFactorsOf_Y₁, sourceFactorsOf_Y₂,
      sourceY₁Of, sourceY₂Of, hcfc, Matrix.one_mul]
    have hY₁ : ∀ (b : Fin 2), (S₁.diagonal * S₁.U) (er q₁) (b, τ₂) =
        (explicitDiag n * explicitU₁ n) q₁ (b, τ₂) := fun b => by
      have : ∀ {m : ℕ} (hm : m = 2 ^ (n + 1))
          (T : SourceCutSVD (sourceCutM₁ U) (2 ^ (n + 1))),
          ((hm ▸ T : SourceCutSVD (sourceCutM₁ U) m).diagonal *
            (hm ▸ T : SourceCutSVD (sourceCutM₁ U) m).U) (finCongr hm.symm q₁) (b, τ₂) =
            (T.diagonal * T.U) q₁ (b, τ₂) := by
        intro m hm T; subst hm; rfl
      exact this hr (explicitSVD₁ n)
    have hY₂ : ∀ (b : Fin 2), (S₂.diagonal * S₂.U) (el q₂) (τ₁, b) =
        (explicitDiag n * explicitU₂ n) q₂ (τ₁, b) := fun b => by
      have : ∀ {m : ℕ} (hm : m = 2 ^ (n + 1))
          (T : SourceCutSVD (sourceCutM₂ U) (2 ^ (n + 1))),
          ((hm ▸ T : SourceCutSVD (sourceCutM₂ U) m).diagonal *
            (hm ▸ T : SourceCutSVD (sourceCutM₂ U) m).U) (finCongr hm.symm q₂) (τ₁, b) =
            (T.diagonal * T.U) q₂ (τ₁, b) := by
        intro m hm T; subst hm; rfl
      exact this hℓ (explicitSVD₂ n)
    simp_rw [hY₁, hY₂, Fin.sum_univ_two]
    have hsqrtNe : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp only [explicitDiag, explicitU₁, explicitU₂, explicitV₁, explicitSingVal,
      Matrix.diagonal_mul]
    by_cases hq₂ : (wordEquiv n).symm q₂ = τ₁ <;> by_cases hq₁ : (wordEquiv n).symm q₁ = τ₂
    · subst hq₂; subst hq₁
      by_cases h1 : ((wordEquiv n).symm q₂) 0 = 0 <;>
        by_cases h2 : ((wordEquiv n).symm q₁) 0 = 0 <;>
        simp [h1, h2, hsqrtNe]
    · simp [hq₂, hq₁]
    · simp [hq₂, hq₁]
    · simp [hq₂, hq₁]
  have hvEntry : ∀ (σ₁ σ₂ : Fin (n + 1) → Fin 2) (q₁ q₂ : Fin (2 ^ (n + 1))),
      SourceFactors.sourceV U (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef)
          (σ₁, σ₂) (er q₁, el q₂) =
        if (wordEquiv n).symm q₁ = σ₁ ∧ (wordEquiv n).symm q₂ = σ₂ then
          (if σ₂ 0 = 0 then (Real.sqrt 2 : ℂ)⁻¹ else 1)
        else 0 := by
    intro σ₁ σ₂ q₁ q₂
    simp only [SourceFactors.sourceV_apply, sourceFactorsOf_X₁, sourceFactorsOf_X₂,
      sourceX₁Of, sourceX₂Of, hinv, Matrix.mul_one]
    have hX₁ : ∀ (a : Fin 2), S₁.Vᴴ (σ₁, a) (er q₁) = (explicitV₁ n)ᴴ (σ₁, a) q₁ := fun a => by
      have : ∀ {m : ℕ} (hm : m = 2 ^ (n + 1))
          (T : SourceCutSVD (sourceCutM₁ U) (2 ^ (n + 1))),
          (hm ▸ T : SourceCutSVD (sourceCutM₁ U) m).Vᴴ (σ₁, a) (finCongr hm.symm q₁) =
            T.Vᴴ (σ₁, a) q₁ := by
        intro m hm T; subst hm; rfl
      exact this hr (explicitSVD₁ n)
    have hX₂ : ∀ (a : Fin 2), S₂.Vᴴ (a, σ₂) (el q₂) = (explicitV₂ n)ᴴ (a, σ₂) q₂ := fun a => by
      have : ∀ {m : ℕ} (hm : m = 2 ^ (n + 1))
          (T : SourceCutSVD (sourceCutM₂ U) (2 ^ (n + 1))),
          (hm ▸ T : SourceCutSVD (sourceCutM₂ U) m).Vᴴ (a, σ₂) (finCongr hm.symm q₂) =
            T.Vᴴ (a, σ₂) q₂ := by
        intro m hm T; subst hm; rfl
      exact this hℓ (explicitSVD₂ n)
    simp_rw [hX₁, hX₂, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, explicitV₁, explicitV₂, explicitU₁]
    by_cases hq₁ : (wordEquiv n).symm q₁ = σ₁ <;> by_cases hq₂ : (wordEquiv n).symm q₂ = σ₂
    · subst hq₁; subst hq₂
      by_cases h2 : ((wordEquiv n).symm q₂) 0 = 0 <;> simp [h2]
    · simp [hq₁, hq₂]
    · simp [hq₁, hq₂]
    · simp [hq₁, hq₂]
  let u := SourceFactors.sourceU U
    (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef)
  let v := SourceFactors.sourceV U
    (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef)
  have huDiag : ∀ τ₁ τ₂ : Fin (n + 1) → Fin 2,
      (uᴴ * u) (τ₁, τ₂) (τ₁, τ₂) = if τ₁ 0 = 0 then 2 else 1 := fun τ₁ τ₂ => by
    rw [Matrix.mul_apply, ← (Equiv.prodCongr el er).sum_comp]
    simp only [Matrix.conjTranspose_apply, Equiv.prodCongr_apply, Prod.map]
    rw [Fintype.sum_eq_single (wordEquiv n τ₁, wordEquiv n τ₂)]
    · rw [show u (el (wordEquiv n τ₁), er (wordEquiv n τ₂)) (τ₁, τ₂) =
          if τ₁ 0 = 0 then (Real.sqrt 2 : ℂ) else 1 by
        simpa only [Equiv.symm_apply_apply, and_self, ite_true] using
          huEntry (wordEquiv n τ₁) (wordEquiv n τ₂) τ₁ τ₂]
      by_cases h0 : τ₁ 0 = 0
      · simp only [h0, ite_true, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
        norm_num
      · simp [h0]
    · intro ⟨q₂, q₁⟩ hne
      have hfalse : ¬ ((wordEquiv n).symm q₂ = τ₁ ∧ (wordEquiv n).symm q₁ = τ₂) := by
        rintro ⟨h1, h2⟩
        apply hne
        exact Prod.ext ((wordEquiv n).symm.injective (by simpa using h1))
          ((wordEquiv n).symm.injective (by simpa using h2))
      have hz : u (el q₂, er q₁) (τ₁, τ₂) = 0 := by
        simpa only [hfalse, ite_false] using huEntry q₂ q₁ τ₁ τ₂
      simp [hz]
  have hvDiag : ∀ σ₁ σ₂ : Fin (n + 1) → Fin 2,
      (v * vᴴ) (σ₁, σ₂) (σ₁, σ₂) = if σ₂ 0 = 0 then (2 : ℂ)⁻¹ else 1 := fun σ₁ σ₂ => by
    rw [Matrix.mul_apply, ← (Equiv.prodCongr er el).sum_comp]
    simp only [Matrix.conjTranspose_apply, Equiv.prodCongr_apply, Prod.map]
    rw [Fintype.sum_eq_single (wordEquiv n σ₁, wordEquiv n σ₂)]
    · rw [show v (σ₁, σ₂) (er (wordEquiv n σ₁), el (wordEquiv n σ₂)) =
          if σ₂ 0 = 0 then (Real.sqrt 2 : ℂ)⁻¹ else 1 by
        simpa only [Equiv.symm_apply_apply, and_self, ite_true] using
          hvEntry σ₁ σ₂ (wordEquiv n σ₁) (wordEquiv n σ₂)]
      by_cases h0 : σ₂ 0 = 0
      · simp only [h0, ite_true, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        exact Complex.ofReal_sqrt_inv_mul_self 2 zero_le_two
      · simp [h0]
    · intro ⟨q₁, q₂⟩ hne
      have hfalse : ¬ ((wordEquiv n).symm q₁ = σ₁ ∧ (wordEquiv n).symm q₂ = σ₂) := by
        rintro ⟨h1, h2⟩
        apply hne
        exact Prod.ext ((wordEquiv n).symm.injective (by simpa using h1))
          ((wordEquiv n).symm.injective (by simpa using h2))
      have hz : v (σ₁, σ₂) (er q₁, el q₂) = 0 := by
        simpa only [hfalse, ite_false] using hvEntry σ₁ σ₂ q₁ q₂
      simp [hz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using huDiag (fun _ => 0) (fun _ => 0)
  · simpa using huDiag (fun _ => 1) (fun _ => 0)
  · simpa using hvDiag (fun _ => 0) (fun _ => 0)
  · simpa using hvDiag (fun _ => 0) (fun _ => 1)

private theorem unweighted_gram_invariance (n : ℕ)
    (S₁ : SourceCutSVD (sourceCutM₁ (leftSingularBorderedIdentity.blockOp (n + 1)))
      r[leftSingularBorderedIdentity.blockOp (n + 1)])
    (S₂ : SourceCutSVD (sourceCutM₂ (leftSingularBorderedIdentity.blockOp (n + 1)))
      ℓ[leftSingularBorderedIdentity.blockOp (n + 1)]) :
    let u := SourceFactors.sourceU (leftSingularBorderedIdentity.blockOp (n + 1))
      (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef)
    let v := SourceFactors.sourceV (leftSingularBorderedIdentity.blockOp (n + 1))
      (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef)
    (uᴴ * u) (fun _ => 0, fun _ => 0) (fun _ => 0, fun _ => 0) = 2 ∧
    (uᴴ * u) (fun _ => 1, fun _ => 0) (fun _ => 1, fun _ => 0) = 1 ∧
    (v * vᴴ) (fun _ => 0, fun _ => 0) (fun _ => 0, fun _ => 0) = (2 : ℂ)⁻¹ ∧
    (v * vᴴ) (fun _ => 0, fun _ => 1) (fun _ => 0, fun _ => 1) = 1 := by
  dsimp only
  let U := leftSingularBorderedIdentity.blockOp (n + 1)
  have hr : r[U] = 2 ^ (n + 1) := (sourceRanks_leftSingularBorderedIdentity_blockOp n).1
  have hℓ : ℓ[U] = 2 ^ (n + 1) := (sourceRanks_leftSingularBorderedIdentity_blockOp n).2
  let S₁₀ : SourceCutSVD (sourceCutM₁ U) r[U] := hr ▸ explicitSVD₁ n
  let S₂₀ : SourceCutSVD (sourceCutM₂ U) ℓ[U] := hℓ ▸ explicitSVD₂ n
  obtain ⟨x₁, x₂, hu, hv⟩ :=
    sourceU_sourceFactorsOf_eq S₁₀ S₁ S₂₀ S₂ witnessRightFixed witnessRightFixed_posDef
  have hx₁ : (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ)ᴴ * (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ) = 1 :=
    Matrix.conjTranspose_mul_unitary x₁
  have hx₂ : (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ)ᴴ * (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ) = 1 :=
    Matrix.conjTranspose_mul_unitary x₂
  have huGram :
      (SourceFactors.sourceU U
        (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef))ᴴ *
        SourceFactors.sourceU U
          (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef) =
      (SourceFactors.sourceU U
        (sourceFactorsOf S₁₀ S₂₀ witnessRightFixed witnessRightFixed_posDef))ᴴ *
        SourceFactors.sourceU U
          (sourceFactorsOf S₁₀ S₂₀ witnessRightFixed witnessRightFixed_posDef) := by
    rw [hu, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ) ⊗ₖ
        (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ))ᴴ,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hx₂, hx₁,
      Matrix.one_kronecker_one, Matrix.one_mul]
  have hvGram :
      SourceFactors.sourceV U
          (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef) *
        (SourceFactors.sourceV U
          (sourceFactorsOf S₁ S₂ witnessRightFixed witnessRightFixed_posDef))ᴴ =
      SourceFactors.sourceV U
          (sourceFactorsOf S₁₀ S₂₀ witnessRightFixed witnessRightFixed_posDef) *
        (SourceFactors.sourceV U
          (sourceFactorsOf S₁₀ S₂₀ witnessRightFixed witnessRightFixed_posDef))ᴴ := by
    rw [hv, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (star (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ) ⊗ₖ
        star (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ)),
      Matrix.conjTranspose_kronecker, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, hx₁, hx₂, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [huGram, hvGram]
  exact explicit_unweighted_grams n

private theorem not_proportional_unitary_of_two_distinct_diag
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι κ ℂ} {p q : κ} {a b : ℂ} (hab : a ≠ b)
    (hp : (Mᴴ * M) p p = a) (hq : (Mᴴ * M) q q = b) (c : ℂ) :
    Mᴴ * M ≠ c • (1 : Matrix κ κ ℂ) ∧ ¬ (c • M).IsUnitaryBetween := by
  constructor
  · intro h
    have h1 := congrArg (fun X => X p p) h
    have h2 := congrArg (fun X => X q q) h
    simp [hp, hq] at h1 h2
    exact hab (h1.trans h2.symm)
  · intro hU
    have hmul : (c • M)ᴴ * (c • M) = 1 := hU.1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hmul
    have h1 := congrArg (fun X => X p p) hmul
    have h2 := congrArg (fun X => X q q) hmul
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, hp, hq] at h1 h2
    have hne : star c * c ≠ 0 := fun hz => by rw [hz, zero_mul] at h1; exact zero_ne_one h1
    exact hab (mul_left_cancel₀ hne (h1.trans h2.symm))

private theorem not_proportional_unitary_of_two_distinct_diag_right
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι κ ℂ} {p q : ι} {a b : ℂ} (hab : a ≠ b)
    (hp : (M * Mᴴ) p p = a) (hq : (M * Mᴴ) q q = b) (c : ℂ) :
    M * Mᴴ ≠ c • (1 : Matrix ι ι ℂ) ∧ ¬ (c • M).IsUnitaryBetween := by
  constructor
  · intro h
    have h1 := congrArg (fun X => X p p) h
    have h2 := congrArg (fun X => X q q) h
    simp [hp, hq] at h1 h2
    exact hab (h1.trans h2.symm)
  · intro hU
    have hmul : (c • M) * (c • M)ᴴ = 1 := hU.2
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hmul
    have h1 := congrArg (fun X => X p p) hmul
    have h2 := congrArg (fun X => X q q) hmul
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, hp, hq] at h1 h2
    have hne : c * star c ≠ 0 := fun hz => by rw [hz, zero_mul] at h1; exact zero_ne_one h1
    exact hab (mul_left_cancel₀ hne (h1.trans h2.symm))

/-! ### Public obstruction theorems -/

/-- **Sharp no-go for one-sided unweighted source factors ($X_2 = V_2^\dagger$).**
There exists a bond-$2$ qubit MPU tensor $A$ generating the qubit identity at every
positive length and a fixed pair $(L, R)$ with singular $L \succeq 0$ and strictly
positive-definite $R > 0$ such that, simultaneously for **every** blocking length
$k \ge 1$:

1. the normalized transfer map of $A^{[k]}$ is already stabilized to
   $X \mapsto \operatorname{tr}(L X)\,R$;
2. the raw blocked source ranks already agree with the canonical-form-II ranks
   $r[A^{[k]}] = \ell[A^{[k]}] = 2^k$; yet
3. for **every** choice of compact SVDs of `sourceCutM₁ (A.blockOp k)` and
   `sourceCutM₂ (A.blockOp k)` and **every** scalar $c \in \mathbb{C}$, the literal
   one-sided $R$-normalized gates $u$ and $v$ satisfy $u^\dagger u \neq c I$ and
   $v v^\dagger \neq c I$, so neither $c u$ nor $c v$ is unitary.

Source context: `docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem exists_isMPU_posDef_rightFixed_unweighted_sourceGates_not_proportional_unitary :
    ∃ (A : MPOTensor 2 2) (_hA : IsMPU A) (L R : Matrix (Fin 2) (Fin 2) ℂ)
      (_hL : L.PosSemidef) (_hLnot : ¬ L.PosDef) (hR : R.PosDef),
      (∀ N, 0 < N → mpo A N = mpo (identityMPUTensor 2) N) ∧
      ∀ k, 1 ≤ k →
        (∀ X, Kraus.transferMap (normalizedFlattening (A.blockOp k)) X =
            Matrix.trace (L * X) • R) ∧
        r[A.blockOp k] = 2 ^ k ∧ ℓ[A.blockOp k] = 2 ^ k ∧
        ∀ (S₁ : SourceCutSVD (sourceCutM₁ (A.blockOp k)) r[A.blockOp k])
          (S₂ : SourceCutSVD (sourceCutM₂ (A.blockOp k)) ℓ[A.blockOp k])
          (c : ℂ),
          let F := sourceFactorsOf S₁ S₂ R hR
          let u := SourceFactors.sourceU (A.blockOp k) F
          let v := SourceFactors.sourceV (A.blockOp k) F
          uᴴ * u ≠ c • 1 ∧ ¬ (c • u).IsUnitaryBetween ∧
          v * vᴴ ≠ c • 1 ∧ ¬ (c • v).IsUnitaryBetween := by
  refine ⟨leftSingularBorderedIdentity, leftSingularBorderedIdentity_isMPU,
    witnessLeftFixed, witnessRightFixed, witnessLeftFixed_posSemidef,
    witnessLeftFixed_not_posDef, witnessRightFixed_posDef,
    mpo_leftSingularBorderedIdentity, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨hr, hℓ⟩ := sourceRanks_leftSingularBorderedIdentity_blockOp n
  refine ⟨transferMap_leftSingularBorderedIdentity_blockOp n, hr, hℓ, fun S₁ S₂ c => ?_⟩
  obtain ⟨hu0, hu1, hv0, hv1⟩ := unweighted_gram_invariance n S₁ S₂
  have h21 : (2 : ℂ) ≠ 1 := by norm_num
  have hhalf1 : (2 : ℂ)⁻¹ ≠ 1 := by norm_num
  obtain ⟨huGram, huUnit⟩ := not_proportional_unitary_of_two_distinct_diag h21 hu0 hu1 c
  obtain ⟨hvGram, hvUnit⟩ := not_proportional_unitary_of_two_distinct_diag_right hhalf1 hv0 hv1 c
  exact ⟨huGram, huUnit, hvGram, hvUnit⟩

/-- **Blocking past $3 D^2$ does not rescue the selected one-sided unweighted gates.**
For every $k \ge 3 \cdot 2^2$, the canonical one-sided unweighted gates
`sourceU (A.blockOp k) R hR` and `sourceV (A.blockOp k) R hR` of the bond-$2$ witness
with strictly positive-definite $R > 0$ are not proportional to unitaries. -/
theorem exists_isMPU_posDef_rightFixed_selected_unweighted_gates_not_unitary_of_three_sq_le :
    ∃ (A : MPOTensor 2 2) (_hA : IsMPU A) (L R : Matrix (Fin 2) (Fin 2) ℂ)
      (_hL : L.PosSemidef) (_hLnot : ¬ L.PosDef) (hR : R.PosDef),
      ∀ k, 3 * 2 * 2 ≤ k →
        (∀ X, Kraus.transferMap (normalizedFlattening (A.blockOp k)) X =
            Matrix.trace (L * X) • R) ∧
        ∀ c : ℂ,
          ¬ (c • sourceU (A.blockOp k) R hR).IsUnitaryBetween ∧
          ¬ (c • sourceV (A.blockOp k) R hR).IsUnitaryBetween := by
  obtain ⟨A, hA, L, R, hL, hLnot, hR, _, hall⟩ :=
    exists_isMPU_posDef_rightFixed_unweighted_sourceGates_not_proportional_unitary
  refine ⟨A, hA, L, R, hL, hLnot, hR, fun k hk => ?_⟩
  obtain ⟨hT, _, _, hgates⟩ := hall k (by omega)
  refine ⟨hT, fun c => ?_⟩
  obtain ⟨_, hu, _, hv⟩ := hgates (sourceSVD₁ (A.blockOp k)) (sourceSVD₂ (A.blockOp k)) c
  exact ⟨hu, hv⟩

/-- **CPSV17's $D^4$-site blocking does not rescue the selected one-sided unweighted gates.**
At $k = 2^4 = 16$, the canonical one-sided unweighted gates `sourceU (A.blockOp (2 ^ 4)) R hR`
and `sourceV (A.blockOp (2 ^ 4)) R hR` of the bond-$2$ witness with $R > 0$ fail to be
proportional to unitaries. -/
theorem exists_isMPU_posDef_rightFixed_selected_unweighted_gates_not_unitary_pow_four :
    ∃ (A : MPOTensor 2 2) (_hA : IsMPU A) (L R : Matrix (Fin 2) (Fin 2) ℂ)
      (_hL : L.PosSemidef) (_hLnot : ¬ L.PosDef) (hR : R.PosDef),
      (∀ X, Kraus.transferMap (normalizedFlattening (A.blockOp (2 ^ 4))) X =
          Matrix.trace (L * X) • R) ∧
      ∀ c : ℂ,
        ¬ (c • sourceU (A.blockOp (2 ^ 4)) R hR).IsUnitaryBetween ∧
        ¬ (c • sourceV (A.blockOp (2 ^ 4)) R hR).IsUnitaryBetween := by
  obtain ⟨A, hA, L, R, hL, hLnot, hR, hthree⟩ :=
    exists_isMPU_posDef_rightFixed_selected_unweighted_gates_not_unitary_of_three_sq_le
  exact ⟨A, hA, L, R, hL, hLnot, hR, hthree (2 ^ 4) (by norm_num)⟩

end MPOTensor
