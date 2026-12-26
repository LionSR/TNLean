/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.BoundaryVector
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Localization
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.NormBound
public import TNLean.MPS.Operator.ReductionComposition
public import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import TNLean.MPS.Operator.PairAlphabet

/-!
# Rational rank densities

Let `A` be an operator tensor whose open operators are bounded, and let `X > 0` satisfy
`∑_{ij} A^{ij} X (A^{ij})† = d X`. The operators `R_n = A⁽ⁿ⁾ (X ⊗ 1) A⁽ⁿ⁾†` have the rank of
`A⁽ⁿ⁾`. Their entries are the words of the tensor `S` of `A A†` applied to the bond
vector `X`, on which the partial trace of `S` has eigenvalue `d`. If `S` is tight, the string `S`
ends on `X`:

`R_{n+1} = R_n ⊗ 1` for all large `n`.

Hence `rank A⁽ⁿ⁺¹⁾ = d rank A⁽ⁿ⁾` for all large `n`, and the rank density of `A` is a rational
number whose denominator is a power of `d`.

## Main results

* `MPOTensor.exists_opNorm_wordFunctional_le`: a bound on the periodic operators bounds the open
  operators.
* `MPOTensor.isLeftLocalized`: `R_{n+m} = R_n ⊗ 1` for large `n`.
* `MPOTensor.exists_forall_rank_openOp_succ`: exact growth of the open ranks.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Matrix

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D : ℕ}

section Bound

open scoped Matrix.Norms.L2Operator

/-- **Open operators are bounded by the periodic ones.** If the periodic operators of an admissible
tensor are bounded, so are the operators with entries `tr (Y A_{στ})`, for each bond matrix `Y`. -/
theorem exists_opNorm_wordFunctional_le {A : MPOTensor d D} (hA : A.IsAdmissible) {K : ℝ}
    (hK : ∀ L, 0 < L → ‖mpo A L‖ ≤ K) (Y : Matrix (Fin D) (Fin D) ℂ) :
    ∃ C : ℝ, ∀ n, ‖Matrix.of fun σ τ : Fin n → Fin d =>
      (Y * Kraus.evalWord A (List.ofFn fun k => (σ k, τ k))).trace‖ ≤ C := by
  have hsimple : IsSimpleModule (WordAlgebra (Fin d × Fin d)) A.WordModule :=
    (isIrreducibleAction_and_pos_iff_isSimpleModule A).1
      ⟨hA.isIrreducibleAction, dim_pos_of_exists_ne_zero hA.exists_ne_zero⟩
  obtain ⟨b, rfl⟩ := exists_wordEval_eq_of_isSimpleModule A Y
  induction b using MonoidAlgebra.induction_on with
  | of m =>
    refine ⟨max K ‖mpo A 0‖, fun n => ?_⟩
    have hK' : ∀ L, ‖mpo A L‖ ≤ max K ‖mpo A 0‖ := fun L => by
      rcases L.eq_zero_or_pos with rfl | hL
      · exact le_max_right _ _
      · exact (hK L hL).trans (le_max_left _ _)
    set v : List (Fin d × Fin d) := m.toList
    have hv : A.wordEval (MonoidAlgebra.of ℂ _ m) = Kraus.evalWord A v := wordEval_ofWord A v
    have hinj : ∀ (u : Fin v.length → Fin d), Function.Injective
        fun σ : Fin n → Fin d => Fin.append u σ := fun u σ σ' h => by
      ext i : 1
      simpa using congrFun h (Fin.natAdd _ i)
    refine le_trans (le_of_eq_of_le ?_ (Matrix.l2_opNorm_submatrix_le_of_injective
      (mpo A (v.length + n)) (r := fun σ => Fin.append (fun k => (v.get k).1) σ)
      (c := fun τ => Fin.append (fun k => (v.get k).2) τ)
      (hinj _) (hinj _))) (hK' _)
    congr 1
    ext σ τ
    rw [Matrix.submatrix_apply, mpo_apply_eq_trace_kraus_evalWord, ofFn_append_pair,
      Kraus.evalWord_append, Matrix.of_apply, hv]
    simp
  | add x y hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨C', hC'⟩ := hy
    refine ⟨C + C', fun n => le_of_eq_of_le (congrArg _ ?_)
      ((norm_add_le _ _).trans (add_le_add (hC n) (hC' n)))⟩
    ext σ τ
    simp [Matrix.add_mul]
  | smul r x hx =>
    obtain ⟨C, hC⟩ := hx
    refine ⟨‖r‖ * C, fun n => le_of_eq_of_le (congrArg _ ?_)
      ((norm_smul_le r _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg r)))⟩
    ext σ τ
    simp

/-- **Open operators are bounded.** If the periodic operators of an admissible tensor are bounded,
so are its open operators. -/
theorem exists_opNorm_openOp_le {A : MPOTensor d D} (hA : A.IsAdmissible) {K : ℝ}
    (hK : ∀ L, 0 < L → ‖mpo A L‖ ≤ K) : ∃ C : ℝ, ∀ n, ‖openOp A n‖ ≤ C := by
  choose C hC using fun x : Fin D × Fin D =>
    exists_opNorm_wordFunctional_le hA hK (Matrix.single x.2 x.1 1)
  refine ⟨∑ x : Fin D × Fin D, ‖Matrix.single x.1 x.2 (1 : ℂ)‖ * C x, fun n => ?_⟩
  have h : openOp A n = ∑ x : Fin D × Fin D, Matrix.single x.1 x.2 (1 : ℂ) ⊗ₖ
      Matrix.of fun σ τ : Fin n → Fin d => (Matrix.single x.2 x.1 (1 : ℂ) *
        Kraus.evalWord A (List.ofFn fun k => (σ k, τ k))).trace := by
    ext ⟨a, σ⟩ ⟨b, τ⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single (a, b)]
    · simp [openOp, Matrix.trace_single_mul]
    · rintro ⟨a', b'⟩ - hne
      rw [Matrix.kroneckerMap_apply, Matrix.single_apply_of_ne, zero_mul]
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    · simp
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Matrix.l2_opNorm_kronecker]
  exact mul_le_mul_of_nonneg_left (hC x n) (norm_nonneg _)

end Bound

/-! ### The open Gram operators -/

/-- `A⁽ⁿ⁾ (X ⊗ 1) A⁽ⁿ⁾†`. -/
noncomputable def openGram (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    Matrix (Fin D × (Fin n → Fin d)) (Fin D × (Fin n → Fin d)) ℂ :=
  openOp A n * (X ⊗ₖ 1) * (openOp A n)ᴴ

/-- A matrix as a vector of the bond space of `A A†`. -/
def boundaryVector (X : Matrix (Fin D) (Fin D) ℂ) : Fin (D * D) → ℂ :=
  fun x => X (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

/-- The open Gram operators are read off from the words of `A A†` applied to `X`. -/
theorem openGram_apply (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) {n : ℕ} (a b : Fin D)
    (σ τ : Fin n → Fin d) : openGram A X n (a, σ) (b, τ) =
      (Kraus.evalWord (mulTensor A (physicalAdjointTensor A)) (List.ofFn fun k => (σ k, τ k)) *ᵥ
        boundaryVector X) (finProdFinEquiv (a, b)) := by
  have hadj : ∀ ρ : Fin n → Fin d,
      Kraus.evalWord (physicalAdjointTensor A) (List.ofFn fun k => (ρ k, τ k)) =
        (Kraus.evalWord A (List.ofFn fun k => (τ k, ρ k))).map (starRingEnd ℂ) := fun ρ => by
    rw [kraus_evalWord_ofFn_pair, kraus_evalWord_ofFn_pair,
      evalWord_physicalAdjointTensor A _ _ (by simp)]
  rw [kraus_evalWord_mulTensor_ofFn]
  simp only [hadj, openGram, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mulVec, dotProduct,
    ← finProdFinEquiv.sum_comp, Matrix.submatrix_apply, Equiv.symm_apply_apply, boundaryVector,
    Matrix.sum_apply, Matrix.kroneckerMap_apply]
  simp only [openOp, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.map_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := Fin D))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun ρ _ => mul_right_comm _ _ _

/-- The letters of `A A†` act on a matrix by `X ↦ ∑_j A^{ij} X (A^{kj})†`. -/
theorem mulTensor_mulVec_boundaryVector (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ)
    (i k : Fin d) : mulTensor A (physicalAdjointTensor A) (i, k) *ᵥ boundaryVector X =
      boundaryVector (∑ j, A (i, j) * X * (A (k, j))ᴴ) := by
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  simp only [mulTensor_apply, Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, boundaryVector, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Matrix.conjTranspose_apply, physicalAdjointTensor_apply]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := Fin D))]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin d))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun ρ _ => mul_right_comm _ _ _

/-- The energy of the words applied to `X` is the squared Hilbert–Schmidt norm of `R_n`. -/
theorem wordEnergy_boundaryVector (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    wordEnergy (mulTensor A (physicalAdjointTensor A)) (boundaryVector X) n =
      ∑ x, ∑ y, ‖openGram A X n x y‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, openGram_apply, wordEnergy, EuclideanSpace.norm_sq_eq,
    ← finProdFinEquiv.sum_comp]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin d) fun _ => Fin d).symm.sum_comp,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := Fin n → Fin d))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rfl

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
/-- The open Gram operator of a positive definite `X` has the rank of the open operator. -/
theorem rank_openGram (A : MPOTensor d D) {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.PosDef) (n : ℕ) :
    (openGram A X n).rank = (openOp A n).rank := by
  have hY : (X ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)).PosDef := hX.kronecker .one
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hY.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hV
  have hdet : IsUnit Vᴴ.det := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 hY.isUnit
    rw [hV, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  rw [openGram, hV, ← Matrix.mul_assoc, Matrix.mul_assoc,
    show V * (openOp A n)ᴴ = (openOp A n * Vᴴ)ᴴ by simp, Matrix.rank_self_mul_conjTranspose,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet]

/-- The action `X ↦ ∑_l A^{il} X (A^{jl})†` of the letters of the string of `A A†`. -/
noncomputable def gramEnd (A : MPOTensor d D) (p : Fin d × Fin d) :
    Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  ∑ l, (LinearMap.mulLeft ℂ (A (p.1, l))).comp (LinearMap.mulRight ℂ (A (p.2, l))ᴴ)

theorem gramEnd_apply (A : MPOTensor d D) (p : Fin d × Fin d) (X : Matrix (Fin D) (Fin D) ℂ) :
    gramEnd A p X = ∑ l, A (p.1, l) * X * (A (p.2, l))ᴴ := by
  simp [gramEnd, Matrix.mul_assoc]

theorem sum_gramEnd (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) :
    ∑ i, gramEnd A (i, i) X = ∑ p, A p * X * (A p)ᴴ := by
  simp only [gramEnd_apply, Fintype.sum_prod_type]

theorem evalWord_mulVec_boundaryVector (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ)
    (w : List (Fin d × Fin d)) :
    Kraus.evalWord (mulTensor A (physicalAdjointTensor A)) w *ᵥ boundaryVector X =
      boundaryVector (wordMap (gramEnd A) w X) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [Kraus.evalWord_cons, ← Matrix.mulVec_mulVec, ih, wordMap_cons, gramEnd_apply]
    exact mulTensor_mulVec_boundaryVector A _ p.1 p.2

/-- The entries of the open Gram operators in terms of words. -/
theorem openGram_eq_wordMap (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) {n : ℕ}
    (a b : Fin D) (σ τ : Fin n → Fin d) : openGram A X n (a, σ) (b, τ) =
      wordMap (gramEnd A) (List.ofFn fun k => (σ k, τ k)) X a b := by
  rw [openGram_apply, evalWord_mulVec_boundaryVector]
  simp [boundaryVector]

/-- **Localization at the left end.** The operator `A⁽ⁿ⁾ (X ⊗ 1) A⁽ⁿ⁾†` acts on the bond and on a
fixed number of sites at the left end. -/
def IsLeftLocalized (A : MPOTensor d D) (X : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  IsLocalized (gramEnd A) X

/-- For `n ≥ k` the operator `A⁽ⁿ⁺ᵐ⁾ (X ⊗ 1) A⁽ⁿ⁺ᵐ⁾†` is the operator of length `n` on the bond and
the first `n` sites. -/
theorem IsLeftLocalized.exists_forall_openGram_add {A : MPOTensor d D}
    {X : Matrix (Fin D) (Fin D) ℂ} (h : IsLeftLocalized A X) : ∃ k, ∀ n m, k ≤ n →
      (openGram A X (n + m)).submatrix (joinSites (Fin D) d n m) (joinSites (Fin D) d n m) =
        ampliate (bondFst _ _ _) (openGram A X n) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun n m hn => ?_⟩
  ext ⟨a, σ, σ'⟩ ⟨b, τ, τ'⟩
  change openGram A X (n + m) (a, Fin.append σ σ') (b, Fin.append τ τ') = _
  rw [openGram_eq_wordMap, ofFn_append_pair, hk _ _ (by simpa using hn), ampliate_apply]
  simp only [bondFst, Equiv.prodAssoc_symm_apply, openGram_eq_wordMap]
  by_cases h : σ' = τ'
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun h0 => h (funext fun l => h0 _ (List.mem_ofFn.2 ⟨l, rfl⟩))]
    rfl

section Stabilization

variable [NeZero d] {A : MPOTensor d D}

open scoped Matrix.Norms.L2Operator in
/-- **The operator string `A A†` ends on the fixed point.** If the open operators of `A` are
bounded, the tensor of `A A†` is tight and `∑_p A^p X (A^p)† = d X`, then `A⁽ⁿ⁾ (X ⊗ 1) A⁽ⁿ⁾†` is
localized at the left end. -/
theorem isLeftLocalized {c : ℝ} (hc : ∀ n, ‖openOp A n‖ ≤ c)
    (hS : IsTight (mulTensor A (physicalAdjointTensor A))) {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X) : IsLeftLocalized A X := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have hx : physicalTrace (mulTensor A (physicalAdjointTensor A)) *ᵥ boundaryVector X =
      (d : ℂ) • boundaryVector X := by
    simp only [physicalTrace, Matrix.sum_mulVec, mulTensor_mulVec_boundaryVector]
    ext x
    have := congrFun₂ hX (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    simpa [boundaryVector, Matrix.sum_apply, Fintype.sum_prod_type] using this
  obtain ⟨k, hk⟩ := hS.exists_evalWord_snoc_mulVec hx
    (K := (c * ‖X‖ * c) ^ 2 * D) (fun n => by
      have h : ‖openGram A X n‖ ≤ c * ‖X‖ * c := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        rw [Matrix.l2_opNorm_conjTranspose]
        refine mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans ?_) (hc n) (norm_nonneg _)
          (by positivity)
        exact mul_le_mul (hc n) (Matrix.l2_opNorm_kronecker_one X).le (norm_nonneg _) hc0
      rw [wordEnergy_boundaryVector]
      exact (sum_norm_sq_apply_le h).trans (by simp [mul_assoc]))
  refine IsLocalized.of_snoc (k := k) fun w hw p => ?_
  have h := hk w hw p
  simp only [evalWord_mulVec_boundaryVector] at h
  ext a b
  have h1 := congrFun h (finProdFinEquiv (a, b))
  split_ifs at h1 ⊢ <;> simpa [boundaryVector] using h1

open scoped ComplexOrder Matrix.Norms.L2Operator in
/-- **Exact growth of the open ranks**: `rank A⁽ⁿ⁺¹⁾ = d rank A⁽ⁿ⁾` for large `n`. -/
theorem exists_forall_rank_openOp_succ {c : ℝ} (hc : ∀ n, ‖openOp A n‖ ≤ c)
    (hS : IsTight (mulTensor A (physicalAdjointTensor A))) {X : Matrix (Fin D) (Fin D) ℂ}
    (hX0 : X.PosDef) (hX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X) :
    ∃ k, ∀ n, k ≤ n → (openOp A (n + 1)).rank = (openOp A n).rank * d := by
  obtain ⟨k, hk⟩ := (isLeftLocalized hc hS hX).exists_forall_openGram_add
  refine ⟨k, fun n hn => ?_⟩
  rw [← rank_openGram A hX0, ← rank_openGram A hX0,
    ← Matrix.rank_submatrix _ (joinSites (Fin D) d n 1) (joinSites (Fin D) d n 1), hk n 1 hn,
    rank_ampliate]
  simp

end Stabilization

end MPOTensor
