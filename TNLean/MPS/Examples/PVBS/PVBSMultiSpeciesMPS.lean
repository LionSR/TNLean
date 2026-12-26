/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import QICLean.Algebra.Combinatorics.TupleEquiv
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.Examples.PVBS.PVBSHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# The matrix product representation of the multi-species PVBS model

Bachmann and Nachtergaele (arXiv:1212.3718, Section 3.2) represent the relations
\(v_iv_j=e^{iθ_{ij}}λ_iλ_j^{-1}v_jv_i\) for `i ≠ j` and \(v_i^2=0\) for `i ≠ 0` by matrices of size
`2 ^ n` and show that the ground space of every open chain is the space of matrix product states
with open boundaries of these matrices.

Here the matrices are written in the basis of the subsets `T` of the `n` species: `M₀` multiplies
the row `T` by `∏_{j ∈ T} q j`, and `Mᵢ` leads from the row `T ∋ i` to the column `T \ {i}`. In the
source the basis is that of the tensor product of `n` factors `ℂ²`; the product order of a word is
reversed there. The ground space is found by a dimension count: the entries in the column `∅` of
the words of length `N` give one nonzero vector for every set of at most `N` species, and these
vectors have disjoint supports.

## Main results

* `MPSTensor.pvbsMultiMatrix_mul_eq`, `MPSTensor.pvbsMultiMatrix_succ_mul_self`,
  `MPSTensor.pvbsMultiMatrix_mul_ne_zero`: the relations, and the products that do not vanish.
* `MPSTensor.pvbsMultiLocalMatrix_eq_toMatrix'_parentInteraction`: the interaction of the model is
  the two-site parent interaction of this representation.
* `MPSTensor.ker_pvbsMultiOpenInteraction_eq_map_groundSpace`: the ground space of every open chain
  consists of the matrix product states.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix ComplexOrder MPSTensor.PVBS

namespace MPSTensor

variable {n : ℕ}

/-- The matrix with one possibly nonzero entry `w T` in the row `T`, in the column `f T`. -/
def pvbsStepMatrix {ι : Type*} [DecidableEq ι] (f : ι → ι) (w : ι → ℂ) : Matrix ι ι ℂ :=
  fun T T' ↦ if f T = T' then w T else 0

private theorem pvbsStepMatrix_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (w : ι → ℂ) (B : Matrix ι ι ℂ) (T T' : ι) :
    (pvbsStepMatrix f w * B) T T' = w T * B (f T) T' := by
  simp [Matrix.mul_apply, pvbsStepMatrix]

/-- The entry of `Mᵢ` from the row `T` to the column `T \ {i}`: the factors `q j` of the remaining
species and the exchange phases with the species below `i`; zero if `i ∉ T`. -/
def pvbsStepWeight (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (i : Fin n) (T : Finset (Fin n)) : ℂ :=
  if i ∈ T then (∏ j ∈ T.erase i, q j) * ∏ j ∈ T with j < i, η j i else 0

/-- The matrices of the `n`-species PVBS model (arXiv:1212.3718, equations (v0) and (vi)). -/
def pvbsMultiMatrix (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) :
    Fin (n + 1) → Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  Fin.cases (pvbsStepMatrix id fun T ↦ ∏ j ∈ T, q j)
    fun i ↦ pvbsStepMatrix (fun T ↦ T.erase i) (pvbsStepWeight q η i)

variable {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}

private theorem pvbsMultiMatrix_zero_mul_succ (i : Fin n) :
    pvbsMultiMatrix q η 0 * pvbsMultiMatrix q η i.succ =
      q i • (pvbsMultiMatrix q η i.succ * pvbsMultiMatrix q η 0) := by
  ext T T'
  simp only [pvbsMultiMatrix, Fin.cases_zero, Fin.cases_succ, pvbsStepMatrix_mul_apply,
    Matrix.smul_apply, smul_eq_mul, pvbsStepMatrix, pvbsStepWeight, id]
  split_ifs with h h'
  · rw [← Finset.mul_prod_erase T q h']
    ring
  all_goals simp

theorem pvbsStepWeight_ne_zero (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {i : Fin n}
    {T : Finset (Fin n)} (hi : i ∈ T) : pvbsStepWeight q η i T ≠ 0 := by
  rw [pvbsStepWeight, ite_eq_left hi]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq j)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ norm_ne_zero_iff.mp (by
      rw [hη.norm_eq_one]; exact one_ne_zero))

/-- A species occurs at most once (arXiv:1212.3718, equation (cr2)). -/
theorem pvbsMultiMatrix_succ_mul_self (i : Fin n) :
    pvbsMultiMatrix q η i.succ * pvbsMultiMatrix q η i.succ = 0 := by
  ext T T'
  simp [pvbsMultiMatrix, pvbsStepMatrix_mul_apply, pvbsStepMatrix, pvbsStepWeight]

private theorem pvbsMultiMatrix_succ_mul_succ (hη : IsPVBSExchangePhase η) {i j : Fin n}
    (hij : i < j) :
    q i • (pvbsMultiMatrix q η i.succ * pvbsMultiMatrix q η j.succ) =
      (η j i * q j) • (pvbsMultiMatrix q η j.succ * pvbsMultiMatrix q η i.succ) := by
  ext T T'
  simp only [pvbsMultiMatrix, Fin.cases_succ, pvbsStepMatrix_mul_apply, Matrix.smul_apply,
    smul_eq_mul, pvbsStepMatrix, pvbsStepWeight, Finset.erase_right_comm (a := i) (b := j),
    Finset.mem_erase]
  by_cases hT : (T.erase j).erase i = T'
  swap; · simp [hT]
  by_cases hi : i ∈ T
  swap; · simp [hi]
  by_cases hj : j ∈ T
  swap; · simp [hj]
  have hηij : η j i * η i j = 1 := by
    rw [hη.conj_symm i j]
    have := Complex.mul_conj (η i j)
    rw [Complex.normSq_eq_norm_sq, hη.norm_eq_one] at this
    simpa [mul_comm] using this
  have h₁ : ∏ k ∈ T.erase i, q k = q j * ∏ k ∈ (T.erase j).erase i, q k := by
    rw [← Finset.mul_prod_erase (T.erase i) q (Finset.mem_erase.mpr ⟨hij.ne', hj⟩),
      Finset.erase_right_comm]
  have h₂ : ∏ k ∈ T.erase j, q k = q i * ∏ k ∈ (T.erase j).erase i, q k :=
    (Finset.mul_prod_erase (T.erase j) q (Finset.mem_erase.mpr ⟨hij.ne, hi⟩)).symm
  have h₃ : ∏ k ∈ T with k < j, η k j = η i j * ∏ k ∈ T.erase i with k < j, η k j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨hi, hij⟩), Finset.filter_erase]
  have h₄ : (T.erase j).filter (· < i) = T.filter (· < i) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp [hij.not_gt]
  simp only [hi, hj, hij.ne, hij.ne', ne_eq, not_false_eq_true, and_self, ite_true, h₁, h₂, h₃, h₄]
  simp only [hT, ↓reduceIte]
  linear_combination (-(q i * q j * (∏ k ∈ T', q k) ^ 2 * (∏ k ∈ T with k < i, η k i) *
    ∏ k ∈ T.erase i with k < j, η k j)) * hηij

/-- The exchange relation (arXiv:1212.3718, equation (cr1)). -/
theorem pvbsMultiMatrix_mul_eq (hη : IsPVBSExchangePhase η) {a b : Fin (n + 1)} (hab : a ≠ b) :
    extP q a • (pvbsMultiMatrix q η a * pvbsMultiMatrix q η b) =
      (extE η b a * extP q b) • (pvbsMultiMatrix q η b * pvbsMultiMatrix q η a) := by
  wlog h : a < b generalizing a b
  · have := congrArg (extE η b a • ·) (this hab.symm (lt_of_le_of_ne (not_lt.mp h) hab.symm))
    simpa only [smul_smul, ← mul_assoc, extE_mul_swap hη b a, one_mul] using this.symm
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt h)
    refine Fin.cases (fun _ ↦ ?_) (fun i h ↦ ?_) a h
    · simpa [pvbsMultiExtParam, pvbsMultiExtPhase] using pvbsMultiMatrix_zero_mul_succ j
    · exact pvbsMultiMatrix_succ_mul_succ hη (Fin.succ_lt_succ_iff.mp h)

/-- The products of two different matrices and the square of `M₀` do not vanish. -/
theorem pvbsMultiMatrix_mul_ne_zero (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η)
    {a b : Fin (n + 1)} (h : a ≠ b ∨ a = 0) :
    pvbsMultiMatrix q η a * pvbsMultiMatrix q η b ≠ 0 := by
  have hw {i : Fin n} {T : Finset (Fin n)} (hi : i ∈ T) := pvbsStepWeight_ne_zero hq hη hi
  have key (a b : Fin (n + 1)) (hb : a ≠ b ∨ a = 0) : ∃ T T' : Finset (Fin n),
      (pvbsMultiMatrix q η a * pvbsMultiMatrix q η b) T T' ≠ 0 := by
    revert hb
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hb
    · exact ⟨∅, ∅, by simp [pvbsMultiMatrix, pvbsStepMatrix_mul_apply, pvbsStepMatrix]⟩
    · refine ⟨{j}, ∅, ?_⟩
      simp [pvbsMultiMatrix, pvbsStepMatrix_mul_apply, pvbsStepMatrix, hq, hw]
    · refine ⟨{i}, ∅, ?_⟩
      simp [pvbsMultiMatrix, pvbsStepMatrix_mul_apply, pvbsStepMatrix, hw]
    · have hij : j ≠ i := by simpa [eq_comm, Fin.succ_ne_zero] using hb
      refine ⟨{i, j}, ∅, ?_⟩
      have he : ({i, j} : Finset (Fin n)).erase i = {j} := by
        rw [Finset.erase_insert]; simpa using hij.symm
      simp [pvbsMultiMatrix, pvbsStepMatrix_mul_apply, pvbsStepMatrix, hw, he]
  obtain ⟨T, T', hT⟩ := key a b h
  exact fun h0 ↦ hT (by rw [h0]; rfl)

/-! ### The words of the representation -/

private theorem evalWord_pvbsMultiMatrix_zero_cons (w : List (Fin (n + 1)))
    (T T' : Finset (Fin n)) : Kraus.evalWord (pvbsMultiMatrix q η) (0 :: w) T T' =
      (∏ j ∈ T, q j) * Kraus.evalWord (pvbsMultiMatrix q η) w T T' :=
  pvbsStepMatrix_mul_apply _ _ _ _ _

private theorem evalWord_pvbsMultiMatrix_succ_cons (i : Fin n) (w : List (Fin (n + 1)))
    (T T' : Finset (Fin n)) : Kraus.evalWord (pvbsMultiMatrix q η) (i.succ :: w) T T' =
      pvbsStepWeight q η i T * Kraus.evalWord (pvbsMultiMatrix q η) w (T.erase i) T' :=
  pvbsStepMatrix_mul_apply _ _ _ _ _

/-- A word contributes to the entry from `T` to `∅` only if `T` is the set of its species. -/
private theorem mem_iff_of_evalWord_ne_zero (w : List (Fin (n + 1))) (T : Finset (Fin n))
    (h : Kraus.evalWord (pvbsMultiMatrix q η) w T ∅ ≠ 0) (i : Fin n) : i ∈ T ↔ i.succ ∈ w := by
  induction w generalizing T with
  | nil =>
    have : T = ∅ := by
      by_contra hT
      exact h (Matrix.one_apply_ne hT)
    simp [this]
  | cons a w ih =>
    revert h
    refine Fin.cases (fun h ↦ ?_) (fun j h ↦ ?_) a
    · rw [evalWord_pvbsMultiMatrix_zero_cons] at h
      simpa [Fin.succ_ne_zero] using ih T (right_ne_zero_of_mul h)
    · rw [evalWord_pvbsMultiMatrix_succ_cons] at h
      have hj : j ∈ T := by
        by_contra hj
        exact left_ne_zero_of_mul h (ite_eq_right hj)
      have := ih _ (right_ne_zero_of_mul h)
      rw [Finset.mem_erase] at this
      rw [List.mem_cons, Fin.succ_inj, ← this]
      by_cases hij : i = j
      · simp [hij, hj]
      · simp [hij]

/-- Every set of at most `N` species occurs. -/
private theorem exists_evalWord_ne_zero (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (N : ℕ)
    (T : Finset (Fin n)) (hT : T.card ≤ N) : ∃ σ : Fin N → Fin (n + 1),
      Kraus.evalWord (pvbsMultiMatrix q η) (List.ofFn σ) T ∅ ≠ 0 := by
  induction N generalizing T with
  | zero => exact ⟨Fin.elim0, by simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hT)]⟩
  | succ N ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · obtain ⟨σ, hσ⟩ := ih ∅ (by simp)
      refine ⟨Fin.cons 0 σ, ?_⟩
      rw [List.ofFn_cons, evalWord_pvbsMultiMatrix_zero_cons]
      simpa using hσ
    · obtain ⟨σ, hσ⟩ := ih (T.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
      refine ⟨Fin.cons i.succ σ, ?_⟩
      rw [List.ofFn_cons, evalWord_pvbsMultiMatrix_succ_cons]
      refine mul_ne_zero ?_ hσ
      exact pvbsStepWeight_ne_zero hq hη hi

/-- The matrices of the `n`-species PVBS model as a tensor of virtual dimension `2 ^ n`. -/
noncomputable def pvbsMultiTensor (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) :
    MPSTensor (n + 1) (2 ^ n) := fun a ↦
  let e : Finset (Fin n) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  Matrix.reindex e e (pvbsMultiMatrix q η a)

/-- The matrix product states with open boundaries, in the basis of the sets of species. -/
theorem mem_groundSpace_pvbsMultiTensor_iff {N : ℕ} (v : NSiteSpace (Fin (n + 1)) N) :
    v ∈ groundSpace (pvbsMultiTensor q η) N ↔ ∃ X : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ,
      ∀ σ, v σ = trace (Kraus.evalWord (pvbsMultiMatrix q η) (List.ofFn σ) * X) := by
  let e : Finset (Fin n) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  have hword (w : List (Fin (n + 1))) : Kraus.evalWord (pvbsMultiTensor q η) w =
      Matrix.reindex e e (Kraus.evalWord (pvbsMultiMatrix q η) w) := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [Kraus.evalWord, ih, Kraus.evalWord]
      exact Matrix.submatrix_mul_equiv _ _ _ _ _
  have htr (w) (X : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) :
      trace (Kraus.evalWord (pvbsMultiTensor q η) w * Matrix.reindex e e X) =
        trace (Kraus.evalWord (pvbsMultiMatrix q η) w * X) := by
    rw [hword, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.trace_submatrix_equiv]
  constructor
  · rintro ⟨Y, rfl⟩
    refine ⟨(Matrix.reindex e e).symm Y, fun σ ↦ ?_⟩
    rw [groundSpaceMap_apply, ← htr, Equiv.apply_symm_apply]
  · rintro ⟨X, hX⟩
    exact ⟨Matrix.reindex e e X, funext fun σ ↦ by rw [groundSpaceMap_apply, htr, hX]⟩

/-! ### The ground space -/

private theorem mulVec_eq_zero_of_mem (hη : IsPVBSExchangePhase η) (hq : ∀ i, q i ≠ 0)
    {v : NSiteSpace (Fin (n + 1)) 2}
    (hv : v ∈ groundSpace (pvbsMultiTensor q η) 2) : pvbsMultiLocalMatrix q η *ᵥ v = 0 := by
  obtain ⟨X, hX⟩ := (mem_groundSpace_pvbsMultiTensor_iff v).mp hv
  have hX' (σ : Cfg (n + 1) 2) : v σ =
      trace (pvbsMultiMatrix q η (σ 0) * pvbsMultiMatrix q η (σ 1) * X) := by
    rw [hX]; simp [List.ofFn_succ, Kraus.evalWord]
  funext σ
  rw [pvbsMultiLocalMatrix_mulVec_apply q hη, hX', hX', pvbsLocalStep]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Pi.zero_apply]
  generalize σ 0 = a
  generalize σ 1 = b
  split_ifs with h h0 hd
  · rfl
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr h0
    rw [← h, pvbsMultiMatrix_succ_mul_self, Matrix.zero_mul, trace_zero]
  · have : extP q a ≠ 0 := Fin.cases one_ne_zero hq a
    have := norm_pos_iff.mpr this
    exact absurd hd (ne_of_gt (by positivity))
  · have h := congrArg (fun M ↦ trace (M * X)) (pvbsMultiMatrix_mul_eq (q := q) hη h)
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul] at h
    rw [div_eq_zero_iff]
    left
    push_cast
    linear_combination star (extP q a) * h -
      trace (pvbsMultiMatrix q η a * pvbsMultiMatrix q η b * X) * mul_star_eq_norm_sq (extP q a)

private theorem card_le_finrank_groundSpace (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η)
    (N : ℕ) : Fintype.card {T : Finset (Fin n) // T.card ≤ N} ≤
      Module.finrank ℂ (groundSpace (pvbsMultiTensor q η) N) := by
  let g (T : {T : Finset (Fin n) // T.card ≤ N}) : groundSpace (pvbsMultiTensor q η) N :=
    ⟨fun σ ↦ Kraus.evalWord (pvbsMultiMatrix q η) (List.ofFn σ) T.val ∅,
      (mem_groundSpace_pvbsMultiTensor_iff _).mpr ⟨single ∅ T.val 1, fun σ ↦ by
        rw [trace_mul_single]; simp⟩⟩
  have hg : LinearIndependent ℂ g := Fintype.linearIndependent_iff.mpr fun a ha S ↦ by
    obtain ⟨σ, hσ⟩ := exists_evalWord_ne_zero hq hη N S.val S.property
    have h := congrFun (congrArg Subtype.val ha) σ
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply, g] at h
    rw [Finset.sum_eq_single S (fun T _ hT ↦ ?_) (by simp)] at h
    · exact (mul_eq_zero.mp h).resolve_right hσ
    · by_contra h0
      exact hT (Subtype.ext (Finset.ext fun i ↦
        (mem_iff_of_evalWord_ne_zero _ _ (right_ne_zero_of_mul h0) i).trans
          (mem_iff_of_evalWord_ne_zero _ _ hσ i).symm))
  exact hg.fintype_card_le_finrank

private theorem finrank_ker_le (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (N : ℕ) :
    Module.finrank ℂ (LinearMap.ker (toEuclideanLin (Hopen q η N).hamiltonian)) ≤
      Module.finrank ℂ ((groundSpace (pvbsMultiTensor q η) N).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  rw [LinearEquiv.finrank_map_eq, ker_pvbsMultiOpenInteraction_eq_span hq hη N]
  exact (finrank_range_le_card _).trans (card_le_finrank_groundSpace hq hη N)

/-- The interaction of the `n`-species PVBS model is the two-site parent interaction of its matrix
product representation, for nonzero parameters (arXiv:1212.3718, Section 3.2). -/
theorem pvbsMultiLocalMatrix_eq_toMatrix'_parentInteraction (hq : ∀ i, q i ≠ 0)
    (hη : IsPVBSExchangePhase η) :
    pvbsMultiLocalMatrix q η =
      LinearMap.toMatrix' (parentInteraction (pvbsMultiTensor q η) 2) := by
  refine eq_toMatrix'_parentInteraction_of_mulVec_eq_zero_iff _
    (isStarProjection_pvbsMultiLocalMatrix q η) fun v ↦ ⟨fun h ↦ ?_, mulVec_eq_zero_of_mem hη hq⟩
  have hham : (Hopen q η 2).hamiltonian = pvbsMultiLocalMatrix q η :=
    hamiltonian_chainTranslates_self _
  have hle : (groundSpace (pvbsMultiTensor q η) 2).map
      (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ≤
        LinearMap.ker (toEuclideanLin (Hopen q η 2).hamiltonian) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hham]
    exact WithLp.ofLp_injective 2 (mulVec_eq_zero_of_mem hη hq hv)
  have := Submodule.eq_of_le_of_finrank_le hle (finrank_ker_le hq hη 2)
  refine (mem_map_groundSpace_iff _ 2 (WithLp.toLp 2 v)).mp ?_
  rw [this, hham]
  exact WithLp.ofLp_injective 2 h

/-- **The ground space consists of matrix product states** (arXiv:1212.3718, Section 3.2). For
nonzero parameters the kernel of every open chain is the space of the vectors
`σ ↦ tr(M_{σ₀} ⋯ M_{σ_{N-1}} X)`. For `N ≥ n` its dimension is `2 ^ n`
(`finrank_ker_pvbsMultiOpenInteraction_of_le`). -/
theorem ker_pvbsMultiOpenInteraction_eq_map_groundSpace (hq : ∀ i, q i ≠ 0)
    (hη : IsPVBSExchangePhase η) (N : ℕ) :
    LinearMap.ker (toEuclideanLin (Hopen q η N).hamiltonian) =
      (groundSpace (pvbsMultiTensor q η) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap := by
  refine (Submodule.eq_of_le_of_finrank_le ?_ (finrank_ker_le hq hη N)).symm
  rw [pvbsMultiOpenInteraction, pvbsMultiLocalMatrix_eq_toMatrix'_parentInteraction hq hη]
  exact map_groundSpace_le_ker_hamiltonian_parentChainInteraction _ 2 N

end MPSTensor
