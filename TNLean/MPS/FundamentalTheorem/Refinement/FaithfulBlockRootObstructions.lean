/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.ComplexSqrt
public import TNLean.MPS.FundamentalTheorem.Periodic.IrreducibleFormII
public import TNLean.MPS.FundamentalTheorem.Refinement.NilpotentDeletionObstruction
import QICLean.Kraus.Wielandt.KrausIterateChoi
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.FundamentalTheorem.Refinement.RootChannelRankRefinement
import QICLean.Channel.Schwarz.Closure
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible
import TNLean.MPS.Tensor.DirectSum.InvariantSubspaceDecomp
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer

/-!
# Sharp minimal supplied-root obstructions for Theorem 4.1 (`D = 3` non-faithful and `D = 6`)

Sharp witness modules complementing `QuarticRootRank` for de las
Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. **Minimal non-faithful qutrit obstruction (`D = 3`):** A column-stochastic diagonal qutrit
   channel of Choi rank `4` whose square has Choi rank `3` and is idempotent, proving that
   faithfulness is necessary at `D = 3` (whereas `D ≤ 2` holds unconditionally) while the minimal
   three-letter target tensor remains `2`-refinable via itself.
2. **Minimal multi-block irreducible-form-II obstruction (`D = 6`):** A faithful four-cycle
   cyclic-reset channel on sector dimensions `(2, 2, 1, 1)` of Choi rank `9` whose square has Choi
   rank `8` and decomposes into two period-two irreducible-form-II blocks of bond dimension `3`.
   Replacing the `2 → 2` depolarizing branch by a unitary yields an alternative channel root of
   Choi rank `6 ≤ 8`, proving `2`-refinability while lowering the faithful supplied-root
   rank-drop threshold from single-block `D = 7` to multi-block `D = 6`.

**Local fix (minimal supplied-root obstructions for the root-rank step):**
Documents explicit non-faithful (`D = 3`) and faithful multi-block irreducible-form-II (`D = 6`)
channel square roots whose Choi rank exceeds that of their square, clarifying the exact boundary
of the root-rank lemma in `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators Pointwise ComplexOrder

namespace MPSTensor

private theorem single_mul_single_conjTranspose_apply {n : ℕ} (r₁ c₁ r₂ c₂ a b : Fin n)
    (z₁ z₂ : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ((Matrix.single r₁ c₁ z₁ : Matrix (Fin n) (Fin n) ℂ) * X *
      (Matrix.single r₂ c₂ z₂ : Matrix (Fin n) (Fin n) ℂ)ᴴ) a b =
      if a = r₁ ∧ b = r₂ then z₁ * star z₂ * X c₁ c₂ else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases ha : a = r₁
  · subst ha; by_cases hb : b = r₂
    · subst hb; simp [apply_ite]; ring
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

private theorem single_val_sandwich_apply {n : ℕ} (r c a b : Fin n) (z : ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ((Matrix.single r c z : Matrix (Fin n) (Fin n) ℂ) * X *
      (Matrix.single r c z : Matrix (Fin n) (Fin n) ℂ)ᴴ) a b =
      if a = r ∧ b = r then z * star z * X c c else 0 :=
  single_mul_single_conjTranspose_apply r c r c a b z z X

private theorem single_conjTranspose_mul_single {n : ℕ} (r₁ c₁ r₂ c₂ : Fin n) (z₁ z₂ : ℂ) :
    (Matrix.single r₁ c₁ z₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * Matrix.single r₂ c₂ z₂ =
      if r₁ = r₂ then Matrix.single c₁ c₂ (star z₁ * z₂) else 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases hr : r₁ = r₂
  · subst hr; by_cases ha : a = c₁
    · subst ha; by_cases hb : b = c₂
      · subst hb; simp
      · simp [Ne.symm hb]
    · simp [Ne.symm ha]
  · simp only [hr, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs <;> simp_all

private theorem single_mulVec {n : ℕ} (r c : Fin n) (z : ℂ) (u : Fin n → ℂ) :
    (Matrix.single r c z : Matrix (Fin n) (Fin n) ℂ) *ᵥ u = (z * u c) • Pi.single r 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  by_cases hi : i = r
  · subst hi; simp
  · simp [hi, Ne.symm hi]

private theorem invSqrtTwo_mul_star : Complex.invSqrtTwo * star Complex.invSqrtTwo = (2 : ℂ)⁻¹ := by
  rw [Complex.star_def, Complex.conj_invSqrtTwo, Complex.invSqrtTwo_mul_self]

private theorem star_invSqrtTwo_mul : star Complex.invSqrtTwo * Complex.invSqrtTwo = (2 : ℂ)⁻¹ := by
  rw [mul_comm]; exact invSqrtTwo_mul_star

/-! ## Section 1: Minimal non-faithful qutrit obstruction (`D = 3`) -/

namespace NonFaithfulQutritObstruction

/-- Column-stochastic `3 × 3` matrix with `4` nonzero entries whose square has `3` nonzero entries
and is idempotent. -/
noncomputable def matP : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, 0], ![(2 : ℝ)⁻¹, 0, 0], ![(2 : ℝ)⁻¹, 1, 1]]

private def matPSq : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 0], ![0, 0, 0], ![1, 1, 1]]

/-- Non-faithful qutrit diagonal channel of Choi rank `4` whose square has Choi rank `3`. -/
noncomputable def rootChannel : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ) := diagChannelMap matP

/-- Minimal three-letter tensor for `rootChannel ^ 2`. -/
def targetTensor : MPSTensor 3 3 :=
  ![Matrix.single 2 0 1, Matrix.single 2 1 1, Matrix.single 2 2 1]

private theorem matP_sq : matP ^ 2 = matPSq := by
  rw [pow_two]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [matP, matPSq]

private theorem matPSq_idempotent : matPSq * matPSq = matPSq := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [matPSq]

end NonFaithfulQutritObstruction

/-- **Minimal non-faithful qutrit supplied-root obstruction (`D = 3`).**
Without faithfulness, a qutrit channel can strictly decrease Choi rank upon squaring:
`rootChannel` has Choi rank `4 > 3 = choiRank (rootChannel ^ 2)`, proving faithfulness is necessary
at `D = 3` (whereas `D ≤ 2` holds unconditionally). Because `rootChannel ^ 2` is idempotent, the
minimal three-letter target tensor is nevertheless `2`-refinable via itself. Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem nonFaithful_qutrit_supplied_root_obstruction :
    let F := NonFaithfulQutritObstruction.rootChannel
    let B := NonFaithfulQutritObstruction.targetTensor
    IsChannel F ∧ Kraus.mapLM B = F ^ 2 ∧
      Channel.choiRank F = 4 ∧ Channel.choiRank (Kraus.mapLM B) = 3 ∧
      ¬ Channel.HasKrausRankLE F 3 ∧
      (¬ ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosDef ∧ F ρ = ρ) ∧
      (¬ ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosDef ∧ Kraus.mapLM B ρ = ρ) ∧
      (Kraus.mapLM B) ^ 2 = Kraus.mapLM B ∧ IsPRefinable B 2 := by
  open NonFaithfulQutritObstruction in
  have hPnn : ∀ i j : Fin 3, 0 ≤ matP i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [matP]
  have hFchan : IsChannel rootChannel := diagChannelMap_isChannel matP hPnn fun j => by
    rw [Fin.sum_univ_three]; fin_cases j <;> norm_num [matP]
  have hSqEq : Kraus.mapLM targetTensor = rootChannel ^ 2 := by
    rw [rootChannel, ← diagChannelMap_pow matP (by norm_num), matP_sq]
    ext X i j
    simp only [Kraus.transferMap_apply, Fin.sum_univ_three, Matrix.sum_apply, targetTensor,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, single_val_sandwich_apply,
      star_one, mul_one, one_mul, diagChannelMap, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases i <;> fin_cases j <;> norm_num [matPSq, Fin.sum_univ_three]
  have hRankF : Channel.choiRank rootChannel = 4 := by
    rw [rootChannel, choiRank_diagChannelMap matP hPnn,
      show (Finset.univ.filter fun q : Fin 3 × Fin 3 => matP q.1 q.2 ≠ 0) =
        {(1, 0), (2, 0), (2, 1), (2, 2)} from
        Finset.ext fun q => (Finset.mem_filter_univ q).trans <| match q with
          | (0, 0) | (0, 1) | (0, 2) | (1, 1) | (1, 2) =>
            iff_of_false (fun h => h rfl) (by decide)
          | (1, 0) | (2, 0) => iff_of_true (inv_ne_zero two_ne_zero) (by decide)
          | (2, 1) | (2, 2) => iff_of_true one_ne_zero (by decide)]
    decide
  have hRankSq : Channel.choiRank (Kraus.mapLM targetTensor) = 3 := by
    rw [hSqEq, rootChannel, ← diagChannelMap_pow matP (by norm_num), matP_sq,
      choiRank_diagChannelMap _ (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [matPSq]),
      show (Finset.univ.filter fun q : Fin 3 × Fin 3 => matPSq q.1 q.2 ≠ 0) =
        {(2, 0), (2, 1), (2, 2)} from
        Finset.ext fun q => (Finset.mem_filter_univ q).trans <| match q with
          | (0, 0) | (0, 1) | (0, 2) | (1, 0) | (1, 1) | (1, 2) =>
            iff_of_false (fun h => h rfl) (by decide)
          | (2, 0) | (2, 1) | (2, 2) => iff_of_true one_ne_zero (by decide)]
    decide
  have hNoFix (T : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ)) (h0 : ∀ ρ, (T ρ) 0 0 = 0) :
      ¬ ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosDef ∧ T ρ = ρ := by
    rintro ⟨ρ, hρ, hfix⟩
    have hpos : (0 : ℂ) < ρ 0 0 := by
      have h := hρ.dotProduct_mulVec_pos (x := Pi.single 0 1) fun h1 =>
        (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h1 0)
      simpa [Matrix.mulVec_single_one, dotProduct, Pi.single_apply] using h
    rw [← hfix, h0 ρ] at hpos; exact lt_irrefl 0 hpos
  have hIdem : (Kraus.mapLM targetTensor) ^ 2 = Kraus.mapLM targetTensor := by
    rw [hSqEq, rootChannel, ← diagChannelMap_pow matP (by norm_num), matP_sq, pow_two,
      ← diagChannelMap_mul, matPSq_idempotent]
  have hBchan : IsChannel (Kraus.mapLM targetTensor) :=
    hSqEq ▸ ⟨hFchan.cp.pow 2, hFchan.tp.pow 2⟩
  refine ⟨hFchan, hSqEq, hRankF, hRankSq,
    fun hle => by have := Channel.choiRank_le_of_hasKrausRankLE hle; omega,
    hNoFix _ (fun _ => by simp [rootChannel, diagChannelMap, matP, Fin.sum_univ_three]),
    hNoFix _ (fun _ => by
      rw [hSqEq, rootChannel, ← diagChannelMap_pow matP (by norm_num), matP_sq]
      simp [diagChannelMap, matPSq, Fin.sum_univ_three]),
    hIdem, isPRefinable_of_cp_root_choiRank_le_transferMap targetTensor (by norm_num) hBchan.cp
      hIdem.symm le_rfl⟩

/-! ## Section 2: Minimal multi-block irreducible-form-II obstruction (`D = 6`) -/

namespace MultiBlockDimSixObstruction

/-- Sector labels of the four-cycle `(2, 2, 1, 1)` on `Fin 6`: `{0, 1} ∪ {2}` and
`{3, 4} ∪ {5}`. -/
def sec6 : Fin 6 → Fin 4 := ![0, 0, 2, 1, 1, 3]

/-- First period-two irreducible-form-II block of bond dimension `3` (letters `0..3`). -/
noncomputable def blockA : MPSTensor 8 3
  | 0 => Matrix.single 2 0 1
  | 1 => Matrix.single 2 1 1
  | 2 => Matrix.single 0 2 Complex.invSqrtTwo
  | 3 => Matrix.single 1 2 Complex.invSqrtTwo
  | _ => 0

/-- Second period-two irreducible-form-II block of bond dimension `3` (letters `4..7`). -/
noncomputable def blockB : MPSTensor 8 3
  | 4 => Matrix.single 2 0 1
  | 5 => Matrix.single 2 1 1
  | 6 => Matrix.single 0 2 Complex.invSqrtTwo
  | 7 => Matrix.single 1 2 Complex.invSqrtTwo
  | _ => 0

private theorem blockA_apply :
    blockA 0 = Matrix.single 2 0 1 ∧ blockA 1 = Matrix.single 2 1 1 ∧
      blockA 2 = Matrix.single 0 2 Complex.invSqrtTwo ∧
      blockA 3 = Matrix.single 1 2 Complex.invSqrtTwo ∧
      blockA 4 = 0 ∧ blockA 5 = 0 ∧ blockA 6 = 0 ∧ blockA 7 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blockB_apply :
    blockB 0 = 0 ∧ blockB 1 = 0 ∧ blockB 2 = 0 ∧ blockB 3 = 0 ∧
      blockB 4 = Matrix.single 2 0 1 ∧ blockB 5 = Matrix.single 2 1 1 ∧
      blockB 6 = Matrix.single 0 2 Complex.invSqrtTwo ∧
      blockB 7 = Matrix.single 1 2 Complex.invSqrtTwo :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Eight-letter `D = 6` target tensor equal to the direct sum `blockA ⊕ blockB`. -/
noncomputable def targetTensor : MPSTensor 8 6 := fun i =>
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (blockA i) 0 0 (blockB i))

/-- Column-stochastic `6 × 6` transition matrix of the four-cycle `(2, 2, 1, 1)` channel. -/
noncomputable def rootMat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => match sec6 i, sec6 j with
    | 1, 0 => (2 : ℝ)⁻¹ | 2, 1 => 1 | 3, 2 => 1 | 0, 3 => (2 : ℝ)⁻¹ | _, _ => 0

private noncomputable def rootMatSq : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => match sec6 i, sec6 j with
    | 2, 0 => 1 | 3, 1 => 1 | 0, 2 => (2 : ℝ)⁻¹ | 1, 3 => (2 : ℝ)⁻¹ | _, _ => 0

/-- Twice `rootMat`, with integer entries, on which its finite identities are decided. -/
private def rootMatInt : Fin 6 → Fin 6 → ℤ :=
  fun i j => match sec6 i, sec6 j with
    | 1, 0 => 1 | 2, 1 => 2 | 3, 2 => 2 | 0, 3 => 1 | _, _ => 0

/-- Twice `rootMatSq`, with integer entries. -/
private def rootMatSqInt : Fin 6 → Fin 6 → ℤ :=
  fun i j => match sec6 i, sec6 j with
    | 2, 0 => 2 | 3, 1 => 2 | 0, 2 => 1 | 1, 3 => 1 | _, _ => 0

private theorem rootMat_apply (i j : Fin 6) : rootMat i j = (rootMatInt i j : ℝ) / 2 := by
  dsimp only [rootMat, rootMatInt, Matrix.of_apply]
  generalize sec6 i = si; generalize sec6 j = sj
  fin_cases si <;> fin_cases sj <;> simp

private theorem rootMatSq_apply (i j : Fin 6) : rootMatSq i j = (rootMatSqInt i j : ℝ) / 2 := by
  dsimp only [rootMatSq, rootMatSqInt, Matrix.of_apply]
  generalize sec6 i = si; generalize sec6 j = sj
  fin_cases si <;> fin_cases sj <;> simp

/-- Faithful supplied channel square root of Choi rank `9` on `M_6(ℂ)`. -/
noncomputable def rootChannel : Module.End ℂ (Matrix (Fin 6) (Fin 6) ℂ) := diagChannelMap rootMat

/-- Six-operator alternative channel square root replacing the `2 → 2` depolarizing branch
`{0, 1} → {3, 4}` by the unitary `E_{30} + E_{41}`. -/
noncomputable def altRoot : MPSTensor 6 6
  | 0 => Matrix.single 3 0 1 + Matrix.single 4 1 1
  | 1 => Matrix.single 2 3 1
  | 2 => Matrix.single 2 4 1
  | 3 => Matrix.single 5 2 1
  | 4 => Matrix.single 0 5 Complex.invSqrtTwo
  | 5 => Matrix.single 1 5 Complex.invSqrtTwo

private def rootSupp (q : Fin 6 × Fin 6) : Bool :=
  match sec6 q.1, sec6 q.2 with | 1, 0 | 2, 1 | 3, 2 | 0, 3 => true | _, _ => false

private def sqSupp (q : Fin 6 × Fin 6) : Bool :=
  match sec6 q.1, sec6 q.2 with | 2, 0 | 3, 1 | 0, 2 | 1, 3 => true | _, _ => false

private theorem card_rootSupp :
    (Finset.univ.filter fun q : Fin 6 × Fin 6 => rootSupp q = true).card = 9 := by decide

private theorem card_sqSupp :
    (Finset.univ.filter fun q : Fin 6 × Fin 6 => sqSupp q = true).card = 8 := by decide

private theorem transferMap_blockA (X : Matrix (Fin 3) (Fin 3) ℂ) :
    Kraus.mapLM blockA X =
      Matrix.diagonal ![(2 : ℂ)⁻¹ * X 2 2, (2 : ℂ)⁻¹ * X 2 2, X 0 0 + X 1 1] := by
  ext a b
  simp only [Kraus.transferMap_apply, Fin.sum_univ_eight, Matrix.sum_apply, blockA_apply,
    Matrix.zero_mul, Matrix.zero_apply, single_val_sandwich_apply, star_one, mul_one, one_mul,
    invSqrtTwo_mul_star, add_zero]
  match a, b with
  | 0, 0 => change 0 + 0 + (2 : ℂ)⁻¹ * X 2 2 + 0 = (2 : ℂ)⁻¹ * X 2 2; ring
  | 1, 1 => change 0 + 0 + 0 + (2 : ℂ)⁻¹ * X 2 2 = (2 : ℂ)⁻¹ * X 2 2; ring
  | 2, 2 => change X 0 0 + X 1 1 + 0 + 0 = X 0 0 + X 1 1; ring
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
    change (0 : ℂ) + 0 + 0 + 0 = 0; simp only [add_zero]

private theorem transferMap_blockB_eq : Kraus.mapLM blockB = Kraus.mapLM blockA := by
  ext X a b
  simp only [Kraus.transferMap_apply, Fin.sum_univ_eight, Matrix.sum_apply, blockA_apply,
    blockB_apply, Matrix.zero_mul, Matrix.zero_apply]
  ring

private theorem sum_single_eq_one :
    Matrix.single 0 0 1 + Matrix.single 1 1 1 + Matrix.single 2 2 (2 : ℂ)⁻¹ +
      Matrix.single 2 2 (2 : ℂ)⁻¹ = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [add_assoc, ← Matrix.single_add, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num]
  ext a b
  match a, b with
  | 0, 0 => change (1 : ℂ) + 0 + 0 = 1; simp only [add_zero]
  | 1, 1 => change (0 : ℂ) + 1 + 0 = 1; simp only [add_zero, zero_add]
  | 2, 2 => change (0 : ℂ) + 0 + 1 = 1; simp only [zero_add]
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
    change (0 : ℂ) + 0 + 0 = 0; simp only [add_zero]

private theorem blockA_isLeftCanonical : IsLeftCanonical blockA := by
  unfold IsLeftCanonical Kraus.IsTP
  simp only [Fin.sum_univ_eight, blockA_apply, Matrix.mul_zero, single_conjTranspose_mul_single,
    star_one, mul_one, star_invSqrtTwo_mul, ↓reduceIte, add_zero]
  exact sum_single_eq_one

private theorem blockB_isLeftCanonical : IsLeftCanonical blockB := by
  unfold IsLeftCanonical Kraus.IsTP
  simp only [Fin.sum_univ_eight, blockB_apply, Matrix.mul_zero, single_conjTranspose_mul_single,
    star_one, mul_one, star_invSqrtTwo_mul, ↓reduceIte, zero_add]
  exact sum_single_eq_one

private theorem blockA_isIrreducible : Kraus.IsIrreducibleFamily blockA := by
  apply Kraus.isIrreducibleFamily_of_isIrreducibleAction blockA
  intro W hW; by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hMem {c : ℂ} (hc : c ≠ 0) {u : Fin 3 → ℂ} (hu : c • u ∈ W) : u ∈ W := by
      have h := W.smul_mem c⁻¹ hu; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    have he2 : Pi.single (2 : Fin 3) (1 : ℂ) ∈ W := by
      by_cases h0 : v 0 ≠ 0
      · exact hMem h0 (by simpa [blockA_apply, single_mulVec] using hW 0 v hvW)
      by_cases h1 : v 1 ≠ 0
      · exact hMem h1 (by simpa [blockA_apply, single_mulVec] using hW 1 v hvW)
      have h2 : v 2 ≠ 0 := fun h2 => hv0 (funext fun
        | 0 => not_not.mp h0
        | 1 => not_not.mp h1
        | 2 => h2)
      have he0 : Pi.single (0 : Fin 3) (1 : ℂ) ∈ W := hMem
        (mul_ne_zero Complex.invSqrtTwo_ne_zero h2)
        (by simpa [blockA_apply, single_mulVec] using hW 2 v hvW)
      have h := hW 0 _ he0; rw [blockA_apply.1, single_mulVec] at h; simpa using h
    have he0 : Pi.single (0 : Fin 3) (1 : ℂ) ∈ W := by
      have h := hW 2 _ he2; rw [blockA_apply.2.2.1, single_mulVec] at h
      exact hMem Complex.invSqrtTwo_ne_zero (by simpa using h)
    have he1 : Pi.single (1 : Fin 3) (1 : ℂ) ∈ W := by
      have h := hW 3 _ he2; rw [blockA_apply.2.2.2.1, single_mulVec] at h
      exact hMem Complex.invSqrtTwo_ne_zero (by simpa using h)
    rw [eq_top_iff]; intro u _
    rw [show u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 by
      ext i; fin_cases i <;> simp]
    exact W.add_mem (W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2)

private theorem blockA_isIrreducibleFormIIBlock : IsIrreducibleFormIIBlock blockA := by
  refine ⟨blockA_isIrreducible, blockA_isLeftCanonical,
    Matrix.diagonal ![(4 : ℂ)⁻¹, (4 : ℂ)⁻¹, (2 : ℂ)⁻¹], ?_, Matrix.isDiag_diagonal _, ?_, ?_⟩
  · rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num [Complex.pos_iff]
  · simp [Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  · rw [transferMap_blockA]; ext a b; fin_cases a <;> fin_cases b <;> norm_num

private theorem blockA_isPeriodic_two : IsPeriodic 2 blockA := by
  refine ⟨blockA_isIrreducible, blockA_isLeftCanonical, by norm_num, ?_⟩
  ext μ; constructor
  · rintro ⟨hEig, hμnorm⟩
    obtain ⟨X, hXeig, hXne⟩ := hEig.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, transferMap_blockA] at hXeig
    have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμnorm]; exact one_ne_zero)
    have hOff {a b : Fin 3} (hab : a ≠ b) : X a b = 0 := by
      have h := congrFun (congrFun hXeig a) b; simp [hab] at h; exact h.resolve_left hμ0
    have h00 : (2 : ℂ)⁻¹ * X 2 2 = μ * X 0 0 := by simpa using congrFun (congrFun hXeig 0) 0
    have h11 : (2 : ℂ)⁻¹ * X 2 2 = μ * X 1 1 := by simpa using congrFun (congrFun hXeig 1) 1
    have h22 : X 0 0 + X 1 1 = μ * X 2 2 := by simpa using congrFun (congrFun hXeig 2) 2
    have hX22 : X 2 2 ≠ 0 := fun h0 => hXne <| by
      ext a b; by_cases hab : a = b
      · subst hab; fin_cases a
        · exact (mul_eq_zero.mp (by simpa [h0] using h00.symm)).resolve_left hμ0
        · exact (mul_eq_zero.mp (by simpa [h0] using h11.symm)).resolve_left hμ0
        · exact h0
      · exact hOff hab
    change μ ^ 2 = 1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (μ ^ 2 - 1) * X 2 2 = 0 by
      linear_combination -μ * h22 - h00 - h11)).resolve_right hX22)
  · intro hμsq; change μ ^ 2 = 1 at hμsq
    refine ⟨hasEigenvalue_of_eigenvector_eq _ μ (Matrix.diagonal ![1, 1, 2 * μ]) ?_
        (fun h0 => by have := congrFun (congrFun h0 0) 0; simp at this), ?_⟩
    · rw [transferMap_blockA]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.smul_apply]
      linear_combination -2 * hμsq
    · have hnorm2 : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hμsq, norm_one]
      nlinarith only [hnorm2, norm_nonneg μ]

private theorem rootMat_sq : rootMat ^ 2 = rootMatSq := by
  have h : ∀ i j, ∑ k, rootMatInt i k * rootMatInt k j = 2 * rootMatSqInt i j := by
    decide +kernel
  rw [pow_two]; ext i j
  have hij : ∑ k, (rootMatInt i k * rootMatInt k j : ℝ) = 2 * rootMatSqInt i j := by
    exact_mod_cast h i j
  rw [Matrix.mul_apply, rootMatSq_apply]
  simp only [rootMat_apply, div_mul_div_comm, ← Finset.sum_div, hij]
  ring

/-- The channel `rootChannel` on diagonal entries. -/
private theorem diagChannelMap_rootMat_apply (X : Matrix (Fin 6) (Fin 6) ℂ) (a : Fin 6) :
    diagChannelMap rootMat X a a =
      ![(2 : ℂ)⁻¹ * X 5 5, (2 : ℂ)⁻¹ * X 5 5, X 3 3 + X 4 4, (2 : ℂ)⁻¹ * (X 0 0 + X 1 1),
        (2 : ℂ)⁻¹ * (X 0 0 + X 1 1), X 2 2] a := by
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have h1 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have h2 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by norm_num
  refine (Matrix.diagonal_apply_eq _ a).trans ?_
  rw [Fin.sum_univ_six]
  match a with
  | 0 | 1 =>
    change ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ +
      ((0 : ℝ) : ℂ) * _ + (((2 : ℝ)⁻¹ : ℝ) : ℂ) * _ = (2 : ℂ)⁻¹ * X 5 5
    rw [h0, h2]; ring
  | 2 =>
    change ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ + ((1 : ℝ) : ℂ) * _ +
      ((1 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ = X 3 3 + X 4 4
    rw [h0, h1]; ring
  | 3 | 4 =>
    change (((2 : ℝ)⁻¹ : ℝ) : ℂ) * _ + (((2 : ℝ)⁻¹ : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ +
      ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ = (2 : ℂ)⁻¹ * (X 0 0 + X 1 1)
    rw [h0, h2]; ring
  | 5 =>
    change ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ + ((1 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ +
      ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ = X 2 2
    rw [h0, h1]; ring

/-- The square of `rootChannel` on diagonal entries. -/
private theorem diagChannelMap_rootMatSq_apply (X : Matrix (Fin 6) (Fin 6) ℂ) (a : Fin 6) :
    diagChannelMap rootMatSq X a a =
      ![(2 : ℂ)⁻¹ * X 2 2, (2 : ℂ)⁻¹ * X 2 2, X 0 0 + X 1 1, (2 : ℂ)⁻¹ * X 5 5,
        (2 : ℂ)⁻¹ * X 5 5, X 3 3 + X 4 4] a := by
  rw [← rootMat_sq, pow_two, diagChannelMap_mul]
  refine (diagChannelMap_rootMat_apply _ a).trans ?_
  have h (k : Fin 6) := diagChannelMap_rootMat_apply X k
  match a with
  | 0 | 1 => exact congrArg ((2 : ℂ)⁻¹ * ·) (h 5)
  | 2 =>
    refine (congrArg₂ (· + ·) (h 3) (h 4)).trans ?_
    change (2 : ℂ)⁻¹ * (X 0 0 + X 1 1) + (2 : ℂ)⁻¹ * (X 0 0 + X 1 1) = X 0 0 + X 1 1
    ring
  | 3 | 4 =>
    refine congrArg ((2 : ℂ)⁻¹ * ·) (congrArg₂ (· + ·) (h 0) (h 1)) |>.trans ?_
    change (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * X 5 5 + (2 : ℂ)⁻¹ * X 5 5) = (2 : ℂ)⁻¹ * X 5 5
    ring
  | 5 => exact h 2

private theorem altRoot_apply (X : Matrix (Fin 6) (Fin 6) ℂ) (a b : Fin 6) :
    (Kraus.mapLM altRoot X) a b =
      if a = b then
        ![(2 : ℂ)⁻¹ * X 5 5, (2 : ℂ)⁻¹ * X 5 5, X 3 3 + X 4 4, X 0 0, X 1 1, X 2 2] a
      else if a = 3 ∧ b = 4 then X 0 1
      else if a = 4 ∧ b = 3 then X 1 0 else 0 := by
  have hU : (((Matrix.single 3 0 1 + Matrix.single 4 1 1 : Matrix (Fin 6) (Fin 6) ℂ) * X *
      (Matrix.single 3 0 1 + Matrix.single 4 1 1 : Matrix (Fin 6) (Fin 6) ℂ)ᴴ)) a b =
      (if a = 3 ∧ b = 3 then X 0 0 else 0) + (if a = 3 ∧ b = 4 then X 0 1 else 0) +
      (if a = 4 ∧ b = 3 then X 1 0 else 0) + (if a = 4 ∧ b = 4 then X 1 1 else 0) := by
    simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply,
      single_mul_single_conjTranspose_apply, star_one, mul_one, one_mul]
    ring
  simp only [Kraus.transferMap_apply, Fin.sum_univ_six, Matrix.sum_apply, altRoot, hU,
    single_val_sandwich_apply, star_one, mul_one, one_mul, invSqrtTwo_mul_star]
  by_cases hab : a = b
  · subst hab; fin_cases a <;> simp
  · simp only [hab, ↓reduceIte]
    have hdiag : ∀ k : Fin 6, ¬(a = k ∧ b = k) := fun _ ⟨ha, hb⟩ => hab (ha.trans hb.symm)
    simp only [hdiag, ↓reduceIte, add_zero, zero_add]
    by_cases h34 : a = 3 ∧ b = 4
    · rcases h34 with ⟨rfl, rfl⟩; simp
    · by_cases h43 : a = 4 ∧ b = 3
      · rcases h43 with ⟨rfl, rfl⟩; simp
      · simp [h34, h43]

private theorem rootMat_ne_zero_iff (i j : Fin 6) : rootMat i j ≠ 0 ↔ rootSupp (i, j) = true := by
  rw [rootMat_apply, div_ne_zero_iff, and_iff_left two_ne_zero, Int.cast_ne_zero]
  exact (by decide +kernel : ∀ i j, rootMatInt i j ≠ 0 ↔ rootSupp (i, j) = true) i j

private theorem rootMat_nonneg (i j : Fin 6) : 0 ≤ rootMat i j := by
  rw [rootMat_apply]
  refine div_nonneg (Int.cast_nonneg ?_) zero_le_two
  exact (by decide +kernel : ∀ i j, 0 ≤ rootMatInt i j) i j

private theorem rootMatSq_nonneg (i j : Fin 6) : 0 ≤ rootMatSq i j := by
  rw [rootMatSq_apply]
  refine div_nonneg (Int.cast_nonneg ?_) zero_le_two
  exact (by decide +kernel : ∀ i j, 0 ≤ rootMatSqInt i j) i j

private theorem rootMatSq_ne_zero_iff (i j : Fin 6) :
    rootMatSq i j ≠ 0 ↔ sqSupp (i, j) = true := by
  rw [rootMatSq_apply, div_ne_zero_iff, and_iff_left two_ne_zero, Int.cast_ne_zero]
  exact (by decide +kernel : ∀ i j, rootMatSqInt i j ≠ 0 ↔ sqSupp (i, j) = true) i j

private theorem transferMap_targetTensor_eq :
    Kraus.mapLM targetTensor = rootChannel ^ 2 := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let re : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ ≃ₐ[ℂ] Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e
  rw [rootChannel, ← diagChannelMap_pow rootMat (by norm_num), rootMat_sq]
  apply LinearMap.ext; intro X
  let Y := re.symm X
  have hXeq : X = re (Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂) := by
    rw [Matrix.fromBlocks_toBlocks, re.apply_symm_apply]
  have hDisj (i : Fin 8) : blockA i = 0 ∨ blockB i = 0 := match i with
    | 0 | 1 | 2 | 3 => Or.inr rfl
    | 4 | 5 | 6 | 7 => Or.inl rfl
  have hTerm (i : Fin 8) : targetTensor i * X * (targetTensor i)ᴴ = re (Matrix.fromBlocks
      (blockA i * Y.toBlocks₁₁ * (blockA i)ᴴ) 0 0 (blockB i * Y.toBlocks₂₂ * (blockB i)ᴴ)) := by
    conv_lhs => rw [hXeq]
    change re _ * re _ * (re _)ᴴ = _
    have hAdj : (re (Matrix.fromBlocks (blockA i) 0 0 (blockB i)))ᴴ =
        re (Matrix.fromBlocks (blockA i)ᴴ 0 0 (blockB i)ᴴ) := by
      simp [re, Matrix.coe_reindexAlgEquiv, Matrix.fromBlocks_conjTranspose]
    rw [hAdj, ← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1; rcases hDisj i with h0 | h0 <;> simp [h0]
  have hSum : Kraus.mapLM targetTensor X = re (Matrix.fromBlocks
      (Kraus.mapLM blockA Y.toBlocks₁₁) 0 0 (Kraus.mapLM blockB Y.toBlocks₂₂)) := by
    simp only [Kraus.transferMap_apply, hTerm, ← map_sum]; congr 1
    ext (a | a) (b | b) <;> simp [Matrix.sum_apply, Matrix.fromBlocks]
  have hInv : ∀ i : Fin 6, e.symm i =
      ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2] i := by decide
  have hBlkOff (dA dB : Fin 3 → ℂ) {u v : Fin 3 ⊕ Fin 3} (huv : u ≠ v) :
      Matrix.fromBlocks (Matrix.diagonal dA) 0 0 (Matrix.diagonal dB) u v = 0 :=
    match u, v with
    | .inl _, .inl _ => Matrix.diagonal_apply_ne _ fun h => huv (congrArg Sum.inl h)
    | .inr _, .inr _ => Matrix.diagonal_apply_ne _ fun h => huv (congrArg Sum.inr h)
    | .inl _, .inr _ | .inr _, .inl _ => rfl
  rw [hSum, transferMap_blockB_eq, transferMap_blockA, transferMap_blockA]
  ext a b; by_cases hab : a = b
  · subst hab
    rw [diagChannelMap_rootMatSq_apply]
    change Matrix.fromBlocks _ 0 0 _ (e.symm a) (e.symm a) = _
    rw [hInv]
    exact match a with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  · simp only [re, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      diagChannelMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply_ne _ hab]
    exact hBlkOff _ _ (e.symm.injective.ne hab)

private theorem altRoot_isTP : Kraus.IsTP altRoot := by
  unfold Kraus.IsTP
  simp only [Fin.sum_univ_six, altRoot, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    single_conjTranspose_mul_single, star_one, mul_one, star_invSqrtTwo_mul, ↓reduceIte]
  ext a b
  by_cases hab : a = b
  · subst hab
    fin_cases a <;> norm_num [Matrix.single_apply]
  · have hdiag : ∀ k : Fin 6, ¬(k = a ∧ k = b) := fun _ ⟨ha, hb⟩ => hab (ha.symm.trans hb)
    simp [Matrix.one_apply_ne hab, hdiag]

private theorem transferMap_targetTensor_eq_altRoot_sq :
    Kraus.mapLM targetTensor = (Kraus.mapLM altRoot) ^ 2 := by
  rw [transferMap_targetTensor_eq, rootChannel, ← diagChannelMap_pow rootMat (by norm_num),
    rootMat_sq]
  apply LinearMap.ext; intro X; rw [pow_two]; ext a b
  change (diagChannelMap _ X) a b = (Kraus.mapLM altRoot (Kraus.mapLM altRoot X)) a b
  rw [altRoot_apply]
  by_cases hab : a = b
  · subst hab
    have h (k : Fin 6) := (altRoot_apply X k k).trans (ite_eq_left rfl)
    rw [diagChannelMap_rootMatSq_apply, ite_eq_left rfl]
    exact match a with
      | 0 | 1 => congrArg ((2 : ℂ)⁻¹ * ·) (h 5).symm
      | 2 => (congrArg₂ (· + ·) (h 3) (h 4)).symm
      | 3 => (h 0).symm
      | 4 => (h 1).symm
      | 5 => (h 2).symm
  · simp [hab, altRoot_apply, diagChannelMap]

private theorem choiRank_altRoot : Channel.choiRank (Kraus.mapLM altRoot) = 6 := by
  rw [Channel.choiRank_mapLM_eq_finrank_span]
  have hli : LinearIndependent ℂ altRoot := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    let r : Fin 6 → Fin 6 := ![3, 2, 2, 5, 0, 1]; let c : Fin 6 → Fin 6 := ![0, 3, 4, 2, 5, 5]
    have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (r i) (c i)) hg
    fin_cases i <;>
      simpa [r, c, altRoot, Fin.sum_univ_six, Matrix.single_apply, Complex.invSqrtTwo_ne_zero]
        using h
  simpa using finrank_span_eq_card hli

end MultiBlockDimSixObstruction

/-- **Minimal multi-block irreducible-form-II supplied-root obstruction (`D = 6`).**
The four-cycle cyclic-reset channel on sector dimensions `(2, 2, 1, 1)` is a faithful channel of
Choi rank `9` whose square has Choi rank `8` and splits into two period-two irreducible-form-II
blocks of dimension `3`, tightening the single-block `D = 7` supplied-root obstruction to `D = 6`
for multi-block irreducible-form-II targets. Replacing the `2 → 2` depolarizing branch by a unitary
yields an alternative channel root of Choi rank `6 ≤ 8`, proving `2`-refinability. Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem multiBlock_dim_six_supplied_root_obstruction :
    let F := MultiBlockDimSixObstruction.rootChannel
    let B := MultiBlockDimSixObstruction.targetTensor
    let G := Kraus.mapLM MultiBlockDimSixObstruction.altRoot
    IsIrreducibleFormIIBlock MultiBlockDimSixObstruction.blockA ∧
      IsIrreducibleFormIIBlock MultiBlockDimSixObstruction.blockB ∧
      IsPeriodic 2 MultiBlockDimSixObstruction.blockA ∧
      IsPeriodic 2 MultiBlockDimSixObstruction.blockB ∧
      Nonempty (IsIrreducibleForm B) ∧
      IsChannel F ∧ Kraus.mapLM B = F ^ 2 ∧
      (∃ ρ : Matrix (Fin 6) (Fin 6) ℂ, ρ.PosDef ∧ F ρ = ρ ∧ Kraus.mapLM B ρ = ρ) ∧
      Channel.choiRank F = 9 ∧ Channel.choiRank (Kraus.mapLM B) = 8 ∧
      ¬ Channel.HasKrausRankLE F 8 ∧
      IsChannel G ∧ Kraus.mapLM B = G ^ 2 ∧ Channel.choiRank G = 6 ∧ IsPRefinable B 2 := by
  open MultiBlockDimSixObstruction in
  have hBirr : Kraus.IsIrreducibleFamily blockB :=
    Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM blockB (by
      rw [transferMap_blockB_eq]
      exact Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily blockA blockA_isIrreducible)
  have hBformII : IsIrreducibleFormIIBlock blockB := by
    obtain ⟨_, _, ρ, hρpd, hρdiag, hρtr, hρfix⟩ := blockA_isIrreducibleFormIIBlock
    exact ⟨hBirr, blockB_isLeftCanonical, ρ, hρpd, hρdiag, hρtr, by
      rw [transferMap_blockB_eq]; exact hρfix⟩
  have hBper : IsPeriodic 2 blockB := ⟨hBirr, blockB_isLeftCanonical, by norm_num, by
    rw [transferMap_blockB_eq]; exact blockA_isPeriodic_two.peripheral_eq⟩
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let re : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ ≃ₐ[ℂ] Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e
  have hForm : Nonempty (IsIrreducibleForm targetTensor) := by
    have hEval (w : List (Fin 8)) : Kraus.evalWord targetTensor w =
        re (Matrix.fromBlocks (Kraus.evalWord blockA w) 0 0 (Kraus.evalWord blockB w)) := by
      induction w with
      | nil => exact (map_one re).symm.trans (congrArg re Matrix.fromBlocks_one.symm)
      | cons a w ih =>
          rw [Kraus.evalWord_cons, Kraus.evalWord_cons, Kraus.evalWord_cons, ih]
          change re (Matrix.fromBlocks (blockA a) 0 0 (blockB a)) * _ = _
          rw [← map_mul, Matrix.fromBlocks_multiply]; simp
    refine ⟨{
      r := 2, dim := fun _ => 3, blocks := ![blockA, blockB], μ := fun _ => 1,
      period := fun _ => 2,
      periodic := fun | 0 => blockA_isPeriodic_two | 1 => hBper,
      weight_pos := fun _ => by norm_num, sameMPV := fun N σ => ?_ }⟩
    rw [mpv_toTensorFromBlocks_eq_sum]; simp only [Fin.sum_univ_two, one_pow, one_smul]
    simp only [mpv, coeff, hEval, re, Matrix.coe_reindexAlgEquiv, Matrix.trace_reindex,
      trace_fromBlocks_diag, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hRnn : ∀ i j : Fin 6, 0 ≤ rootMat i j := rootMat_nonneg
  have hFchan : IsChannel rootChannel := diagChannelMap_isChannel rootMat hRnn fun j => by
    have h : ∑ i, (rootMatInt i j : ℝ) = 2 := by
      exact_mod_cast (by decide +kernel : ∀ j, ∑ i, rootMatInt i j = 2) j
    rw [show ∑ i, rootMat i j = (∑ i, (rootMatInt i j : ℝ)) / 2 by
      simp only [rootMat_apply, Finset.sum_div], h, div_self two_ne_zero]
  have hSqEq := transferMap_targetTensor_eq
  have hFaith : ∃ ρ : Matrix (Fin 6) (Fin 6) ℂ,
      ρ.PosDef ∧ rootChannel ρ = ρ ∧ Kraus.mapLM targetTensor ρ = ρ := by
    let ρ : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.diagonal ![(8 : ℂ)⁻¹, (8 : ℂ)⁻¹, (4 : ℂ)⁻¹, (8 : ℂ)⁻¹, (8 : ℂ)⁻¹, (4 : ℂ)⁻¹]
    have hρfix : rootChannel ρ = ρ := by
      ext a b; by_cases hab : a = b
      · subst hab
        refine (diagChannelMap_rootMat_apply ρ a).trans ?_
        match a with
        | 0 | 1 => change (2 : ℂ)⁻¹ * (4 : ℂ)⁻¹ = (8 : ℂ)⁻¹; norm_num
        | 2 => change (8 : ℂ)⁻¹ + (8 : ℂ)⁻¹ = (4 : ℂ)⁻¹; norm_num
        | 3 | 4 => change (2 : ℂ)⁻¹ * ((8 : ℂ)⁻¹ + (8 : ℂ)⁻¹) = (8 : ℂ)⁻¹; norm_num
        | 5 => rfl
      · simp [rootChannel, diagChannelMap, hab, ρ]
    exact ⟨ρ,
      by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num [Complex.pos_iff],
      hρfix, by rw [hSqEq, pow_two, mul_apply_eq_comp, hρfix, hρfix]⟩
  have hRankF : Channel.choiRank rootChannel = 9 := by
    rw [rootChannel, choiRank_diagChannelMap rootMat hRnn, ← card_rootSupp]
    exact congrArg Finset.card (Finset.filter_congr fun ⟨i, j⟩ _ => rootMat_ne_zero_iff i j)
  have hRankSq : Channel.choiRank (Kraus.mapLM targetTensor) = 8 := by
    rw [hSqEq, rootChannel, ← diagChannelMap_pow rootMat (by norm_num), rootMat_sq,
      choiRank_diagChannelMap _ rootMatSq_nonneg, ← card_sqSupp]
    exact congrArg Finset.card (Finset.filter_congr fun ⟨i, j⟩ _ => rootMatSq_ne_zero_iff i j)
  refine ⟨blockA_isIrreducibleFormIIBlock, hBformII, blockA_isPeriodic_two, hBper, hForm,
    hFchan, hSqEq, hFaith, hRankF, hRankSq,
    fun hle => by have := Channel.choiRank_le_of_hasKrausRankLE hle; omega,
    Kraus.isChannel_mapLM altRoot altRoot_isTP, transferMap_targetTensor_eq_altRoot_sq,
    choiRank_altRoot,
    isPRefinable_of_channel_root_hasKrausRankLE targetTensor (by norm_num)
      (Kraus.mapLM altRoot) transferMap_targetTensor_eq_altRoot_sq
      ⟨6, by norm_num, altRoot, fun _ => by simp⟩⟩

end MPSTensor
