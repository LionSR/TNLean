/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral

/-!
# Yang–Lee Fibonacci non-Haar multi-block coupled-pentagon counterexample

Constructs an explicit invertible solution `(yangLeeFSymbols, yangLeeLSymbols)` of
`MultiBlockCoupledPentagon` for the regular module (`M = Nf`, `r = s = 2`) of the Fibonacci fusion
ring (`fibonacciFusionTable`, `1 × τ = τ`, `τ × τ = 1 + τ`) realizing the non-unitary Yang–Lee
Galois conjugate (`ψ = (1 - √5) / 2`, `ψ⁻¹ = -φ`), and proves that it lies strictly outside the
Haar-cointegral and unitarizable loci:

1. `fibonacciFusionTable` and `isFusionRing_fibonacciFusionTable`: the rank-2 Fibonacci fusion
   ring with unit `0` and involution `id`.
2. `yangLeeGoldenRatio`, `yangLeeFSymbols`, `yangLeeLSymbols`, `yangLeeLSymbolsInv`: purely real,
   self-inverse coupled-pentagon data with `(1, 1, 1, 1)` block `!![-φ, 1; -φ, φ]`.
3. `isInvertibleMultiBlockLSymbol_yangLeeLSymbols`, `multiBlockCoupledPentagon_yangLeeLSymbols`,
   `yangLeeLSymbols_mem_coupledPentagonLocus`: verified exact membership in
   `MultiBlockCoupledPentagonLocus yangLeeFSymbols`.
4. `not_positiveWeighted_haarCointegral_yangLeeLSymbols`,
   `not_hasMultiBlockHaarCointegral_yangLeeLSymbols`,
   `not_isUnitarizableMultiBlockLSymbol_yangLeeLSymbols`, and
   `exists_not_hasMultiBlockHaarCointegral_of_isFusionRing`: a single matrix unit exhibits an
   explicit sign obstruction (`-φ · w(1, 1, 0) < 0 < w(1, 1, 1)`) refuting
   `HasMultiBlockHaarCointegral` (and every positive-weighted variant) as well as unitarizability.

Source: Etingof–Nikshych–Ostrik, *On fusion categories* (2005), §2; Garre-Rubio–Lootens–Molnár,
`arXiv:2203.12563v3`, §3 (lines 517–605).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

/-! ### Fibonacci fusion ring and Yang–Lee `F`/`L`-symbols -/

section YangLeeDefs

/-- Rank-2 Fibonacci fusion table on `Fin 2` (`0 = 1`, `1 = τ`, with `τ × τ = 1 + τ`). -/
def fibonacciFusionTable (a b c : Fin 2) : ℕ :=
  match a.val, b.val, c.val with
  | 0, b, c => if b = c then 1 else 0
  | 1, 0, c => if c = 1 then 1 else 0
  | _, _, _ => 1

/-- `fibonacciFusionTable` is a rank-2 fusion ring with unit `0` and self-dual involution `id`. -/
theorem isFusionRing_fibonacciFusionTable :
    MPOTensor.IsFusionRing fibonacciFusionTable 0 id where
  assoc := by decide
  isFusionUnit := fun b c ↦ by
    fin_cases b <;> fin_cases c <;> simp [fibonacciFusionTable]
  dual_dual _ := rfl
  apply_unit := by decide
  dual_anti := by decide

/-- The golden ratio `φ = (1 + √5) / 2 > 0`, satisfying `φ² = φ + 1` (`ψ⁻¹ = -φ` for the
Yang–Lee conjugate `ψ = (1 - √5) / 2`). -/
def yangLeeGoldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- `yangLeeGoldenRatio` is strictly positive (`φ = (1 + √5) / 2 > 0`). -/
theorem yangLeeGoldenRatio_pos : 0 < yangLeeGoldenRatio := by
  unfold yangLeeGoldenRatio
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The golden ratio satisfies `φ² = φ + 1` in `ℂ`. -/
theorem yangLeeGoldenRatio_sq :
    (yangLeeGoldenRatio : ℂ) ^ 2 = (yangLeeGoldenRatio : ℂ) + 1 := by
  have hreal : yangLeeGoldenRatio ^ 2 = yangLeeGoldenRatio + 1 := by
    unfold yangLeeGoldenRatio
    have hsq : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith
  exact_mod_cast hreal

private def ylCoeff (a b c d u v : Fin 2) : ℤ × ℤ :=
  if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 then
    match u.val, v.val with
    | 0, 0 => (0, -1)
    | 0, 1 => (1, 0)
    | 1, 0 => (0, -1)
    | _, _ => (0, 1)
  else (1, 0)

private def ylEval (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * (yangLeeGoldenRatio : ℂ)

private def ylAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)

private def ylMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

private theorem ylEval_add (p q : ℤ × ℤ) : ylEval (ylAdd p q) = ylEval p + ylEval q := by
  simp only [ylEval, ylAdd, Int.cast_add]; ring

private theorem ylEval_mul (p q : ℤ × ℤ) : ylEval (ylMul p q) = ylEval p * ylEval q := by
  simp only [ylEval, ylMul, Int.cast_add, Int.cast_mul]
  linear_combination (p.2 : ℂ) * (q.2 : ℂ) * yangLeeGoldenRatio_sq.symm

private theorem ylEval_ite (P : Prop) [Decidable P] (p : ℤ × ℤ) :
    (if P then ylEval p else 0) = ylEval (if P then p else (0, 0)) := by
  split_ifs <;> simp [ylEval]

/-- Every Fibonacci fusion multiplicity is at most `1`. -/
theorem fibonacciFusionTable_le_one (u v t : Fin 2) : fibonacciFusionTable u v t ≤ 1 := by
  revert u v t; decide

private theorem fib_sub {u v t : Fin 2} (p₁ p₂ : Fin (fibonacciFusionTable u v t)) : p₁ = p₂ :=
  Fin.ext (by have := fibonacciFusionTable_le_one u v t; omega)

/-- Non-unitary Yang–Lee Fibonacci fusion `F`-symbols (`F^{τ,τ,τ}_τ = !![-φ, 1; -φ, φ]`). -/
def yangLeeFSymbols : FusionFSymbols fibonacciFusionTable :=
  fun a b c e p q ↦ ylEval (ylCoeff a b c e p.1 q.1)

/-- Regular-module Yang–Lee Fibonacci multi-block `L`-symbols
(`L^{τ,τ}_{τ,τ} = !![-φ, 1; -φ, φ]`). -/
def yangLeeLSymbols : MultiBlockLSymbols fibonacciFusionTable fibonacciFusionTable :=
  fun a b x y p q ↦ ylEval (ylCoeff a b x y p.1 q.1)

/-- Explicit two-sided inverse of `yangLeeLSymbols` on the swapped index types. -/
def yangLeeLSymbolsInv : MultiBlockLSymbolInv fibonacciFusionTable fibonacciFusionTable :=
  fun a b x y q p ↦ ylEval (ylCoeff a b x y q.1 p.1)

/-- Explicit entry formula for `yangLeeLSymbols`. -/
theorem yangLeeLSymbols_apply (a b x y : Fin 2)
    (p : SequentialActionMultiplicity fibonacciFusionTable a b x y)
    (q : FusionActionMultiplicity fibonacciFusionTable fibonacciFusionTable a b x y) :
    yangLeeLSymbols a b x y p q =
      if a = 1 ∧ b = 1 ∧ x = 1 ∧ y = 1 then
        match p.1.val, q.1.val with
        | 0, 0 => -(yangLeeGoldenRatio : ℂ)
        | 0, 1 => 1
        | 1, 0 => -(yangLeeGoldenRatio : ℂ)
        | _, _ => (yangLeeGoldenRatio : ℂ)
      else 1 := by
  simp only [yangLeeLSymbols, ylCoeff, ylEval]
  split_ifs
  · rcases p.1 with ⟨_ | _ | _, _⟩ <;> rcases q.1 with ⟨_ | _ | _, _⟩ <;> simp
  · simp

/-- Explicit entry formula for `yangLeeLSymbolsInv`. -/
theorem yangLeeLSymbolsInv_apply (a b x y : Fin 2)
    (q : FusionActionMultiplicity fibonacciFusionTable fibonacciFusionTable a b x y)
    (p : SequentialActionMultiplicity fibonacciFusionTable a b x y) :
    yangLeeLSymbolsInv a b x y q p =
      if a = 1 ∧ b = 1 ∧ x = 1 ∧ y = 1 then
        match q.1.val, p.1.val with
        | 0, 0 => -(yangLeeGoldenRatio : ℂ)
        | 0, 1 => 1
        | 1, 0 => -(yangLeeGoldenRatio : ℂ)
        | _, _ => (yangLeeGoldenRatio : ℂ)
      else 1 := by
  simp only [yangLeeLSymbolsInv, ylCoeff, ylEval]
  split_ifs
  · rcases q.1 with ⟨_ | _ | _, _⟩ <;> rcases p.1 with ⟨_ | _ | _, _⟩ <;> simp
  · simp

end YangLeeDefs

/-! ### Invertibility and coupled pentagon verification -/

section YangLeePentagon

/-- Right-inverse identity `yangLeeLSymbols * yangLeeLSymbolsInv = 1`. -/
theorem yangLeeLSymbols_mul_inv (a b x y : Fin 2) :
    yangLeeLSymbols a b x y *ₘ yangLeeLSymbolsInv a b x y = 1 := by
  have hcheck : ∀ (a b x y u w : Fin 2),
      0 < fibonacciFusionTable a u y → 0 < fibonacciFusionTable b x u →
      0 < fibonacciFusionTable a w y → 0 < fibonacciFusionTable b x w →
      ylAdd
        (if 0 < fibonacciFusionTable 0 x y ∧ 0 < fibonacciFusionTable a b 0 then
          ylMul (ylCoeff a b x y u 0) (ylCoeff a b x y 0 w) else (0, 0))
        (if 0 < fibonacciFusionTable 1 x y ∧ 0 < fibonacciFusionTable a b 1 then
          ylMul (ylCoeff a b x y u 1) (ylCoeff a b x y 1 w) else (0, 0)) =
        if u = w then (1, 0) else (0, 0) := by decide
  ext ⟨u, i, j⟩ ⟨w, i', j'⟩
  have hEq := congrArg ylEval (hcheck a b x y u w
    (Nat.pos_of_ne_zero (Fin.pos i).ne') (Nat.pos_of_ne_zero (Fin.pos j).ne')
    (Nat.pos_of_ne_zero (Fin.pos i').ne') (Nat.pos_of_ne_zero (Fin.pos j').ne'))
  have hLHS : (yangLeeLSymbols a b x y *ₘ yangLeeLSymbolsInv a b x y) ⟨u, i, j⟩ ⟨w, i', j'⟩ =
      ∑ v : Fin 2,
        if 0 < fibonacciFusionTable v x y ∧ 0 < fibonacciFusionTable a b v then
          ylEval (ylMul (ylCoeff a b x y u v) (ylCoeff a b x y v w))
        else 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, yangLeeLSymbols,
      yangLeeLSymbolsInv]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 0 < fibonacciFusionTable v x y ∧ 0 < fibonacciFusionTable a b v
    · simp only [hv.1, hv.2, and_self, ↓reduceIte, ylEval_mul]
      rw [Finset.sum_eq_single ⟨0, hv.1⟩ (fun k _ hk ↦ (hk (fib_sub k _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hv.2⟩ (fun μ _ hμ ↦ (hμ (fib_sub μ _)).elim) (by simp)]
    · simp only [hv, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun μ _ ↦
        (hv ⟨Nat.pos_of_ne_zero (Fin.pos k).ne', Nat.pos_of_ne_zero (Fin.pos μ).ne'⟩).elim
  rw [hLHS, Fin.sum_univ_two, ylEval_ite, ylEval_ite, ← ylEval_add, hEq, Matrix.one_apply]
  by_cases huw : u = w
  · subst huw; rw [fib_sub i i', fib_sub j j']; simp [ylEval]
  · have hne : (⟨u, i, j⟩ : SequentialActionMultiplicity fibonacciFusionTable a b x y) ≠
        ⟨w, i', j'⟩ := fun h0 ↦ huw (Sigma.mk.inj_iff.mp h0).1
    simp [huw, hne, ylEval]

/-- Left-inverse identity `yangLeeLSymbolsInv * yangLeeLSymbols = 1`. -/
theorem yangLeeLSymbolsInv_mul (a b x y : Fin 2) :
    yangLeeLSymbolsInv a b x y *ₘ yangLeeLSymbols a b x y = 1 := by
  have hcheck : ∀ (a b x y c c' : Fin 2),
      0 < fibonacciFusionTable c x y → 0 < fibonacciFusionTable a b c →
      0 < fibonacciFusionTable c' x y → 0 < fibonacciFusionTable a b c' →
      ylAdd
        (if 0 < fibonacciFusionTable a 0 y ∧ 0 < fibonacciFusionTable b x 0 then
          ylMul (ylCoeff a b x y c 0) (ylCoeff a b x y 0 c') else (0, 0))
        (if 0 < fibonacciFusionTable a 1 y ∧ 0 < fibonacciFusionTable b x 1 then
          ylMul (ylCoeff a b x y c 1) (ylCoeff a b x y 1 c') else (0, 0)) =
        if c = c' then (1, 0) else (0, 0) := by decide
  ext ⟨c, k, μ⟩ ⟨c', k', μ'⟩
  have hEq := congrArg ylEval (hcheck a b x y c c'
    (Nat.pos_of_ne_zero (Fin.pos k).ne') (Nat.pos_of_ne_zero (Fin.pos μ).ne')
    (Nat.pos_of_ne_zero (Fin.pos k').ne') (Nat.pos_of_ne_zero (Fin.pos μ').ne'))
  have hRHS : (yangLeeLSymbolsInv a b x y *ₘ yangLeeLSymbols a b x y) ⟨c, k, μ⟩ ⟨c', k', μ'⟩ =
      ∑ z : Fin 2,
        if 0 < fibonacciFusionTable a z y ∧ 0 < fibonacciFusionTable b x z then
          ylEval (ylMul (ylCoeff a b x y c z) (ylCoeff a b x y z c'))
        else 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, yangLeeLSymbols,
      yangLeeLSymbolsInv]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : 0 < fibonacciFusionTable a z y ∧ 0 < fibonacciFusionTable b x z
    · simp only [hz.1, hz.2, and_self, ↓reduceIte, ylEval_mul]
      rw [Finset.sum_eq_single ⟨0, hz.1⟩ (fun i _ hi ↦ (hi (fib_sub i _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hz.2⟩ (fun j _ hj ↦ (hj (fib_sub j _)).elim) (by simp)]
    · simp only [hz, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        (hz ⟨Nat.pos_of_ne_zero (Fin.pos i).ne', Nat.pos_of_ne_zero (Fin.pos j).ne'⟩).elim
  rw [hRHS, Fin.sum_univ_two, ylEval_ite, ylEval_ite, ← ylEval_add, hEq, Matrix.one_apply]
  by_cases hcc : c = c'
  · subst hcc; rw [fib_sub k k', fib_sub μ μ']; simp [ylEval]
  · have hne : (⟨c, k, μ⟩ : FusionActionMultiplicity fibonacciFusionTable fibonacciFusionTable
        a b x y) ≠ ⟨c', k', μ'⟩ := fun h0 ↦ hcc (Sigma.mk.inj_iff.mp h0).1
    simp [hcc, hne, ylEval]

/-- `yangLeeLSymbols` is invertible (`IsInvertibleMultiBlockLSymbol`) with inverse
`yangLeeLSymbolsInv`. -/
theorem isInvertibleMultiBlockLSymbol_yangLeeLSymbols :
    IsInvertibleMultiBlockLSymbol yangLeeLSymbols := fun a b x y ↦
  ⟨yangLeeLSymbolsInv a b x y, yangLeeLSymbols_mul_inv a b x y, yangLeeLSymbolsInv_mul a b x y⟩

/-- `(yangLeeFSymbols, yangLeeLSymbols)` solves `MultiBlockCoupledPentagon` across all `2^9`
admissible index tuples. -/
theorem multiBlockCoupledPentagon_yangLeeLSymbols :
    MultiBlockCoupledPentagon yangLeeFSymbols yangLeeLSymbols := by
  have hcheck : ∀ (a b c e f x y z w : Fin 2),
      0 < fibonacciFusionTable a z y → 0 < fibonacciFusionTable b w z →
      0 < fibonacciFusionTable c x w → 0 < fibonacciFusionTable e x y →
      0 < fibonacciFusionTable b c f → 0 < fibonacciFusionTable a f e →
      ylAdd
        (if 0 < fibonacciFusionTable 0 w y ∧ 0 < fibonacciFusionTable a b 0 ∧
            0 < fibonacciFusionTable 0 c e then
          ylMul (ylMul (ylCoeff a b w y z 0) (ylCoeff 0 c x y w e)) (ylCoeff a b c e 0 f)
        else (0, 0))
        (if 0 < fibonacciFusionTable 1 w y ∧ 0 < fibonacciFusionTable a b 1 ∧
            0 < fibonacciFusionTable 1 c e then
          ylMul (ylMul (ylCoeff a b w y z 1) (ylCoeff 1 c x y w e)) (ylCoeff a b c e 1 f)
        else (0, 0)) =
      if 0 < fibonacciFusionTable f x z then
        ylMul (ylCoeff b c x z w f) (ylCoeff a f x y z e)
      else (0, 0) := by decide
  intro a b c e f x y z w i j k l' μ ν
  have hLHS : (∑ v : Fin 2, ∑ n : Fin (fibonacciFusionTable v w y),
        ∑ η : Fin (fibonacciFusionTable a b v), ∑ χ' : Fin (fibonacciFusionTable v c e),
        yangLeeLSymbols a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
          yangLeeLSymbols v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
          yangLeeFSymbols a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
      ∑ v : Fin 2,
        if 0 < fibonacciFusionTable v w y ∧ 0 < fibonacciFusionTable a b v ∧
            0 < fibonacciFusionTable v c e then
          ylEval (ylMul (ylMul (ylCoeff a b w y z v) (ylCoeff v c x y w e)) (ylCoeff a b c e v f))
        else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 0 < fibonacciFusionTable v w y ∧ 0 < fibonacciFusionTable a b v ∧
        0 < fibonacciFusionTable v c e
    · simp only [hv.1, hv.2.1, hv.2.2, and_self, ↓reduceIte, yangLeeLSymbols, yangLeeFSymbols,
        ylEval_mul]
      rw [Finset.sum_eq_single ⟨0, hv.1⟩ (fun n _ hn ↦ (hn (fib_sub n _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hv.2.1⟩ (fun η _ hη ↦ (hη (fib_sub η _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hv.2.2⟩ (fun χ' _ hχ ↦ (hχ (fib_sub χ' _)).elim) (by simp)]
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun η _ ↦ Finset.sum_eq_zero fun χ' _ ↦
        (hv ⟨Nat.pos_of_ne_zero (Fin.pos n).ne', Nat.pos_of_ne_zero (Fin.pos η).ne',
          Nat.pos_of_ne_zero (Fin.pos χ').ne'⟩).elim
  have hRHS : (∑ l : Fin (fibonacciFusionTable f x z),
        yangLeeLSymbols b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
          yangLeeLSymbols a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩) =
      if 0 < fibonacciFusionTable f x z then
        ylEval (ylMul (ylCoeff b c x z w f) (ylCoeff a f x y z e))
      else 0 := by
    by_cases hf : 0 < fibonacciFusionTable f x z
    · simp only [hf, ↓reduceIte, yangLeeLSymbols, ylEval_mul]
      rw [Finset.sum_eq_single ⟨0, hf⟩ (fun l _ hl ↦ (hl (fib_sub l _)).elim) (by simp)]
    · simp only [hf, ↓reduceIte]
      exact Finset.sum_eq_zero fun l _ ↦ (hf (Nat.pos_of_ne_zero (Fin.pos l).ne')).elim
  rw [hLHS, hRHS, Fin.sum_univ_two, ylEval_ite, ylEval_ite, ← ylEval_add, ylEval_ite]
  exact congrArg ylEval (hcheck a b c e f x y z w
    (Nat.pos_of_ne_zero (Fin.pos i).ne') (Nat.pos_of_ne_zero (Fin.pos j).ne')
    (Nat.pos_of_ne_zero (Fin.pos k).ne') (Nat.pos_of_ne_zero (Fin.pos l').ne')
    (Nat.pos_of_ne_zero (Fin.pos μ).ne') (Nat.pos_of_ne_zero (Fin.pos ν).ne'))

/-- `yangLeeLSymbols` lies in `MultiBlockCoupledPentagonLocus yangLeeFSymbols`. -/
theorem yangLeeLSymbols_mem_coupledPentagonLocus :
    yangLeeLSymbols ∈ MultiBlockCoupledPentagonLocus yangLeeFSymbols :=
  ⟨isInvertibleMultiBlockLSymbol_yangLeeLSymbols, multiBlockCoupledPentagon_yangLeeLSymbols⟩

end YangLeePentagon

/-! ### Explicit sign obstruction refuting `HasMultiBlockHaarCointegral` and unitarizability -/

section SignObstruction

private def ylProbeX : MultiBlockExtAlg fibonacciFusionTable :=
  fun f x p q ↦ if f = 1 ∧ x = 1 ∧ p.1 = 1 ∧ q.1 = 1 then 1 else 0

private theorem fib000_pos : 0 < fibonacciFusionTable 0 0 0 := by decide
private theorem fib101_pos : 0 < fibonacciFusionTable 1 0 1 := by decide
private theorem fib110_pos : 0 < fibonacciFusionTable 1 1 0 := by decide
private theorem fib111_pos : 0 < fibonacciFusionTable 1 1 1 := by decide

private theorem yl_coprod_probe_eval (w : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    (∑ c : Fin 2, ∑ x : Fin 2, (w c x 0 : ℂ) *
      ∑ k : Fin (fibonacciFusionTable c x 0),
        multiBlockExtCoprod yangLeeLSymbols yangLeeLSymbolsInv ylProbeX 1 c x
          ⟨1, ⟨0, ⟨0, fib101_pos⟩, k⟩⟩ ⟨1, ⟨0, ⟨0, fib101_pos⟩, k⟩⟩) =
      (w 1 1 0 : ℂ) * (-(yangLeeGoldenRatio : ℂ)) := by
  have hterm : ∀ (c x : Fin 2),
      (∑ k : Fin (fibonacciFusionTable c x 0),
        multiBlockExtCoprod yangLeeLSymbols yangLeeLSymbolsInv ylProbeX 1 c x
          ⟨1, ⟨0, ⟨0, fib101_pos⟩, k⟩⟩ ⟨1, ⟨0, ⟨0, fib101_pos⟩, k⟩⟩) =
      if c = 1 ∧ x = 1 then -(yangLeeGoldenRatio : ℂ) else 0 := fun c x ↦ by
    fin_cases c <;> fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, false_and, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, fib000_pos⟩ (fun k _ hk ↦ (hk (fib_sub k _)).elim) (by simp)]
      simp [multiBlockExtCoprod, Matrix.mul_apply, multiBlockExtFusDiag, ylProbeX,
        fibonacciFusionTable]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ (by have := k.isLt; simp [fibonacciFusionTable] at this)
    · simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ (by have := k.isLt; simp [fibonacciFusionTable] at this)
    · simp only [Fin.mk_one, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, fib110_pos⟩ (fun k _ hk ↦ (hk (fib_sub k _)).elim) (by simp)]
      simp only [multiBlockExtCoprod, Matrix.mul_apply, Fintype.sum_sigma, multiBlockExtL,
        multiBlockExtFusDiag, multiBlockExtK, ylProbeX]
      rw [Finset.sum_eq_single (1 : Fin 2) (fun y _ hy ↦ by simp [hy]) (by simp)]
      rw [Finset.sum_eq_single (1 : Fin 2) (fun e _ he ↦ by simp [he]) (by simp)]
      rw [Finset.sum_eq_single (⟨⟨0, fib111_pos⟩, ⟨0, fib111_pos⟩⟩ :
            Fin (fibonacciFusionTable 1 1 1) × Fin (fibonacciFusionTable 1 1 1))
          (fun p _ hp ↦ (hp (Prod.ext (fib_sub p.1 _) (fib_sub p.2 _))).elim) (by simp)]
      simp only [↓reduceDIte]
      rw [Finset.sum_eq_single (1 : Fin 2) (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
      rw [Finset.sum_eq_single (1 : Fin 2) (fun e _ he ↦ by simp [he]) (by simp)]
      rw [Finset.sum_eq_single (⟨⟨0, fib111_pos⟩, ⟨0, fib111_pos⟩⟩ :
            Fin (fibonacciFusionTable 1 1 1) × Fin (fibonacciFusionTable 1 1 1))
          (fun p _ hp ↦ (hp (Prod.ext (fib_sub p.1 _) (fib_sub p.2 _))).elim) (by simp)]
      simp [yangLeeLSymbols, yangLeeLSymbolsInv, ylCoeff, ylEval]
  simp_rw [hterm]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp

private theorem yl_trace_probe_eval (w : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    (∑ f : Fin 2, ∑ x : Fin 2, (w f x 1 : ℂ) *
      ∑ l : Fin (fibonacciFusionTable f x 1), ylProbeX f x ⟨1, l⟩ ⟨1, l⟩) = (w 1 1 1 : ℂ) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ylProbeX, Fin.zero_ne_one, false_and, and_false, ↓reduceIte, Finset.sum_const_zero,
    mul_zero, zero_add, and_self]
  rw [Finset.sum_eq_single ⟨0, fib111_pos⟩ (fun l _ hl ↦ (hl (fib_sub l _)).elim) (by simp),
    mul_one]

/-- **Sign obstruction for every strictly positive weight table:** `yangLeeLSymbols` cannot satisfy
the right partial-trace Haar-cointegral identity for any strictly positive real weight function
`w : Fin 2 → Fin 2 → Fin 2 → ℝ`. -/
theorem not_positiveWeighted_haarCointegral_yangLeeLSymbols (w : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hw : ∀ c x t, 0 < w c x t) :
    ¬ (∀ X : MultiBlockExtAlg fibonacciFusionTable,
        (fun b t p q ↦ ∑ c, ∑ x, (w c x t : ℂ) *
          ∑ k : Fin (fibonacciFusionTable c x t),
            multiBlockExtCoprod yangLeeLSymbols yangLeeLSymbolsInv X b c x
              ⟨p.1, ⟨t, p.2, k⟩⟩ ⟨q.1, ⟨t, q.2, k⟩⟩) =
        multiBlockDiagScalar (fun z ↦ ∑ f, ∑ x, (w f x z : ℂ) *
          ∑ l : Fin (fibonacciFusionTable f x z), X f x ⟨z, l⟩ ⟨z, l⟩)) := by
  intro hEq
  have h0 := congrFun (congrFun (congrFun (congrFun (hEq ylProbeX) 1) 0)
    ⟨1, ⟨0, fib101_pos⟩⟩) ⟨1, ⟨0, fib101_pos⟩⟩
  dsimp only at h0
  rw [yl_coprod_probe_eval w] at h0
  simp only [multiBlockDiagScalar, ↓reduceDIte, ↓reduceIte, yl_trace_probe_eval w] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im] at hre
  have hneg : w 1 1 0 * -yangLeeGoldenRatio < 0 :=
    mul_neg_of_pos_of_neg (hw 1 1 0) (neg_lt_zero.mpr yangLeeGoldenRatio_pos)
  have hpos : 0 < w 1 1 1 := hw 1 1 1
  linarith

/-- `yangLeeLSymbols` does not satisfy `HasMultiBlockHaarCointegral`. -/
theorem not_hasMultiBlockHaarCointegral_yangLeeLSymbols :
    ¬ HasMultiBlockHaarCointegral yangLeeLSymbols := fun hH ↦ by
  have hMe : ∀ x y : Fin 2, fibonacciFusionTable 0 x y = if x = y then 1 else 0 := by decide
  have hw : ∀ c x t, 0 < multiBlockWeight fibonacciFusionTable fibonacciFusionTable c x t :=
    fun c x t ↦ multiBlockWeight_pos isFusionRing_fibonacciFusionTable hMe c x t
  refine not_positiveWeighted_haarCointegral_yangLeeLSymbols
    (multiBlockWeight fibonacciFusionTable fibonacciFusionTable) hw fun X ↦ ?_
  exact hH.partialTraceRight_coprod yangLeeLSymbols_mul_inv X

/-- `yangLeeLSymbols` is not unitarizable (`¬ IsUnitarizableMultiBlockLSymbol`). -/
theorem not_isUnitarizableMultiBlockLSymbol_yangLeeLSymbols :
    ¬ IsUnitarizableMultiBlockLSymbol yangLeeLSymbols := fun hU ↦
  not_hasMultiBlockHaarCointegral_yangLeeLSymbols
    (hasMultiBlockHaarCointegral_of_isUnitarizable isFusionRing_fibonacciFusionTable
      (by decide) multiBlockCoupledPentagon_yangLeeLSymbols hU)

/-- **Strictness of the Haar-cointegral boundary for fusion rings:** there exists a rank-2 fusion
ring (`fibonacciFusionTable`) and an invertible coupled-pentagon solution in
`MultiBlockCoupledPentagonLocus` that carries neither `HasMultiBlockHaarCointegral` nor
unitarizability. -/
theorem exists_not_hasMultiBlockHaarCointegral_of_isFusionRing :
    ∃ (r s : ℕ) (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
      (e : Fin r) (dual : Fin r → Fin r)
      (F : FusionFSymbols Nf) (L : MultiBlockLSymbols Nf M),
      MPOTensor.IsFusionRing Nf e dual ∧
      L ∈ MultiBlockCoupledPentagonLocus F ∧
      ¬ HasMultiBlockHaarCointegral L ∧
      ¬ IsUnitarizableMultiBlockLSymbol L :=
  ⟨2, 2, fibonacciFusionTable, fibonacciFusionTable, 0, id, yangLeeFSymbols, yangLeeLSymbols,
    isFusionRing_fibonacciFusionTable, yangLeeLSymbols_mem_coupledPentagonLocus,
    not_hasMultiBlockHaarCointegral_yangLeeLSymbols,
    not_isUnitarizableMultiBlockLSymbol_yangLeeLSymbols⟩

end SignObstruction

end MPSTensor.MPOSymmetry
