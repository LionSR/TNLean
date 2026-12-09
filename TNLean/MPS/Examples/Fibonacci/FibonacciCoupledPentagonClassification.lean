/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.Fibonacci.FibonacciFSymbol
import TNLean.MPS.Examples.Fibonacci.FibonacciNIMRepDecomposition
import TNLean.MPS.Examples.Fibonacci.MultiplicityFreeCoupledPentagon
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockOffHaarYangLeeRigidity

/-!
# Coupled-pentagon `L`-symbol classification for Fibonacci and Yang–Lee

Constructs the unitary Fibonacci coupled-pentagon solution `(unitaryFibonacciFSymbols,
unitaryFibonacciLSymbols)` matching `FibonacciCompression.fibFSymbolGolden`, proves unique
`GL`-orbit classification on the two-block regular Fibonacci module for BOTH unitary Fibonacci and
non-unitary Yang–Lee (`yangLeeFSymbols`), and combines this with
`FibonacciCompression.exists_equiv_of_isIndecomposable_fibNim` to prove complete indecomposable
module-category classification — closing the remaining associativity-data gap in
`docs/paper-gaps/glm23_fibonacci_module_rank_scope.tex`.

## Main definitions

* `MPSTensor.MPOSymmetry.unitaryFibonacciFSymbols`: unitary Fibonacci fusion `F`-symbols
  (`F^{τ,τ,τ}_τ = !![φ⁻¹, φ⁻¹/²; φ⁻¹/², -φ⁻¹]`) lifted from `FibonacciCompression.fibFTauGolden`.
* `MPSTensor.MPOSymmetry.unitaryFibonacciLSymbols`: canonical regular-module unitary Fibonacci
  multi-block `L`-symbols.

## Main results

* `MPSTensor.MPOSymmetry.unitaryFibonacciFSymbols_eq_fibFSymbolGolden`: entrywise match with
  `FibonacciCompression.fibFSymbolGolden`.
* `MPSTensor.MPOSymmetry.isUnitaryMultiBlockLSymbol_unitaryFibonacciLSymbols` and
  `MPSTensor.MPOSymmetry.unitaryFibonacciLSymbols_mem_coupledPentagonLocus`: unitarity and
  coupled-pentagon membership.
* `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_unitaryFibonacci` and
  `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_yangLee`: unique `GL`-orbit on the
  regular Fibonacci module for both unitary Fibonacci and non-unitary Yang–Lee.
* `MPSTensor.MPOSymmetry.locallyRigidMultiBlockLSymbols_unitaryFibonacci`: local Ocneanu rigidity.
* `MPSTensor.MPOSymmetry.exists_permGaugeEquiv_fibonacci_of_isIndecomposable` and
  `MPSTensor.MPOSymmetry.exists_permGaugeEquiv_yangLee_of_isIndecomposable`: complete
  indecomposable module-category classification for Fibonacci and Yang–Lee.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (`sec:examples`, lines 1991–1993);
Bultinck et al., `arXiv:1511.08090`, Appendix D.1.1.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor MPTensor FibonacciCompression GoldenInt
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section FibonacciClassification

private theorem fibonacciFusionTable_eq_fibNim : fibonacciFusionTable = fibNim := by
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private theorem fib_sub_idx {u v t : Fin 2} (p₁ p₂ : Fin (fibonacciFusionTable u v t)) : p₁ = p₂ :=
  Fin.ext (by have := fibonacciFusionTable_le_one u v t; omega)

private def fibUnitGolden (a b c e u v : Fin 2) : GoldenInt :=
  if a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1 then
    match u.val, v.val with
    | 0, 0 => ⟨0, 0, 1, 0⟩
    | 0, 1 => ⟨0, 1, 0, 0⟩
    | 1, 0 => ⟨0, 1, 0, 0⟩
    | _, _ => ⟨0, 0, -1, 0⟩
  else ⟨1, 0, 0, 0⟩

private theorem fibUnitGolden_eq_fibFTauGolden (u v : Fin 2) :
    fibUnitGolden 1 1 1 1 u v = fibFTauGolden u v := by
  fin_cases u <;> fin_cases v <;> decide

/-- Unitary Fibonacci fusion `F`-symbols (`F^{τ,τ,τ}_τ = !![φ⁻¹, φ⁻¹/²; φ⁻¹/², -φ⁻¹]`), lifted
from `FibonacciCompression.fibFTauGolden`.
Source: Bultinck et al., `arXiv:1511.08090`, Appendix D.1.1; GLM23, `arXiv:2203.12563v3`, §6.1. -/
def unitaryFibonacciFSymbols : FusionFSymbols fibonacciFusionTable :=
  fun a b c e p q ↦ goldenToComplex (fibUnitGolden a b c e p.1 q.1)

/-- Canonical unitary Fibonacci regular-module multi-block `L`-symbols (`L = F`).
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (lines 1991–1993). -/
def unitaryFibonacciLSymbols : MultiBlockLSymbols fibonacciFusionTable fibonacciFusionTable :=
  fun a b x y p q ↦ goldenToComplex (fibUnitGolden a b x y p.1 q.1)

private def unitaryFibonacciLSymbolsInv :
    MultiBlockLSymbolInv fibonacciFusionTable fibonacciFusionTable :=
  fun a b x y q p ↦ goldenToComplex (fibUnitGolden a b x y q.1 p.1)

/-- `unitaryFibonacciFSymbols` agrees with `FibonacciCompression.fibFSymbolGolden` on every
admissible tuple. -/
theorem unitaryFibonacciFSymbols_eq_fibFSymbolGolden (a b c e : Fin 2)
    (p : FusionLeftMultiplicity fibonacciFusionTable a b c e)
    (q : FusionRightMultiplicity fibonacciFusionTable a b c e) :
    unitaryFibonacciFSymbols a b c e p q =
      goldenToComplex (fibFSymbolGolden a b c e p.1 q.1) := by
  have hN : ∀ u v w : Fin 2, fibonacciFusionTable u v w = fibNim u v w := fun u v w ↦
    congrFun (congrFun (congrFun fibonacciFusionTable_eq_fibNim u) v) w
  have h1 : fibNim a b p.1 ≠ 0 := by rw [← hN]; exact (Fin.pos p.2.1).ne'
  have h2 : fibNim c e p.1 ≠ 0 := by
    have hsym : ∀ u v w : Fin 2, fibonacciFusionTable u v w = fibonacciFusionTable v w u := by
      decide
    rw [← hN, ← hsym]; exact (Fin.pos p.2.2).ne'
  have h3 : fibNim a e q.1 ≠ 0 := by
    have hsym : ∀ u v w : Fin 2, fibonacciFusionTable u v w = fibonacciFusionTable u w v := by
      decide
    rw [← hN, hsym]; exact (Fin.pos q.2.2).ne'
  have h4 : fibNim b c q.1 ≠ 0 := by rw [← hN]; exact (Fin.pos q.2.1).ne'
  unfold unitaryFibonacciFSymbols
  apply congrArg goldenToComplex
  unfold fibFSymbolGolden
  split_ifs with hcond h11
  · simp only [Prod.mk.injEq] at h11
    rcases h11 with ⟨rfl, rfl, rfl, rfl⟩
    exact fibUnitGolden_eq_fibFTauGolden p.1 q.1
  · simp only [Prod.mk.injEq] at h11
    simp [fibUnitGolden, h11]; rfl
  · exact (hcond ⟨h1, h2, h3, h4⟩).elim

private theorem fibUnitGolden_mul_inv :
    ∀ (a b x y u w : Fin 2),
      0 < fibonacciFusionTable a u y → 0 < fibonacciFusionTable b x u →
      0 < fibonacciFusionTable a w y → 0 < fibonacciFusionTable b x w →
      (if 0 < fibonacciFusionTable 0 x y ∧ 0 < fibonacciFusionTable a b 0 then
          fibUnitGolden a b x y u 0 * fibUnitGolden a b x y 0 w else 0) +
        (if 0 < fibonacciFusionTable 1 x y ∧ 0 < fibonacciFusionTable a b 1 then
          fibUnitGolden a b x y u 1 * fibUnitGolden a b x y 1 w else 0) =
        if u = w then 1 else 0 := by decide

private theorem fibUnitGolden_inv_mul :
    ∀ (a b x y c c' : Fin 2),
      0 < fibonacciFusionTable c x y → 0 < fibonacciFusionTable a b c →
      0 < fibonacciFusionTable c' x y → 0 < fibonacciFusionTable a b c' →
      (if 0 < fibonacciFusionTable a 0 y ∧ 0 < fibonacciFusionTable b x 0 then
          fibUnitGolden a b x y c 0 * fibUnitGolden a b x y 0 c' else 0) +
        (if 0 < fibonacciFusionTable a 1 y ∧ 0 < fibonacciFusionTable b x 1 then
          fibUnitGolden a b x y c 1 * fibUnitGolden a b x y 1 c' else 0) =
        if c = c' then 1 else 0 := by decide

private def fibB (a b c : Fin 2) : Bool := 0 < fibonacciFusionTable a b c

private def fibUnitPentAllOk : Bool :=
  (List.finRange 2).all fun a ↦ (List.finRange 2).all fun b ↦ (List.finRange 2).all fun c ↦
  (List.finRange 2).all fun e ↦ (List.finRange 2).all fun f ↦
    !(fibB b c f && fibB a f e) ||
    (List.finRange 2).all fun x ↦ (List.finRange 2).all fun y ↦
    (List.finRange 2).all fun z ↦ (List.finRange 2).all fun w ↦
      !(fibB a z y && fibB b w z && fibB c x w && fibB e x y) ||
      decide (
        ((if fibB 0 w y && fibB a b 0 && fibB 0 c e then
            fibUnitGolden a b w y z 0 * fibUnitGolden 0 c x y w e * fibUnitGolden a b c e 0 f
          else 0) +
         (if fibB 1 w y && fibB a b 1 && fibB 1 c e then
            fibUnitGolden a b w y z 1 * fibUnitGolden 1 c x y w e * fibUnitGolden a b c e 1 f
          else 0)) =
        if fibB f x z then fibUnitGolden b c x z w f * fibUnitGolden a f x y z e else 0)

private theorem fibUnitGolden_pentagon (a b c e f x y z w : Fin 2)
    (hi : 0 < fibonacciFusionTable a z y) (hj : 0 < fibonacciFusionTable b w z)
    (hk : 0 < fibonacciFusionTable c x w) (hl' : 0 < fibonacciFusionTable e x y)
    (hμ : 0 < fibonacciFusionTable b c f) (hν : 0 < fibonacciFusionTable a f e) :
    (if 0 < fibonacciFusionTable 0 w y ∧ 0 < fibonacciFusionTable a b 0 ∧
          0 < fibonacciFusionTable 0 c e then
        fibUnitGolden a b w y z 0 * fibUnitGolden 0 c x y w e * fibUnitGolden a b c e 0 f
      else 0) +
    (if 0 < fibonacciFusionTable 1 w y ∧ 0 < fibonacciFusionTable a b 1 ∧
          0 < fibonacciFusionTable 1 c e then
        fibUnitGolden a b w y z 1 * fibUnitGolden 1 c x y w e * fibUnitGolden a b c e 1 f
      else 0) =
    if 0 < fibonacciFusionTable f x z then
      fibUnitGolden b c x z w f * fibUnitGolden a f x y z e
    else 0 := by
  have hall : fibUnitPentAllOk = true := by decide
  simp only [fibUnitPentAllOk, fibB, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hall
  have h1 := ((hall a b c e f).resolve_left (by simp [hμ, hν]) x y z w).resolve_left
    (by simp [hi, hj, hk, hl'])
  simpa only [and_assoc] using h1

private theorem unitaryFibonacciLSymbols_mul_inv (a b x y : Fin 2) :
    unitaryFibonacciLSymbols a b x y *ₘ unitaryFibonacciLSymbolsInv a b x y = 1 := by
  ext ⟨u, i, j⟩ ⟨w, i', j'⟩
  have hEq := congrArg goldenToComplex (fibUnitGolden_mul_inv a b x y u w
    (Nat.pos_of_ne_zero (Fin.pos i).ne') (Nat.pos_of_ne_zero (Fin.pos j).ne')
    (Nat.pos_of_ne_zero (Fin.pos i').ne') (Nat.pos_of_ne_zero (Fin.pos j').ne'))
  have hLHS : (unitaryFibonacciLSymbols a b x y *ₘ unitaryFibonacciLSymbolsInv a b x y)
        ⟨u, i, j⟩ ⟨w, i', j'⟩ =
      ∑ v : Fin 2,
        if 0 < fibonacciFusionTable v x y ∧ 0 < fibonacciFusionTable a b v then
          goldenToComplex (fibUnitGolden a b x y u v * fibUnitGolden a b x y v w)
        else 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
      unitaryFibonacciLSymbols, unitaryFibonacciLSymbolsInv]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 0 < fibonacciFusionTable v x y ∧ 0 < fibonacciFusionTable a b v
    · simp only [hv.1, hv.2, and_self, ↓reduceIte, map_mul]
      rw [Finset.sum_eq_single ⟨0, hv.1⟩ (fun k _ hk ↦ (hk (fib_sub_idx k _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hv.2⟩ (fun μ _ hμ ↦ (hμ (fib_sub_idx μ _)).elim) (by simp)]
    · simp only [hv, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun μ _ ↦
        (hv ⟨Nat.pos_of_ne_zero (Fin.pos k).ne', Nat.pos_of_ne_zero (Fin.pos μ).ne'⟩).elim
  rw [hLHS, Fin.sum_univ_two]
  simp only [map_add, apply_ite goldenToComplex, map_zero, map_one] at hEq
  rw [hEq]
  change (if u = w then (1 : ℂ) else 0) =
    (1 : Matrix (SequentialActionMultiplicity fibonacciFusionTable a b x y)
      (SequentialActionMultiplicity fibonacciFusionTable a b x y) ℂ) ⟨u, i, j⟩ ⟨w, i', j'⟩
  rw [Matrix.one_apply]
  by_cases huw : u = w
  · subst huw; rw [fib_sub_idx i i', fib_sub_idx j j']; simp
  · have hne : (⟨u, i, j⟩ : SequentialActionMultiplicity fibonacciFusionTable a b x y) ≠
        ⟨w, i', j'⟩ := fun h0 ↦ huw (Sigma.mk.inj_iff.mp h0).1
    simp [huw, hne]

private theorem unitaryFibonacciLSymbolsInv_mul (a b x y : Fin 2) :
    unitaryFibonacciLSymbolsInv a b x y *ₘ unitaryFibonacciLSymbols a b x y = 1 := by
  ext ⟨c, k, μ⟩ ⟨c', k', μ'⟩
  have hEq := congrArg goldenToComplex (fibUnitGolden_inv_mul a b x y c c'
    (Nat.pos_of_ne_zero (Fin.pos k).ne') (Nat.pos_of_ne_zero (Fin.pos μ).ne')
    (Nat.pos_of_ne_zero (Fin.pos k').ne') (Nat.pos_of_ne_zero (Fin.pos μ').ne'))
  have hLHS : (unitaryFibonacciLSymbolsInv a b x y *ₘ unitaryFibonacciLSymbols a b x y)
        ⟨c, k, μ⟩ ⟨c', k', μ'⟩ =
      ∑ z : Fin 2,
        if 0 < fibonacciFusionTable a z y ∧ 0 < fibonacciFusionTable b x z then
          goldenToComplex (fibUnitGolden a b x y c z * fibUnitGolden a b x y z c')
        else 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
      unitaryFibonacciLSymbols, unitaryFibonacciLSymbolsInv]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : 0 < fibonacciFusionTable a z y ∧ 0 < fibonacciFusionTable b x z
    · simp only [hz.1, hz.2, and_self, ↓reduceIte, map_mul]
      rw [Finset.sum_eq_single ⟨0, hz.1⟩ (fun i _ hi ↦ (hi (fib_sub_idx i _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hz.2⟩ (fun j _ hj ↦ (hj (fib_sub_idx j _)).elim) (by simp)]
    · simp only [hz, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        (hz ⟨Nat.pos_of_ne_zero (Fin.pos i).ne', Nat.pos_of_ne_zero (Fin.pos j).ne'⟩).elim
  rw [hLHS, Fin.sum_univ_two]
  simp only [map_add, apply_ite goldenToComplex, map_zero, map_one] at hEq
  rw [hEq]
  change (if c = c' then (1 : ℂ) else 0) =
    (1 : Matrix (FusionActionMultiplicity fibonacciFusionTable fibonacciFusionTable a b x y)
      (FusionActionMultiplicity fibonacciFusionTable fibonacciFusionTable a b x y) ℂ)
      ⟨c, k, μ⟩ ⟨c', k', μ'⟩
  rw [Matrix.one_apply]
  by_cases hcc : c = c'
  · subst hcc; rw [fib_sub_idx k k', fib_sub_idx μ μ']; simp
  · have hne : (⟨c, k, μ⟩ : FusionActionMultiplicity fibonacciFusionTable fibonacciFusionTable
        a b x y) ≠ ⟨c', k', μ'⟩ := fun h0 ↦ hcc (Sigma.mk.inj_iff.mp h0).1
    simp [hcc, hne]

/-- `unitaryFibonacciLSymbols` is unitary (`IsUnitaryMultiBlockLSymbol`): every block is a real
symmetric involution. -/
theorem isUnitaryMultiBlockLSymbol_unitaryFibonacciLSymbols :
    IsUnitaryMultiBlockLSymbol unitaryFibonacciLSymbols := by
  have hreal : ∀ a b x y u v,
      star (goldenToComplex (fibUnitGolden a b x y u v)) =
        goldenToComplex (fibUnitGolden a b x y u v) := fun a b x y u v ↦ by
    by_cases h : a = 1 ∧ b = 1 ∧ x = 1 ∧ y = 1
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rw [fibUnitGolden_eq_fibFTauGolden]
      fin_cases u <;> fin_cases v <;> simp [fibFTauGolden, goldenSigmaComplex]
    · have h1 : fibUnitGolden a b x y u v = 1 := by simp [fibUnitGolden, h]; rfl
      rw [h1, map_one, star_one]
  have hsym : ∀ a b x y u v, fibUnitGolden a b x y u v = fibUnitGolden a b x y v u := by decide
  have hconj : ∀ a b x y,
      (unitaryFibonacciLSymbols a b x y)ᴴ = unitaryFibonacciLSymbolsInv a b x y := fun a b x y ↦ by
    ext q p
    simp only [Matrix.conjTranspose_apply, unitaryFibonacciLSymbols, unitaryFibonacciLSymbolsInv,
      hreal, hsym a b x y p.1 q.1]
  exact fun a b x y ↦ by
    rw [hconj a b x y]
    exact ⟨unitaryFibonacciLSymbolsInv_mul a b x y, unitaryFibonacciLSymbols_mul_inv a b x y⟩

/-- `unitaryFibonacciLSymbols` belongs to `MultiBlockCoupledPentagonLocus unitaryFibonacciFSymbols`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (lines 1991–1993). -/
theorem unitaryFibonacciLSymbols_mem_coupledPentagonLocus :
    unitaryFibonacciLSymbols ∈ MultiBlockCoupledPentagonLocus unitaryFibonacciFSymbols := by
  refine ⟨fun a b x y ↦ ⟨unitaryFibonacciLSymbolsInv a b x y,
    unitaryFibonacciLSymbols_mul_inv a b x y, unitaryFibonacciLSymbolsInv_mul a b x y⟩, ?_⟩
  intro a b c e f x y z w i j k l' μ ν
  have hLHS : (∑ v : Fin 2, ∑ n : Fin (fibonacciFusionTable v w y),
        ∑ η : Fin (fibonacciFusionTable a b v), ∑ χ' : Fin (fibonacciFusionTable v c e),
        unitaryFibonacciLSymbols a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
          unitaryFibonacciLSymbols v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
          unitaryFibonacciFSymbols a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
      ∑ v : Fin 2,
        if 0 < fibonacciFusionTable v w y ∧ 0 < fibonacciFusionTable a b v ∧
            0 < fibonacciFusionTable v c e then
          goldenToComplex (fibUnitGolden a b w y z v * fibUnitGolden v c x y w e *
            fibUnitGolden a b c e v f)
        else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 0 < fibonacciFusionTable v w y ∧ 0 < fibonacciFusionTable a b v ∧
        0 < fibonacciFusionTable v c e
    · simp only [hv.1, hv.2.1, hv.2.2, and_self, ↓reduceIte, unitaryFibonacciLSymbols,
        unitaryFibonacciFSymbols, map_mul]
      rw [Finset.sum_eq_single ⟨0, hv.1⟩ (fun n _ hn ↦ (hn (fib_sub_idx n _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hv.2.1⟩ (fun η _ hη ↦ (hη (fib_sub_idx η _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hv.2.2⟩ (fun χ' _ hχ ↦ (hχ (fib_sub_idx χ' _)).elim) (by simp)]
    · simp only [hv, ↓reduceIte]
      exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun η _ ↦
        Finset.sum_eq_zero fun χ' _ ↦ (hv ⟨Nat.pos_of_ne_zero (Fin.pos n).ne',
          Nat.pos_of_ne_zero (Fin.pos η).ne', Nat.pos_of_ne_zero (Fin.pos χ').ne'⟩).elim
  have hRHS : (∑ l : Fin (fibonacciFusionTable f x z),
        unitaryFibonacciLSymbols b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
          unitaryFibonacciLSymbols a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩) =
      if 0 < fibonacciFusionTable f x z then
        goldenToComplex (fibUnitGolden b c x z w f * fibUnitGolden a f x y z e)
      else 0 := by
    by_cases hf : 0 < fibonacciFusionTable f x z
    · simp only [hf, ↓reduceIte, unitaryFibonacciLSymbols, map_mul]
      rw [Finset.sum_eq_single ⟨0, hf⟩ (fun l _ hl ↦ (hl (fib_sub_idx l _)).elim) (by simp)]
    · simp only [hf, ↓reduceIte]
      exact Finset.sum_eq_zero fun l _ ↦ (hf (Nat.pos_of_ne_zero (Fin.pos l).ne')).elim
  rw [hLHS, hRHS, Fin.sum_univ_two]
  have hEq := congrArg goldenToComplex (fibUnitGolden_pentagon a b c e f x y z w
    (Nat.pos_of_ne_zero (Fin.pos i).ne') (Nat.pos_of_ne_zero (Fin.pos j).ne')
    (Nat.pos_of_ne_zero (Fin.pos k).ne') (Nat.pos_of_ne_zero (Fin.pos l').ne')
    (Nat.pos_of_ne_zero (Fin.pos μ).ne') (Nat.pos_of_ne_zero (Fin.pos ν).ne'))
  simp only [map_add, apply_ite goldenToComplex, map_zero] at hEq
  exact hEq

/-- **Unique `GL`-orbit for unitary Fibonacci:** every coupled-pentagon `L`-symbol on the regular
Fibonacci module for `unitaryFibonacciFSymbols` is `GL`-gauge equivalent to
`unitaryFibonacciLSymbols`. Source: GLM23, `arXiv:2203.12563v3`, lines 1991–1993. -/
theorem exists_multiBlockLSymbolGaugeEquiv_unitaryFibonacci
    {L : MultiBlockLSymbols fibonacciFusionTable fibonacciFusionTable}
    (hL : L ∈ MultiBlockCoupledPentagonLocus unitaryFibonacciFSymbols) :
    MultiBlockLSymbolGaugeEquiv L unitaryFibonacciLSymbols :=
  exists_multiBlockLSymbolGaugeEquiv_regular_of_le_one isFusionRing_fibonacciFusionTable
    fibonacciFusionTable_le_one
    (fun c p q ↦ by
      change goldenToComplex (1 : GoldenInt) = 1
      exact map_one goldenToComplex)
    (fun a p q ↦ by
      have h1 : fibUnitGolden a 0 0 a p.1 q.1 = 1 := by simp [fibUnitGolden]; rfl
      simp [unitaryFibonacciFSymbols, h1])
    hL unitaryFibonacciLSymbols_mem_coupledPentagonLocus

/-- **Unique `GL`-orbit for non-unitary Yang–Lee Fibonacci:** every coupled-pentagon `L`-symbol on
the regular Fibonacci module for `yangLeeFSymbols` is `GL`-gauge equivalent to `yangLeeLSymbols`.
Source: GLM23, `arXiv:2203.12563v3`, lines 1991–1993; ENO 2005. -/
theorem exists_multiBlockLSymbolGaugeEquiv_yangLee
    {L : MultiBlockLSymbols fibonacciFusionTable fibonacciFusionTable}
    (hL : L ∈ MultiBlockCoupledPentagonLocus yangLeeFSymbols) :
    MultiBlockLSymbolGaugeEquiv L yangLeeLSymbols :=
  exists_multiBlockLSymbolGaugeEquiv_regular_of_le_one isFusionRing_fibonacciFusionTable
    fibonacciFusionTable_le_one
    (fun c p q ↦ by
      have h0 : (0 : Fin 2) ≠ 1 := by decide
      change yangLeeLSymbols 0 0 0 0 ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
        ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ = 1
      simp [yangLeeLSymbols_apply, h0])
    (fun a p q ↦ by
      fin_cases a
      · change yangLeeLSymbols 0 0 0 0 ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
          ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ = 1
        simp [yangLeeLSymbols_apply]
      · change yangLeeLSymbols 0 0 0 0 ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
          ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ = 1
        simp [yangLeeLSymbols_apply])
    hL yangLeeLSymbols_mem_coupledPentagonLocus

/-- Local Ocneanu rigidity for unitary Fibonacci on the regular module with trivial neighbourhood
`Set.univ`. -/
theorem locallyRigidMultiBlockLSymbols_unitaryFibonacci :
    LocallyRigidMultiBlockLSymbols
      (MultiBlockCoupledPentagonLocus (M := fibonacciFusionTable) unitaryFibonacciFSymbols) :=
  ⟨multiBlockCoupledPentagon_regauge_invariant unitaryFibonacciFSymbols, fun _ hL ↦
    ⟨Set.univ, isOpen_univ, trivial, fun _ ⟨hL', _⟩ ↦
      (exists_multiBlockLSymbolGaugeEquiv_unitaryFibonacci hL').trans
        (exists_multiBlockLSymbolGaugeEquiv_unitaryFibonacci hL).symm⟩⟩

private theorem exists_permGaugeEquiv_fibonacci_aux
    {F : FusionFSymbols fibonacciFusionTable}
    {Lcan : MultiBlockLSymbols fibonacciFusionTable fibonacciFusionTable}
    (hUniq : ∀ L' : MultiBlockLSymbols fibonacciFusionTable fibonacciFusionTable,
      L' ∈ MultiBlockCoupledPentagonLocus F → MultiBlockLSymbolGaugeEquiv L' Lcan)
    {s : ℕ} [NeZero s] {M : Fin 2 → Fin s → Fin s → ℕ}
    (hMe : ∀ x y : Fin s, M 0 x y = if x = y then 1 else 0)
    (hind : Matrix.IsIndecomposable (M 1))
    {L : MultiBlockLSymbols fibonacciFusionTable M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    ∃ hs : s = 2,
      MultiBlockLSymbolPermGaugeEquiv
        (M₀ := hs ▸ M) (M₁ := fibonacciFusionTable)
        (cast (by subst hs; rfl) L) Lcan := by
  have hNIM : IsNIMRep fibNim M := fun a b x y ↦ by
    have hcard := card_multiBlockFusionAction_eq_seq_of_isInvertible hL.1 a b x y
    rw [← fibonacciFusionTable_eq_fibNim]
    simpa only [mul_comm (fibonacciFusionTable a b _), mul_comm (M a _ _)] using hcard
  obtain ⟨hcard, e, he⟩ := exists_equiv_of_isIndecomposable_fibNim hNIM hMe hind
  have hs : s = 2 := by simpa only [Fintype.card_fin] using hcard
  subst hs
  have hM : M = permuteMultiplicity e fibonacciFusionTable := by
    funext a x y
    rw [he a x y, ← fibonacciFusionTable_eq_fibNim]
  exact ⟨rfl, multiBlockLSymbolPermGaugeEquiv_of_unique_orbit e hM hL hUniq⟩

/-- **Complete indecomposable module-category classification for unitary Fibonacci:** every
nonempty indecomposable coupled-pentagon `L`-symbol for `unitaryFibonacciFSymbols` has rank `s = 2`
and is block-permutation-plus-`GL` gauge equivalent to `unitaryFibonacciLSymbols`.
Closes the associativity-data gap in `docs/paper-gaps/glm23_fibonacci_module_rank_scope.tex`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (lines 1991–1993). -/
theorem exists_permGaugeEquiv_fibonacci_of_isIndecomposable {s : ℕ} [NeZero s]
    {M : Fin 2 → Fin s → Fin s → ℕ}
    (hMe : ∀ x y : Fin s, M 0 x y = if x = y then 1 else 0)
    (hind : Matrix.IsIndecomposable (M 1))
    {L : MultiBlockLSymbols fibonacciFusionTable M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus unitaryFibonacciFSymbols) :
    ∃ hs : s = 2,
      MultiBlockLSymbolPermGaugeEquiv
        (M₀ := hs ▸ M) (M₁ := fibonacciFusionTable)
        (cast (by subst hs; rfl) L) unitaryFibonacciLSymbols :=
  exists_permGaugeEquiv_fibonacci_aux
    (fun _ h ↦ exists_multiBlockLSymbolGaugeEquiv_unitaryFibonacci h) hMe hind hL

/-- **Complete indecomposable module-category classification for non-unitary Yang–Lee Fibonacci:**
every nonempty indecomposable coupled-pentagon `L`-symbol for `yangLeeFSymbols` has rank `s = 2`
and is block-permutation-plus-`GL` gauge equivalent to `yangLeeLSymbols`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (lines 1991–1993); ENO 2005. -/
theorem exists_permGaugeEquiv_yangLee_of_isIndecomposable {s : ℕ} [NeZero s]
    {M : Fin 2 → Fin s → Fin s → ℕ}
    (hMe : ∀ x y : Fin s, M 0 x y = if x = y then 1 else 0)
    (hind : Matrix.IsIndecomposable (M 1))
    {L : MultiBlockLSymbols fibonacciFusionTable M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus yangLeeFSymbols) :
    ∃ hs : s = 2,
      MultiBlockLSymbolPermGaugeEquiv
        (M₀ := hs ▸ M) (M₁ := fibonacciFusionTable)
        (cast (by subst hs; rfl) L) yangLeeLSymbols :=
  exists_permGaugeEquiv_fibonacci_aux
    (fun _ h ↦ exists_multiBlockLSymbolGaugeEquiv_yangLee h) hMe hind hL

end FibonacciClassification

end MPSTensor.MPOSymmetry
