/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockBlockPermutation
public import TNLean.MPS.Examples.RepS3.RepS3SubgroupLSymbols
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockBaseBlock
import TNLean.MPS.Examples.RepS3.RepS3Z2Uniqueness
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.RepS3Classification
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockFrobeniusReciprocity

/-!
# Complete four-phase coupled-pentagon classification for `Rep(S₃)`

Combines the four single-orbit `GL`-gauge uniqueness theorems for the four subgroup phases
`H ∈ {ℤ₁, ℤ₂, ℤ₃, S₃}` with automatic multi-block Frobenius reciprocity
(`isTransposeDual_of_mem_multiBlockCoupledPentagonLocus`) and the dual NIM-rep classification
(`exists_equiv_of_isIndecomposable_repS3`) to prove exact four-phase completeness for
`repS3FSymbols` with zero NIM-rep duality premise:

* `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_repS3Z1`: unique `GL`-orbit on
  `repS3Z1` (`H = ℤ₁`), reduced directly to `exists_singleBlockLSymbolGaugeEquiv_repS3Canonical`.
* `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_repS3Regular`: unique `GL`-orbit on
  the regular module `repS3Fusion` (`H = S₃`), via
  `multiBlockLSymbolGaugeEquiv_regular`.
* `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_repS3Z3`: unique `GL`-orbit on
  `repS3Z3` (`H = ℤ₃`), whose block `x` has a stabilizer of order two.
* `MPSTensor.MPOSymmetry.not_permGaugeEquiv_repS3Z3_repS3Regular`: the two 3-block phases
  (`H = ℤ₃` and `H = S₃`) are not permutation-gauge equivalent, so all four phases are distinct.
* `MPSTensor.MPOSymmetry.exists_permGaugeEquiv_repS3_of_isIndecomposable`: every indecomposable
  solution `L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols` on `s > 0` blocks with trivial unit
  action is permutation-gauge equivalent to one of the four canonical subgroup `L`-symbols.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (`sec:examples`, `Rep(S₃)`,
lines 1933–1989).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

section RepS3Classification

/-- Every coupled-pentagon `L`-symbol on `repS3Z1` (`H = ℤ₁`) is `GL`-gauge equivalent to
`repS3Z1LSymbol`. Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1939–1940). -/
theorem exists_multiBlockLSymbolGaugeEquiv_repS3Z1
    {L : MultiBlockLSymbols repS3Fusion repS3Z1}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) :
    MultiBlockLSymbolGaugeEquiv repS3Z1LSymbol L := by
  let eSeq (a b : Fin 3) :
      SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ (![1, 2, 1] : Fin 3 → ℕ) c) a b 0 0 ≃
        SequentialActionMultiplicity repS3Z1 a b 0 0 :=
    { toFun := fun ⟨_, i, j⟩ ↦
        ⟨0, (finCongr (repS3Z1_eq_singleBlock a 0 0)).symm i,
            (finCongr (repS3Z1_eq_singleBlock b 0 0)).symm j⟩
      invFun := fun ⟨z, i, j⟩ ↦
        ⟨0, finCongr (repS3Z1_eq_singleBlock a z 0) i, finCongr (repS3Z1_eq_singleBlock b 0 z) j⟩
      left_inv := fun ⟨z, i, j⟩ ↦ by obtain rfl : z = 0 := Fin.eq_zero z; simp
      right_inv := fun ⟨z, i, j⟩ ↦ by obtain rfl : z = 0 := Fin.eq_zero z; simp }
  let eFus (a b : Fin 3) :
      FusionActionMultiplicity repS3Fusion
        (fun c (_ _ : Fin 1) ↦ (![1, 2, 1] : Fin 3 → ℕ) c) a b 0 0 ≃
        FusionActionMultiplicity repS3Fusion repS3Z1 a b 0 0 :=
    { toFun := fun ⟨c, k, μ⟩ ↦ ⟨c, (finCongr (repS3Z1_eq_singleBlock c 0 0)).symm k, μ⟩
      invFun := fun ⟨c, k, μ⟩ ↦ ⟨c, finCongr (repS3Z1_eq_singleBlock c 0 0) k, μ⟩
      left_inv := fun ⟨c, k, μ⟩ ↦ by simp
      right_inv := fun ⟨c, k, μ⟩ ↦ by simp }
  have hS : repS3MultiToSingle L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols := by
    constructor
    · intro a b
      obtain ⟨K, hLK, hKL⟩ := hL.1 a b 0 0
      refine ⟨Matrix.of fun q p ↦ K (eFus a b q) (eSeq a b p), ?_, ?_⟩
      · ext p₁ p₂
        change (∑ q, repS3MultiToSingle L a b p₁ q * K (eFus a b q) (eSeq a b p₂)) =
          (1 : Matrix _ _ ℂ) p₁ p₂
        have hsum : (∑ q, repS3MultiToSingle L a b p₁ q * K (eFus a b q) (eSeq a b p₂)) =
            ∑ q', L a b 0 0 (eSeq a b p₁) q' * K q' (eSeq a b p₂) :=
          Fintype.sum_equiv (eFus a b) _ _ fun _ ↦ rfl
        rw [hsum, Matrix.one_apply]
        have h1 := congrFun (congrFun hLK (eSeq a b p₁)) (eSeq a b p₂)
        simpa only [Matrix.mul_apply, Matrix.one_apply, (eSeq a b).injective.eq_iff] using h1
      · ext q₁ q₂
        change (∑ p, K (eFus a b q₁) (eSeq a b p) * repS3MultiToSingle L a b p q₂) =
          (1 : Matrix _ _ ℂ) q₁ q₂
        have hsum : (∑ p, K (eFus a b q₁) (eSeq a b p) * repS3MultiToSingle L a b p q₂) =
            ∑ p', K (eFus a b q₁) p' * L a b 0 0 p' (eFus a b q₂) :=
          Fintype.sum_equiv (eSeq a b) _ _ fun _ ↦ rfl
        rw [hsum, Matrix.one_apply]
        have h1 := congrFun (congrFun hKL (eFus a b q₁)) (eFus a b q₂)
        simpa only [Matrix.mul_apply, Matrix.one_apply, (eFus a b).injective.eq_iff] using h1
    · intro a b c e f i j k l' μ ν
      have hp := hL.2 a b c e f 0 0 0 0
        ((finCongr (repS3Z1_eq_singleBlock a 0 0)).symm i)
        ((finCongr (repS3Z1_eq_singleBlock b 0 0)).symm j)
        ((finCongr (repS3Z1_eq_singleBlock c 0 0)).symm k)
        ((finCongr (repS3Z1_eq_singleBlock e 0 0)).symm l') μ ν
      have hLHS : ∀ v : Fin 3,
          (∑ n : Fin ((![1, 2, 1] : Fin 3 → ℕ) v), ∑ η : Fin (repS3Fusion a b v),
              ∑ χ' : Fin (repS3Fusion v c e),
              repS3MultiToSingle L a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
                repS3MultiToSingle L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
                repS3FSymbols a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
          ∑ n : Fin (repS3Z1 v 0 0), ∑ η : Fin (repS3Fusion a b v),
            ∑ χ' : Fin (repS3Fusion v c e),
            L a b 0 0 ⟨0, (finCongr (repS3Z1_eq_singleBlock a 0 0)).symm i,
                (finCongr (repS3Z1_eq_singleBlock b 0 0)).symm j⟩ ⟨v, n, η⟩ *
              L v c 0 0 ⟨0, n, (finCongr (repS3Z1_eq_singleBlock c 0 0)).symm k⟩
                ⟨e, (finCongr (repS3Z1_eq_singleBlock e 0 0)).symm l', χ'⟩ *
              repS3FSymbols a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := fun v ↦
        Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock v 0 0)).symm _ _ fun _ ↦ rfl
      have hRHS : (∑ l : Fin ((![1, 2, 1] : Fin 3 → ℕ) f),
            repS3MultiToSingle L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ *
              repS3MultiToSingle L a f ⟨0, i, l⟩ ⟨e, l', ν⟩) =
          ∑ l : Fin (repS3Z1 f 0 0),
            L b c 0 0 ⟨0, (finCongr (repS3Z1_eq_singleBlock b 0 0)).symm j,
                (finCongr (repS3Z1_eq_singleBlock c 0 0)).symm k⟩ ⟨f, l, μ⟩ *
              L a f 0 0 ⟨0, (finCongr (repS3Z1_eq_singleBlock a 0 0)).symm i, l⟩
                ⟨e, (finCongr (repS3Z1_eq_singleBlock e 0 0)).symm l', ν⟩ :=
        Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock f 0 0)).symm _ _ fun _ ↦ rfl
      simp_rw [hLHS, hRHS]; exact hp
  obtain ⟨G, hG⟩ := exists_singleBlockLSymbolGaugeEquiv_repS3Canonical hS
  let reidx (a : Fin 3) (x y : Fin 1) :
      Matrix.GeneralLinearGroup (Fin (repS3Z1 a x y)) ℂ :=
    { val := Matrix.of fun i j ↦ (G a).val (finCongr (repS3Z1_eq_singleBlock a x y) i)
        (finCongr (repS3Z1_eq_singleBlock a x y) j)
      inv := Matrix.of fun i j ↦ (G a).inv (finCongr (repS3Z1_eq_singleBlock a x y) i)
        (finCongr (repS3Z1_eq_singleBlock a x y) j)
      val_inv := by
        ext i j
        change (∑ k, (G a).val (finCongr (repS3Z1_eq_singleBlock a x y) i)
            (finCongr (repS3Z1_eq_singleBlock a x y) k) *
          (G a).inv (finCongr (repS3Z1_eq_singleBlock a x y) k)
            (finCongr (repS3Z1_eq_singleBlock a x y) j)) = (1 : Matrix _ _ ℂ) i j
        rw [Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock a x y)) _
          (fun k ↦ (G a).val (finCongr (repS3Z1_eq_singleBlock a x y) i) k *
            (G a).inv k (finCongr (repS3Z1_eq_singleBlock a x y) j)) (fun _ ↦ rfl)]
        have h1 := congrFun (congrFun (G a).val_inv (finCongr (repS3Z1_eq_singleBlock a x y) i))
          (finCongr (repS3Z1_eq_singleBlock a x y) j)
        simpa only [Matrix.mul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] using h1
      inv_val := by
        ext i j
        change (∑ k, (G a).inv (finCongr (repS3Z1_eq_singleBlock a x y) i)
            (finCongr (repS3Z1_eq_singleBlock a x y) k) *
          (G a).val (finCongr (repS3Z1_eq_singleBlock a x y) k)
            (finCongr (repS3Z1_eq_singleBlock a x y) j)) = (1 : Matrix _ _ ℂ) i j
        rw [Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock a x y)) _
          (fun k ↦ (G a).inv (finCongr (repS3Z1_eq_singleBlock a x y) i) k *
            (G a).val k (finCongr (repS3Z1_eq_singleBlock a x y) j)) (fun _ ↦ rfl)]
        have h1 := congrFun (congrFun (G a).inv_val (finCongr (repS3Z1_eq_singleBlock a x y) i))
          (finCongr (repS3Z1_eq_singleBlock a x y) j)
        simpa only [Matrix.mul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] using h1 }
  apply MultiBlockLSymbolGaugeEquiv.symm
  refine ⟨reidx, ?_⟩
  funext a b x y
  obtain rfl : x = 0 := Fin.eq_zero x; obtain rfl : y = 0 := Fin.eq_zero y
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain rfl : z = 0 := Fin.eq_zero z
  have hg := congrFun (congrFun (congrFun (congrFun hG a) b)
    ⟨0, finCongr (repS3Z1_eq_singleBlock a 0 0) i, finCongr (repS3Z1_eq_singleBlock b 0 0) j⟩)
    ⟨c, finCongr (repS3Z1_eq_singleBlock c 0 0) k, μ⟩
  simp only [repS3MultiToSingle, Equiv.symm_apply_apply] at hg
  rw [hg]; unfold regaugeMultiBlockLSymbols regaugeSingleBlockLSymbols
  refine (Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock a 0 0)) _ _ fun i' ↦
    Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock b 0 0)) _ _ fun j' ↦
      Fintype.sum_equiv (finCongr (repS3Z1_eq_singleBlock c 0 0)) _ _ fun k' ↦ by
        simp [reidx, repS3Z1LSymbol, repS3SingleToMulti]).symm

/-- Every coupled-pentagon `L`-symbol on the regular `Rep(S₃)` module (`H = S₃`) is `GL`-gauge
equivalent to `repS3RegularLSymbol`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1974–1987). -/
theorem exists_multiBlockLSymbolGaugeEquiv_repS3Regular
    {L : MultiBlockLSymbols repS3Fusion repS3Fusion}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) :
    MultiBlockLSymbolGaugeEquiv repS3RegularLSymbol L :=
  multiBlockLSymbolGaugeEquiv_regular isFusionRing_repS3Fusion
    repS3RegularLSymbol_mem_coupledPentagonLocus hL

/-- The block `x` of the `ℤ₃` phase is fixed by `1` and `ψ` only, and `π` carries it to `y` and
`z`. Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1959–1972). -/
theorem isOrderTwoBaseBlock_repS3Z3 :
    IsOrderTwoBaseBlock repS3Fusion repS3Z3 0 0 2 1 ![2, 1, 0] 1 2 where
  unit := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  generator := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  involutive := by unfold Function.Involutive; decide +kernel
  map_unit := rfl
  unit_lt := by decide
  le_one := by decide +kernel
  reach := by decide +kernel
  orbit := by decide +kernel
  fixed_iff := by decide +kernel
  reach_fixed := by decide +kernel
  reach_unique := by decide +kernel
  dual_fixed := by decide +kernel

/-- Every coupled-pentagon `L`-symbol on `repS3Z3` (`H = ℤ₃`) is `GL`-gauge equivalent to
`repS3Z3LSymbol`. Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1959–1972). -/
theorem exists_multiBlockLSymbolGaugeEquiv_repS3Z3
    {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) :
    MultiBlockLSymbolGaugeEquiv repS3Z3LSymbol L :=
  isOrderTwoBaseBlock_repS3Z3.gaugeEquiv repS3Z3LSymbol_mem_coupledPentagonLocus hL

/-- The two 3-block `Rep(S₃)` phases (`H = ℤ₃` and `H = S₃`) are not permutation-gauge equivalent:
`ψ` fixes every block in `repS3Z3`, whereas `ψ` swaps blocks `0` and `2` in `repS3Fusion`. -/
theorem not_permGaugeEquiv_repS3Z3_repS3Regular :
    ¬ MultiBlockLSymbolPermGaugeEquiv repS3Z3LSymbol repS3RegularLSymbol := by
  rintro ⟨σ, hσ, -⟩
  have h := congrFun (congrFun (congrFun hσ 2) (σ.symm 0)) (σ.symm 0)
  simp only [permuteMultiplicity, Equiv.apply_symm_apply] at h
  have h1 : repS3Z3 2 (σ.symm 0) (σ.symm 0) = 1 := by
    generalize σ.symm 0 = x; fin_cases x <;> decide
  have h0 : repS3Fusion 2 0 0 = 0 := by decide
  omega

/-- **Complete four-phase coupled-pentagon classification for `Rep(S₃)` (zero duality premise):**
every indecomposable solution `L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols` on `s > 0` blocks
with trivial unit action is permutation-gauge equivalent to one of the four canonical subgroup
`L`-symbols (`H = ℤ₁`, `ℤ₂`, `ℤ₃`, or `S₃`). Transpose duality `IsTransposeDual M id` is derived
automatically from `isTransposeDual_of_mem_multiBlockCoupledPentagonLocus`.

Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`sec:examples`, `Rep(S₃)`, lines 1933–1989). -/
theorem exists_permGaugeEquiv_repS3_of_isIndecomposable {s : ℕ} [NeZero s]
    {M : Fin 3 → Fin s → Fin s → ℕ} {L : MultiBlockLSymbols repS3Fusion M}
    (hMe : ∀ x y : Fin s, M 0 x y = if x = y then 1 else 0)
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hInd : Matrix.IsIndecomposable (M 1)) :
    (∃ (hs : s = 1), MultiBlockLSymbolPermGaugeEquiv (M₀ := cast (by subst hs; rfl) M)
        (M₁ := repS3Z1) (cast (by subst hs; rfl) L) repS3Z1LSymbol) ∨
    (∃ (hs : s = 2), MultiBlockLSymbolPermGaugeEquiv (M₀ := cast (by subst hs; rfl) M)
        (M₁ := repS3Z2) (cast (by subst hs; rfl) L) repS3Z2LSymbol) ∨
    (∃ (hs : s = 3), MultiBlockLSymbolPermGaugeEquiv (M₀ := cast (by subst hs; rfl) M)
        (M₁ := repS3Z3) (cast (by subst hs; rfl) L) repS3Z3LSymbol) ∨
    (∃ (hs : s = 3), MultiBlockLSymbolPermGaugeEquiv (M₀ := cast (by subst hs; rfl) M)
        (M₁ := repS3Fusion) (cast (by subst hs; rfl) L) repS3RegularLSymbol) := by
  have hNIM : IsNIMRep repS3Fusion M := fun a b x y ↦ by
    have hcard := card_multiBlockFusionAction_eq_seq_of_isInvertible hL.1 a b x y
    simpa only [mul_comm (repS3Fusion a b _), mul_comm (M a _ _)] using hcard
  have hDual : IsTransposeDual M id :=
    isTransposeDual_of_mem_multiBlockCoupledPentagonLocus isFusionRing_repS3Fusion hMe hL
  rcases exists_equiv_of_isIndecomposable_repS3 hNIM hMe hDual hInd with
    ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · have hs : s = 1 := by simpa using Fintype.card_congr e
    subst hs; refine Or.inl ⟨rfl, ?_⟩
    exact multiBlockLSymbolPermGaugeEquiv_of_unique
      (fun _ _ h h' ↦ (exists_multiBlockLSymbolGaugeEquiv_repS3Z1 h).symm.trans
        (exists_multiBlockLSymbolGaugeEquiv_repS3Z1 h'))
      e (Equiv.refl _) (funext fun a ↦ funext fun x ↦ funext fun y ↦ he a x y) rfl hL
      repS3Z1LSymbol_mem_coupledPentagonLocus
  · have hs : s = 2 := by simpa using Fintype.card_congr e
    subst hs; refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    exact multiBlockLSymbolPermGaugeEquiv_of_unique
      (fun _ _ h h' ↦ (exists_multiBlockLSymbolGaugeEquiv_repS3Z2 h).symm.trans
        (exists_multiBlockLSymbolGaugeEquiv_repS3Z2 h'))
      e (Equiv.refl _) (funext fun a ↦ funext fun x ↦ funext fun y ↦ he a x y) rfl hL
      repS3Z2LSymbol_mem_coupledPentagonLocus
  · have hs : s = 3 := by simpa using Fintype.card_congr e
    subst hs; refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
    exact multiBlockLSymbolPermGaugeEquiv_of_unique
      (fun _ _ h h' ↦ (exists_multiBlockLSymbolGaugeEquiv_repS3Z3 h).symm.trans
        (exists_multiBlockLSymbolGaugeEquiv_repS3Z3 h'))
      e (Equiv.refl _) (funext fun a ↦ funext fun x ↦ funext fun y ↦ he a x y) rfl hL
      repS3Z3LSymbol_mem_coupledPentagonLocus
  · have hs : s = 3 := by simpa using Fintype.card_congr e
    subst hs; refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
    exact multiBlockLSymbolPermGaugeEquiv_of_unique
      (fun _ _ h h' ↦ (exists_multiBlockLSymbolGaugeEquiv_repS3Regular h).symm.trans
        (exists_multiBlockLSymbolGaugeEquiv_repS3Regular h'))
      e (Equiv.refl _) (funext fun a ↦ funext fun x ↦ funext fun y ↦ he a x y) rfl hL
      repS3RegularLSymbol_mem_coupledPentagonLocus

end RepS3Classification

end MPSTensor.MPOSymmetry
