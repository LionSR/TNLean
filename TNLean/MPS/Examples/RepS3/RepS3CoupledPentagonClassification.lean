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

/-- For one block with multiplicities `M a x y = m a`, uniqueness of single-block solutions up to
gauge gives uniqueness of multi-block solutions up to gauge. -/
private theorem multiBlockLSymbolGaugeEquiv_of_eq_singleBlock {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
    {M : Fin r → Fin 1 → Fin 1 → ℕ} (h : ∀ a x y, M a x y = m a) {S₀ : SingleBlockLSymbols Nf m}
    (hS₀ : ∀ S ∈ SingleBlockCoupledPentagonLocus F, SingleBlockLSymbolGaugeEquiv S S₀)
    {L : MultiBlockLSymbols Nf M} (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    MultiBlockLSymbolGaugeEquiv
      (fun a b x y p q ↦ S₀ a b ⟨0, finCongr (h a p.1 y) p.2.1, finCongr (h b x p.1) p.2.2⟩
        ⟨q.1, finCongr (h q.1 x y) q.2.1, q.2.2⟩) L := by
  obtain rfl : M = fun a _ _ ↦ m a := funext fun a ↦ funext fun x ↦ funext fun y ↦ h a x y
  obtain ⟨S, rfl⟩ := (singleBlockToMultiBlockHomeomorph Nf m).surjective L
  refine (congrArg (MultiBlockLSymbolGaugeEquiv · _) ?_).mpr
    ((singleBlockLSymbolGaugeEquiv_iff_multiBlock S S₀).mp
      (hS₀ S ((mem_singleBlockCoupledPentagonLocus_iff_multiBlock F S).mpr hL))).symm
  ext a b x y ⟨z, i, j⟩ q
  obtain rfl := Fin.eq_zero z
  rfl

/-- Every coupled-pentagon `L`-symbol on `repS3Z1` (`H = ℤ₁`) is `GL`-gauge equivalent to
`repS3Z1LSymbol`. Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1939–1940). -/
theorem exists_multiBlockLSymbolGaugeEquiv_repS3Z1
    {L : MultiBlockLSymbols repS3Fusion repS3Z1}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) :
    MultiBlockLSymbolGaugeEquiv repS3Z1LSymbol L :=
  multiBlockLSymbolGaugeEquiv_of_eq_singleBlock repS3Z1_eq_singleBlock
    (fun _ ↦ exists_singleBlockLSymbolGaugeEquiv_repS3Canonical) hL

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
  unit_ne := by decide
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
