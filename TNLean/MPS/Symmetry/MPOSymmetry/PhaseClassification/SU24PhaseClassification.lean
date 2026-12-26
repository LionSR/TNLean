/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.SU24Classification
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MetricPhaseClassification
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockBaseBlock
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockFrobeniusReciprocity

/-!
# There are at most two phases with `su(2)₄` symmetry

An indecomposable module of the `su(2)₄` fusion ring that carries a solution of the coupled
pentagon equation is the regular one, with five blocks, or `𝓜_TY`, with four. On each of them the
solution is unique up to a change of basis of the multiplicity spaces. The unit is a base block
of the regular module. The block `x` of `𝓜_TY` is fixed by the labels `0` and `2`, and
`2 × 2 = 0`; the label `1` carries it to `y` and `z`, on which `2` acts by opposite characters.

The argument uses no entry of the `F`-symbols, so it covers the solution with positive
Frobenius–Schur indicators to which the source restricts.

## Main results

* `MPSTensor.MPOSymmetry.isOrderTwoBaseBlock_su24TY`: the block `x` of `𝓜_TY`.
* `MPSTensor.MPOSymmetry.multiBlockLSymbolPermGaugeEquiv_su24`: two indecomposable solutions with
  the same number of blocks are equivalent.
* `MPSTensor.MPOSymmetry.isSamePhase_su24`: two block-injective tensors with `su(2)₄` symmetry,
  the same `F`-symbols and the same number of blocks are in the same phase, if the label `1/2`
  acts indecomposably on the blocks of each.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (lines 1890–1931).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPOTensor

/-- `su(2)₄` is a fusion ring in which every label is its own dual
(arXiv:2203.12563, lines 1891–1904). -/
theorem isFusionRing_su24Fusion : IsFusionRing su24Fusion 0 id where
  assoc := by decide +kernel
  isFusionUnit := isFusionUnit_su24Fusion
  dual_dual _ := rfl
  apply_unit := by decide +kernel
  dual_anti := show ∀ a b c, (id su24Fusion : Fin 5 → Fin 5 → Fin 5 → ℕ) b a c =
      (id su24Fusion : Fin 5 → Fin 5 → Fin 5 → ℕ) a b c by decide +kernel

end MPOTensor

namespace MPSTensor.MPOSymmetry

/-- The block `x` of `𝓜_TY` is fixed by the labels `0` and `2` only. The label `2` exchanges `0`
with `2` and `1/2` with `3/2`, and fixes `1`, which carries `x` to `y` and `z`
(arXiv:2203.12563, lines 1911–1925). -/
theorem isOrderTwoBaseBlock_su24TY :
    IsOrderTwoBaseBlock su24Fusion su24TY 0 0 4 2 ![4, 3, 2, 1, 0] 1 2 where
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

/-- The multiplicities of an indecomposable solution of the coupled pentagon equation over `su(2)₄`
are, up to a relabelling of the blocks, those of the regular module or of `𝓜_TY`.
Source: arXiv:2203.12563, lines 1906–1925. -/
theorem exists_equiv_of_mem_locus_su24 {s : ℕ} [NeZero s] {F : FusionFSymbols su24Fusion}
    {M : Fin 5 → Fin s → Fin s → ℕ} {L : MultiBlockLSymbols su24Fusion M}
    (hunit : ∀ x y, M 0 x y = if x = y then 1 else 0)
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hind : Matrix.IsIndecomposable (M 1)) :
    (∃ e : Fin s ≃ Fin 5, ∀ a x y, M a x y = su24Fusion a (e x) (e y)) ∨
      (∃ e : Fin s ≃ Fin 4, ∀ a x y, M a x y = su24TY a (e x) (e y)) := by
  refine exists_equiv_of_isIndecomposable_su24 (fun a b x y ↦ ?_) hunit
    (isTransposeDual_of_mem_multiBlockCoupledPentagonLocus isFusionRing_su24Fusion hunit hL) hind
  simpa only [mul_comm (su24Fusion a b _), mul_comm (M a _ _)] using
    card_multiBlockFusionAction_eq_seq_of_isInvertible hL.1 a b x y

/-- **Uniqueness of the action associators over `su(2)₄`.** Two solutions of the coupled pentagon
equation with the same `F`-symbols on the same number of blocks are gauge equivalent up to a
permutation of the blocks, if the unit acts trivially and `1/2` acts indecomposably in each.
Source: arXiv:2203.12563, lines 1906–1925. -/
theorem multiBlockLSymbolPermGaugeEquiv_su24 {s : ℕ} [NeZero s] {F : FusionFSymbols su24Fusion}
    {M₀ M₁ : Fin 5 → Fin s → Fin s → ℕ}
    {L₀ : MultiBlockLSymbols su24Fusion M₀} {L₁ : MultiBlockLSymbols su24Fusion M₁}
    (hunit₀ : ∀ x y, M₀ 0 x y = if x = y then 1 else 0)
    (hunit₁ : ∀ x y, M₁ 0 x y = if x = y then 1 else 0)
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus F) (hL₁ : L₁ ∈ MultiBlockCoupledPentagonLocus F)
    (hind₀ : Matrix.IsIndecomposable (M₀ 1)) (hind₁ : Matrix.IsIndecomposable (M₁ 1)) :
    MultiBlockLSymbolPermGaugeEquiv L₀ L₁ := by
  rcases exists_equiv_of_mem_locus_su24 hunit₀ hL₀ hind₀ with ⟨e₀, h₀⟩ | ⟨e₀, h₀⟩ <;>
    rcases exists_equiv_of_mem_locus_su24 hunit₁ hL₁ hind₁ with ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩
  · obtain rfl : s = 5 := by simpa using Fintype.card_congr e₀
    exact multiBlockLSymbolPermGaugeEquiv_of_unique
      (fun _ _ ↦ multiBlockLSymbolGaugeEquiv_regular isFusionRing_su24Fusion) e₀ e₁
      (by funext a x y; exact h₀ a x y) (by funext a x y; exact h₁ a x y) hL₀ hL₁
  · have h5 : s = 5 := by simpa using Fintype.card_congr e₀
    have h4 : s = 4 := by simpa using Fintype.card_congr e₁
    omega
  · have h4 : s = 4 := by simpa using Fintype.card_congr e₀
    have h5 : s = 5 := by simpa using Fintype.card_congr e₁
    omega
  · obtain rfl : s = 4 := by simpa using Fintype.card_congr e₀
    exact multiBlockLSymbolPermGaugeEquiv_of_unique
      (fun _ _ ↦ isOrderTwoBaseBlock_su24TY.gaugeEquiv) e₀ e₁
      (by funext a x y; exact h₀ a x y) (by funext a x y; exact h₁ a x y) hL₀ hL₁

section Endpoints

variable {s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin 5 → ℕ}
  {A₀ : ∀ x, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x, MPSTensor d₁ (D₁ x)}
  {O₀ : ∀ a, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a, MPOTensor d₁ (χ₁ a)}

/-- **At most two phases with `su(2)₄` symmetry.** Two block-injective tensors with matrix product
operator symmetries forming `su(2)₄` with the same `F`-symbols, whose unit fixes every block and
whose label `1/2` acts indecomposably on the blocks, are in the same symmetric phase as soon as
they have the same number of blocks. That number is four or five.
Source: arXiv:2203.12563, lines 1906–1925. -/
theorem isSamePhase_su24 {F : FusionFSymbols su24Fusion} {M₀ M₁ : Fin 5 → Fin s → Fin s → ℕ}
    (hs : 0 < s) (hspan₀ : WordTupleSpanTop A₀ 1) (hspan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (hχ₀ : ∀ a, 0 < χ₀ a) (hχ₁ : ∀ a, 0 < χ₁ a)
    {VF₀ : ∀ a b c, Fin (su24Fusion a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ}
    {WF₀ : ∀ a b c, Fin (su24Fusion a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {VF₁ : ∀ a b c, Fin (su24Fusion a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ}
    {WF₁ : ∀ a b c, Fin (su24Fusion a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin 5) × Fin (su24Fusion a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin 5) × Fin (su24Fusion a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F)
    (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)
    (hnormal₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hnormal₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hdual₀ : MPOTensor.IsPeriodicAdjointFamily O₀ id)
    (hdual₁ : MPOTensor.IsPeriodicAdjointFamily O₁ id)
    (hunit₀ : ∀ x y, M₀ 0 x y = if x = y then 1 else 0)
    (hunit₁ : ∀ x y, M₁ 0 x y = if x = y then 1 else 0)
    (hind₀ : Matrix.IsIndecomposable (M₀ 1)) (hind₁ : Matrix.IsIndecomposable (M₁ 1)) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  have : NeZero s := ⟨hs.ne'⟩
  refine (isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_of_isFusionRing
    isFusionRing_su24Fusion hs hspan₀ hspan₁ hD₀ hD₁ hχ₀ hχ₁ hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁
    hnormal₀ hnormal₁ hdual₀ hdual₁ hunit₀ hunit₁).2 ?_
  refine (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).1
    (multiBlockLSymbolPermGaugeEquiv_su24 (F := F) hunit₀ hunit₁ ?_ ?_ hind₀ hind₁)
  · exact actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action VF₀ WF₀ hF₀ hA₀
      (fun x ↦ (hspan₀.isInjective_one x).isNormal) hD₀ hFmove₀ one_pos hspan₀
  · exact actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action VF₁ WF₁ hF₁ hA₁
      (fun x ↦ (hspan₁.isInjective_one x).isNormal) hD₁ hFmove₁ one_pos hspan₁

end Endpoints

end MPSTensor.MPOSymmetry
