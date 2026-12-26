/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Block-permutation algebra for multi-block action `L`-symbols

Defines zero-cast block relabeling `permuteMultiplicity σ M` and `permuteMultiBlockLSymbols σ L`
under a block permutation `σ : Equiv.Perm (Fin s)`, together with block-permutation-plus-gauge
equivalence relations and invariance of all algebraic and analytic loci:

1. `permuteMultiplicity`, `permuteMultiBlockLSymbols`, and exact composition/regauging identities
   (zero casts in `permuteMultiBlockLSymbols` and literal equality on reindexed `actionLMatrix`).
2. `MultiBlockLSymbolPermGaugeEquiv`, `UnitaryMultiBlockLSymbolPermGaugeEquiv`,
   `ActionLMatrixPermGaugeEquiv`, and `UnitaryActionLMatrixPermGaugeEquiv`, with reflexivity,
   symmetry, transitivity, and exact `iff` identifications.
3. Preservation of `IsInvertibleMultiBlockLSymbol`, `MultiBlockCoupledPentagon`,
   `IsUnitaryMultiBlockLSymbol`, and `HasMultiBlockHaarCointegral` under block permutation.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (lines 517–605, 1551–1650).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section PermuteDefs

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Permute the MPS block labels of a multi-block multiplicity table `M` by `σ : Equiv.Perm (Fin s)`
via `permuteMultiplicity σ M a x y = M a (σ x) (σ y)`. -/
abbrev permuteMultiplicity (σ : Equiv.Perm (Fin s)) (M : Fin r → Fin s → Fin s → ℕ) :
    Fin r → Fin s → Fin s → ℕ :=
  fun a x y ↦ M a (σ x) (σ y)

/-- Zero-cast block relabeling of a multi-block `L`-symbol family `L : MultiBlockLSymbols Nf M`
along a block permutation `σ : Equiv.Perm (Fin s)`. -/
def permuteMultiBlockLSymbols (σ : Equiv.Perm (Fin s)) (L : MultiBlockLSymbols Nf M) :
    MultiBlockLSymbols Nf (permuteMultiplicity σ M) :=
  fun a b x y p q ↦ L a b (σ x) (σ y) ⟨σ p.1, p.2.1, p.2.2⟩ q

/-- Block-permutation-plus-`GL` gauge equivalence between two multi-block `L`-symbol families
`L₀ : MultiBlockLSymbols Nf M₀` and `L₁ : MultiBlockLSymbols Nf M₁`. -/
def MultiBlockLSymbolPermGaugeEquiv {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (L₀ : MultiBlockLSymbols Nf M₀) (L₁ : MultiBlockLSymbols Nf M₁) : Prop :=
  ∃ (σ : Equiv.Perm (Fin s)) (hM : M₀ = permuteMultiplicity σ M₁),
    MultiBlockLSymbolGaugeEquiv (hM ▸ L₀) (permuteMultiBlockLSymbols σ L₁)

/-- Block-permutation-plus-unitary gauge equivalence between two multi-block `L`-symbol families. -/
def UnitaryMultiBlockLSymbolPermGaugeEquiv {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (L₀ : MultiBlockLSymbols Nf M₀) (L₁ : MultiBlockLSymbols Nf M₁) : Prop :=
  ∃ (σ : Equiv.Perm (Fin s)) (hM : M₀ = permuteMultiplicity σ M₁),
    UnitaryMultiBlockLSymbolGaugeEquiv (hM ▸ L₀) (permuteMultiBlockLSymbols σ L₁)

/-- Block-permutation-plus-`GL` gauge equivalence between two concrete `actionLMatrix` families. -/
def ActionLMatrixPermGaugeEquiv {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin s)) (hM : M₀ = permuteMultiplicity σ M₁),
    ActionLMatrixGaugeEquiv (M := permuteMultiplicity σ M₁) WF₀
      (cast (congrArg (fun M' ↦ ∀ a x y, Fin (M' a x y) →
        Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ) hM) VA₀)
      (cast (congrArg (fun M' ↦ ∀ a x y, Fin (M' a x y) →
        Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ) hM) WA₀)
      WF₁ (fun a x y ↦ VA₁ a (σ x) (σ y)) (fun a x y ↦ WA₁ a (σ x) (σ y))

/-- Block-permutation-plus-unitary gauge equivalence between two concrete `actionLMatrix`
families. -/
def UnitaryActionLMatrixPermGaugeEquiv {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin s)) (hM : M₀ = permuteMultiplicity σ M₁),
    UnitaryActionLMatrixGaugeEquiv (M := permuteMultiplicity σ M₁) WF₀
      (cast (congrArg (fun M' ↦ ∀ a x y, Fin (M' a x y) →
        Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ) hM) VA₀)
      (cast (congrArg (fun M' ↦ ∀ a x y, Fin (M' a x y) →
        Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ) hM) WA₀)
      WF₁ (fun a x y ↦ VA₁ a (σ x) (σ y)) (fun a x y ↦ WA₁ a (σ x) (σ y))

end PermuteDefs

section PermuteAlgebra

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Block permutation commutes with multi-block `GL`-regauging by pulling back the gauge family
along `σ`. -/
theorem permuteMultiBlockLSymbols_regauge (σ : Equiv.Perm (Fin s))
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (L : MultiBlockLSymbols Nf M) :
    permuteMultiBlockLSymbols σ (regaugeMultiBlockLSymbols G L) =
      regaugeMultiBlockLSymbols (fun a x y ↦ G a (σ x) (σ y)) (permuteMultiBlockLSymbols σ L) :=
  rfl

private theorem permuteMultiBlockLSymbols_eq_inv_left_cast (σ : Equiv.Perm (Fin s))
    (L : MultiBlockLSymbols Nf M)
    (hM : M = permuteMultiplicity σ.symm (permuteMultiplicity σ M)) :
    hM ▸ L = permuteMultiBlockLSymbols σ.symm (permuteMultiBlockLSymbols σ L) := by
  have haux : ∀ (τ : Equiv.Perm (Fin s)) (_hτ : Equiv.refl _ = τ)
      (hM' : M = permuteMultiplicity τ M), hM' ▸ L = permuteMultiBlockLSymbols τ L := by
    rintro _ rfl _; rfl
  exact haux (σ.symm.trans σ) (Equiv.symm_trans_self σ).symm hM

/-- Reflexivity of `MultiBlockLSymbolPermGaugeEquiv`. -/
theorem MultiBlockLSymbolPermGaugeEquiv.refl (L : MultiBlockLSymbols Nf M) :
    MultiBlockLSymbolPermGaugeEquiv L L :=
  ⟨Equiv.refl _, rfl, MultiBlockLSymbolGaugeEquiv.refl L⟩

/-- Transitivity of `MultiBlockLSymbolPermGaugeEquiv`. -/
theorem MultiBlockLSymbolPermGaugeEquiv.trans {M₀ M₁ M₂ : Fin r → Fin s → Fin s → ℕ}
    {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    {L₂ : MultiBlockLSymbols Nf M₂}
    (h01 : MultiBlockLSymbolPermGaugeEquiv L₀ L₁)
    (h12 : MultiBlockLSymbolPermGaugeEquiv L₁ L₂) :
    MultiBlockLSymbolPermGaugeEquiv L₀ L₂ := by
  obtain ⟨σ₁, rfl, G₁, hG₁⟩ := h01
  obtain ⟨σ₂, rfl, G₂, hG₂⟩ := h12
  dsimp only at hG₁ hG₂
  refine ⟨σ₁.trans σ₂, rfl, fun a x y ↦ G₁ a x y * G₂ a (σ₁ x) (σ₁ y), ?_⟩
  change L₀ = _
  rw [hG₁, hG₂, permuteMultiBlockLSymbols_regauge, regaugeMultiBlockLSymbols_mul]; rfl

/-- Symmetry of `MultiBlockLSymbolPermGaugeEquiv`. -/
theorem MultiBlockLSymbolPermGaugeEquiv.symm {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    (h : MultiBlockLSymbolPermGaugeEquiv L₀ L₁) :
    MultiBlockLSymbolPermGaugeEquiv L₁ L₀ := by
  obtain ⟨σ, rfl, G, hG⟩ := h
  dsimp only at hG
  have hM : M₁ = permuteMultiplicity σ.symm (permuteMultiplicity σ M₁) := by
    funext a x y; simp [permuteMultiplicity]
  refine ⟨σ.symm, hM, fun a x y ↦ (G a (σ.symm x) (σ.symm y))⁻¹, ?_⟩
  rw [permuteMultiBlockLSymbols_eq_inv_left_cast σ L₁ hM, hG, permuteMultiBlockLSymbols_regauge,
    regaugeMultiBlockLSymbols_mul]
  simpa only [inv_mul_cancel] using (regaugeMultiBlockLSymbols_one _).symm

/-- Reflexivity of `UnitaryMultiBlockLSymbolPermGaugeEquiv`. -/
theorem UnitaryMultiBlockLSymbolPermGaugeEquiv.refl (L : MultiBlockLSymbols Nf M) :
    UnitaryMultiBlockLSymbolPermGaugeEquiv L L :=
  ⟨Equiv.refl _, rfl, UnitaryMultiBlockLSymbolGaugeEquiv.refl L⟩

/-- Transitivity of `UnitaryMultiBlockLSymbolPermGaugeEquiv`. -/
theorem UnitaryMultiBlockLSymbolPermGaugeEquiv.trans {M₀ M₁ M₂ : Fin r → Fin s → Fin s → ℕ}
    {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    {L₂ : MultiBlockLSymbols Nf M₂}
    (h01 : UnitaryMultiBlockLSymbolPermGaugeEquiv L₀ L₁)
    (h12 : UnitaryMultiBlockLSymbolPermGaugeEquiv L₁ L₂) :
    UnitaryMultiBlockLSymbolPermGaugeEquiv L₀ L₂ := by
  obtain ⟨σ₁, rfl, U₁, hU₁⟩ := h01
  obtain ⟨σ₂, rfl, U₂, hU₂⟩ := h12
  dsimp only at hU₁ hU₂
  refine ⟨σ₁.trans σ₂, rfl, fun a x y ↦ U₁ a x y * U₂ a (σ₁ x) (σ₁ y), ?_⟩
  change L₀ = _
  rw [hU₁, hU₂, permuteMultiBlockLSymbols_regauge, regaugeMultiBlockLSymbols_mul]
  congr 1; funext a x y; exact Units.ext rfl

/-- Symmetry of `UnitaryMultiBlockLSymbolPermGaugeEquiv`. -/
theorem UnitaryMultiBlockLSymbolPermGaugeEquiv.symm {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    (h : UnitaryMultiBlockLSymbolPermGaugeEquiv L₀ L₁) :
    UnitaryMultiBlockLSymbolPermGaugeEquiv L₁ L₀ := by
  obtain ⟨σ, rfl, U, hU⟩ := h
  dsimp only at hU
  have hM : M₁ = permuteMultiplicity σ.symm (permuteMultiplicity σ M₁) := by
    funext a x y; simp [permuteMultiplicity]
  refine ⟨σ.symm, hM, fun a x y ↦ (U a (σ.symm x) (σ.symm y))⁻¹, ?_⟩
  rw [permuteMultiBlockLSymbols_eq_inv_left_cast σ L₁ hM, hU, permuteMultiBlockLSymbols_regauge,
    regaugeMultiBlockLSymbols_mul]
  have hone : (fun a x y ↦ MPOTensor.unitaryToGL (U a (σ.symm x) (σ.symm y))⁻¹ *
      MPOTensor.unitaryToGL (U a (σ.symm x) (σ.symm y))) = fun _ _ _ ↦ 1 := by
    funext a x y; apply Units.ext
    exact congrArg Subtype.val (inv_mul_cancel (U a (σ.symm x) (σ.symm y)))
  rw [hone, regaugeMultiBlockLSymbols_one]

/-- Exact identification of `MultiBlockLSymbolPermGaugeEquiv` with `ActionLMatrixPermGaugeEquiv`. -/
theorem multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv
    {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) :
    MultiBlockLSymbolPermGaugeEquiv (actionLMatrix WF₀ VA₀ WA₀) (actionLMatrix WF₁ VA₁ WA₁) ↔
      ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  constructor
  · rintro ⟨σ, rfl, hG⟩
    exact ⟨σ, rfl, (multiBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv
      (WF₀ := WF₀) (VA₀ := VA₀) (WA₀ := WA₀)
      (WF₁ := WF₁) (VA₁ := fun a x y ↦ VA₁ a (σ x) (σ y))
      (WA₁ := fun a x y ↦ WA₁ a (σ x) (σ y))).mp hG⟩
  · rintro ⟨σ, rfl, hG⟩
    exact ⟨σ, rfl, (multiBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv
      (WF₀ := WF₀) (VA₀ := VA₀) (WA₀ := WA₀)
      (WF₁ := WF₁) (VA₁ := fun a x y ↦ VA₁ a (σ x) (σ y))
      (WA₁ := fun a x y ↦ WA₁ a (σ x) (σ y))).mpr hG⟩

/-- Exact identification of `UnitaryMultiBlockLSymbolPermGaugeEquiv` with
`UnitaryActionLMatrixPermGaugeEquiv`. -/
theorem unitaryMultiBlockLSymbolPermGaugeEquiv_iff_unitaryActionLMatrixPermGaugeEquiv
    {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) :
    UnitaryMultiBlockLSymbolPermGaugeEquiv (actionLMatrix WF₀ VA₀ WA₀)
        (actionLMatrix WF₁ VA₁ WA₁) ↔
      UnitaryActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  constructor
  · rintro ⟨σ, rfl, hU⟩
    exact ⟨σ, rfl, (unitaryMultiBlockLSymbolGaugeEquiv_iff_unitaryActionLMatrixGaugeEquiv
      (WF₀ := WF₀) (VA₀ := VA₀) (WA₀ := WA₀)
      (WF₁ := WF₁) (VA₁ := fun a x y ↦ VA₁ a (σ x) (σ y))
      (WA₁ := fun a x y ↦ WA₁ a (σ x) (σ y))).mp hU⟩
  · rintro ⟨σ, rfl, hU⟩
    exact ⟨σ, rfl, (unitaryMultiBlockLSymbolGaugeEquiv_iff_unitaryActionLMatrixGaugeEquiv
      (WF₀ := WF₀) (VA₀ := VA₀) (WA₀ := WA₀)
      (WF₁ := WF₁) (VA₁ := fun a x y ↦ VA₁ a (σ x) (σ y))
      (WA₁ := fun a x y ↦ WA₁ a (σ x) (σ y))).mpr hU⟩

end PermuteAlgebra

/-! ### Preservation of invertibility, coupled pentagon, unitarity, and Haar cointegral -/

section PermutePreservation

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private theorem seq_perm_inj (σ : Equiv.Perm (Fin s)) (a b : Fin r) (x y : Fin s)
    (p₁ p₂ : SequentialActionMultiplicity (permuteMultiplicity σ M) a b x y) :
    (⟨σ p₁.1, p₁.2.1, p₁.2.2⟩ : SequentialActionMultiplicity M a b (σ x) (σ y)) =
      ⟨σ p₂.1, p₂.2.1, p₂.2.2⟩ ↔ p₁ = p₂ := by
  constructor
  · rcases p₁ with ⟨z₁, i₁, j₁⟩; rcases p₂ with ⟨z₂, i₂, j₂⟩; intro h
    have hz : z₁ = z₂ := σ.injective (Sigma.mk.inj_iff.mp h).1; subst hz
    have h2 : (i₁, j₁) = (i₂, j₂) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    cases h2; rfl
  · rintro rfl; rfl

/-- Block permutation preserves `IsInvertibleMultiBlockLSymbol`. -/
theorem isInvertibleMultiBlockLSymbol_permute (σ : Equiv.Perm (Fin s))
    {L : MultiBlockLSymbols Nf M} (hL : IsInvertibleMultiBlockLSymbol L) :
    IsInvertibleMultiBlockLSymbol (permuteMultiBlockLSymbols σ L) := by
  intro a b x y
  obtain ⟨K, hLK, hKL⟩ := hL a b (σ x) (σ y)
  let K' : Matrix (FusionActionMultiplicity Nf (permuteMultiplicity σ M) a b x y)
      (SequentialActionMultiplicity (permuteMultiplicity σ M) a b x y) ℂ :=
    Matrix.of fun q p ↦ K q ⟨σ p.1, p.2.1, p.2.2⟩
  refine ⟨K', ?_, ?_⟩
  · ext p₁ p₂
    have h1 := congrFun (congrFun hLK ⟨σ p₁.1, p₁.2.1, p₁.2.2⟩) ⟨σ p₂.1, p₂.2.1, p₂.2.2⟩
    simpa only [K', Matrix.mul_apply, Matrix.of_apply, permuteMultiBlockLSymbols,
      Matrix.one_apply, seq_perm_inj] using h1
  · ext q₁ q₂
    have h1 := congrFun (congrFun hKL q₁) q₂
    simp only [K', Matrix.mul_apply, Matrix.of_apply, permuteMultiBlockLSymbols,
      Matrix.one_apply] at h1 ⊢
    rw [← h1, Fintype.sum_sigma, Fintype.sum_sigma]
    exact Equiv.sum_comp σ (fun z ↦ ∑ ij : Fin (M a z (σ y)) × Fin (M b (σ x) z),
      K q₁ ⟨z, ij⟩ * L a b (σ x) (σ y) ⟨z, ij⟩ q₂)

/-- Block permutation preserves `MultiBlockCoupledPentagon F`. -/
theorem multiBlockCoupledPentagon_permute (σ : Equiv.Perm (Fin s)) {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} (hP : MultiBlockCoupledPentagon F L) :
    MultiBlockCoupledPentagon F (permuteMultiBlockLSymbols σ L) :=
  fun a b c e f x y z w i j k l' μ ν ↦ hP a b c e f (σ x) (σ y) (σ z) (σ w) i j k l' μ ν

/-- Block permutation preserves `IsUnitaryMultiBlockLSymbol`. -/
theorem isUnitaryMultiBlockLSymbol_permute (σ : Equiv.Perm (Fin s))
    {L : MultiBlockLSymbols Nf M} (hU : IsUnitaryMultiBlockLSymbol L) :
    IsUnitaryMultiBlockLSymbol (permuteMultiBlockLSymbols σ L) := by
  intro a b x y
  obtain ⟨h1, h2⟩ := hU a b (σ x) (σ y)
  constructor
  · ext q₁ q₂
    have h := congrFun (congrFun h1 q₁) q₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permuteMultiBlockLSymbols,
      Matrix.one_apply] at h ⊢
    rw [← h, Fintype.sum_sigma, Fintype.sum_sigma]
    exact Equiv.sum_comp σ (fun z ↦ ∑ ij : Fin (M a z (σ y)) × Fin (M b (σ x) z),
      star (L a b (σ x) (σ y) ⟨z, ij⟩ q₁) * L a b (σ x) (σ y) ⟨z, ij⟩ q₂)
  · ext p₁ p₂
    have h := congrFun (congrFun h2 ⟨σ p₁.1, p₁.2.1, p₁.2.2⟩) ⟨σ p₂.1, p₂.2.1, p₂.2.2⟩
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, permuteMultiBlockLSymbols,
      Matrix.one_apply, seq_perm_inj] using h

/-- Relabelling the blocks of the extended coproduct `L^{ext} D^{ext}(X) K^{ext}`. -/
private theorem multiBlockExtCoprod_permute (σ : Equiv.Perm (Fin s))
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    {K' : MultiBlockLSymbolInv Nf (permuteMultiplicity σ M)}
    (hK : ∀ a b x y q p, K' a b x y q p = K a b (σ x) (σ y) q ⟨σ p.1, p.2.1, p.2.2⟩)
    {X : MultiBlockExtAlg (permuteMultiplicity σ M)} {X' : MultiBlockExtAlg M}
    (hX : ∀ (f : Fin r) (x y₁ y₂ : Fin s) (i₁ : Fin (M f (σ x) (σ y₁)))
      (i₂ : Fin (M f (σ x) (σ y₂))),
      X' f (σ x) ⟨σ y₁, i₁⟩ ⟨σ y₂, i₂⟩ = X f x ⟨y₁, i₁⟩ ⟨y₂, i₂⟩) (b c : Fin r) (x : Fin s)
    (p q : MultiBlockExtSeqIdx (permuteMultiplicity σ M) b c x) :
    multiBlockExtCoprod (permuteMultiBlockLSymbols σ L) K' X b c x p q =
      multiBlockExtCoprod L K X' b c (σ x) ⟨σ p.1, σ p.2.1, p.2.2⟩ ⟨σ q.1, σ q.2.1, q.2.2⟩ := by
  let g : MultiBlockExtFusIdx Nf (permuteMultiplicity σ M) b c x ≃
      MultiBlockExtFusIdx Nf M b c (σ x) :=
    σ.sigmaCongrLeft (β := fun z ↦ FusionActionMultiplicity Nf M b c (σ x) z)
  have hg (z y) : g ⟨z, y⟩ = ⟨σ z, y⟩ := rfl
  have h₁ (y : MultiBlockExtFusIdx Nf (permuteMultiplicity σ M) b c x) :
      multiBlockExtL (permuteMultiBlockLSymbols σ L) b c x p y =
        multiBlockExtL L b c (σ x) ⟨σ p.1, σ p.2.1, p.2.2⟩ (g y) := by
    rcases p with ⟨z, p⟩; rcases y with ⟨z', y⟩; rw [hg]
    dsimp only [multiBlockExtL]
    by_cases hz : z = z'
    · subst hz; rw [dite_eq_left rfl, dite_eq_left rfl]; rfl
    · rw [dite_eq_right hz, dite_eq_right (σ.injective.ne hz)]
  have h₂ (y y' : MultiBlockExtFusIdx Nf (permuteMultiplicity σ M) b c x) :
      multiBlockExtFusDiag Nf X b c x y y' =
        multiBlockExtFusDiag Nf X' b c (σ x) (g y) (g y') := by
    rcases y with ⟨z, f, l, μ⟩; rcases y' with ⟨z', f', l', μ'⟩; rw [hg, hg]
    dsimp only [multiBlockExtFusDiag]
    by_cases hf : f = f'
    · subst hf
      rw [dite_eq_left rfl, dite_eq_left rfl]
      exact if_congr Iff.rfl (hX f x z z' l l').symm rfl
    · rw [dite_eq_right hf, dite_eq_right hf]
  have h₃ (y : MultiBlockExtFusIdx Nf (permuteMultiplicity σ M) b c x) :
      multiBlockExtK K' b c x y q =
        multiBlockExtK K b c (σ x) (g y) ⟨σ q.1, σ q.2.1, q.2.2⟩ := by
    rcases q with ⟨z, q⟩; rcases y with ⟨z', y⟩; rw [hg]
    dsimp only [multiBlockExtK]
    by_cases hz : z' = z
    · subst hz; rw [dite_eq_left rfl, dite_eq_left rfl]; exact hK _ _ _ _ _ _
    · rw [dite_eq_right hz, dite_eq_right (σ.injective.ne hz)]
  rw [multiBlockExtCoprod, multiBlockExtCoprod, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp g, h₃]
  exact congrArg (· * _) (Finset.sum_congr rfl fun y' _ ↦ congrArg₂ (· * ·) (h₁ y') (h₂ y' y))

/-- Block permutation preserves `HasMultiBlockHaarCointegral`. -/
theorem hasMultiBlockHaarCointegral_permute (σ : Equiv.Perm (Fin s))
    {L : MultiBlockLSymbols Nf M} (hH : HasMultiBlockHaarCointegral L) :
    HasMultiBlockHaarCointegral (permuteMultiBlockLSymbols σ L) := by
  have hNim : ∀ t : Fin s, multiBlockNimVec Nf (permuteMultiplicity σ M) t =
      multiBlockNimVec Nf M (σ t) := fun t ↦ by
    simp only [multiBlockNimVec, permuteMultiplicity]
    exact Finset.sum_congr rfl fun c _ ↦
      Equiv.sum_comp σ (fun x ↦ perronFrobeniusDim Nf c * (M c x (σ t) : ℝ))
  have hWt : ∀ c x t, multiBlockWeight Nf (permuteMultiplicity σ M) c x t =
      multiBlockWeight Nf M c (σ x) (σ t) := fun c x t ↦ by
    simp only [multiBlockWeight, hNim]
  obtain ⟨hTr1, K, hLK, hKL, hCop⟩ := hH
  let K' : MultiBlockLSymbolInv Nf (permuteMultiplicity σ M) :=
    fun a b x y ↦ Matrix.of fun q p ↦ K a b (σ x) (σ y) q ⟨σ p.1, p.2.1, p.2.2⟩
  refine ⟨fun t ↦ ?_, K', fun a b x y ↦ ?_, fun a b x y ↦ ?_, fun X ↦ ?_⟩
  · have h := hTr1 (σ t)
    simp only [multiBlockBlockTrace, hWt, permuteMultiplicity] at h ⊢
    rw [← h]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Equiv.sum_comp σ (fun x ↦ (multiBlockWeight Nf M f x (σ t) : ℂ) *
      ∑ l : Fin (M f x (σ t)), (1 : MultiBlockExtAlg M) f x ⟨σ t, l⟩ ⟨σ t, l⟩)]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
    change (if (⟨t, l⟩ : (y : Fin s) × Fin (M f (σ x) (σ y))) = ⟨t, l⟩ then (1 : ℂ) else 0) =
      if (⟨σ t, l⟩ : (y : Fin s) × Fin (M f (σ x) y)) = ⟨σ t, l⟩ then 1 else 0
    simp
  · ext p₁ p₂
    have h := congrFun (congrFun (hLK a b (σ x) (σ y)) ⟨σ p₁.1, p₁.2.1, p₁.2.2⟩)
      ⟨σ p₂.1, p₂.2.1, p₂.2.2⟩
    simpa only [K', Matrix.mul_apply, Matrix.of_apply, permuteMultiBlockLSymbols, Matrix.one_apply,
      seq_perm_inj] using h
  · ext q₁ q₂
    have h := congrFun (congrFun (hKL a b (σ x) (σ y)) q₁) q₂
    simp only [K', Matrix.mul_apply, Matrix.of_apply, permuteMultiBlockLSymbols,
      Matrix.one_apply] at h ⊢
    rw [← h, Fintype.sum_sigma, Fintype.sum_sigma]
    exact Equiv.sum_comp σ (fun z ↦ ∑ ij : Fin (M a z (σ y)) × Fin (M b (σ x) z),
      K a b (σ x) (σ y) q₁ ⟨z, ij⟩ * L a b (σ x) (σ y) ⟨z, ij⟩ q₂)
  · let X' : MultiBlockExtAlg M := fun f x p q ↦
      X f (σ.symm x)
        ⟨σ.symm p.1, cast (congrArg Fin (show M f x p.1 =
          permuteMultiplicity σ M f (σ.symm x) (σ.symm p.1) by
            dsimp only [permuteMultiplicity]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])) p.2⟩
        ⟨σ.symm q.1, cast (congrArg Fin (show M f x q.1 =
          permuteMultiplicity σ M f (σ.symm x) (σ.symm q.1) by
            dsimp only [permuteMultiplicity]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])) q.2⟩
    have hX' : ∀ (f : Fin r) (x y₁ y₂ : Fin s) (i₁ : Fin (M f (σ x) (σ y₁)))
        (i₂ : Fin (M f (σ x) (σ y₂))),
        X' f (σ x) ⟨σ y₁, i₁⟩ ⟨σ y₂, i₂⟩ = X f x ⟨y₁, i₁⟩ ⟨y₂, i₂⟩ := fun f x y₁ y₂ i₁ i₂ ↦ by
      have haux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : Fin s} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
          (j₁ : Fin (M f (σ a₂) (σ b₂))) (j₂ : Fin (M f (σ a₂) (σ c₂)))
          (h1 : M f (σ a₂) (σ b₂) = permuteMultiplicity σ M f a₁ b₁)
          (h2 : M f (σ a₂) (σ c₂) = permuteMultiplicity σ M f a₁ c₁),
          X f a₁ ⟨b₁, cast (congrArg Fin h1) j₁⟩ ⟨c₁, cast (congrArg Fin h2) j₂⟩ =
            X f a₂ ⟨b₂, j₁⟩ ⟨c₂, j₂⟩ := by
        rintro _ _ _ _ _ _ rfl rfl rfl _ _ _ _; rfl
      dsimp only [X']
      exact haux (σ.symm_apply_apply x) (σ.symm_apply_apply y₁) (σ.symm_apply_apply y₂) i₁ i₂
        (by dsimp only [permuteMultiplicity]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
        (by dsimp only [permuteMultiplicity]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    funext b t p q
    have h := congrFun (congrFun (congrFun (congrFun (hCop X') b) (σ t))
      ⟨σ p.1, p.2⟩) ⟨σ q.1, q.2⟩
    have hLHS : multiBlockPartialTraceRight Nf (multiBlockExtCoprod (permuteMultiBlockLSymbols σ L)
          K' X) b t p q =
        multiBlockPartialTraceRight Nf (multiBlockExtCoprod L K X') b (σ t)
          ⟨σ p.1, p.2⟩ ⟨σ q.1, q.2⟩ := by
      simp only [multiBlockPartialTraceRight, hWt,
        multiBlockExtCoprod_permute σ (K := K) (K' := K') (fun _ _ _ _ _ _ ↦ rfl) hX']
      exact Finset.sum_congr rfl fun c _ ↦ Equiv.sum_comp σ (fun x ↦
        (multiBlockWeight Nf M c x (σ t) : ℂ) * ∑ k : Fin (M c x (σ t)),
          multiBlockExtCoprod L K X' b c x ⟨σ p.1, σ t, p.2, k⟩ ⟨σ q.1, σ t, q.2, k⟩)
    have hRHS : multiBlockDiagScalar (fun z ↦ multiBlockBlockTrace Nf z X) b t p q =
        multiBlockDiagScalar (fun z ↦ multiBlockBlockTrace Nf z X') b (σ t)
          ⟨σ p.1, p.2⟩ ⟨σ q.1, q.2⟩ := by
      simp only [multiBlockDiagScalar]
      by_cases hpq : p.1 = q.1
      · rcases p with ⟨y, i⟩; rcases q with ⟨y', j⟩; dsimp only at hpq; subst hpq
        simp only [↓reduceDIte]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, multiBlockBlockTrace, hWt]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← Equiv.sum_comp σ (fun x ↦ (multiBlockWeight Nf M f x (σ y) : ℂ) *
            ∑ l : Fin (M f x (σ y)), X' f x ⟨σ y, l⟩ ⟨σ y, l⟩)]
          refine Finset.sum_congr rfl fun x _ ↦ congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
          exact (hX' f x y y l l).symm
        · simp only [hij, ↓reduceIte]
      · have hne : σ p.1 ≠ σ q.1 := fun h0 ↦ hpq (σ.injective h0)
        simp only [hpq, hne, ↓reduceDIte]
    rw [hLHS, h, ← hRHS]

/-- A solution on a module is equivalent to a solution on any relabelling of the module. -/
theorem exists_mem_locus_permGaugeEquiv {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M₀}
    (σ : Equiv.Perm (Fin s)) (hM : M₀ = permuteMultiplicity σ M₁)
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus F) :
    ∃ L : MultiBlockLSymbols Nf M₁, L ∈ MultiBlockCoupledPentagonLocus F ∧
      MultiBlockLSymbolPermGaugeEquiv L₀ L := by
  subst hM
  have hM' : permuteMultiplicity σ.symm (permuteMultiplicity σ M₁) = M₁ := by
    funext a x y; simp [permuteMultiplicity]
  have hCast : ∀ {M' : Fin r → Fin s → Fin s → ℕ} (h : M' = M₁) (L : MultiBlockLSymbols Nf M'),
      L ∈ MultiBlockCoupledPentagonLocus F →
        (h ▸ L : MultiBlockLSymbols Nf M₁) ∈ MultiBlockCoupledPentagonLocus F ∧
          h.symm ▸ (h ▸ L : MultiBlockLSymbols Nf M₁) = L := by
    rintro _ rfl L hL; exact ⟨hL, rfl⟩
  obtain ⟨hmem, hrec⟩ := hCast hM' (permuteMultiBlockLSymbols σ.symm L₀)
    ⟨isInvertibleMultiBlockLSymbol_permute σ.symm hL₀.1,
      multiBlockCoupledPentagon_permute σ.symm hL₀.2⟩
  refine ⟨_, hmem, MultiBlockLSymbolPermGaugeEquiv.symm ⟨σ.symm, hM'.symm, ?_⟩⟩
  rw [hrec]
  exact MultiBlockLSymbolGaugeEquiv.refl _

/-- If any two solutions on a module `M` are gauge equivalent, then any two solutions on
relabellings of `M` are gauge equivalent up to a permutation of the blocks. -/
theorem multiBlockLSymbolPermGaugeEquiv_of_unique {M M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    (huniq : ∀ L L' : MultiBlockLSymbols Nf M, L ∈ MultiBlockCoupledPentagonLocus F →
      L' ∈ MultiBlockCoupledPentagonLocus F → MultiBlockLSymbolGaugeEquiv L L')
    (σ₀ σ₁ : Equiv.Perm (Fin s)) (hM₀ : M₀ = permuteMultiplicity σ₀ M)
    (hM₁ : M₁ = permuteMultiplicity σ₁ M) (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus F)
    (hL₁ : L₁ ∈ MultiBlockCoupledPentagonLocus F) : MultiBlockLSymbolPermGaugeEquiv L₀ L₁ := by
  obtain ⟨L, hL, h₀⟩ := exists_mem_locus_permGaugeEquiv σ₀ hM₀ hL₀
  obtain ⟨L', hL', h₁⟩ := exists_mem_locus_permGaugeEquiv σ₁ hM₁ hL₁
  exact h₀.trans (.trans ⟨Equiv.refl _, rfl, huniq L L' hL hL'⟩ h₁.symm)

end PermutePreservation

end MPSTensor.MPOSymmetry
