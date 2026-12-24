/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockZigzag
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockCoalgebraAntipode
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockWeakHopfAntipodeAxioms

/-!
# Antipode Intertwiner for Multi-Block Fusion Multiplicities

Uses the weak-Hopf anti-coalgebra identity `coprod_antipode` to construct the antipode
intertwiner `antipodeIntertwiner` between the fusion multiplicities `(a, b → c)` and
`(b*, a* → c*)` and proves it commutes with all multiplicity-space endomorphisms
(`antipode_intertwiner_comm`; Etingof–Nikshych–Ostrik 2005, Thm. 2.3).
-/

@[expose] public section

open MPOTensor
noncomputable section

namespace MPSTensor.MPOSymmetry
namespace MultiBlockWeakHopfData

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
variable {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

open scoped BigOperators Matrix Kronecker

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero
/-- Sequential antipode-conjugation matrix on `SequentialActionMultiplicity`. -/
def seqAntipodeConj (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    Matrix (SequentialActionMultiplicity M a b x y)
      (SequentialActionMultiplicity M (dual b) (dual a) y x) ℂ :=
  fun ⟨z₁, i₁, j₁⟩ ⟨z₂, v, u⟩ ↦
    if hz : z₁ = z₂ then
      hd.lam z₁ * multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ (hz ▸ u) *
        multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ (hz ▸ v) else 0

/-- Inverse sequential antipode-conjugation matrix. -/
def seqAntipodeConjInv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    Matrix (SequentialActionMultiplicity M (dual b) (dual a) y x)
      (SequentialActionMultiplicity M a b x y) ℂ :=
  fun ⟨z₁, v, u⟩ ⟨z₂, i₂, j₂⟩ ↦
    if hz : z₁ = z₂ then
      (hd.lam z₁)⁻¹ * hd.Ci a y z₁ u (hz ▸ i₂) * hd.Ci b z₁ x v (hz ▸ j₂) else 0

/-- `seqAntipodeConj` is block diagonal, with a scaled Kronecker product in each block. -/
theorem seqAntipodeConj_eq_blockDiagonal' (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqAntipodeConj a b x y = Matrix.blockDiagonal' fun z ↦
      hd.lam z • (multiBlockPairC hd.hN hd.hMe L a y z ⊗ₖ
        multiBlockPairC hd.hN hd.hMe L b z x).submatrix id Prod.swap := by
  ext ⟨z₁, i₁, j₁⟩ ⟨z₂, v, u⟩
  by_cases hz : z₁ = z₂
  · subst hz
    rw [Matrix.blockDiagonal'_apply_eq]
    exact (dite_eq_left rfl).trans (mul_assoc _ _ _)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hz]
    exact dite_eq_right hz

/-- `seqAntipodeConjInv` is block diagonal, with a scaled Kronecker product in each block. -/
theorem seqAntipodeConjInv_eq_blockDiagonal' (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqAntipodeConjInv a b x y = Matrix.blockDiagonal' fun z ↦
      (hd.lam z)⁻¹ • (hd.Ci a y z ⊗ₖ hd.Ci b z x).submatrix Prod.swap id := by
  ext ⟨z₁, v, u⟩ ⟨z₂, i₂, j₂⟩
  by_cases hz : z₁ = z₂
  · subst hz
    rw [Matrix.blockDiagonal'_apply_eq]
    exact (dite_eq_left rfl).trans (mul_assoc _ _ _)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hz]
    exact dite_eq_right hz

theorem seqAntipodeConj_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqAntipodeConj a b x y *ₘ hd.seqAntipodeConjInv a b x y = 1 := by
  rw [seqAntipodeConj_eq_blockDiagonal', seqAntipodeConjInv_eq_blockDiagonal',
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
  congr 1; funext z
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hd.hlam z), one_smul]
  refine (Matrix.submatrix_mul_equiv _ _ id (Equiv.prodComm _ _) id).trans ?_
  rw [← Matrix.mul_kronecker_mul, hd.hCCi, hd.hCCi, Matrix.one_kronecker_one]; rfl

theorem seqAntipodeConjInv_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqAntipodeConjInv a b x y *ₘ hd.seqAntipodeConj a b x y = 1 := by
  rw [seqAntipodeConj_eq_blockDiagonal', seqAntipodeConjInv_eq_blockDiagonal',
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
  congr 1; funext z
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (hd.hlam z), one_smul]
  refine (Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _).trans ?_
  rw [← Matrix.mul_kronecker_mul, hd.hCiC, hd.hCiC, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv (Equiv.prodComm _ _)

/-- Block-diagonal `C`-pairing matrix on `FusionActionMultiplicity`. -/
def fusPairC (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    Matrix (FusionActionMultiplicity Nf M a b x y)
      ((c : Fin r) × Fin (M (dual c) y x) × Fin (Nf a b c)) ℂ :=
  fun ⟨c₁, l₁, η₁⟩ ⟨c₂, k₂, η₂⟩ ↦
    if hc : c₁ = c₂ then if η₁ = hc ▸ η₂ then
      multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ (hc ▸ k₂) else 0 else 0

/-- Inverse block-diagonal `C`-pairing matrix on `FusionActionMultiplicity`. -/
def fusPairCi (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    Matrix ((c : Fin r) × Fin (M (dual c) y x) × Fin (Nf a b c))
      (FusionActionMultiplicity Nf M a b x y) ℂ :=
  fun ⟨c₁, k₁, η₁⟩ ⟨c₂, l₂, η₂⟩ ↦
    if hc : c₁ = c₂ then if η₁ = hc ▸ η₂ then
      hd.Ci c₁ y x k₁ (hc ▸ l₂) else 0 else 0

/-- `fusPairC` is block diagonal, with the pairing times the identity in each block. -/
theorem fusPairC_eq_blockDiagonal' (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPairC a b x y =
      Matrix.blockDiagonal' fun c ↦ multiBlockPairC hd.hN hd.hMe L c y x ⊗ₖ 1 := by
  ext ⟨c₁, l₁, η₁⟩ ⟨c₂, k₂, η₂⟩
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero]
    exact dite_eq_left rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc]
    exact dite_eq_right hc

/-- `fusPairCi` is block diagonal, with the inverse pairing times the identity in each block. -/
theorem fusPairCi_eq_blockDiagonal' (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPairCi a b x y = Matrix.blockDiagonal' fun c ↦ hd.Ci c y x ⊗ₖ 1 := by
  ext ⟨c₁, k₁, η₁⟩ ⟨c₂, l₂, η₂⟩
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero]
    exact dite_eq_left rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc]
    exact dite_eq_right hc

theorem fusPairC_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPairC a b x y *ₘ hd.fusPairCi a b x y = 1 := by
  rw [fusPairC_eq_blockDiagonal', fusPairCi_eq_blockDiagonal', ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_one]
  congr 1; funext c
  rw [← Matrix.mul_kronecker_mul, hd.hCCi, Matrix.one_mul, Matrix.one_kronecker_one]; rfl

theorem fusPairCi_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPairCi a b x y *ₘ hd.fusPairC a b x y = 1 := by
  rw [fusPairC_eq_blockDiagonal', fusPairCi_eq_blockDiagonal', ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_one]
  congr 1; funext c
  rw [← Matrix.mul_kronecker_mul, hd.hCiC, Matrix.one_mul, Matrix.one_kronecker_one]; rfl

/-- Left block-diagonal lift of multiplicity endomorphisms `Z` onto `(c, M(c*, y, x), Nf a b c)`. -/
def antipodeZL (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
    (dual : Fin r → Fin r) (a b : Fin r) (x y : Fin s)
    (Z : ∀ d : Fin r, Matrix (Fin (M d y x)) (Fin (M d y x)) ℂ) :
    Matrix ((c : Fin r) × Fin (M (dual c) y x) × Fin (Nf a b c))
      ((c : Fin r) × Fin (M (dual c) y x) × Fin (Nf a b c)) ℂ :=
  fun ⟨c₁, k₁, η₁⟩ ⟨c₂, k₂, η₂⟩ ↦
    if hc : c₁ = c₂ then if η₁ = hc ▸ η₂ then Z (dual c₁) k₁ (hc ▸ k₂) else 0 else 0

/-- Right block-diagonal lift of multiplicity endomorphisms `Z` onto
`(d, M(d, y, x), Nf b* a* d)`. -/
def antipodeZR (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
    (dual : Fin r → Fin r) (a b : Fin r) (x y : Fin s)
    (Z : ∀ d : Fin r, Matrix (Fin (M d y x)) (Fin (M d y x)) ℂ) :
    Matrix (FusionActionMultiplicity Nf M (dual b) (dual a) y x)
      (FusionActionMultiplicity Nf M (dual b) (dual a) y x) ℂ :=
  fun ⟨d₁, k₁, ν₁⟩ ⟨d₂, k₂, ν₂⟩ ↦
    if hd' : d₁ = d₂ then if ν₁ = hd' ▸ ν₂ then Z d₁ k₁ (hd' ▸ k₂) else 0 else 0

/-- Antipode intertwiner `W = fusPairCi * K * seqAntipodeConj * K_{b*,a*}ᵀ`. -/
def antipodeIntertwiner (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    Matrix ((c : Fin r) × Fin (M (dual c) y x) × Fin (Nf a b c))
      (FusionActionMultiplicity Nf M (dual b) (dual a) y x) ℂ :=
  hd.fusPairCi a b x y *ₘ K a b x y *ₘ hd.seqAntipodeConj a b x y *ₘ (K (dual b) (dual a) y x)ᵀ

/-- The block-diagonal lift of `Z` conjugated by the `C`-pairings is block diagonal, the block of
`c` being `T c = C_c Z_{c*} C_c⁻¹` times the identity on the fusion multiplicity. -/
private theorem fusPairC_mul_antipodeZL_mul_fusPairCi_apply
    (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a b : Fin r) (x y : Fin s)
    (Z : ∀ d : Fin r, Matrix (Fin (M d y x)) (Fin (M d y x)) ℂ)
    {T : ∀ c : Fin r, Fin (M c x y) → Fin (M c x y) → ℂ}
    (hT : ∀ c l₁ l₂, T c l₁ l₂ = ∑ k₂, (∑ k₁, multiBlockPairC hd.hN hd.hMe L c y x l₁ k₁ *
      Z (dual c) k₁ k₂) * hd.Ci c y x k₂ l₂) :
    ∀ p q : FusionActionMultiplicity Nf M a b x y,
      (hd.fusPairC a b x y *ₘ antipodeZL Nf M dual a b x y Z *ₘ hd.fusPairCi a b x y) p q =
        if hc : p.1 = q.1 then if p.2.2 = hc ▸ q.2.2 then
          T p.1 p.2.1 (hc ▸ q.2.1) else 0 else 0 := by
  rintro ⟨c₁, l₁, η₁⟩ ⟨c₂, l₂, η₂⟩
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, fusPairC, fusPairCi, antipodeZL]
  rw [Finset.sum_eq_single c₁ (fun c₂' _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_left
      (Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          by_cases h1 : c₁ = c'
          · subst h1; simp [Ne.symm h]
          · simp [h1]) _) (by simp)]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceDIte]
    have h1 : ∀ k₂ : Fin (M (dual c₁) y x), ∀ η' : Fin (Nf a b c₁),
        (∑ c', ∑ k₁ : Fin (M (dual c') y x), ∑ η'' : Fin (Nf a b c'),
          (if h1 : c₁ = c' then if η₁ = h1 ▸ η'' then
            multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ (h1 ▸ k₁) else 0 else 0) *
          (if h2 : c' = c₁ then if η'' = h2 ▸ η' then
            Z (dual c') k₁ (h2 ▸ k₂) else 0 else 0)) =
        if η₁ = η' then ∑ k₁ : Fin (M (dual c₁) y x),
          multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ k₁ * Z (dual c₁) k₁ k₂ else 0 :=
      fun k₂ η' ↦ by
        rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
        simp only [↓reduceDIte]
        have h2 : ∀ k₁ : Fin (M (dual c₁) y x), (∑ η'' : Fin (Nf a b c₁),
            (if η₁ = η'' then multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ k₁ else 0) *
            if η'' = η' then Z (dual c₁) k₁ k₂ else 0) =
            if η₁ = η' then multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ k₁ *
              Z (dual c₁) k₁ k₂ else 0 := fun k₁ ↦ by
          rw [Finset.sum_eq_single η₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
          by_cases hη : η₁ = η' <;> simp [hη]
        simp_rw [h2]; by_cases hη : η₁ = η' <;> simp [hη]
    simp_rw [h1]
    have h3 : ∀ k₂ : Fin (M (dual c₁) y x), (∑ η' : Fin (Nf a b c₁),
        (if η₁ = η' then ∑ k₁, multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ k₁ *
          Z (dual c₁) k₁ k₂ else 0) * if η' = η₂ then hd.Ci c₁ y x k₂ l₂ else 0) =
        if η₁ = η₂ then (∑ k₁, multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ k₁ *
          Z (dual c₁) k₁ k₂) * hd.Ci c₁ y x k₂ l₂ else 0 := fun k₂ ↦ by
      rw [Finset.sum_eq_single η₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
      by_cases hη : η₁ = η₂ <;> simp [hη]
    simp_rw [h3]
    by_cases hη : η₁ = η₂
    · subst hη
      simp only [↓reduceIte, hT]
    · simp [hη]
  · simp only [hc, ↓reduceDIte]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Entries of the swapped coproduct of antipodes `(S ⊗ S) Δᵒᵖ(Y)` on composable index pairs, as the
coproduct of `Y` conjugated by the sequential `C`-pairings. -/
private theorem antipodeSwapCoprod_apply (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (Y : MultiBlockWeakHopfAlg M) (a b : Fin r) (x y z₁ z₂ : Fin s)
    (i₁ : Fin (M a z₁ y)) (j₁ : Fin (M b x z₁)) (i₂ : Fin (M a z₂ y)) (j₂ : Fin (M b x z₂)) :
    hd.antipodeSwapCoprod Y a b (⟨z₁, y, i₁⟩, ⟨x, z₁, j₁⟩) (⟨z₂, y, i₂⟩, ⟨x, z₂, j₂⟩) =
      ∑ v₁ : Fin (M (dual b) z₁ x), ∑ u₁ : Fin (M (dual a) y z₁),
        ∑ v₂ : Fin (M (dual b) z₂ x), ∑ u₂ : Fin (M (dual a) y z₂),
          (hd.lam z₁ * multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ u₁ *
            multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ v₁) *
          hd.coprod Y (dual b) (dual a)
            (⟨z₂, x, v₂⟩, ⟨y, z₂, u₂⟩) (⟨z₁, x, v₁⟩, ⟨y, z₁, u₁⟩) *
          ((hd.lam z₂)⁻¹ * hd.Ci a y z₂ u₂ i₂ * hd.Ci b z₂ x v₂ j₂) := by
  dsimp only [antipodeSwapCoprod]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mbWeakHopfKron, antipode,
    mul_inv_cancel₀ (hd.hlam y), one_mul]
  have h1 : ∀ p q, hd.coprodCoeff Y p q *
      ((∑ u₁ : Fin (M (dual a) y z₁), ∑ u₂ : Fin (M (dual a) y z₂),
        multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ u₁ *
          mbWeakHopfUnit q (dual a) ⟨y, z₂, u₂⟩ ⟨y, z₁, u₁⟩ * hd.Ci a y z₂ u₂ i₂) *
      (hd.lam z₁ * (hd.lam z₂)⁻¹ *
        ∑ v₁ : Fin (M (dual b) z₁ x), ∑ v₂ : Fin (M (dual b) z₂ x),
          multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ v₁ *
            mbWeakHopfUnit p (dual b) ⟨z₂, x, v₂⟩ ⟨z₁, x, v₁⟩ * hd.Ci b z₂ x v₂ j₂)) =
      ∑ v₁ : Fin (M (dual b) z₁ x), ∑ u₁ : Fin (M (dual a) y z₁),
        ∑ v₂ : Fin (M (dual b) z₂ x), ∑ u₂ : Fin (M (dual a) y z₂),
          (hd.coprodCoeff Y p q *
            mbWeakHopfUnit p (dual b) ⟨z₂, x, v₂⟩ ⟨z₁, x, v₁⟩ *
            mbWeakHopfUnit q (dual a) ⟨y, z₂, u₂⟩ ⟨y, z₁, u₁⟩) *
          ((hd.lam z₁ * multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ u₁ *
            multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ v₁) *
          ((hd.lam z₂)⁻¹ * hd.Ci a y z₂ u₂ i₂ * hd.Ci b z₂ x v₂ j₂)) := fun p q ↦ by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [h1]
  have hpull2 : ∀ {ι α β γ δ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
      [Fintype δ] (g : ι → ι → α → β → γ → δ → ℂ),
      (∑ p, ∑ q, ∑ a, ∑ b, ∑ c, ∑ d, g p q a b c d) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, g p q a b c d := fun g ↦ by
    have hs : ∀ p, (∑ q, ∑ a, ∑ b, ∑ c, ∑ d, g p q a b c d) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ q, g p q a b c d := fun _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))
    simp_rw [hs]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))
  rw [hpull2]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun u₁ _ ↦
    Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
  simp_rw [← Finset.sum_mul]
  rw [hd.sum_coprodCoeff_unit_mul]; ring

/-- The antipode intertwiner commutes with all multiplicity-space endomorphisms. -/
theorem antipode_intertwiner_comm (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s)
    (Z : ∀ d : Fin r, Matrix (Fin (M d y x)) (Fin (M d y x)) ℂ) :
    antipodeZL Nf M dual a b x y Z *ₘ hd.antipodeIntertwiner a b x y =
      hd.antipodeIntertwiner a b x y *ₘ antipodeZR Nf M dual a b x y Z := by
  let W := hd.antipodeIntertwiner a b x y
  let ZL := antipodeZL Nf M dual a b x y Z
  let ZR := antipodeZR Nf M dual a b x y Z
  change ZL *ₘ W = W *ₘ ZR
  let Y : MultiBlockWeakHopfAlg M := fun d ⟨y₁, x₁, k₁⟩ ⟨y₂, x₂, k₂⟩ ↦
    if hy : y₁ = y ∧ x₁ = x ∧ y₂ = y ∧ x₂ = x then
      (Z d)ᵀ (hy.1 ▸ hy.2.1 ▸ k₁) (hy.2.2.1 ▸ hy.2.2.2 ▸ k₂) else 0
  have hL_eq : L a b x y *ₘ hd.fusPairC a b x y *ₘ ZL *ₘ hd.fusPairCi a b x y *ₘ K a b x y =
      hd.seqAntipodeConj a b x y *ₘ (K (dual b) (dual a) y x)ᵀ *ₘ ZR *ₘ
        (L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y := by
    ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
    have hCA := congrFun (congrFun (hd.coprod_antipode Y a b)
      (⟨z₁, y, i₁⟩, ⟨x, z₁, j₁⟩)) (⟨z₂, y, i₂⟩, ⟨x, z₂, j₂⟩)
    have hLHS : hd.coprod (hd.antipode Y) a b (⟨z₁, y, i₁⟩, ⟨x, z₁, j₁⟩)
        (⟨z₂, y, i₂⟩, ⟨x, z₂, j₂⟩) =
        (L a b x y *ₘ hd.fusPairC a b x y *ₘ ZL *ₘ hd.fusPairCi a b x y *ₘ K a b x y)
          ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩ := by
      have hMid : ∀ (p q : FusionActionMultiplicity Nf M a b x y),
          (hd.fusPairC a b x y *ₘ ZL *ₘ hd.fusPairCi a b x y) p q =
            if hc : p.1 = q.1 then if p.2.2 = hc ▸ q.2.2 then
              hd.antipode Y p.1 ⟨x, y, p.2.1⟩ ⟨x, y, hc ▸ q.2.1⟩ else 0 else 0 :=
        hd.fusPairC_mul_antipodeZL_mul_fusPairCi_apply a b x y Z
          (T := fun c l₁ l₂ ↦ hd.antipode Y c ⟨x, y, l₁⟩ ⟨x, y, l₂⟩) fun c l₁ l₂ ↦ by
          simp only [antipode, Y, and_self, ↓reduceDIte, Matrix.transpose_apply,
            mul_inv_cancel₀ (hd.hlam y), one_mul, Finset.sum_mul]
          exact Finset.sum_comm
      have hassoc : L a b x y *ₘ hd.fusPairC a b x y *ₘ ZL *ₘ hd.fusPairCi a b x y *ₘ K a b x y =
          L a b x y *ₘ (hd.fusPairC a b x y *ₘ ZL *ₘ hd.fusPairCi a b x y) *ₘ K a b x y := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply (M := L a b x y), hMid]
      simp only [coprod, ↓reduceDIte, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      have hcol : ∀ l₂ : Fin (M c x y), (∑ c', ∑ l₁', ∑ η',
          L a b x y ⟨z₁, i₁, j₁⟩ ⟨c', l₁', η'⟩ *
            (if hc : c' = c then if η' = hc ▸ η then
              hd.antipode Y c' ⟨x, y, l₁'⟩ ⟨x, y, hc ▸ l₂⟩ else 0 else 0)) =
          ∑ l₁ : Fin (M c x y), L a b x y ⟨z₁, i₁, j₁⟩ ⟨c, l₁, η⟩ *
            hd.antipode Y c ⟨x, y, l₁⟩ ⟨x, y, l₂⟩ := fun l₂ ↦ by
        rw [Finset.sum_eq_single c (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.sum_eq_single η (fun _ _ h ↦ by simp [h]) (by simp)]
        simp
      simp_rw [hcol, Finset.sum_mul]; exact Finset.sum_comm
    have hRHS : hd.antipodeSwapCoprod Y a b (⟨z₁, y, i₁⟩, ⟨x, z₁, j₁⟩)
        (⟨z₂, y, i₂⟩, ⟨x, z₂, j₂⟩) =
        (hd.seqAntipodeConj a b x y *ₘ (K (dual b) (dual a) y x)ᵀ *ₘ ZR *ₘ
          (L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y)
          ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩ := by
      have hEval : ∀ (v₁ : Fin (M (dual b) z₁ x)) (u₁ : Fin (M (dual a) y z₁))
          (v₂ : Fin (M (dual b) z₂ x)) (u₂ : Fin (M (dual a) y z₂)),
          hd.coprod Y (dual b) (dual a) (⟨z₂, x, v₂⟩, ⟨y, z₂, u₂⟩) (⟨z₁, x, v₁⟩, ⟨y, z₁, u₁⟩) =
            ((K (dual b) (dual a) y x)ᵀ *ₘ ZR *ₘ (L (dual b) (dual a) y x)ᵀ)
              ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩ := fun v₁ u₁ v₂ u₂ ↦ by
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
        simp only [coprod, ↓reduceDIte, Fintype.sum_sigma, Fintype.sum_prod_type,
          Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hcol : ∀ k₁ : Fin (M d y x), (∑ d', ∑ k₂', ∑ ν',
            K (dual b) (dual a) y x ⟨d', k₂', ν'⟩ ⟨z₁, v₁, u₁⟩ * ZR ⟨d', k₂', ν'⟩ ⟨d, k₁, ν⟩) =
            ∑ k₂ : Fin (M d y x), K (dual b) (dual a) y x ⟨d, k₂, ν⟩ ⟨z₁, v₁, u₁⟩ *
              Z d k₂ k₁ := fun k₁ ↦ by
          rw [Finset.sum_eq_single d (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [ZR, antipodeZR, h]) (by simp)]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [Finset.sum_eq_single ν (fun _ _ h ↦ by simp [ZR, antipodeZR, h]) (by simp)]
          simp [ZR, antipodeZR]
        simp_rw [hcol]
        simp only [Finset.sum_mul, Y, and_self, ↓reduceDIte, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [antipodeSwapCoprod_apply]; simp_rw [hEval]
      have hassoc : hd.seqAntipodeConj a b x y *ₘ (K (dual b) (dual a) y x)ᵀ *ₘ ZR *ₘ
          (L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y =
          hd.seqAntipodeConj a b x y *ₘ
            ((K (dual b) (dual a) y x)ᵀ *ₘ ZR *ₘ (L (dual b) (dual a) y x)ᵀ) *ₘ
            hd.seqAntipodeConjInv a b x y := by simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply (M := hd.seqAntipodeConj a b x y)]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, seqAntipodeConj, seqAntipodeConjInv]
      rw [Finset.sum_eq_single z₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)]
      simp only [↓reduceDIte]
      have h1 : ∀ v₂ u₂, (∑ z', ∑ v₁ : Fin (M (dual b) z' x), ∑ u₁ : Fin (M (dual a) y z'),
          (if hz : z₁ = z' then hd.lam z₁ * multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ (hz ▸ u₁) *
            multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ (hz ▸ v₁) else 0) *
          ((K (dual b) (dual a) y x)ᵀ *ₘ ZR *ₘ (L (dual b) (dual a) y x)ᵀ)
            ⟨z', v₁, u₁⟩ ⟨z₂, v₂, u₂⟩) =
          ∑ v₁, ∑ u₁, hd.lam z₁ * multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ u₁ *
            multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ v₁ *
            ((K (dual b) (dual a) y x)ᵀ *ₘ ZR *ₘ (L (dual b) (dual a) y x)ᵀ)
              ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩ := fun v₂ u₂ ↦ by
        rw [Finset.sum_eq_single z₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
        simp only [↓reduceDIte]
      simp_rw [h1, Finset.sum_mul]
      refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans ?_
      exact Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [← hLHS, hCA, hRHS]
  have hW_id : hd.fusPairCi a b x y *ₘ K a b x y *ₘ
      (L a b x y *ₘ hd.fusPairC a b x y *ₘ ZL *ₘ hd.fusPairCi a b x y *ₘ K a b x y) *ₘ
      hd.seqAntipodeConj a b x y *ₘ (K (dual b) (dual a) y x)ᵀ = ZL *ₘ W := by
    dsimp only [W, antipodeIntertwiner]
    calc _ = (hd.fusPairCi a b x y *ₘ ((K a b x y *ₘ L a b x y) *ₘ hd.fusPairC a b x y)) *ₘ ZL *ₘ
            (hd.fusPairCi a b x y *ₘ K a b x y *ₘ hd.seqAntipodeConj a b x y *ₘ
              (K (dual b) (dual a) y x)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = ZL *ₘ (hd.fusPairCi a b x y *ₘ K a b x y *ₘ hd.seqAntipodeConj a b x y *ₘ
            (K (dual b) (dual a) y x)ᵀ) := by
          rw [hd.hKL, Matrix.one_mul, hd.fusPairCi_mul, Matrix.one_mul]
  have hW_id2 : hd.fusPairCi a b x y *ₘ K a b x y *ₘ
      (hd.seqAntipodeConj a b x y *ₘ (K (dual b) (dual a) y x)ᵀ *ₘ ZR *ₘ
        (L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y) *ₘ
      hd.seqAntipodeConj a b x y *ₘ (K (dual b) (dual a) y x)ᵀ = W *ₘ ZR := by
    dsimp only [W, antipodeIntertwiner]
    have hLTKT : (L (dual b) (dual a) y x)ᵀ *ₘ (K (dual b) (dual a) y x)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hd.hKL, Matrix.transpose_one]
    calc _ = (hd.fusPairCi a b x y *ₘ K a b x y *ₘ hd.seqAntipodeConj a b x y *ₘ
              (K (dual b) (dual a) y x)ᵀ) *ₘ ZR *ₘ
            ((L (dual b) (dual a) y x)ᵀ *ₘ
              ((hd.seqAntipodeConjInv a b x y *ₘ hd.seqAntipodeConj a b x y) *ₘ
                (K (dual b) (dual a) y x)ᵀ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hd.seqAntipodeConjInv_mul, Matrix.one_mul, hLTKT, Matrix.mul_one]
  rw [← hW_id, hL_eq, hW_id2]

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
