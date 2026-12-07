/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockAntipodeIntertwiner

/-!
# Duality Trace Identity for the Double-Dual Intertwiner `Φ_{a,b}^c`

Inverts `antipodeIntertwiner`, applies Schur's lemma to block-diagonalize it across multiplicity
blocks, conjugates the pivotal coproduct identity `pivotal_coprod_eq`, and proves the duality trace
identity `Tr(Φ_{a,b}^c) = Tr((Φ_{b*,a*}^{c*})⁻¹)` (Etingof–Nikshych–Ostrik 2005, Thm. 2.3).
-/

open MPOTensor MPSTensor
open scoped BigOperators Matrix

noncomputable section

namespace MPSTensor.MPOSymmetry
namespace MultiBlockWeakHopfData

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
variable {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

/-- Explicit inverse of `antipodeIntertwiner`. -/
def antipodeIntertwinerInv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    Matrix (FusionActionMultiplicity Nf M (dual b) (dual a) y x)
      ((c : Fin r) × Fin (M (dual c) y x) × Fin (Nf a b c)) ℂ :=
  (L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y *ₘ L a b x y *ₘ hd.fusPairC a b x y

theorem antipodeIntertwiner_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.antipodeIntertwiner a b x y *ₘ hd.antipodeIntertwinerInv a b x y = 1 := by
  dsimp only [antipodeIntertwiner, antipodeIntertwinerInv]
  have hKT_LT : (K (dual b) (dual a) y x)ᵀ *ₘ (L (dual b) (dual a) y x)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hd.hLK, Matrix.transpose_one]
  calc (hd.fusPairCi a b x y *ₘ K a b x y *ₘ hd.seqAntipodeConj a b x y *ₘ
          (K (dual b) (dual a) y x)ᵀ) *ₘ
        ((L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y *ₘ
          L a b x y *ₘ hd.fusPairC a b x y)
      = hd.fusPairCi a b x y *ₘ (K a b x y *ₘ (hd.seqAntipodeConj a b x y *ₘ
          (((K (dual b) (dual a) y x)ᵀ *ₘ (L (dual b) (dual a) y x)ᵀ) *ₘ
            hd.seqAntipodeConjInv a b x y)) *ₘ L a b x y) *ₘ hd.fusPairC a b x y := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hKT_LT, Matrix.one_mul, hd.seqAntipodeConj_mul_inv, Matrix.mul_one,
          hd.hKL, Matrix.mul_one, hd.fusPairCi_mul]

theorem antipodeIntertwinerInv_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.antipodeIntertwinerInv a b x y *ₘ hd.antipodeIntertwiner a b x y = 1 := by
  dsimp only [antipodeIntertwiner, antipodeIntertwinerInv]
  have hLT_KT : (L (dual b) (dual a) y x)ᵀ *ₘ (K (dual b) (dual a) y x)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hd.hKL, Matrix.transpose_one]
  calc ((L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y *ₘ
          L a b x y *ₘ hd.fusPairC a b x y) *ₘ
        (hd.fusPairCi a b x y *ₘ K a b x y *ₘ hd.seqAntipodeConj a b x y *ₘ
          (K (dual b) (dual a) y x)ᵀ)
      = (L (dual b) (dual a) y x)ᵀ *ₘ (hd.seqAntipodeConjInv a b x y *ₘ
          (L a b x y *ₘ ((hd.fusPairC a b x y *ₘ hd.fusPairCi a b x y) *ₘ K a b x y)) *ₘ
          hd.seqAntipodeConj a b x y) *ₘ (K (dual b) (dual a) y x)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hd.fusPairC_mul_inv, Matrix.one_mul, hd.hLK, Matrix.mul_one,
          hd.seqAntipodeConjInv_mul, Matrix.mul_one, hLT_KT]

private def dualPivotalPhiL (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    Matrix ((c : Fin r) × Fin (M (dual c) y x) × Fin (Nf a b c))
      ((c : Fin r) × Fin (M (dual c) y x) × Fin (Nf a b c)) ℂ :=
  fun ⟨c₁, k₁, η₁⟩ ⟨c₂, k₂, η₂⟩ ↦
    if hc : c₁ = c₂ then
      (hd.pivotalMatInv (dual c₁) y x)ᵀ k₁ (hc ▸ k₂) *
        doubleDualPhi hd.hN F a b c₁ η₁ (hc ▸ η₂) else 0

private def dualPivotalPhiR (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    Matrix (FusionActionMultiplicity Nf M (dual b) (dual a) y x)
      (FusionActionMultiplicity Nf M (dual b) (dual a) y x) ℂ :=
  fun ⟨d₁, k₁, ν₁⟩ ⟨d₂, k₂, ν₂⟩ ↦
    if hd' : d₁ = d₂ then
      (hd.pivotalMatInv d₁ y x)ᵀ k₁ (hd' ▸ k₂) *
        (hd.doubleDualPhiInv (dual b) (dual a) d₁)ᵀ ν₁ (hd' ▸ ν₂) else 0

private theorem fusPairC_conj_fusPivotalPhiMat (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPairCi a b x y *ₘ hd.fusPivotalPhiMat a b x y *ₘ hd.fusPairC a b x y =
      hd.dualPivotalPhiL a b x y := by
  ext ⟨c₁, k₁, η₁⟩ ⟨c₂, k₂, η₂⟩
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, fusPairCi, fusPairC,
    fusPivotalPhiMat, dualPivotalPhiL]
  rw [Finset.sum_eq_single c₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceDIte]
    have h1 : ∀ l₂ η', (∑ c', ∑ l₁', ∑ η'',
        (if h1 : c₁ = c' then if η₁ = h1 ▸ η'' then hd.Ci c₁ y x k₁ (h1 ▸ l₁') else 0 else 0) *
        (if h2 : c' = c₁ then hd.pivotalMat c' x y l₁' (h2 ▸ l₂) *
          doubleDualPhi hd.hN F a b c' η'' (h2 ▸ η') else 0)) =
        (∑ l₁, hd.Ci c₁ y x k₁ l₁ * hd.pivotalMat c₁ x y l₁ l₂) *
          doubleDualPhi hd.hN F a b c₁ η₁ η' := fun l₂ η' ↦ by
      rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
      simp only [↓reduceDIte]
      have h2 : ∀ l₁, (∑ η'', (if η₁ = η'' then hd.Ci c₁ y x k₁ l₁ else 0) *
          (hd.pivotalMat c₁ x y l₁ l₂ * doubleDualPhi hd.hN F a b c₁ η'' η')) =
          hd.Ci c₁ y x k₁ l₁ * hd.pivotalMat c₁ x y l₁ l₂ *
            doubleDualPhi hd.hN F a b c₁ η₁ η' := fun l₁ ↦ by
        rw [Finset.sum_eq_single η₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
        simp only [↓reduceIte]; ring
      simp_rw [h2, ← Finset.sum_mul]
    simp_rw [h1]
    have h3 : ∀ l₂, (∑ η', (∑ l₁, hd.Ci c₁ y x k₁ l₁ * hd.pivotalMat c₁ x y l₁ l₂) *
        doubleDualPhi hd.hN F a b c₁ η₁ η' *
        if η' = η₂ then multiBlockPairC hd.hN hd.hMe L c₁ y x l₂ k₂ else 0) =
        (∑ l₁, hd.Ci c₁ y x k₁ l₁ * hd.pivotalMat c₁ x y l₁ l₂) *
          multiBlockPairC hd.hN hd.hMe L c₁ y x l₂ k₂ *
          doubleDualPhi hd.hN F a b c₁ η₁ η₂ := fun l₂ ↦ by
      rw [Finset.sum_eq_single η₂ (fun _ _ h ↦ by simp [h]) (by simp)]
      simp only [↓reduceIte]; ring
    simp_rw [h3, ← Finset.sum_mul]
    congr 1
    have hconj : hd.Ci c₁ y x *ₘ hd.pivotalMat c₁ x y *ₘ multiBlockPairC hd.hN hd.hMe L c₁ y x =
        (hd.pivotalMatInv (dual c₁) y x)ᵀ := by
      rw [← hd.pivotalMatInv_dual_conj c₁ x y]
      calc hd.Ci c₁ y x *ₘ (multiBlockPairC hd.hN hd.hMe L c₁ y x *ₘ
              (hd.pivotalMatInv (dual c₁) y x)ᵀ *ₘ hd.Ci c₁ y x) *ₘ
              multiBlockPairC hd.hN hd.hMe L c₁ y x
          = (hd.Ci c₁ y x *ₘ multiBlockPairC hd.hN hd.hMe L c₁ y x) *ₘ
              (hd.pivotalMatInv (dual c₁) y x)ᵀ *ₘ
              (hd.Ci c₁ y x *ₘ multiBlockPairC hd.hN hd.hMe L c₁ y x) := by
            simp only [Matrix.mul_assoc]
        _ = (hd.pivotalMatInv (dual c₁) y x)ᵀ := by
            rw [hd.hCiC, Matrix.one_mul, Matrix.mul_one]
    have he := congrFun (congrFun hconj k₁) k₂
    rw [Matrix.mul_apply] at he; simp_rw [Matrix.mul_apply] at he; exact he
  · simp only [hc, ↓reduceDIte]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_left
      (Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        by_cases h1 : c₁ = c'
        · subst h1; simp [hc]
        · simp [h1]) _

private theorem seqAntipodeConj_conj_seqPivotalMat (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqAntipodeConjInv a b x y *ₘ hd.seqPivotalMat a b x y *ₘ hd.seqAntipodeConj a b x y =
      fun ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩ ↦
        if hz : z₁ = z₂ then
          (hd.pivotalMatInv (dual b) z₁ x)ᵀ v₁ (hz ▸ v₂) *
            (hd.pivotalMatInv (dual a) y z₁)ᵀ u₁ (hz ▸ u₂) else 0 := by
  ext ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, seqAntipodeConj, seqAntipodeConjInv,
    seqPivotalMat]
  rw [Finset.sum_eq_single z₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)]
  by_cases hz : z₁ = z₂
  · subst hz; simp only [↓reduceDIte]
    have h1 : ∀ i₂ j₂, (∑ z', ∑ i₁', ∑ j₁',
        (if h1 : z₁ = z' then (hd.lam z₁)⁻¹ * hd.Ci a y z₁ u₁ (h1 ▸ i₁') *
          hd.Ci b z₁ x v₁ (h1 ▸ j₁') else 0) *
        (if h2 : z' = z₁ then hd.pivotalMat a z' y i₁' (h2 ▸ i₂) *
          hd.pivotalMat b x z' j₁' (h2 ▸ j₂) else 0)) =
        (hd.lam z₁)⁻¹ * (∑ i₁, hd.Ci a y z₁ u₁ i₁ * hd.pivotalMat a z₁ y i₁ i₂) *
          (∑ j₁, hd.Ci b z₁ x v₁ j₁ * hd.pivotalMat b x z₁ j₁ j₂) := fun i₂ j₂ ↦ by
      rw [Finset.sum_eq_single z₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
      simp only [↓reduceDIte, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [h1]
    have h2 : (∑ i₂, ∑ j₂, (hd.lam z₁)⁻¹ *
        (∑ i₁, hd.Ci a y z₁ u₁ i₁ * hd.pivotalMat a z₁ y i₁ i₂) *
        (∑ j₁, hd.Ci b z₁ x v₁ j₁ * hd.pivotalMat b x z₁ j₁ j₂) *
        (hd.lam z₁ * multiBlockPairC hd.hN hd.hMe L a y z₁ i₂ u₂ *
          multiBlockPairC hd.hN hd.hMe L b z₁ x j₂ v₂)) =
        (hd.Ci b z₁ x *ₘ hd.pivotalMat b x z₁ *ₘ multiBlockPairC hd.hN hd.hMe L b z₁ x) v₁ v₂ *
        (hd.Ci a y z₁ *ₘ hd.pivotalMat a z₁ y *ₘ
          multiBlockPairC hd.hN hd.hMe L a y z₁) u₁ u₂ := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hl : (hd.lam z₁)⁻¹ * hd.lam z₁ = 1 := inv_mul_cancel₀ (hd.hlam z₁)
      linear_combination (∑ i₁, hd.Ci a y z₁ u₁ i₁ * hd.pivotalMat a z₁ y i₁ i₂) *
        (∑ j₁, hd.Ci b z₁ x v₁ j₁ * hd.pivotalMat b x z₁ j₁ j₂) *
        multiBlockPairC hd.hN hd.hMe L a y z₁ i₂ u₂ *
        multiBlockPairC hd.hN hd.hMe L b z₁ x j₂ v₂ * hl
    rw [h2]
    have hcb : hd.Ci b z₁ x *ₘ hd.pivotalMat b x z₁ *ₘ multiBlockPairC hd.hN hd.hMe L b z₁ x =
        (hd.pivotalMatInv (dual b) z₁ x)ᵀ := by
      rw [← hd.pivotalMatInv_dual_conj b x z₁]
      calc hd.Ci b z₁ x *ₘ (multiBlockPairC hd.hN hd.hMe L b z₁ x *ₘ
              (hd.pivotalMatInv (dual b) z₁ x)ᵀ *ₘ hd.Ci b z₁ x) *ₘ
              multiBlockPairC hd.hN hd.hMe L b z₁ x
          = (hd.Ci b z₁ x *ₘ multiBlockPairC hd.hN hd.hMe L b z₁ x) *ₘ
              (hd.pivotalMatInv (dual b) z₁ x)ᵀ *ₘ
              (hd.Ci b z₁ x *ₘ multiBlockPairC hd.hN hd.hMe L b z₁ x) := by
            simp only [Matrix.mul_assoc]
        _ = (hd.pivotalMatInv (dual b) z₁ x)ᵀ := by
            rw [hd.hCiC, Matrix.one_mul, Matrix.mul_one]
    have hca : hd.Ci a y z₁ *ₘ hd.pivotalMat a z₁ y *ₘ multiBlockPairC hd.hN hd.hMe L a y z₁ =
        (hd.pivotalMatInv (dual a) y z₁)ᵀ := by
      rw [← hd.pivotalMatInv_dual_conj a z₁ y]
      calc hd.Ci a y z₁ *ₘ (multiBlockPairC hd.hN hd.hMe L a y z₁ *ₘ
              (hd.pivotalMatInv (dual a) y z₁)ᵀ *ₘ hd.Ci a y z₁) *ₘ
              multiBlockPairC hd.hN hd.hMe L a y z₁
          = (hd.Ci a y z₁ *ₘ multiBlockPairC hd.hN hd.hMe L a y z₁) *ₘ
              (hd.pivotalMatInv (dual a) y z₁)ᵀ *ₘ
              (hd.Ci a y z₁ *ₘ multiBlockPairC hd.hN hd.hMe L a y z₁) := by
            simp only [Matrix.mul_assoc]
        _ = (hd.pivotalMatInv (dual a) y z₁)ᵀ := by
            rw [hd.hCiC, Matrix.one_mul, Matrix.mul_one]
    rw [hcb, hca]
  · simp only [hz, ↓reduceDIte]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_left
      (Finset.sum_eq_zero fun z' _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        by_cases h1 : z₁ = z'
        · subst h1; simp [hz]
        · simp [h1]) _

private theorem antipodeIntertwiner_conj_pivotal (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.antipodeIntertwinerInv a b x y *ₘ hd.dualPivotalPhiL a b x y *ₘ
        hd.antipodeIntertwiner a b x y =
      hd.dualPivotalPhiR a b x y := by
  have hMR_eq : (L (dual b) (dual a) y x)ᵀ *ₘ
      (hd.seqAntipodeConjInv a b x y *ₘ hd.seqPivotalMat a b x y *ₘ hd.seqAntipodeConj a b x y) *ₘ
      (K (dual b) (dual a) y x)ᵀ = hd.dualPivotalPhiR a b x y := by
    have hDualPiv := hd.pivotal_coprod_eq (dual b) (dual a) y x
    let Sinv : Matrix (SequentialActionMultiplicity M (dual b) (dual a) y x)
        (SequentialActionMultiplicity M (dual b) (dual a) y x) ℂ :=
      fun ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩ ↦ if hz : z₁ = z₂ then
        hd.pivotalMatInv (dual b) z₁ x v₁ (hz ▸ v₂) *
          hd.pivotalMatInv (dual a) y z₁ u₁ (hz ▸ u₂) else 0
    have hInv : K (dual b) (dual a) y x *ₘ Sinv *ₘ L (dual b) (dual a) y x =
        (hd.dualPivotalPhiR a b x y)ᵀ := by
      have hSinv : hd.seqPivotalMat (dual b) (dual a) y x *ₘ Sinv = 1 := by
        ext ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩
        rw [Matrix.mul_apply]; simp only [Fintype.sum_sigma, Fintype.sum_prod_type, seqPivotalMat,
          Sinv, Matrix.one_apply]
        rw [Finset.sum_eq_single z₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
        by_cases hz : z₁ = z₂
        · subst hz; simp only [↓reduceDIte]
          have hp : (∑ v', ∑ u', hd.pivotalMat (dual b) z₁ x v₁ v' *
              hd.pivotalMat (dual a) y z₁ u₁ u' *
              (hd.pivotalMatInv (dual b) z₁ x v' v₂ * hd.pivotalMatInv (dual a) y z₁ u' u₂)) =
              (hd.pivotalMat (dual b) z₁ x *ₘ hd.pivotalMatInv (dual b) z₁ x) v₁ v₂ *
              (hd.pivotalMat (dual a) y z₁ *ₘ hd.pivotalMatInv (dual a) y z₁) u₁ u₂ := by
            rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring)
          rw [hp, hd.pivotalMat_mul_inv, hd.pivotalMat_mul_inv]
          by_cases hv : v₁ = v₂ <;> by_cases hu : u₁ = u₂ <;> simp [Matrix.one_apply, hv, hu]
        · simp [hz]
      have hMinv : hd.fusPivotalPhiMat (dual b) (dual a) y x *ₘ
          (hd.dualPivotalPhiR a b x y)ᵀ = 1 := by
        ext ⟨d₁, k₁, ν₁⟩ ⟨d₂, k₂, ν₂⟩
        rw [Matrix.mul_apply]
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type, fusPivotalPhiMat,
          Matrix.transpose_apply, Matrix.one_apply]
        simp only [dualPivotalPhiR, Matrix.transpose_apply]
        rw [Finset.sum_eq_single d₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
        by_cases hd' : d₁ = d₂
        · subst hd'; simp only [↓reduceDIte]
          have hp : (∑ k', ∑ ν', hd.pivotalMat d₁ y x k₁ k' *
              doubleDualPhi hd.hN F (dual b) (dual a) d₁ ν₁ ν' *
              (hd.pivotalMatInv d₁ y x k' k₂ *
                hd.doubleDualPhiInv (dual b) (dual a) d₁ ν' ν₂)) =
              (hd.pivotalMat d₁ y x *ₘ hd.pivotalMatInv d₁ y x) k₁ k₂ *
              (doubleDualPhi hd.hN F (dual b) (dual a) d₁ *ₘ
                hd.doubleDualPhiInv (dual b) (dual a) d₁) ν₁ ν₂ := by
            rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring)
          rw [hp, hd.pivotalMat_mul_inv, hd.doubleDualPhi_mul_inv]
          by_cases hk : k₁ = k₂ <;> by_cases hν : ν₁ = ν₂ <;> simp [Matrix.one_apply, hk, hν]
        · simp [hd', Ne.symm hd']
      have h1 : (K (dual b) (dual a) y x *ₘ Sinv *ₘ L (dual b) (dual a) y x) =
          (K (dual b) (dual a) y x *ₘ Sinv *ₘ L (dual b) (dual a) y x) *ₘ
            (hd.fusPivotalPhiMat (dual b) (dual a) y x *ₘ (hd.dualPivotalPhiR a b x y)ᵀ) := by
        rw [hMinv, Matrix.mul_one]
      have h2 : K (dual b) (dual a) y x *ₘ hd.seqPivotalMat (dual b) (dual a) y x *ₘ
          L (dual b) (dual a) y x = hd.fusPivotalPhiMat (dual b) (dual a) y x := by
        rw [← hDualPiv]
        calc K (dual b) (dual a) y x *ₘ
              (L (dual b) (dual a) y x *ₘ hd.fusPivotalPhiMat (dual b) (dual a) y x *ₘ
                K (dual b) (dual a) y x) *ₘ L (dual b) (dual a) y x
            = (K (dual b) (dual a) y x *ₘ L (dual b) (dual a) y x) *ₘ
                hd.fusPivotalPhiMat (dual b) (dual a) y x *ₘ
                (K (dual b) (dual a) y x *ₘ L (dual b) (dual a) y x) := by
              simp only [Matrix.mul_assoc]
          _ = hd.fusPivotalPhiMat (dual b) (dual a) y x := by
              rw [hd.hKL, Matrix.one_mul, Matrix.mul_one]
      have h3 : (K (dual b) (dual a) y x *ₘ Sinv *ₘ L (dual b) (dual a) y x) *ₘ
          hd.fusPivotalPhiMat (dual b) (dual a) y x = 1 := by
        rw [← h2]
        calc (K (dual b) (dual a) y x *ₘ Sinv *ₘ L (dual b) (dual a) y x) *ₘ
              (K (dual b) (dual a) y x *ₘ hd.seqPivotalMat (dual b) (dual a) y x *ₘ
                L (dual b) (dual a) y x)
            = K (dual b) (dual a) y x *ₘ Sinv *ₘ
                ((L (dual b) (dual a) y x *ₘ K (dual b) (dual a) y x) *ₘ
                  hd.seqPivotalMat (dual b) (dual a) y x) *ₘ L (dual b) (dual a) y x := by
              simp only [Matrix.mul_assoc]
          _ = K (dual b) (dual a) y x *ₘ (Sinv *ₘ hd.seqPivotalMat (dual b) (dual a) y x) *ₘ
                L (dual b) (dual a) y x := by
              rw [hd.hLK, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by
            have hSinv2 : Sinv *ₘ hd.seqPivotalMat (dual b) (dual a) y x = 1 := by
              ext ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩
              rw [Matrix.mul_apply]; simp only [Fintype.sum_sigma, Fintype.sum_prod_type,
                seqPivotalMat, Sinv, Matrix.one_apply]
              rw [Finset.sum_eq_single z₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
              by_cases hz : z₁ = z₂
              · subst hz; simp only [↓reduceDIte]
                have hp : (∑ v', ∑ u', hd.pivotalMatInv (dual b) z₁ x v₁ v' *
                    hd.pivotalMatInv (dual a) y z₁ u₁ u' *
                    (hd.pivotalMat (dual b) z₁ x v' v₂ * hd.pivotalMat (dual a) y z₁ u' u₂)) =
                    (hd.pivotalMatInv (dual b) z₁ x *ₘ hd.pivotalMat (dual b) z₁ x) v₁ v₂ *
                    (hd.pivotalMatInv (dual a) y z₁ *ₘ hd.pivotalMat (dual a) y z₁) u₁ u₂ := by
                  rw [Matrix.mul_apply, Matrix.mul_apply]
                  simp only [Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
                    Finset.sum_congr rfl fun _ _ ↦ by ring)
                rw [hp, hd.pivotalMatInv_mul, hd.pivotalMatInv_mul]
                by_cases hv : v₁ = v₂ <;> by_cases hu : u₁ = u₂ <;> simp [Matrix.one_apply, hv, hu]
              · simp [hz]
            rw [hSinv2, Matrix.mul_one, hd.hKL]
      rw [h1, ← Matrix.mul_assoc, h3, Matrix.one_mul]
    have hT := congrArg Matrix.transpose hInv
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at hT
    rw [hd.seqAntipodeConj_conj_seqPivotalMat a b x y]
    have hST : (fun ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩ ↦
        if hz : z₁ = z₂ then
          (hd.pivotalMatInv (dual b) z₁ x)ᵀ v₁ (hz ▸ v₂) *
            (hd.pivotalMatInv (dual a) y z₁)ᵀ u₁ (hz ▸ u₂) else 0) = Sinvᵀ := by
      ext ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩
      rw [Matrix.transpose_apply]
      by_cases hz : z₁ = z₂
      · subst hz; simp [Sinv]
      · simp [Sinv, hz, Ne.symm hz]
    rw [hST, Matrix.mul_assoc]; exact hT
  rw [← hd.fusPairC_conj_fusPivotalPhiMat a b x y, ← hMR_eq]
  dsimp only [antipodeIntertwiner, antipodeIntertwinerInv]
  calc ((L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y *ₘ L a b x y *ₘ
          hd.fusPairC a b x y) *ₘ
        (hd.fusPairCi a b x y *ₘ hd.fusPivotalPhiMat a b x y *ₘ hd.fusPairC a b x y) *ₘ
        (hd.fusPairCi a b x y *ₘ K a b x y *ₘ hd.seqAntipodeConj a b x y *ₘ
          (K (dual b) (dual a) y x)ᵀ)
      = (L (dual b) (dual a) y x)ᵀ *ₘ hd.seqAntipodeConjInv a b x y *ₘ
          (L a b x y *ₘ (hd.fusPairC a b x y *ₘ hd.fusPairCi a b x y) *ₘ
            hd.fusPivotalPhiMat a b x y *ₘ (hd.fusPairC a b x y *ₘ hd.fusPairCi a b x y) *ₘ
            K a b x y) *ₘ hd.seqAntipodeConj a b x y *ₘ (K (dual b) (dual a) y x)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (L (dual b) (dual a) y x)ᵀ *ₘ (hd.seqAntipodeConjInv a b x y *ₘ
          hd.seqPivotalMat a b x y *ₘ hd.seqAntipodeConj a b x y) *ₘ
          (K (dual b) (dual a) y x)ᵀ := by
        rw [hd.fusPairC_mul_inv, Matrix.mul_one, Matrix.mul_one, hd.pivotal_coprod_eq]
        simp only [Matrix.mul_assoc]

/-- **Duality trace identity:** `Tr(Φ_{a,b}^c) = Tr((Φ_{b*,a*}^{c*})⁻¹)`, proved by Schur-lemma
block diagonalization of the antipode intertwiner from `coprod_antipode`. -/
theorem trace_doubleDualPhi_dual_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b c : Fin r) :
    (doubleDualPhi hd.hN F a b c).trace =
      (hd.doubleDualPhiInv (dual b) (dual a) (dual c)).trace := by
  obtain ⟨x, hxpos⟩ := exists_multiBlockMult_pos_of_isFusionRing hd.hN hd.hMe
    (fun a b x y ↦ ⟨K a b x y, hd.hLK a b x y, hd.hKL a b x y⟩) c hd.t₀
  let y := hd.t₀
  have hdual_pos : 0 < M (dual c) y x := by
    by_contra h0; push Not at h0
    have hM0 : M (dual c) y x = 0 := Nat.eq_zero_of_le_zero h0
    have h1 := congrFun (congrFun (hd.hCCi c y x) ⟨0, hxpos⟩) ⟨0, hxpos⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hsum0 : (∑ j : Fin (M (dual c) y x),
        multiBlockPairC hd.hN hd.hMe L c y x ⟨0, hxpos⟩ j * hd.Ci c y x j ⟨0, hxpos⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)
    rw [hsum0] at h1; exact zero_ne_one h1
  let k0 : Fin (M (dual c) y x) := ⟨0, hdual_pos⟩
  let W := hd.antipodeIntertwiner a b x y
  let Wi := hd.antipodeIntertwinerInv a b x y
  have hWWi : W *ₘ Wi = 1 := hd.antipodeIntertwiner_mul_inv a b x y
  have hWiW : Wi *ₘ W = 1 := hd.antipodeIntertwinerInv_mul a b x y
  have hSchurW : ∀ (c₁ d : Fin r) (k₁ : Fin (M (dual c₁) y x)) (k₂ : Fin (M d y x))
      (η : Fin (Nf a b c₁)) (ν : Fin (Nf (dual b) (dual a) d)),
      W ⟨c₁, k₁, η⟩ ⟨d, k₂, ν⟩ =
        if hd' : d = dual c₁ then
          if k₁ = hd' ▸ k₂ then
            W ⟨c₁, k₁, η⟩ ⟨dual c₁, k₁, hd' ▸ ν⟩
          else 0 else 0 := by
    intro c₁ d k₁ k₂ η ν
    by_cases hd' : d = dual c₁
    · subst hd'; simp only [↓reduceDIte]
      by_cases hk : k₁ = k₂
      · subst hk; simp
      · simp only [hk, ↓reduceIte]
        let Z : ∀ f : Fin r, Matrix (Fin (M f y x)) (Fin (M f y x)) ℂ :=
          fun f u₁ u₂ ↦ if hf : f = dual c₁ then
            if u₁ = hf ▸ k₁ ∧ u₂ = hf ▸ k₁ then 1 else 0 else 0
        have hcomm := congrFun (congrFun (hd.antipode_intertwiner_comm a b x y Z)
          ⟨c₁, k₁, η⟩) ⟨dual c₁, k₂, ν⟩
        rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type, antipodeZL, antipodeZR] at hcomm
        rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)] at hcomm
        rw [Finset.sum_eq_single k₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Z, h]) (by simp),
          Finset.sum_eq_single η (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)] at hcomm
        rw [Finset.sum_eq_single (dual c₁) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)] at hcomm
        rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Z, Ne.symm hk]] at hcomm
        simpa [Z, W] using hcomm
    · simp only [hd', ↓reduceDIte]
      let Z : ∀ f : Fin r, Matrix (Fin (M f y x)) (Fin (M f y x)) ℂ :=
        fun f ↦ if f = dual c₁ then 1 else 0
      have hcomm := congrFun (congrFun (hd.antipode_intertwiner_comm a b x y Z)
        ⟨c₁, k₁, η⟩) ⟨d, k₂, ν⟩
      rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, antipodeZL, antipodeZR] at hcomm
      rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)] at hcomm
      rw [Finset.sum_eq_single k₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Z, Ne.symm h]) (by simp),
        Finset.sum_eq_single η (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)] at hcomm
      rw [Finset.sum_eq_single d (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)] at hcomm
      simpa [Z, hd', W] using hcomm
  have hW_indep : ∀ (k₁ : Fin (M (dual c) y x)) (η : Fin (Nf a b c))
      (ν : Fin (Nf (dual b) (dual a) (dual c))),
      W ⟨c, k₁, η⟩ ⟨dual c, k₁, ν⟩ = W ⟨c, k0, η⟩ ⟨dual c, k0, ν⟩ := by
    intro k₁ η ν
    let Z : ∀ f : Fin r, Matrix (Fin (M f y x)) (Fin (M f y x)) ℂ :=
      fun f u₁ u₂ ↦ if hf : f = dual c then
        if u₁ = hf ▸ k0 ∧ u₂ = hf ▸ k₁ then 1 else 0 else 0
    have hcomm := congrFun (congrFun (hd.antipode_intertwiner_comm a b x y Z)
      ⟨c, k0, η⟩) ⟨dual c, k₁, ν⟩
    rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, antipodeZL, antipodeZR] at hcomm
    rw [Finset.sum_eq_single c (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)] at hcomm
    rw [Finset.sum_eq_single k₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Z, h]) (by simp),
      Finset.sum_eq_single η (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)] at hcomm
    rw [Finset.sum_eq_single (dual c) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)] at hcomm
    rw [Finset.sum_eq_single k0 (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Z, h]) (by simp),
      Finset.sum_eq_single ν (fun _ _ h ↦ by simp [h]) (by simp)] at hcomm
    simpa [Z, W] using hcomm
  let D : Matrix (Fin (Nf a b c)) (Fin (Nf (dual b) (dual a) (dual c))) ℂ :=
    fun η ν ↦ W ⟨c, k0, η⟩ ⟨dual c, k0, ν⟩
  let Di : Matrix (Fin (Nf (dual b) (dual a) (dual c))) (Fin (Nf a b c)) ℂ :=
    fun ν η ↦ Wi ⟨dual c, k0, ν⟩ ⟨c, k0, η⟩
  have hW_c : ∀ (k₁ k₂ : Fin (M (dual c) y x)) (η : Fin (Nf a b c))
      (ν : Fin (Nf (dual b) (dual a) (dual c))),
      W ⟨c, k₁, η⟩ ⟨dual c, k₂, ν⟩ = if k₁ = k₂ then D η ν else 0 := fun k₁ k₂ η ν ↦ by
    rw [hSchurW c (dual c) k₁ k₂ η ν]; simp only [↓reduceDIte]
    by_cases hk : k₁ = k₂
    · subst hk; simp [D, hW_indep]
    · simp [hk]
  have hWi_comm : ∀ Z : ∀ d : Fin r, Matrix (Fin (M d y x)) (Fin (M d y x)) ℂ,
      Wi *ₘ antipodeZL Nf M dual a b x y Z = antipodeZR Nf M dual a b x y Z *ₘ Wi := fun Z ↦ by
    have h1 := hd.antipode_intertwiner_comm a b x y Z
    calc Wi *ₘ antipodeZL Nf M dual a b x y Z
        = Wi *ₘ (antipodeZL Nf M dual a b x y Z *ₘ W) *ₘ Wi := by
            simp only [Matrix.mul_assoc, hWWi, Matrix.mul_one]
      _ = Wi *ₘ (W *ₘ antipodeZR Nf M dual a b x y Z) *ₘ Wi := by rw [h1]
      _ = antipodeZR Nf M dual a b x y Z *ₘ Wi := by
            simp only [← Matrix.mul_assoc, hWiW, Matrix.one_mul]
  have hSchurWi : ∀ (d c₁ : Fin r) (k₁ : Fin (M d y x)) (k₂ : Fin (M (dual c₁) y x))
      (ν : Fin (Nf (dual b) (dual a) d)) (η : Fin (Nf a b c₁)),
      Wi ⟨d, k₁, ν⟩ ⟨c₁, k₂, η⟩ =
        if hd' : d = dual c₁ then
          if k₁ = hd' ▸ k₂ then Wi ⟨dual c₁, hd' ▸ k₁, hd' ▸ ν⟩ ⟨c₁, hd' ▸ k₁, η⟩
          else 0 else 0 := by
    intro d c₁ k₁ k₂ ν η
    by_cases hd' : d = dual c₁
    · subst hd'; simp only [↓reduceDIte]
      by_cases hk : k₁ = k₂
      · subst hk; simp
      · simp only [hk, ↓reduceIte]
        let Z : ∀ f : Fin r, Matrix (Fin (M f y x)) (Fin (M f y x)) ℂ :=
          fun f u₁ u₂ ↦ if hf : f = dual c₁ then
            if u₁ = hf ▸ k₁ ∧ u₂ = hf ▸ k₁ then 1 else 0 else 0
        have hcomm := congrFun (congrFun (hWi_comm Z) ⟨dual c₁, k₁, ν⟩) ⟨c₁, k₂, η⟩
        rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type, antipodeZL, antipodeZR] at hcomm
        rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)] at hcomm
        rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Z, Ne.symm hk]] at hcomm
        rw [Finset.sum_eq_single (dual c₁) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)] at hcomm
        rw [Finset.sum_eq_single k₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Z, h]) (by simp),
          Finset.sum_eq_single ν (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)] at hcomm
        simpa [Z] using hcomm.symm
    · simp only [hd', ↓reduceDIte]
      let Z : ∀ f : Fin r, Matrix (Fin (M f y x)) (Fin (M f y x)) ℂ :=
        fun f ↦ if f = d then 1 else 0
      have hcomm := congrFun (congrFun (hWi_comm Z) ⟨d, k₁, ν⟩) ⟨c₁, k₂, η⟩
      rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, antipodeZL, antipodeZR] at hcomm
      rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)] at hcomm
      rw [Finset.sum_eq_single d (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)] at hcomm
      rw [Finset.sum_eq_single k₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Z, Ne.symm h]) (by simp),
        Finset.sum_eq_single ν (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)] at hcomm
      simpa [Z, Ne.symm hd'] using hcomm.symm
  have hDDi : D *ₘ Di = 1 := by
    ext η₁ η₂
    have h1 := congrFun (congrFun hWWi ⟨c, k0, η₁⟩) ⟨c, k0, η₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type] at h1
    rw [Finset.sum_eq_single (dual c) (fun d _ hd' ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun ν _ ↦ by rw [hSchurW]; simp [hd']) (by simp)] at h1
    rw [Finset.sum_eq_single k0 (fun k _ hk ↦ Finset.sum_eq_zero fun ν _ ↦ by
      rw [hW_c]; simp [Ne.symm hk]) (by simp)] at h1
    simp only [hW_c, ↓reduceIte] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Di] using h1
  have hDiD : Di *ₘ D = 1 := by
    ext ν₁ ν₂
    have h1 := congrFun (congrFun hWiW ⟨dual c, k0, ν₁⟩) ⟨dual c, k0, ν₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type] at h1
    rw [Finset.sum_eq_single c (fun c₁ _ hc₁ ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun η _ ↦ by
        have hne : dual c ≠ dual c₁ := fun h ↦ hc₁ (by
          have := congrArg dual h; simpa [hd.hN.dual_dual] using this.symm)
        rw [hSchurWi]; simp [hne]) (by simp)] at h1
    rw [Finset.sum_eq_single k0 (fun k _ hk ↦ Finset.sum_eq_zero fun η _ ↦ by
      rw [hSchurWi]; simp [Ne.symm hk]) (by simp)] at h1
    simp only [hW_c, ↓reduceIte] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Di] using h1
  have hConj : Wi *ₘ hd.dualPivotalPhiL a b x y *ₘ W = hd.dualPivotalPhiR a b x y :=
    hd.antipodeIntertwiner_conj_pivotal a b x y
  have hGinv_ne : ∃ k₁ k₂ : Fin (M (dual c) y x), (hd.pivotalMatInv (dual c) y x)ᵀ k₁ k₂ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ((hd.pivotalMatInv (dual c) y x)ᵀ *ₘ (hd.pivotalMat (dual c) y x)ᵀ) k0 k0 = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hall k0 k, zero_mul]
    rw [← Matrix.transpose_mul, hd.pivotalMat_mul_inv, Matrix.transpose_one,
      Matrix.one_apply_eq] at h0
    exact one_ne_zero h0
  rcases hGinv_ne with ⟨k₁, k₂, hk_ne⟩
  have hD_conj : Di *ₘ doubleDualPhi hd.hN F a b c *ₘ D =
      (hd.doubleDualPhiInv (dual b) (dual a) (dual c))ᵀ := by
    ext ν₁ ν₂
    have hent := congrFun (congrFun hConj ⟨dual c, k₁, ν₁⟩) ⟨dual c, k₂, ν₂⟩
    rw [Matrix.mul_apply] at hent; simp_rw [Matrix.mul_apply] at hent
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type] at hent
    have hWi_indep : ∀ (k : Fin (M (dual c) y x)) (ν : Fin (Nf (dual b) (dual a) (dual c)))
        (η : Fin (Nf a b c)), Wi ⟨dual c, k, ν⟩ ⟨c, k, η⟩ = Di ν η := by
      intro k ν η
      let Z : ∀ f : Fin r, Matrix (Fin (M f y x)) (Fin (M f y x)) ℂ :=
        fun f u₁ u₂ ↦ if hf : f = dual c then
          if u₁ = hf ▸ k0 ∧ u₂ = hf ▸ k then 1 else 0 else 0
      have hcomm := congrFun (congrFun (hWi_comm Z) ⟨dual c, k0, ν⟩) ⟨c, k, η⟩
      rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, antipodeZL, antipodeZR] at hcomm
      rw [Finset.sum_eq_single c (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)] at hcomm
      rw [Finset.sum_eq_single k0 (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Z, h]) (by simp),
        Finset.sum_eq_single η (fun _ _ h ↦ by simp [h]) (by simp)] at hcomm
      rw [Finset.sum_eq_single (dual c) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)] at hcomm
      rw [Finset.sum_eq_single k (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Z, h]) (by simp),
        Finset.sum_eq_single ν (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)] at hcomm
      simpa [Z, Di] using hcomm.symm
    rw [Finset.sum_eq_single c (fun c₂ _ hc₂ ↦ Finset.sum_eq_zero fun k₂' _ ↦
      Finset.sum_eq_zero fun η₂' _ ↦ by
        have hne : dual c ≠ dual c₂ := fun h ↦ hc₂ (by
          have := congrArg dual h; simpa [hd.hN.dual_dual] using this.symm)
        rw [hSchurW]; simp [hne]) (by simp)] at hent
    rw [Finset.sum_eq_single k₂ (fun k₂' _ hk₂ ↦ Finset.sum_eq_zero fun η₂' _ ↦ by
      rw [hW_c]; simp [hk₂]) (by simp)] at hent
    have hinner : ∀ η₂' : Fin (Nf a b c),
        (∑ c₁', ∑ k₁' : Fin (M (dual c₁') y x), ∑ η₁' : Fin (Nf a b c₁'),
          Wi ⟨dual c, k₁, ν₁⟩ ⟨c₁', k₁', η₁'⟩ *
            hd.dualPivotalPhiL a b x y ⟨c₁', k₁', η₁'⟩ ⟨c, k₂, η₂'⟩) =
        (hd.pivotalMatInv (dual c) y x)ᵀ k₁ k₂ *
          ∑ η₁' : Fin (Nf a b c), Di ν₁ η₁' * doubleDualPhi hd.hN F a b c η₁' η₂' := fun η₂' ↦ by
      rw [Finset.sum_eq_single c (fun c₁' _ hc₁ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [dualPivotalPhiL, hc₁]) (by simp)]
      rw [Finset.sum_eq_single k₁ (fun k₁' _ hk₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [hSchurWi]; simp [Ne.symm hk₁]) (by simp)]
      simp only [hWi_indep, dualPivotalPhiL, ↓reduceDIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner, hW_c] at hent
    simp only [↓reduceIte, dualPivotalPhiR, ↓reduceDIte] at hent
    apply mul_left_cancel₀ hk_ne
    rw [← hent, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η₂' _ ↦ ?_
    rw [Matrix.mul_apply]; ring
  calc (doubleDualPhi hd.hN F a b c).trace
      = (doubleDualPhi hd.hN F a b c *ₘ (D *ₘ Di)).trace := by rw [hDDi, Matrix.mul_one]
    _ = (Di *ₘ (doubleDualPhi hd.hN F a b c *ₘ D)).trace := by
        rw [← Matrix.mul_assoc]
        exact Matrix.trace_mul_comm (doubleDualPhi hd.hN F a b c *ₘ D) Di
    _ = ((hd.doubleDualPhiInv (dual b) (dual a) (dual c))ᵀ).trace := by
        rw [← Matrix.mul_assoc, hD_conj]
    _ = (hd.doubleDualPhiInv (dual b) (dual a) (dual c)).trace := Matrix.trace_transpose _

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
