/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockAntipodeIntertwiner
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockDoubleDual
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockWeakHopfAntipode

/-!
# Duality Trace Identity for the Double-Dual Intertwiner `Φ_{a,b}^c`

Inverts `antipodeIntertwiner`, applies Schur's lemma to block-diagonalize it across multiplicity
blocks, conjugates the pivotal coproduct identity `pivotal_coprod_eq`, and proves the duality trace
identity `Tr(Φ_{a,b}^c) = Tr((Φ_{b*,a*}^{c*})⁻¹)` (Etingof–Nikshych–Ostrik 2005, Thm. 2.3).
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

private theorem fusPivotalPhiMat_eq_blockDiagonal' (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPivotalPhiMat a b x y = Matrix.blockDiagonal' fun c ↦
      hd.pivotalMat c x y ⊗ₖ doubleDualPhi hd.hN F a b c := by
  ext ⟨c₁, k₁, η₁⟩ ⟨c₂, k₂, η₂⟩
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Matrix.blockDiagonal'_apply_eq]
    exact dite_eq_left rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc]
    exact dite_eq_right hc

private theorem seqPivotalMat_eq_blockDiagonal' (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqPivotalMat a b x y = Matrix.blockDiagonal' fun c ↦
      hd.pivotalMat a c y ⊗ₖ hd.pivotalMat b x c := by
  ext ⟨c₁, k₁, η₁⟩ ⟨c₂, k₂, η₂⟩
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Matrix.blockDiagonal'_apply_eq]
    exact dite_eq_left rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc]
    exact dite_eq_right hc

private theorem dualPivotalPhiL_eq_blockDiagonal' (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.dualPivotalPhiL a b x y = Matrix.blockDiagonal' fun c ↦
      (hd.pivotalMatInv (dual c) y x)ᵀ ⊗ₖ doubleDualPhi hd.hN F a b c := by
  ext ⟨c₁, k₁, η₁⟩ ⟨c₂, k₂, η₂⟩
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Matrix.blockDiagonal'_apply_eq]
    exact dite_eq_left rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc]
    exact dite_eq_right hc

private theorem dualPivotalPhiR_eq_blockDiagonal' (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.dualPivotalPhiR a b x y = Matrix.blockDiagonal' fun c ↦
      (hd.pivotalMatInv c y x)ᵀ ⊗ₖ (hd.doubleDualPhiInv (dual b) (dual a) c)ᵀ := by
  ext ⟨c₁, k₁, η₁⟩ ⟨c₂, k₂, η₂⟩
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Matrix.blockDiagonal'_apply_eq]
    exact dite_eq_left rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc]
    exact dite_eq_right hc

private theorem fusPairC_conj_fusPivotalPhiMat (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPairCi a b x y *ₘ hd.fusPivotalPhiMat a b x y *ₘ hd.fusPairC a b x y =
      hd.dualPivotalPhiL a b x y := by
  rw [fusPairCi_eq_blockDiagonal', fusPivotalPhiMat_eq_blockDiagonal',
    fusPairC_eq_blockDiagonal', dualPivotalPhiL_eq_blockDiagonal', ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul]
  congr 1; funext c
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hd.pivotalMat_conj_pairC,
    Matrix.one_mul, Matrix.mul_one]

private theorem submatrix_swap_mul_mul_submatrix_swap {ι κ ι' κ' m n : Type*} [Fintype m]
    [Fintype n] (A : Matrix (ι × κ) m ℂ) (P : Matrix m n ℂ) (B : Matrix n (ι' × κ') ℂ) :
    A.submatrix Prod.swap id *ₘ P *ₘ B.submatrix id Prod.swap =
      (A *ₘ P *ₘ B).submatrix Prod.swap Prod.swap := rfl

private theorem kronecker_submatrix_swap {ι κ ι' κ' : Type*} (A : Matrix ι ι' ℂ)
    (B : Matrix κ κ' ℂ) : (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A := by
  ext ⟨v, u⟩ ⟨v', u'⟩
  exact mul_comm _ _

private theorem seqAntipodeConj_conj_seqPivotalMat (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqAntipodeConjInv a b x y *ₘ hd.seqPivotalMat a b x y *ₘ hd.seqAntipodeConj a b x y =
      Matrix.blockDiagonal' fun z ↦
        (hd.pivotalMatInv (dual b) z x)ᵀ ⊗ₖ (hd.pivotalMatInv (dual a) y z)ᵀ := by
  rw [seqAntipodeConjInv_eq_blockDiagonal', seqPivotalMat_eq_blockDiagonal',
    seqAntipodeConj_eq_blockDiagonal', ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1; funext z
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (hd.hlam z), one_smul, ← hd.pivotalMat_conj_pairC b x z,
    ← hd.pivotalMat_conj_pairC a z y]
  rw [submatrix_swap_mul_mul_submatrix_swap, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, kronecker_submatrix_swap]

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
      Matrix.blockDiagonal' fun z ↦
        hd.pivotalMatInv (dual b) z x ⊗ₖ hd.pivotalMatInv (dual a) y z
    have hInv : K (dual b) (dual a) y x *ₘ Sinv *ₘ L (dual b) (dual a) y x =
        (hd.dualPivotalPhiR a b x y)ᵀ := by
      have hMinv : hd.fusPivotalPhiMat (dual b) (dual a) y x *ₘ
          (hd.dualPivotalPhiR a b x y)ᵀ = 1 := by
        rw [fusPivotalPhiMat_eq_blockDiagonal', dualPivotalPhiR_eq_blockDiagonal',
          Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
        congr 1; funext d
        rw [Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, ← Matrix.mul_kronecker_mul,
          hd.pivotalMat_mul_inv, hd.doubleDualPhi_mul_inv, Matrix.one_kronecker_one]; rfl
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
              rw [seqPivotalMat_eq_blockDiagonal', ← Matrix.blockDiagonal'_mul,
                ← Matrix.blockDiagonal'_one]
              congr 1; funext z
              rw [← Matrix.mul_kronecker_mul, hd.pivotalMatInv_mul, hd.pivotalMatInv_mul,
                Matrix.one_kronecker_one]; rfl
            rw [hSinv2, Matrix.mul_one, hd.hKL]
      rw [h1, ← Matrix.mul_assoc, h3, Matrix.one_mul]
    have hT := congrArg Matrix.transpose hInv
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at hT
    rw [hd.seqAntipodeConj_conj_seqPivotalMat a b x y]
    have hST : (Matrix.blockDiagonal' fun z ↦
        (hd.pivotalMatInv (dual b) z x)ᵀ ⊗ₖ (hd.pivotalMatInv (dual a) y z)ᵀ) = Sinvᵀ := by
      rw [Matrix.blockDiagonal'_transpose]; rfl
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

/-- Schur's lemma for the antipode intertwiner: its entries vanish outside the blocks `d = c*` and
are diagonal in the multiplicity index there. -/
private theorem antipodeIntertwiner_apply_eq (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    ∀ (c₁ d : Fin r) (k₁ : Fin (M (dual c₁) y x)) (k₂ : Fin (M d y x))
      (η : Fin (Nf a b c₁)) (ν : Fin (Nf (dual b) (dual a) d)),
      hd.antipodeIntertwiner a b x y ⟨c₁, k₁, η⟩ ⟨d, k₂, ν⟩ =
        if hd' : d = dual c₁ then
          if k₁ = hd' ▸ k₂ then
            hd.antipodeIntertwiner a b x y ⟨c₁, k₁, η⟩ ⟨dual c₁, k₁, hd' ▸ ν⟩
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
      simpa [Z] using hcomm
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
    simpa [Z, hd'] using hcomm

/-- The inverse antipode intertwiner commutes with all multiplicity-space endomorphisms. -/
private theorem antipodeIntertwinerInv_comm (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s)
    (Z : ∀ d : Fin r, Matrix (Fin (M d y x)) (Fin (M d y x)) ℂ) :
    hd.antipodeIntertwinerInv a b x y *ₘ antipodeZL Nf M dual a b x y Z =
      antipodeZR Nf M dual a b x y Z *ₘ hd.antipodeIntertwinerInv a b x y := by
  have hWWi := hd.antipodeIntertwiner_mul_inv a b x y
  have hWiW := hd.antipodeIntertwinerInv_mul a b x y
  have h1 := hd.antipode_intertwiner_comm a b x y Z
  generalize hd.antipodeIntertwiner a b x y = W at *
  generalize hd.antipodeIntertwinerInv a b x y = Wi at *
  calc Wi *ₘ antipodeZL Nf M dual a b x y Z
      = Wi *ₘ (antipodeZL Nf M dual a b x y Z *ₘ W) *ₘ Wi := by
          simp only [Matrix.mul_assoc, hWWi, Matrix.mul_one]
    _ = Wi *ₘ (W *ₘ antipodeZR Nf M dual a b x y Z) *ₘ Wi := by rw [h1]
    _ = antipodeZR Nf M dual a b x y Z *ₘ Wi := by
          simp only [← Matrix.mul_assoc, hWiW, Matrix.one_mul]

/-- Schur's lemma for the inverse antipode intertwiner: its entries vanish outside the blocks
`d = c*` and are diagonal in the multiplicity index there. -/
private theorem antipodeIntertwinerInv_apply_eq (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    ∀ (d c₁ : Fin r) (k₁ : Fin (M d y x)) (k₂ : Fin (M (dual c₁) y x))
      (ν : Fin (Nf (dual b) (dual a) d)) (η : Fin (Nf a b c₁)),
      hd.antipodeIntertwinerInv a b x y ⟨d, k₁, ν⟩ ⟨c₁, k₂, η⟩ =
        if hd' : d = dual c₁ then
          if k₁ = hd' ▸ k₂ then
            hd.antipodeIntertwinerInv a b x y ⟨dual c₁, hd' ▸ k₁, hd' ▸ ν⟩ ⟨c₁, hd' ▸ k₁, η⟩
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
      have hcomm := congrFun (congrFun (hd.antipodeIntertwinerInv_comm a b x y Z)
        ⟨dual c₁, k₁, ν⟩) ⟨c₁, k₂, η⟩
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
    have hcomm := congrFun (congrFun (hd.antipodeIntertwinerInv_comm a b x y Z)
      ⟨d, k₁, ν⟩) ⟨c₁, k₂, η⟩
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
          else 0 else 0 :=
    hd.antipodeIntertwiner_apply_eq a b x y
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
  have hSchurWi : ∀ (d c₁ : Fin r) (k₁ : Fin (M d y x)) (k₂ : Fin (M (dual c₁) y x))
      (ν : Fin (Nf (dual b) (dual a) d)) (η : Fin (Nf a b c₁)),
      Wi ⟨d, k₁, ν⟩ ⟨c₁, k₂, η⟩ =
        if hd' : d = dual c₁ then
          if k₁ = hd' ▸ k₂ then Wi ⟨dual c₁, hd' ▸ k₁, hd' ▸ ν⟩ ⟨c₁, hd' ▸ k₁, η⟩
          else 0 else 0 :=
    hd.antipodeIntertwinerInv_apply_eq a b x y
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
      have hcomm := congrFun (congrFun (hd.antipodeIntertwinerInv_comm a b x y Z)
        ⟨dual c, k0, ν⟩) ⟨c, k, η⟩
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
