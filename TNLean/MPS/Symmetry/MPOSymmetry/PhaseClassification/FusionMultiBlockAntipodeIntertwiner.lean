/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockDoubleDual

/-!
# Antipode Intertwiner for Multi-Block Fusion Multiplicities

Uses the weak-Hopf anti-coalgebra identity `coprod_antipode` to construct the antipode
intertwiner `antipodeIntertwiner` between the fusion multiplicities `(a, b → c)` and
`(b*, a* → c*)` and proves it commutes with all multiplicity-space endomorphisms
(`antipode_intertwiner_comm`; Etingof–Nikshych–Ostrik 2005, Thm. 2.3).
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

theorem seqAntipodeConj_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqAntipodeConj a b x y *ₘ hd.seqAntipodeConjInv a b x y = 1 := by
  ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, seqAntipodeConj, seqAntipodeConjInv,
    Matrix.one_apply]
  rw [Finset.sum_eq_single z₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
  by_cases hz : z₁ = z₂
  · subst hz; simp only [↓reduceDIte]
    have h1 : (∑ v : Fin (M (dual b) z₁ x), ∑ u : Fin (M (dual a) y z₁),
        hd.lam z₁ * multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ u *
          multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ v *
          ((hd.lam z₁)⁻¹ * hd.Ci a y z₁ u i₂ * hd.Ci b z₁ x v j₂)) =
        (∑ u, multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ u * hd.Ci a y z₁ u i₂) *
          (∑ v, multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ v * hd.Ci b z₁ x v j₂) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      have hl : hd.lam z₁ * (hd.lam z₁)⁻¹ = 1 := mul_inv_cancel₀ (hd.hlam z₁)
      linear_combination multiBlockPairC hd.hN hd.hMe L a y z₁ i₁ u * hd.Ci a y z₁ u i₂ *
        multiBlockPairC hd.hN hd.hMe L b z₁ x j₁ v * hd.Ci b z₁ x v j₂ * hl
    rw [h1]
    have hA := congrFun (congrFun (hd.hCCi a y z₁) i₁) i₂
    have hB := congrFun (congrFun (hd.hCCi b z₁ x) j₁) j₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hA hB; rw [hA, hB]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  · simp [hz]

theorem seqAntipodeConjInv_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.seqAntipodeConjInv a b x y *ₘ hd.seqAntipodeConj a b x y = 1 := by
  ext ⟨z₁, v₁, u₁⟩ ⟨z₂, v₂, u₂⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, seqAntipodeConj, seqAntipodeConjInv,
    Matrix.one_apply]
  rw [Finset.sum_eq_single z₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
  by_cases hz : z₁ = z₂
  · subst hz; simp only [↓reduceDIte]
    have h1 : (∑ i : Fin (M a z₁ y), ∑ j : Fin (M b x z₁),
        (hd.lam z₁)⁻¹ * hd.Ci a y z₁ u₁ i * hd.Ci b z₁ x v₁ j *
          (hd.lam z₁ * multiBlockPairC hd.hN hd.hMe L a y z₁ i u₂ *
            multiBlockPairC hd.hN hd.hMe L b z₁ x j v₂)) =
        (∑ i, hd.Ci a y z₁ u₁ i * multiBlockPairC hd.hN hd.hMe L a y z₁ i u₂) *
          (∑ j, hd.Ci b z₁ x v₁ j * multiBlockPairC hd.hN hd.hMe L b z₁ x j v₂) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i _ ↦ ?_)
      have hl : (hd.lam z₁)⁻¹ * hd.lam z₁ = 1 := inv_mul_cancel₀ (hd.hlam z₁)
      linear_combination hd.Ci a y z₁ u₁ i * multiBlockPairC hd.hN hd.hMe L a y z₁ i u₂ *
        hd.Ci b z₁ x v₁ j * multiBlockPairC hd.hN hd.hMe L b z₁ x j v₂ * hl
    rw [h1]
    have hA := congrFun (congrFun (hd.hCiC a y z₁) u₁) u₂
    have hB := congrFun (congrFun (hd.hCiC b z₁ x) v₁) v₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hA hB; rw [hA, hB]
    by_cases hv : v₁ = v₂ <;> by_cases hu : u₁ = u₂ <;> simp [hv, hu]
  · simp [hz]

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

theorem fusPairC_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPairC a b x y *ₘ hd.fusPairCi a b x y = 1 := by
  ext ⟨c₁, l₁, η₁⟩ ⟨c₂, l₂, η₂⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, fusPairC, fusPairCi, Matrix.one_apply]
  rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceDIte]
    have h1 : ∀ k : Fin (M (dual c₁) y x), (∑ η : Fin (Nf a b c₁),
        (if η₁ = η then multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ k else 0) *
          if η = η₂ then hd.Ci c₁ y x k l₂ else 0) =
        if η₁ = η₂ then multiBlockPairC hd.hN hd.hMe L c₁ y x l₁ k * hd.Ci c₁ y x k l₂ else 0 :=
      fun _ ↦ by
        rw [Finset.sum_eq_single η₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
        by_cases hη : η₁ = η₂ <;> simp [hη]
    simp_rw [h1]
    by_cases hη : η₁ = η₂
    · subst hη; simp only [↓reduceIte]
      have hCC := congrFun (congrFun (hd.hCCi c₁ y x) l₁) l₂
      rw [Matrix.mul_apply, Matrix.one_apply] at hCC; rw [hCC]
      by_cases hl : l₁ = l₂ <;> simp [hl]
    · simp [hη]
  · simp [hc]

theorem fusPairCi_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (x y : Fin s) :
    hd.fusPairCi a b x y *ₘ hd.fusPairC a b x y = 1 := by
  ext ⟨c₁, k₁, η₁⟩ ⟨c₂, k₂, η₂⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, fusPairC, fusPairCi, Matrix.one_apply]
  rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceDIte]
    have h1 : ∀ l : Fin (M c₁ x y), (∑ η : Fin (Nf a b c₁),
        (if η₁ = η then hd.Ci c₁ y x k₁ l else 0) *
          if η = η₂ then multiBlockPairC hd.hN hd.hMe L c₁ y x l k₂ else 0) =
        if η₁ = η₂ then hd.Ci c₁ y x k₁ l * multiBlockPairC hd.hN hd.hMe L c₁ y x l k₂ else 0 :=
      fun _ ↦ by
        rw [Finset.sum_eq_single η₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
        by_cases hη : η₁ = η₂ <;> simp [hη]
    simp_rw [h1]
    by_cases hη : η₁ = η₂
    · subst hη; simp only [↓reduceIte]
      have hCiC := congrFun (congrFun (hd.hCiC c₁ y x) k₁) k₂
      rw [Matrix.mul_apply, Matrix.one_apply] at hCiC; rw [hCiC]
      by_cases hk : k₁ = k₂ <;> simp [hk]
    · simp [hη]
  · simp [hc]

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
              hd.antipode Y p.1 ⟨x, y, p.2.1⟩ ⟨x, y, hc ▸ q.2.1⟩ else 0 else 0 := by
        rintro ⟨c₁, l₁, η₁⟩ ⟨c₂, l₂, η₂⟩
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type, fusPairC, fusPairCi, ZL, antipodeZL]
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
            simp only [↓reduceIte, antipode, Y, and_self, ↓reduceDIte, Matrix.transpose_apply,
              mul_inv_cancel₀ (hd.hlam y), one_mul, Finset.sum_mul]
            exact Finset.sum_comm
          · simp [hη]
        · simp only [hc, ↓reduceDIte]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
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
      have hSwap : hd.antipodeSwapCoprod Y a b (⟨z₁, y, i₁⟩, ⟨x, z₁, j₁⟩)
          (⟨z₂, y, i₂⟩, ⟨x, z₂, j₂⟩) =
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
        have hcol : (∑ p, ∑ q, hd.coprodCoeff Y p q *
            mbWeakHopfUnit p (dual b) ⟨z₂, x, v₂⟩ ⟨z₁, x, v₁⟩ *
            mbWeakHopfUnit q (dual a) ⟨y, z₂, u₂⟩ ⟨y, z₁, u₁⟩) =
            hd.coprod Y (dual b) (dual a)
              (⟨z₂, x, v₂⟩, ⟨y, z₂, u₂⟩) (⟨z₁, x, v₁⟩, ⟨y, z₁, u₁⟩) := by
          rw [Finset.sum_eq_single
            (⟨dual b, ⟨z₂, x, v₂⟩, ⟨z₁, x, v₁⟩⟩ : MultiBlockWeakHopfBasisIdx M)
            (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [mbWeakHopfUnit_apply, hp])
            (by simp),
            Finset.sum_eq_single
            (⟨dual a, ⟨y, z₂, u₂⟩, ⟨y, z₁, u₁⟩⟩ : MultiBlockWeakHopfBasisIdx M)
            (fun q _ hq ↦ by simp [mbWeakHopfUnit_apply, hq]) (by simp)]
          simp [mbWeakHopfUnit_apply, coprodCoeff]
        rw [hcol]; ring
      rw [hSwap]; simp_rw [hEval]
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
