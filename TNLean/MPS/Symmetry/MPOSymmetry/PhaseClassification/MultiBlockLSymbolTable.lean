/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockCoupledPentagon

/-!
# Solutions of the coupled pentagon equation with entries in a commutative ring

The `F`- and `L`-symbols of an explicit fusion category usually lie in a number field, so the
coupled pentagon equation is a finite list of identities in its ring of integers once the
denominators are cleared. This file passes from those identities to a solution over the complex
numbers, for a fusion rule whose `F`-symbols do not depend on the labels of the fusion
multiplicities.

## Main results

* `MPSTensor.MPOSymmetry.mem_multiBlockCoupledPentagonLocus_of_table`

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

variable {r s : ℕ} {R : Type*} [CommRing R]

/-- The `F`-symbols `φ (T a b c e v f) / φ d`, independent of the fusion multiplicity labels. -/
def fusionFSymbolsOfTable (Nf : Fin r → Fin r → Fin r → ℕ) (φ : R →+* ℂ)
    (T : Fin r → Fin r → Fin r → Fin r → Fin r → Fin r → R) (d : R) : FusionFSymbols Nf :=
  fun a b c e p q ↦ φ (T a b c e p.1 q.1) / φ d

/-- The `L`-symbols `φ (T a b x y z i j c k) / φ d`, independent of the fusion multiplicity
label. -/
def multiBlockLSymbolsOfTable (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
    (φ : R →+* ℂ) (T : Fin r → Fin r → Fin s → Fin s → Fin s → ℕ → ℕ → Fin r → ℕ → R) (d : R) :
    MultiBlockLSymbols Nf M :=
  fun a b x y p q ↦ φ (T a b x y p.1 p.2.1 p.2.2 q.1 q.2.1) / φ d

/-- A table of `L`-symbols that satisfies the coupled pentagon equation and has a right inverse,
both up to the denominators, gives a solution over the complex numbers.
Source: arXiv:2203.12563, `coupledpent` (lines 554–562). -/
theorem mem_multiBlockCoupledPentagonLocus_of_table {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (φ : R →+* ℂ)
    {TF : Fin r → Fin r → Fin r → Fin r → Fin r → Fin r → R}
    {TL TK : Fin r → Fin r → Fin s → Fin s → Fin s → ℕ → ℕ → Fin r → ℕ → R} {dF dL N : R}
    (hdF : φ dF ≠ 0) (hdL : φ dL ≠ 0) (hN : φ N ≠ 0)
    (hcard : ∀ a b x y, ∑ z, M a z y * M b x z = ∑ c, M c x y * Nf a b c)
    (hinv : ∀ (a b : Fin r) (x y z : Fin s) (i : Fin (M a z y)) (j : Fin (M b x z)) (z' : Fin s)
      (i' : Fin (M a z' y)) (j' : Fin (M b x z')),
      (∑ c, ∑ k : Fin (M c x y), ∑ _ : Fin (Nf a b c),
        TL a b x y z i j c k * TK a b x y z' i' j' c k) =
          if z = z' ∧ i.val = i'.val ∧ j.val = j'.val then N else 0)
    (hpent : ∀ (a b c e f : Fin r) (x y z w : Fin s) (i : Fin (M a z y)) (j : Fin (M b w z))
      (k : Fin (M c x w)) (l' : Fin (M e x y)) (_ : Fin (Nf b c f)) (_ : Fin (Nf a f e)),
      (∑ v, ∑ n : Fin (M v w y), ∑ _ : Fin (Nf a b v), ∑ _ : Fin (Nf v c e),
        TL a b w y z i j v n * TL v c x y w n k e l' * TF a b c e v f) =
        dF * ∑ l : Fin (M f x z), TL b c x z w j k f l * TL a f x y z i l e l') :
    multiBlockLSymbolsOfTable Nf M φ TL dL ∈
      MultiBlockCoupledPentagonLocus (fusionFSymbolsOfTable Nf φ TF dF) := by
  constructor
  · intro a b x y
    let K : Matrix (FusionActionMultiplicity Nf M a b x y) (SequentialActionMultiplicity M a b x y)
        ℂ := fun q p ↦ φ dL / φ N * φ (TK a b x y p.1 p.2.1 p.2.2 q.1 q.2.1)
    have hLK : multiBlockLSymbolsOfTable Nf M φ TL dL a b x y * K = 1 := by
      ext ⟨z, i, j⟩ ⟨z', i', j'⟩
      have h := congrArg φ (hinv a b x y z i j z' i' j')
      simp only [map_sum, map_mul] at h
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, multiBlockLSymbolsOfTable, K]
      calc _ = (φ N)⁻¹ * ∑ c, ∑ k : Fin (M c x y), ∑ _ : Fin (Nf a b c),
            φ (TL a b x y z i j c k) * φ (TK a b x y z' i' j' c k) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun μ _ ↦ ?_
            field_simp
        _ = _ := by
            rw [h, Matrix.one_apply]
            by_cases hz : z = z'
            · subst hz
              by_cases hi : i = i' <;> by_cases hj : j = j' <;>
                simp [hi, hj, hN, Fin.val_inj]
            · simp [hz]
    have hc : Fintype.card (SequentialActionMultiplicity M a b x y) =
        Fintype.card (FusionActionMultiplicity Nf M a b x y) := by
      simpa [SequentialActionMultiplicity, FusionActionMultiplicity, Fintype.card_sigma]
        using hcard a b x y
    exact ⟨K, hLK, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hc).1 hLK⟩
  · intro a b c e f x y z w i j k l' μ ν
    have h := congrArg φ (hpent a b c e f x y z w i j k l' μ ν)
    simp only [map_sum, map_mul] at h
    simp only [multiBlockLSymbolsOfTable, fusionFSymbolsOfTable]
    calc _ = (φ dL ^ 2 * φ dF)⁻¹ * ∑ v, ∑ n : Fin (M v w y), ∑ _ : Fin (Nf a b v),
          ∑ _ : Fin (Nf v c e), φ (TL a b w y z i j v n) * φ (TL v c x y w n k e l') *
            φ (TF a b c e v f) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun n _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          field_simp
      _ = _ := by
          rw [h]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          field_simp

end MPSTensor.MPOSymmetry
