/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeSectors
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Exact entanglement spectrum of Dicke states

For a cut into `R` and `S` sites and total weight `k`, each feasible local
weight `a` contributes one squared Schmidt coefficient
\(\binom{R}{a}\binom{S}{k-a}/\binom{R+S}{k}\). The characteristic polynomial
records multiplicities even when several of these numbers coincide.
This is a project result for arbitrary regions, including disconnected ones.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix
open scoped BigOperators ComplexConjugate

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V]

/-- Columns of unnormalized local Dicke vectors indexed by their weights. -/
def sectorColumns (V : Type*) [Fintype V] (a : ι → ℕ) : Matrix (V → Fin 2) ι ℂ :=
  Matrix.of fun σ i ↦ amplitude V (a i) σ

/-- Distinct sectors are orthogonal with squared norms equal to their sizes. -/
theorem gram_sectorColumns (V : Type*) [Fintype V] [DecidableEq V] [DecidableEq ι]
    {a : ι → ℕ} (ha : Function.Injective a) :
    (sectorColumns V a)ᴴ * sectorColumns V a =
      diagonal fun i ↦ ((Fintype.card V).choose (a i) : ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp +contextual [sectorColumns, amplitude, card_weight]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases hi : weight σ = a i
    · simp [sectorColumns, amplitude, hi, ha.ne hij]
    · simp [sectorColumns, amplitude, hi]

variable [DecidableEq V] (D : Finset V) (k : ℕ)

local notation "J" => (sectors D.card (Fintype.card V - D.card) k)

/-- The Schmidt factorization of the cut matrix into matrices with orthogonal
columns. The columns on the two sides have complementary weights. -/
theorem cutMatrix_eq_sectorColumns_mul :
    cutMatrix D (amplitude V k) =
      sectorColumns D (fun a : J ↦ a.val) *
        (sectorColumns {i : V // i ∉ D} (fun a : J ↦ k - a.val))ᴴ := by
  ext σ τ
  rw [cutMatrix_amplitude, Matrix.mul_apply]
  by_cases h : weight σ + weight τ = k
  · have hs := weight_le_card σ
    have ht := weight_le_card τ
    rw [Fintype.card_coe] at hs
    rw [Fintype.card_subtype_compl, Fintype.card_coe] at ht
    let a : J := ⟨weight σ, mem_sectors.mpr (by omega)⟩
    rw [Finset.sum_eq_single a]
    · simp [sectorColumns, amplitude, a, show weight τ = k - weight σ by omega]
      omega
    · intro b _ hb
      simp [sectorColumns, amplitude, show weight σ ≠ b.val from fun e ↦ hb (Subtype.ext e.symm)]
    · simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have ha := (mem_sectors.mp a.property).2.1
    by_cases he : weight σ = a.val
    · simp [sectorColumns, amplitude, he, show weight τ ≠ k - a.val by omega]
    · simp [sectorColumns, amplitude, he]

/-- The normalized Dicke vector. It is zero if the requested weight is impossible. -/
def normalizedState (V : Type*) [Fintype V] (k : ℕ) : EuclideanSpace ℂ (V → Fin 2) :=
  (↑(Real.sqrt ((Fintype.card V).choose k : ℝ)) : ℂ)⁻¹ • state V k

/-- Unit normalization on the entire physical range, including both endpoints. -/
theorem norm_normalizedState {k : ℕ} (hk : k ≤ Fintype.card V) :
    ‖normalizedState V k‖ = 1 := by
  have h : 0 < ((Fintype.card V).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [normalizedState, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg (state V k)),
    norm_state_sq, inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne']

private theorem charpoly_region_smul (z : ℂ) :
    (regionState (z • state V k) D).charpoly =
      Polynomial.X ^ (2 ^ D.card - Fintype.card J) *
        ∏ a : J, (Polynomial.X - Polynomial.C
          (z * star z * (D.card.choose a.val : ℂ) *
            ((Fintype.card V - D.card).choose (k - a.val) : ℂ))) := by
  let U := sectorColumns D (fun a : J ↦ a.val)
  let W := sectorColumns {i : V // i ∉ D} (fun a : J ↦ k - a.val)
  have hU : Uᴴ * U = diagonal fun a : J ↦ (D.card.choose a.val : ℂ) := by
    simpa only [Fintype.card_coe] using gram_sectorColumns D
      (show Function.Injective (fun a : J ↦ a.val) from Subtype.val_injective)
  have hW : Wᴴ * W =
      diagonal fun a : J ↦ ((Fintype.card V - D.card).choose (k - a.val) : ℂ) := by
    have hi : Function.Injective (fun a : J ↦ k - a.val) := by
      intro a b hab
      have ha := (mem_sectors.mp a.property).2.1
      have hb := (mem_sectors.mp b.property).2.1
      apply Subtype.ext
      dsimp only at hab
      omega
    simpa only [Fintype.card_subtype_compl, Fintype.card_coe] using
      gram_sectorColumns {i : V // i ∉ D} hi
  have hle : Fintype.card J ≤ Fintype.card (↥D → Fin 2) := by
    rw [Fintype.card_coe, ← cutRank_eq_card_sectors D k]
    exact Matrix.rank_le_card_height _
  have he : Fintype.card (↥D → Fin 2) = 2 ^ D.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [regionState_eq_cutMatrix_mul_conjTranspose]
  change (cutMatrix D (z • amplitude V k) * (cutMatrix D (z • amplitude V k))ᴴ).charpoly = _
  rw [cutMatrix_smul, cutMatrix_eq_sectorColumns_mul]
  change ((z • (U * Wᴴ)) * (z • (U * Wᴴ))ᴴ).charpoly = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_smul,
    Matrix.charpoly_mul_comm_of_le _ _ hle, he, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, hU, ← Matrix.mul_assoc, hW, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_smul, Matrix.charpoly_diagonal]
  congr 1
  exact Finset.prod_congr rfl fun a _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring_nf

/-- The complete characteristic polynomial of a reduced Dicke state.
Its nonzero eigenvalues have hypergeometric weights, one factor for each
feasible local excitation count. Repeated factors are retained. -/
theorem charpoly_regionState_normalizedState :
    (regionState (normalizedState V k) D).charpoly =
      Polynomial.X ^ (2 ^ D.card - Fintype.card J) *
        ∏ a : J, (Polynomial.X - Polynomial.C
          ((D.card.choose a.val : ℂ) * ((Fintype.card V - D.card).choose (k - a.val) : ℂ) /
            ((Fintype.card V).choose k : ℂ))) := by
  rw [normalizedState, charpoly_region_smul]
  have hs : (↑(Real.sqrt ((Fintype.card V).choose k : ℝ)) : ℂ) ^ 2 =
      ((Fintype.card V).choose k : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ((Fintype.card V).choose k))
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← sq, hs]
  congr 2
  ring

end MPSTensor.Dicke
