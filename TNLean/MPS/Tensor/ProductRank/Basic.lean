/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import QICLean.ManyBody.Sites.CutMatrix

/-!
# Ordinary tensor rank and Schmidt rank

The ordinary tensor rank counts product terms with complex coefficients.
Restricting each product to the two sides of a cut gives an immediate
factorization of the physical cut matrix.
-/

@[expose] public section

noncomputable section

open ManyBody

namespace MPSTensor

variable {d N K : ℕ}

/-- Ordinary tensor rank at most \(K\), expressed as an exact sum of product states.
No relation between the local factors at different sites is required. -/
def HasTensorRankLE (ψ : (Fin N → Fin d) → ℂ) (K : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (v : I → Fin N → Fin d → ℂ),
    Fintype.card I ≤ K ∧ ∀ σ, ψ σ = ∑ i, c i * ∏ t, v i t (σ t)

/-- The tensor rank bounds every physical Schmidt rank. -/
theorem HasTensorRankLE.cutRank_le {ψ : (Fin N → Fin d) → ℂ} (h : HasTensorRankLE ψ K)
    (S : Finset (Fin N)) : cutRank S ψ ≤ K := by
  classical
  obtain ⟨I, _, c, v, hI, he⟩ := h
  let L : Matrix (RegionConfig (fun _ : Fin N ↦ Fin d) S) I ℂ :=
    Matrix.of fun σ i ↦ c i * ∏ t : {t // t ∈ S}, v i t (σ t)
  let R : Matrix I (ComplConfig (fun _ : Fin N ↦ Fin d) S) ℂ :=
    Matrix.of fun i τ ↦ ∏ t : {t // t ∉ S}, v i t (τ t)
  have hM : cutMatrix S ψ = L * R := by
    ext σ τ
    rw [cutMatrix_apply, he, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t ↦ t ∈ S)]
    have hL (t : {t // t ∈ S}) : (cutEquiv _ S).symm (σ, τ) t = σ t :=
      cutEquiv_symm_apply_mem σ τ t.property
    have hR (t : {t // t ∉ S}) : (cutEquiv _ S).symm (σ, τ) t = τ t :=
      cutEquiv_symm_apply_not_mem σ τ t.property
    simp only [L, R, Matrix.of_apply, mul_assoc, hL, hR]
    rw [Subsingleton.elim (Subtype.fintype fun t ↦ t ∈ S) (Finset.Subtype.fintype S)]
  rw [cutRank, hM]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans hI)

end MPSTensor
