/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Sites.Block
import TNLean.PEPS.Approximation.Local.SeparatedPieces

/-!
# Independence of observables on disjoint tiles

Regroup the original physical sites by their tile. A product amplitude becomes a
Kronecker product density matrix on the grouped sites. Operators supported on disjoint
sets of tiles therefore have exactly factorized expectations.
-/

open Matrix ManyBody
open scoped BigOperators Kronecker InnerProductSpace

namespace TNLean.PEPS.Approximation

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {q : ℕ}

private theorem supported_block_image (owner : V → K) {D : Finset V}
    {A : Matrix (V → Fin q) (V → Fin q) ℂ} (hA : A ∈ supportedOperators (Qudits V q) D) :
    A.submatrix (blockConfigEquiv owner (Qudits V q)) (blockConfigEquiv owner (Qudits V q)) ∈
      supportedOperators (blockSystem owner (Qudits V q)) (D.image owner) := by
  let E := D.image owner
  have hd : D ⊆ blockPreimage owner E :=
    fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩
  obtain ⟨M, he⟩ := exists_eq_place_of_mem_supportedOperators (supportedOperators_mono hd hA)
  let f := blockRegionConfigEquiv owner (Qudits V q) E
  let M' := M.submatrix f f
  let e := blockConfigEquiv owner (Qudits V q)
  have hp := reindex_blockConfigEquiv_place (f := owner) (D' := E) M'
  have hrew : reindex f f M' = M := by ext a b; simp [M', reindex_apply, submatrix_apply]
  change reindex e e (place E M') = place (blockPreimage owner E) (reindex f f M') at hp
  rw [hrew, ← he] at hp
  change A.submatrix e e ∈ _
  rw [← hp, reindex_apply, submatrix_submatrix]
  simpa using place_mem_supportedOperators (D := E) M'

private theorem outer_trace {B : Type*} [Fintype B] (f : EuclideanSpace ℂ B) :
    (vecMulVec f.ofLp (star f.ofLp)).trace = (‖f‖ : ℂ)^2 := by
  rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  rfl

/-- Exact factorization for arbitrary operators whose supports meet disjoint sets of blocks.
The hypothesis specifies the physical amplitudes as a product on the partition; the
individual factors may have arbitrary norms. -/
theorem covariance_eq_zero_of_block_product (owner : V → K)
    (φ : EuclideanSpace ℂ (V → Fin q)) (hφ : ‖φ‖ = 1)
    (f : (k : K) → EuclideanSpace ℂ (blockSystem owner (Qudits V q) k))
    (hprod : ∀ z, φ (blockConfigEquiv owner (Qudits V q) z) = ∏ k, f k (z k))
    {D E : Finset V} (hDE : Disjoint (D.image owner) (E.image owner))
    {A B : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hA : A ∈ supportedOperators (Qudits V q) D) (hB : B ∈ supportedOperators (Qudits V q) E) :
    ⟪φ, toEuclideanCLM (𝕜 := ℂ) (A * B) φ⟫_ℂ =
      ⟪φ, toEuclideanCLM (𝕜 := ℂ) A φ⟫_ℂ * ⟪φ, toEuclideanCLM (𝕜 := ℂ) B φ⟫_ℂ := by
  classical
  let X := blockSystem owner (Qudits V q)
  let e := blockConfigEquiv owner (Qudits V q)
  let ρ (k : K) := vecMulVec (f k).ofLp (star (f k).ofLp)
  let mass (k : K) := (ρ k).trace
  let M := vecMulVec φ.ofLp (star φ.ofLp)
  have hρ : M.submatrix e e = piKronecker ρ := by
    ext z w
    change φ (e z) * star (φ (e w)) = ∏ k, f k (z k) * star (f k (w k))
    rw [hprod, hprod, star_prod, Finset.prod_mul_distrib]
  have htr : ∏ k, mass k = 1 := by
    rw [show (∏ k, mass k) = (piKronecker ρ).trace from (trace_piKronecker ρ).symm, ← hρ,
      trace_submatrix_equiv, outer_trace, hφ]
    norm_num
  let σ (k : K) := (mass k)⁻¹ • ρ k
  have hpos (k : K) : mass k ≠ 0 := fun hk ↦
    one_ne_zero (htr ▸ Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have hσ (k : K) : (σ k).trace = 1 := by
    rw [show (σ k).trace = (mass k)⁻¹ * mass k from trace_smul .., inv_mul_cancel₀ (hpos k)]
  have hσprod : piKronecker σ = M.submatrix e e := by
    rw [hρ]
    ext z w
    change (∏ k, (mass k)⁻¹ * ρ k (z k) (w k)) = _
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, htr, inv_one, one_mul]
    rfl
  have hexp (O : Matrix (V → Fin q) (V → Fin q) ℂ) :
      ⟪φ, toEuclideanCLM (𝕜 := ℂ) O φ⟫_ℂ = (piKronecker σ * O.submatrix e e).trace := by
    change ⟪φ, toEuclideanLin O φ⟫_ℂ = _
    rw [inner_toEuclideanLin_eq_trace, hσprod, submatrix_mul_equiv, trace_submatrix_equiv]
  rw [hexp, hexp, hexp, ← submatrix_mul_equiv A B e e e]
  exact trace_piKronecker_mul_mul σ hσ hDE (supported_block_image owner hA)
    (supported_block_image owner hB)

end TNLean.PEPS.Approximation
