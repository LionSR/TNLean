/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.MarkovGibbs
public import TNLean.MPS.MPDO.RFP.ReferenceInsertion

/-!
# Exact MPDO fixed points have a commuting Gibbs decomposition

The Markov weights built on three sites give a single linear operation
closing all proper marginals. The resulting endpoint reference supplies
a fixed two-site interaction. A fixed virtual insertion sharpens the
three-site bound `d ^ 3` on the number of positive coefficients to `d`.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex` and compare
arXiv:1606.00608, Definition 4.1 and Theorem 4.15. This state-level
statement imposes no length-independence condition on fusion coefficients.
-/

@[expose] public section

open Matrix ManyBody NormedSpace
open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

local notation "Site" => Matrix (Fin d) (Fin d) ℂ
local notation "Pair" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

private theorem close_last (B : CommutingBond d) (Y : Pair)
    (n : ℕ) (X : ChainOperator d (n + 2)) :
    onEndpoints n (LinearMap.mulRight ℂ (Y * B.pairBond.submatrix Prod.swap Prod.swap)) X =
      onEndpoints n (LinearMap.mulRight ℂ Y) X *
        B.bondAt (by omega : 2 ≤ n + 2) (Fin.last (n + 1)) := by
  apply ext_endpoints
  intro u v i j k l
  let e := interiorEndsEquiv d n
  have he (p : (Fin n → Fin d) × Fin d × Fin d) :
      e.symm p = Fin.cons p.2.1 (Fin.snoc p.1 p.2.2) := rfl
  rw [onEndpoints_apply, LinearMap.mulRight_apply, ← Matrix.mul_assoc,
    Matrix.mul_apply, Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [he, B.bondAt_last_apply, mul_ite, mul_zero,
    onEndpoints_apply, LinearMap.mulRight_apply, Matrix.submatrix_apply]
  simp [Fintype.sum_prod_type]

private theorem openPair_supported (B : CommutingBond d) {K L : Site}
    (hk : K.PosDef) (hl : L.PosDef) (hb : B.pairBond = M.openPair * (K ⊗ₖ L)) :
    B.bond_pos.supportProj * M.reducedBlockState 3 2 (by decide) =
      M.reducedBlockState 3 2 (by decide) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finTwoArrowEquiv (Fin d))
  have he : e B.bond = e (M.reducedBlockState 3 2 (by decide)) * (K ⊗ₖ L) := hb
  apply e.injective
  rw [map_mul]
  apply (hk.kronecker hl).isUnit.mul_right_cancel
  rw [Matrix.mul_assoc, ← he, ← map_mul, B.bond_pos.supportProj_mul_self]

/-- The Markov triple constructs a single reference that is supported
on all locally allowed states and closes by an endpoint operation.
The same reference also admits one virtual insertion for all lengths. -/
theorem IsRFPViaTS.exists_endpointReference (h : IsRFPViaTS M) (hM : IsMPDO M)
    (ht : (mpo M 1).trace ≠ 0) :
    ∃ B : CommutingBond d, B.IsEndpointReference M := by
  obtain ⟨B, K, L, hk, hl, hk', _, hb, hrec⟩ := h.exists_open_bond hM ht
  have he := h.open_scaled_eq_product B K L hk' hb hrec
  refine ⟨B, openPair_supported B hk hl hb,
    ⟨LinearMap.mulRight ℂ ((K ⊗ₖ L) * B.pairBond.submatrix Prod.swap Prod.swap), ?_⟩,
    h.exists_reference_insertion B _ he⟩
  intro n
  change onEndpoints (n + 1) _ (M.openMarginal (n + 3)) = _
  rw [close_last, he, B.product_eq_openProduct_mul]

/-- **Exact MPDO fixed-point state decomposition.** The same Hermitian
two-site interaction and the same set of at most `d` positive real
coefficients work on every ring of length at least two. The spectral
projections may vary with the length. The only hypotheses are positivity,
nonzero one-site trace and the channels acting on every insertion. -/
theorem IsRFPViaTS.exists_markov_gibbs_decomposition (h : IsRFPViaTS M)
    (hM : IsMPDO M) (ht : (mpo M 1).trace ≠ 0) :
    ∃ (H : ChainOperator d 2) (s : Finset ℝ), H.IsHermitian ∧
      s.card ≤ d ∧ (∀ t ∈ s, 0 < t) ∧
      ∀ N : ℕ, ∀ hN : 2 ≤ N,
        let term := fun i : Fin N ↦
          placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) H
        (∀ i j, Commute (term i) (term j)) ∧
        ∃ P : ℝ → ChainOperator d N,
          (∀ t, IsOrthogonalProjection (P t)) ∧ (∀ t u, t ≠ u → P t * P u = 0) ∧
          (∀ t, Commute (P t) (∑ i, term i)) ∧
          normalizedMPO M N = exp (-(∑ i, term i)) * ∑ t ∈ s, (t : ℂ) • P t := by
  obtain ⟨B, b⟩ := h.exists_endpointReference hM ht
  obtain ⟨s, _, hc, hp, _, he⟩ := b.exists_gibbs_projections h hM ht
  refine ⟨B.interaction, s, B.interaction_isHermitian, hc, hp, ?_⟩
  intro N hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨P, hP, ho, hcP, _, hρ⟩ := he n
  exact ⟨B.interaction_commute (by omega), P, hP, ho, hcP, hρ⟩

end MPOTensor
