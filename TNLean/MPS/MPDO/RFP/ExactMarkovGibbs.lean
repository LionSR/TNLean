/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.MarkovGibbs
public import TNLean.MPS.MPDO.RFP.ReferenceInsertion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Exact MPDO fixed points have a commuting Gibbs decomposition

The Markov weights built on three sites give a single Kraus operator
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

/-- Right multiplication by a positive endpoint weight acts by conjugation
with its square root whenever the input and output are Hermitian. Interior
off-diagonal blocks need not themselves be Hermitian. -/
theorem onEndpoints_sqrt_of_isHermitian {n : ℕ} {X Y : ChainOperator d (n + 2)}
    {A : Pair} (hA : A.PosSemidef) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (he : onEndpoints n (LinearMap.mulRight ℂ A) X = Y) :
    onEndpoints n (singleKrausMap (CFC.sqrt A)) X = Y := by
  let block (Z : ChainOperator d (n + 2)) (u v : Fin n → Fin d) : Pair :=
    Matrix.of fun p q ↦ Z (Fin.cons p.1 (Fin.snoc u p.2)) (Fin.cons q.1 (Fin.snoc v q.2))
  have adj {Z : ChainOperator d (n + 2)} (hz : Z.IsHermitian) (u v : Fin n → Fin d) :
      (block Z v u)ᴴ = block Z u v := by
    ext p q
    exact hz.apply _ _
  have mul (u v) : block X u v * A = block Y u v := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [← he]
    exact (onEndpoints_apply X (LinearMap.mulRight ℂ A) u v i j k l).symm
  apply ext_endpoints
  intro u v i j k l
  have hc : Commute A (block X u v) := by
    have h := congrArg Matrix.conjTranspose (mul v u)
    rw [conjTranspose_mul, hA.isHermitian.eq, adj hX, adj hY] at h
    exact h.trans (mul u v).symm
  have hs : Commute (CFC.sqrt A) (block X u v) := by
    rw [CFC.sqrt_eq_real_sqrt _ hA.nonneg, cfcₙ_eq_cfc]
    exact hc.cfc_real _
  rw [onEndpoints_apply]
  change singleKrausMap (CFC.sqrt A) (block X u v) (i, k) (j, l) = block Y u v (i, k) (j, l)
  rw [singleKrausMap_apply, conjTranspose_cfc_sqrt, hs.eq, Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self A hA.nonneg, mul]

private theorem close_last (B : CommutingBond d) (n : ℕ) (X : ChainOperator d (n + 2)) :
    onEndpoints n (LinearMap.mulRight ℂ (B.pairBond.submatrix Prod.swap Prod.swap)) X =
      X * B.bondAt (by omega : 2 ≤ n + 2) (Fin.last (n + 1)) := by
  apply ext_endpoints
  intro u v i j k l
  let e := interiorEndsEquiv d n
  have he (p : (Fin n → Fin d) × Fin d × Fin d) :
      e.symm p = Fin.cons p.2.1 (Fin.snoc p.1 p.2.2) := rfl
  rw [onEndpoints_apply, LinearMap.mulRight_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [he, B.bondAt_last_apply, Fintype.sum_prod_type]

/-- If a positive endpoint weight turns every open marginal into the open
product, a single Kraus operator on the two ends produces the closed
product at all lengths. This operation need not preserve trace. -/
theorem CommutingBond.exists_closing_kraus (B : CommutingBond d) (hM : IsMPDO M)
    {A : Pair} (hA : A.PosSemidef)
    (he : ∀ n : ℕ, onEndpoints n (LinearMap.mulRight ℂ A) (M.openMarginal (n + 2)) =
      B.openProduct n) :
    ∃ W : Pair, ∀ n : ℕ, onEndpoints n (singleKrausMap W) (M.openMarginal (n + 2)) =
      B.product (by omega : 2 ≤ n + 2) := by
  let S := B.pairBond.submatrix Prod.swap Prod.swap
  have hs : S.PosSemidef :=
    (B.bond_pos.submatrix (finTwoArrowEquiv (Fin d)).symm).submatrix Prod.swap
  have comp : singleKrausMap (CFC.sqrt S * CFC.sqrt A) =
      (singleKrausMap (CFC.sqrt S)).comp (singleKrausMap (CFC.sqrt A)) := by
    apply LinearMap.ext
    intro Z
    simp only [LinearMap.comp_apply, singleKrausMap_apply, conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨CFC.sqrt S * CFC.sqrt A, fun n ↦ ?_⟩
  have hx : (M.openMarginal (n + 2)).PosSemidef :=
    reducedBlockState_posSemidef M (n + 3) (n + 2) (by omega) (hM _ (by omega))
  have hy : (B.openProduct n).PosSemidef := by
    apply posSemidef_list_prod
    · intro Z hZ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hZ
      exact B.bondAt_posSemidef _ i.castSucc
    · rw [List.pairwise_ofFn]
      exact fun i j _ ↦ B.bondAt_comm _ i.castSucc j.castSucc
  rw [comp, onEndpoints_comp, onEndpoints_sqrt_of_isHermitian hA hx.isHermitian
    hy.isHermitian (he n)]
  apply onEndpoints_sqrt_of_isHermitian hs hy.isHermitian (B.product_posSemidef _).isHermitian
  unfold S
  rw [close_last, B.product_eq_openProduct_mul]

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
  obtain ⟨W, hw⟩ := B.exists_closing_kraus hM (hk.kronecker hl).posSemidef he
  exact ⟨B, openPair_supported B hk hl hb, ⟨singleKrausMap W, fun n ↦ hw (n + 1)⟩,
    h.exists_reference_insertion B _ he⟩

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
