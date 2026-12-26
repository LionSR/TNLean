/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.EndpointRecovery
public import TNLean.MPS.MPDO.Entropy.MarkovBond
public import TNLean.MPS.MPDO.RFP.LocalBondCriterion
import QICLean.Algebra.Word.OrderedProduct

/-!
# A single recurrence for all proper intervals

Take the Markov decomposition of the three-site proper marginal once.
Expanding only its first site carries every identity between slices on
the last two sites to arbitrary lengths. In particular the middle-site
weights and the two-site bond remain fixed.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 2.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor

variable {d D : ℕ} (M : MPOTensor d D)

local notation "Site" => Matrix (Fin d) (Fin d) ℂ
local notation "Pair" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- The state of an interval, using a ring with one site outside it. -/
noncomputable def openMarginal (n : ℕ) : ChainOperator d n :=
  M.reducedBlockState (n + 1) n (Nat.le_succ n)

/-- The open two-site state in pair coordinates. -/
noncomputable def openPair : Pair := pairBondMatrix (M.openMarginal 2)

/-- The open three-site state in product coordinates. -/
noncomputable def openTriple : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ :=
  (M.openMarginal 3).submatrix (finThreeArrowEquiv (Fin d)).symm (finThreeArrowEquiv (Fin d)).symm

variable {M}

namespace IsRFPViaTS

theorem openMarginal_eq (h : IsRFPViaTS M) (n : ℕ) :
    M.openMarginal n = (mpo M 1).trace⁻¹ • physCloseN M n (physTraceTransfer M) :=
  h.reducedBlockState_eq_physCloseN (Nat.lt_succ_self n)

theorem openPair_eq (h : IsRFPViaTS M) :
    M.openPair = (mpo M 1).trace⁻¹ • physClose2 M (physTraceTransfer M) := by
  rw [openPair, h.openMarginal_eq, ← physCloseN_two_eq_physClose2]
  rfl

theorem openTriple_eq (h : IsRFPViaTS M) :
    M.openTriple = (mpo M 1).trace⁻¹ • physClose3 M (physTraceTransfer M) := by
  rw [openTriple, h.openMarginal_eq, ← physCloseN_three_eq_physClose3]
  rfl

/-- Both marginals of the open triple are the same open pair. -/
theorem openTriple_marginals (h : IsRFPViaTS M) :
    traceC_ABC M.openTriple = M.openPair ∧ traceA_ABC M.openTriple = M.openPair := by
  have he := physTraceTransfer_sq_of_isRFPViaTS M h
  rw [h.openTriple_eq, h.openPair_eq]
  constructor
  · ext ⟨i, u⟩ ⟨j, v⟩
    simp only [traceC_ABC, Matrix.smul_apply, smul_eq_mul, physClose3_apply, physClose2_apply,
      ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
    rw [Matrix.mul_assoc _ (∑ k, M (k, k))]
    exact congrArg (fun E ↦ (mpo M 1).trace⁻¹ * trace (M (i, j) * M (u, v) * E)) he
  · ext ⟨u, k⟩ ⟨v, l⟩
    simp only [traceA_ABC, Matrix.smul_apply, smul_eq_mul, physClose3_apply, physClose2_apply,
      ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (∑ i, M (i, i)),
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    exact congrArg (fun E ↦ (mpo M 1).trace⁻¹ * trace (M (u, v) * (M (k, l) * E))) he

/-- One pair of positive weights and a commuting bond from the three-site
Markov decomposition. All data are in the original physical coordinates. -/
theorem exists_open_bond (h : IsRFPViaTS M) (hM : IsMPDO M) (ht : (mpo M 1).trace ≠ 0) :
    ∃ (B : CommutingBond d) (K L : Site), K.PosDef ∧ L.PosDef ∧
      Commute M.openPair (K ⊗ₖ (1 : Site)) ∧ Commute M.openPair ((1 : Site) ⊗ₖ L) ∧
      B.pairBond = M.openPair * (K ⊗ₖ L) ∧
      ∀ i j k l, (Matrix.of fun u v ↦ M.openTriple (i, u, k) (j, v, l)) =
        bipartiteBlock M.openPair i j * (L * K) * bipartiteSlice M.openPair k l := by
  have hsal := isSAL_of_isRFPViaTS_of_trace_ne_zero M hM
    (fun _ hn ↦ (h.trace_mpo_eq hn).symm ▸ ht) h
  have hη : Nonempty (EtaStructure M.openTriple) := by
    simpa only [openTriple, openMarginal, funext (finThreeArrowEquiv_symm_apply (α := Fin d))]
      using exists_etaStructure_reducedBlockState_three_of_isSAL M hsal (by decide : 4 ≤ 4)
  have hp : M.openTriple.PosSemidef :=
    (reducedBlockState_posSemidef M 4 3 (by decide) (hM 4 (by decide))).submatrix _
  obtain ⟨ha, hb⟩ := h.openTriple_marginals
  obtain ⟨K, L, hk, hl, hk', hl', hp', hc, he⟩ := exists_commuting_markov_bond hp hη.some ha hb
  obtain ⟨B, hB⟩ := CommutingBond.exists_of_overlappingLifts_commute _ hp' hc
  exact ⟨B, K, L, hk, hl, hk', hl', hB, he⟩

private theorem eval_snoc {n : ℕ} (u v : Fin n → Fin d) (i j : Fin d) :
    evalWord M (List.ofFn (Fin.snoc u i)) (List.ofFn (Fin.snoc v j)) =
      evalWord M (List.ofFn u) (List.ofFn v) * M (i, j) := by
  rw [List.ofFn_snoc, List.ofFn_snoc, evalWord_append M _ _ _ _ (by simp)]
  simp [evalWord]

private theorem expand_left (h : IsRFPViaTS M) (n : ℕ) :
    ∃ R : Site →ₗ[ℂ] ChainOperator d (n + 1),
      (∀ i j u v, R (bipartiteSlice M.openPair i j) u v =
        M.openMarginal (n + 2) (Fin.snoc u i) (Fin.snoc v j)) ∧
      ∀ i j k l u v, R (Matrix.of fun a b ↦ M.openTriple (a, i, k) (b, j, l)) u v =
        M.openMarginal (n + 3) (Fin.snoc (Fin.snoc u i) k) (Fin.snoc (Fin.snoc v j) l) := by
  obtain ⟨_, R, _, _, _, hr⟩ := h.exists_block_channels n
  let e := Equiv.funUnique (Fin 1) (Fin d)
  let T := R ∘ₗ Matrix.equivReindexMap e.symm
  have he (X) : T (physClose1 M X) = physCloseN M (n + 1) X := by
    have hu : Matrix.equivReindexMap e.symm (physClose1 M X) = physCloseN M 1 X := by
      ext u v
      simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv,
        Matrix.reindex_apply, List.ofFn_succ, e, evalWord]
    rw [show T = _ from rfl, LinearMap.comp_apply, hu, hr]
  refine ⟨T, ?_, ?_⟩
  · intro i j u v
    have hp : bipartiteSlice M.openPair i j =
        (mpo M 1).trace⁻¹ • physClose1 M (M (i, j) * physTraceTransfer M) := by
      rw [h.openPair_eq]
      ext
      simp [Matrix.mul_assoc]
    rw [hp, map_smul, he, h.openMarginal_eq]
    simp only [Matrix.smul_apply, physCloseN_apply, eval_snoc, Matrix.mul_assoc]
  · intro i j k l u v
    have hp : (Matrix.of fun a b ↦ M.openTriple (a, i, k) (b, j, l)) =
        (mpo M 1).trace⁻¹ • physClose1 M (M (i, j) * M (k, l) * physTraceTransfer M) := by
      rw [h.openTriple_eq]
      ext
      simp [Matrix.mul_assoc]
    rw [hp, map_smul, he, h.openMarginal_eq]
    simp only [Matrix.smul_apply, physCloseN_apply, eval_snoc, Matrix.mul_assoc]

/-- Every last-pair recurrence of the open triple persists after expanding
the first site to an arbitrary nonempty block. -/
theorem open_recursion (h : IsRFPViaTS M) (Z : Site)
    (ht : ∀ i j k l, (Matrix.of fun u v ↦ M.openTriple (i, u, k) (j, v, l)) =
      bipartiteBlock M.openPair i j * Z * bipartiteSlice M.openPair k l)
    (n : ℕ) (u v : Fin (n + 1) → Fin d) (i j k l : Fin d) :
    M.openMarginal (n + 3) (Fin.snoc (Fin.snoc u i) k) (Fin.snoc (Fin.snoc v j) l) =
      ∑ t, (∑ s, M.openMarginal (n + 2) (Fin.snoc u i) (Fin.snoc v s) * Z s t) *
        M.openPair (t, k) (j, l) := by
  obtain ⟨T, hp, ht'⟩ := h.expand_left n
  have he : (Matrix.of fun a b ↦ M.openTriple (a, i, k) (b, j, l)) =
      ∑ t, M.openPair (t, k) (j, l) • ∑ s, Z s t • bipartiteSlice M.openPair i s := by
    ext a b
    change (Matrix.of fun x y ↦ M.openTriple (a, x, k) (b, y, l)) i j = _
    rw [ht]
    simp only [Matrix.mul_apply, bipartiteBlock_apply, bipartiteSlice_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm]; simp only [mul_comm (Z _ _)]
  rw [← ht', he, map_sum]
  simp only [map_smul, map_sum, Matrix.sum_apply, Matrix.smul_apply, hp, smul_eq_mul]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm]; simp only [mul_comm (Z _ _)]

end IsRFPViaTS

end MPOTensor
