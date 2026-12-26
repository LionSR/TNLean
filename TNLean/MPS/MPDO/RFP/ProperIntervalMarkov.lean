/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.RFPViaTSSAL
public import TNLean.MPS.Operator.Simple.SimpleLocalStructure
import TNLean.MPS.MPDO.Entropy.SourceZCLMarginal
import QICLean.Entropy.StrongSubadditivity.MarkovChain

/-!
# Proper intervals of an exact MPDO fixed point

The one-site versus two-site equality of the chain mutual informations on
successive rings determines all increments of the proper block entropies.
In particular the three regions may have arbitrary lengths, with no bound
on their relative sizes. One site must remain outside the interval.

See arXiv:1606.00608, Definition 4.1 and Appendix C.2, and
`docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 1.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor.IsRFPViaTS

variable {d D : ℕ} {M : MPOTensor d D}

/-- The proper marginal is the physical closure with one copy of the
trace transfer at the cut, divided by the common trace. -/
theorem reducedBlockState_eq_physCloseN (h : IsRFPViaTS M) {N L : ℕ} (hL : L < N) :
    M.reducedBlockState N L hL.le =
      (mpo M 1).trace⁻¹ • physCloseN M L (physTraceTransfer M) := by
  have he := isIdempotentElem_iff.mpr (physTraceTransfer_sq_of_isRFPViaTS M h)
  ext u v
  rw [reducedBlockState_apply_eq_trace_evalWord_mul_physTraceTransfer_pow,
    he.pow_eq (Nat.sub_pos_of_lt hL).ne', h.trace_mpo_eq (by omega : 0 < N)]
  rfl

/-- Every proper marginal is independent of the number of sites traced out. -/
theorem reducedBlockState_eq (h : IsRFPViaTS M) {N N' L : ℕ}
    (hL : L < N) (hL' : L < N') :
    M.reducedBlockState N L hL.le = M.reducedBlockState N' L hL'.le := by
  rw [h.reducedBlockState_eq_physCloseN hL, h.reducedBlockState_eq_physCloseN hL']

private theorem entropy_eq (h : IsRFPViaTS M) (hM : IsMPDO M) {N L : ℕ} (hL : L < N) :
    M.blockEntropy N L hL.le (hM N (by omega)) =
      M.blockEntropy (L + 1) L (by omega) (hM (L + 1) (by omega)) := by
  unfold blockEntropy
  congr 1
  exact h.reducedBlockState_eq hL (Nat.lt_succ_self L)

private theorem entropy_increment (h : IsRFPViaTS M) (hM : IsMPDO M) (hSAL : IsSAL M) :
    let S := fun n ↦ M.blockEntropy (n + 1) n (by omega) (hM (n + 1) (by omega))
    ∀ n : ℕ, 1 ≤ n → S (n + 1) - S n = S 2 - S 1 := by
  intro S n hn
  by_cases hn' : n = 1
  · subst n
    rfl
  have he := (Classical.choose_spec hSAL).2 (n + 2) 1 (by omega) (by omega)
  simp only [mutualInfoChain_eq] at he
  rw [blockEntropy_congr M (n + 2) (show n + 2 - 1 = n + 1 by omega)
        (by omega) (by omega) (hM _ (by omega)),
      blockEntropy_congr M (n + 2) (show n + 2 - (1 + 1) = n by omega)
        (by omega) (by omega) (hM _ (by omega)),
      h.entropy_eq hM (by omega : 1 < n + 2),
      h.entropy_eq hM (by omega : 2 < n + 2),
      h.entropy_eq hM (by omega : n < n + 2)] at he
  dsimp only [S]
  linarith only [he]

private theorem entropy_add (S : ℕ → ℝ)
    (hs : ∀ n : ℕ, 1 ≤ n → S (n + 1) - S n = S 2 - S 1)
    (a b c : ℕ) (hb : 1 ≤ b) :
    S (a + b + c) + S b = S (a + b) + S (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc b]
    linarith only [ih, hs (a + b + c) (by omega), hs (b + c) (by omega)]

/-- Strong subadditivity is saturated across any nonempty middle block of
a proper interval. Positivity at all lengths and nonzero trace at length one
suffice for normalization. -/
theorem isSSAEquality_reducedBlockState (h : IsRFPViaTS M) (hM : IsMPDO M)
    (ht : (mpo M 1).trace ≠ 0) {N a b c : ℕ} (hb : 1 ≤ b) (hlt : a + b + c < N) :
    IsSSAEquality
      ((M.reducedBlockState N (a + b + c) hlt.le).submatrix
        (tripartiteSplitEquiv d a b c).symm (tripartiteSplitEquiv d a b c).symm)
      ((reducedBlockState_posSemidef M N _ hlt.le (hM N (by omega))).submatrix _).1 := by
  have hp := hM N (by omega)
  have hSAL := isSAL_of_isRFPViaTS_of_trace_ne_zero M hM
    (fun _ hn ↦ (h.trace_mpo_eq hn).symm ▸ ht) h
  rw [IsSSAEquality,
    vonNeumannEntropy_tripartiteSplit_eq_blockEntropy M hlt.le hp,
    vonNeumannEntropy_traceAC_eq_blockEntropy M hlt.le hp,
    vonNeumannEntropy_traceC_eq_blockEntropy M hlt.le hp,
    vonNeumannEntropy_traceA_eq_blockEntropy M hlt.le hp,
    h.entropy_eq hM hlt, h.entropy_eq hM (by omega : b < N),
    h.entropy_eq hM (by omega : a + b < N), h.entropy_eq hM (by omega : b + c < N)]
  exact entropy_add (fun n ↦ M.blockEntropy (n + 1) n (by omega) (hM (n + 1) (by omega)))
    (h.entropy_increment hM hSAL) a b c hb

/-- Each such proper interval admits the direct-sum tensor decomposition
of Hayden, Jozsa, Petz and Winter (Theorem 6). This statement makes a
separate existence claim for each cut. -/
theorem exists_etaStructure_reducedBlockState (h : IsRFPViaTS M) (hM : IsMPDO M)
    (ht : (mpo M 1).trace ≠ 0) {N a b c : ℕ} (hb : 1 ≤ b) (hlt : a + b + c < N) :
    Nonempty (EtaStructure
      ((M.reducedBlockState N (a + b + c) hlt.le).submatrix
        (tripartiteSplitEquiv d a b c).symm (tripartiteSplitEquiv d a b c).symm)) := by
  have hp := reducedBlockState_posSemidef M N _ hlt.le (hM N (by omega))
  refine Matrix.hayashi_ssa_equality_characterization_forward _
    ⟨hp.submatrix _, ?_⟩ (h.isSSAEquality_reducedBlockState hM ht hb hlt)
  rw [Matrix.trace_submatrix_equiv]
  exact reducedBlockState_trace M N _ hlt.le (by rw [h.trace_mpo_eq (by omega)]; exact ht)

end MPOTensor.IsRFPViaTS
