/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Periodic.FirstSite
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Entropy.VonNeumann.EntropyDecomposition
import TNLean.MPS.Operator.DensityOperator.MutualInfoMonotone

/-!
# Saturated area law for local orthogonal sums

Let the periodic operators of `M` be sums, with positive weights, of matrix product density
operators supported on pairwise orthogonal subspaces of the first site. The weights may depend on
the chain length. The sector label remains visible in every nonempty marginal, so the entropy of a
marginal is the Shannon entropy of the sector probabilities plus the averaged sector entropies.
Hence, for `1 ≤ L < N`,

`I_L(M) = H(p) + ∑ s, p s * I_L(K s)`,

where `p` does not depend on `L`. Since each `I_L(K s)` is nondecreasing in `L` below half the
chain, `M` satisfies the saturated area law if and only if every sector does.

## Main results

* `MPOTensor.mutualInfoChain_eq_of_localOrthogonalSum`: the displayed identity.
* `MPOTensor.isSAL_iff_of_localOrthogonalSum`: the saturated area law in the sum and in the sectors.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Appendix C.2, lines 1748--1781 and Proposition `prop4to2`, lines 1801--1808.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {d D : ℕ} {ι : Type*} [Fintype ι] {dim : ι → ℕ}

/-- A one-site matrix fixing the local tensor on the ket index fixes the periodic operators.

Source: arXiv:1606.00608, Appendix C.2, lines 1733--1770. -/
theorem firstSiteMatrix_mul_mpo_of_ketLeftMul_eq
    (M : MPOTensor d D) (P : Matrix (Fin d) (Fin d) ℂ) (hPM : ketLeftMul M P = M) (n : ℕ) :
    firstSiteMatrix P n * mpo M (n + 1) = mpo M (n + 1) := by
  ext σ τ
  obtain ⟨a, σ, rfl⟩ : ∃ a σ', σ = Fin.cons a σ' := ⟨_, _, (Fin.cons_self_tail σ).symm⟩
  obtain ⟨b, τ, rfl⟩ : ∃ b τ', τ = Fin.cons b τ' := ⟨_, _, (Fin.cons_self_tail τ).symm⟩
  have h : ∑ i, P a i • M (i, b) = M (a, b) := congrFun hPM (a, b)
  rw [firstSiteMatrix_mul_apply]
  simp only [Fin.cons_zero, Function.comp_def, Fin.cons_succ, mpo_cons_cons]
  rw [← h, Matrix.sum_mul, Matrix.trace_sum]
  simp

/-- Support on the first site passes to every nonempty marginal.

Source: arXiv:1606.00608, Appendix C.2, lines 1760--1770. -/
private theorem firstSiteMatrix_mul_reducedBlockState
    {M : MPOTensor d D} {P : Matrix (Fin d) (Fin d) ℂ} {n L : ℕ} (hL : L + 1 ≤ n + 1)
    (hP : firstSiteMatrix P n * mpo M (n + 1) = mpo M (n + 1)) :
    firstSiteMatrix P L * reducedBlockState M (n + 1) (L + 1) hL =
      reducedBlockState M (n + 1) (L + 1) hL := by
  have hP' : firstSiteMatrix P n * normalizedMPO M (n + 1) = normalizedMPO M (n + 1) := by
    rw [normalizedMPO, Matrix.mul_smul, hP]
  ext u v
  rw [firstSiteMatrix_mul_apply]
  simp_rw [reducedBlockState_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h (x : Fin d) (u' : Fin L → Fin d) :
      (Fin.append (Fin.cons x u' : Fin (L + 1) → Fin d) w ∘
        Fin.cast (show n + 1 = L + 1 + (n + 1 - (L + 1)) by omega) : Fin (n + 1) → Fin d) =
      Fin.cons x (Fin.append u' w ∘ Fin.cast (by omega)) := by
    rw [Fin.append_cons]
    funext i
    refine Fin.cases rfl (fun j ↦ rfl) i
  obtain ⟨a, u, rfl⟩ : ∃ a u', u = Fin.cons a u' := ⟨_, _, (Fin.cons_self_tail u).symm⟩
  simp only [Fin.cons_zero, Function.comp_def, Fin.cons_succ] at h ⊢
  simp only [h]
  refine Eq.trans ?_ (congrFun (congrFun hP' _) _)
  rw [firstSiteMatrix_mul_apply]
  simp only [Fin.cons_zero, Function.comp_def, Fin.cons_succ]

/-- The probability of a sector in the normalized length-`N` state.

Source: arXiv:1606.00608, Appendix C.2, lines 1753--1770. -/
noncomputable def localOrthogonalSectorProbability
    (M : MPOTensor d D) (K : (s : ι) → MPOTensor d (dim s)) (w : ι → ℝ) (N : ℕ) (s : ι) : ℝ :=
  w s * (mpo (K s) N).trace.re / (mpo M N).trace.re

section FixedLength

variable {M : MPOTensor d D} {K : (s : ι) → MPOTensor d (dim s)}
  {P : ι → Matrix (Fin d) (Fin d) ℂ} {w : ι → ℝ} {N : ℕ}

omit [Fintype ι] in
/-- Every sector has positive probability.

Source: arXiv:1606.00608, Appendix C.2, lines 1753--1770. -/
theorem localOrthogonalSectorProbability_pos (hw : ∀ s, 0 < w s)
    (hMtr : 0 < (mpo M N).trace) (hKtr : ∀ s, 0 < (mpo (K s) N).trace) (s : ι) :
    0 < localOrthogonalSectorProbability M K w N s :=
  div_pos (mul_pos (hw s) (Complex.pos_iff.mp (hKtr s)).1) (Complex.pos_iff.mp hMtr).1

/-- Every marginal of the sum is the average of the sector marginals, with the same probabilities
at every block length.

Source: arXiv:1606.00608, Appendix C.2, equation `entropiesj`, lines 1760--1770. -/
theorem reducedBlockState_eq_sum_localOrthogonalSectorProbability_smul
    (hM : mpo M N = ∑ s, (w s : ℂ) • mpo (K s) N)
    (hMtr : 0 < (mpo M N).trace) (hKtr : ∀ s, 0 < (mpo (K s) N).trace) {L : ℕ} (hL : L ≤ N) :
    reducedBlockState M N L hL = ∑ s,
      (localOrthogonalSectorProbability M K w N s : ℂ) • reducedBlockState (K s) N L hL := by
  have hre {z : ℂ} (hz : 0 < z) : (z.re : ℂ) = z :=
    Complex.ext rfl (by simpa using (Complex.pos_iff.mp hz).2)
  have hfull : normalizedMPO M N = ∑ s,
      (localOrthogonalSectorProbability M K w N s : ℂ) • normalizedMPO (K s) N := by
    simp only [normalizedMPO, localOrthogonalSectorProbability, smul_smul, Complex.ofReal_div,
      Complex.ofReal_mul, hre hMtr, hre (hKtr _)]
    nth_rewrite 2 [hM]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul]
    congr 1
    field_simp [hMtr.ne', (hKtr s).ne']
  ext u v
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, reducedBlockState_eq_sum, hfull,
    Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- The entropy of a nonempty marginal is the Shannon entropy of the sector probabilities plus the
averaged sector entropies.

Source: arXiv:1606.00608, Appendix C.2, equation `entropiesj`, lines 1760--1780. -/
theorem blockEntropy_eq_sum_localOrthogonalSectorProbability
    (hw : ∀ s, 0 < w s) (hP : ∀ s, IsOrthogonalProjection (P s))
    (hPP : ∀ {s t}, s ≠ t → P s * P t = 0)
    (hM : mpo M N = ∑ s, (w s : ℂ) • mpo (K s) N)
    (hsupp : ∀ s n, N = n + 1 → firstSiteMatrix (P s) n * mpo (K s) (n + 1) = mpo (K s) (n + 1))
    (hMpos : (mpo M N).PosSemidef) (hKpos : ∀ s, (mpo (K s) N).PosSemidef)
    (hMtr : 0 < (mpo M N).trace) (hKtr : ∀ s, 0 < (mpo (K s) N).trace)
    {L : ℕ} (hL0 : 0 < L) (hL : L ≤ N) :
    blockEntropy M N L hL hMpos = ∑ s,
      (Real.negMulLog (localOrthogonalSectorProbability M K w N s) +
        localOrthogonalSectorProbability M K w N s * blockEntropy (K s) N L hL (hKpos s)) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hL0.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show N ≠ 0 by omega)
  have hρ s := reducedBlockState_posSemidef (K s) (n + 1) (L + 1) hL (hKpos s)
  have hQρ s := firstSiteMatrix_mul_reducedBlockState hL (hsupp s n rfl)
  have hρQ s : reducedBlockState (K s) (n + 1) (L + 1) hL * firstSiteMatrix (P s) L =
      reducedBlockState (K s) (n + 1) (L + 1) hL := by
    simpa only [Matrix.conjTranspose_mul, (hρ s).isHermitian.eq,
      (firstSiteMatrix_isHermitian (hP s).1 L).eq] using congrArg Matrix.conjTranspose (hQρ s)
  have hp s := localOrthogonalSectorProbability_pos (M := M) hw hMtr hKtr s
  refine (vonNeumannEntropy_eq_sum_of_pairwise_annihilating_supports
    (reducedBlockState M (n + 1) (L + 1) hL) (reducedBlockState_isHermitian M _ _ hL hMpos)
    (fun s ↦ (localOrthogonalSectorProbability M K w (n + 1) s : ℂ) •
      reducedBlockState (K s) (n + 1) (L + 1) hL) (fun s ↦ firstSiteMatrix (P s) L)
    (fun s ↦ ((hρ s).smul (by exact_mod_cast (hp s).le)).isHermitian)
    (reducedBlockState_eq_sum_localOrthogonalSectorProbability_smul hM hMtr hKtr hL)
    (fun s ↦ ⟨by rw [Matrix.mul_smul, hQρ], by rw [Matrix.smul_mul, hρQ]⟩)
    fun s t hst ↦ ?_).trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  · rw [firstSiteMatrix_mul_firstSiteMatrix, hPP hst]
    ext u v
    simp [firstSiteMatrix]
  · refine Eq.trans ?_ (add_comm _ _)
    rw [blockEntropy]
    convert vonNeumannEntropy_smul (hρ s) (reducedBlockState_trace (K s) _ _ hL (hKtr s).ne')
      (localOrthogonalSectorProbability M K w (n + 1) s)

/-- The mutual information of a local orthogonal sum is the Shannon entropy of the sector
probabilities plus the averaged sector mutual informations.

Source: arXiv:1606.00608, Appendix C.2, lines 1760--1780. -/
theorem mutualInfoChain_eq_of_localOrthogonalSum
    (hw : ∀ s, 0 < w s) (hP : ∀ s, IsOrthogonalProjection (P s))
    (hPP : ∀ {s t}, s ≠ t → P s * P t = 0)
    (hM : mpo M N = ∑ s, (w s : ℂ) • mpo (K s) N)
    (hsupp : ∀ s n, N = n + 1 → firstSiteMatrix (P s) n * mpo (K s) (n + 1) = mpo (K s) (n + 1))
    (hMpos : (mpo M N).PosSemidef) (hKpos : ∀ s, (mpo (K s) N).PosSemidef)
    (hMtr : 0 < (mpo M N).trace) (hKtr : ∀ s, 0 < (mpo (K s) N).trace)
    {L : ℕ} (hL0 : 0 < L) (hL : L < N) :
    mutualInfoChain M N L hL.le hMpos =
      ∑ s, Real.negMulLog (localOrthogonalSectorProbability M K w N s) +
        ∑ s, localOrthogonalSectorProbability M K w N s *
          mutualInfoChain (K s) N L hL.le (hKpos s) := by
  have hS {l : ℕ} (hl0 : 0 < l) (hl : l ≤ N) :=
    blockEntropy_eq_sum_localOrthogonalSectorProbability hw hP hPP hM hsupp hMpos hKpos hMtr hKtr
      hl0 hl
  simp only [mutualInfoChain_eq]
  rw [hS hL0 hL.le, hS (by omega) (Nat.sub_le N L), hS (by omega) le_rfl]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

end FixedLength

/-- **Saturated area law of a local orthogonal sum.** Let the operators of `M` on at least two sites
be sums, with positive weights that may depend on the chain length, of the operators of tensors
`K s` that are positive with nonzero trace and supported on pairwise orthogonal projections of the
first site. Then `M` satisfies the saturated area law if and only if every `K s` does.

The forward implication is the sectorwise entropy argument of arXiv:1606.00608, Appendix C.2,
lines 1748--1781. The backward implication is the final sentence of Proposition `prop4to2`,
lines 1801--1808, with the sectorwise saturated area law as an explicit hypothesis; see
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`. -/
theorem isSAL_iff_of_localOrthogonalSum [Nonempty ι]
    (M : MPOTensor d D) (K : (s : ι) → MPOTensor d (dim s))
    (P : ι → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ s, IsOrthogonalProjection (P s))
    (hPP : ∀ {s t}, s ≠ t → P s * P t = 0)
    (hM : ∀ N, 0 < N → ∃ w : ι → ℝ, (∀ s, 0 < w s) ∧ mpo M N = ∑ s, (w s : ℂ) • mpo (K s) N)
    (hsupp : ∀ s n, 0 < n → firstSiteMatrix (P s) n * mpo (K s) (n + 1) = mpo (K s) (n + 1))
    (hK : ∀ s, IsMPDO (K s)) (hKtr : ∀ s N, 0 < N → (mpo (K s) N).trace ≠ 0) :
    IsSAL M ↔ ∀ s, IsSAL (K s) := by
  have hKtr' {N : ℕ} (hN : 0 < N) (s : ι) : 0 < (mpo (K s) N).trace :=
    (hK s N hN).trace_nonneg.lt_of_ne' (hKtr s N hN)
  have hMpdo : IsMPDO M := fun N hN ↦ by
    obtain ⟨w, hw, hMN⟩ := hM N hN
    exact hMN ▸ Matrix.posSemidef_sum _ fun s _ ↦ (hK s N hN).smul (by exact_mod_cast (hw s).le)
  have hMtr {N : ℕ} (hN : 0 < N) : 0 < (mpo M N).trace := by
    obtain ⟨w, hw, hMN⟩ := hM N hN
    rw [hMN, Matrix.trace_sum]
    exact Finset.sum_pos (fun s _ ↦ by
      rw [Matrix.trace_smul]
      exact mul_pos (by exact_mod_cast hw s) (hKtr' hN s)) Finset.univ_nonempty
  have hstep (N L : ℕ) (hL : 1 ≤ L) (hLN : L < N / 2) : ∃ p : ι → ℝ, (∀ s, 0 < p s) ∧
      (mutualInfoChain M N L (by omega) (hMpdo N (by omega)) =
          mutualInfoChain M N (L + 1) (by omega) (hMpdo N (by omega)) ↔
        ∑ s, p s * mutualInfoChain (K s) N L (by omega) (hK s N (by omega)) =
          ∑ s, p s * mutualInfoChain (K s) N (L + 1) (by omega) (hK s N (by omega))) := by
    obtain ⟨w, hw, hMN⟩ := hM N (by omega)
    have hI {l : ℕ} (hl0 : 0 < l) (hl : l < N) :=
      mutualInfoChain_eq_of_localOrthogonalSum hw hP hPP hMN
        (fun s n hn ↦ hsupp s n (by omega)) (hMpdo N (by omega)) (fun s ↦ hK s N (by omega))
        (hMtr (by omega)) (hKtr' (by omega)) hl0 hl
    exact ⟨_, localOrthogonalSectorProbability_pos (N := N) hw (hMtr (by omega))
      (hKtr' (by omega)), by
      rw [hI hL (by omega), hI (l := L + 1) (by omega) (by omega), add_right_inj]⟩
  constructor
  · rintro ⟨_, _, hSAL⟩ s
    refine ⟨hK s, hKtr s, fun N L hL hLN ↦ ?_⟩
    obtain ⟨p, hp, h⟩ := hstep N L hL hLN
    exact eq_of_weighted_sum_eq_of_pos_of_le p _ _ hp
      (fun t ↦ mutualInfoChain_monotone (K t) (by omega) (hK t N (by omega))
        (hKtr t N (by omega))) (h.mp (hSAL N L hL hLN)) s
  · intro hSAL
    refine ⟨hMpdo, fun N hN ↦ (hMtr hN).ne', fun N L hL hLN ↦ ?_⟩
    obtain ⟨p, -, h⟩ := hstep N L hL hLN
    refine h.mpr (Finset.sum_congr rfl fun s _ ↦ ?_)
    obtain ⟨_, _, hs⟩ := hSAL s
    rw [hs N L hL hLN]

end MPOTensor
