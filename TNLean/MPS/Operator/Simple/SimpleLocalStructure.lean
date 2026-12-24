/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Defs
public import TNLean.MPS.Operator.Simple.SimpleLocalInverseMaps
public import TNLean.MPS.Operator.DensityOperator.ZCL
public import QICLean.Entropy.StrongSubadditivity.MarkovChain
public import TNLean.MPS.Operator.DensityOperator.MutualInfoMonotone

/-!
# Simple MPDO local structure

This file states the local entropy-theoretic part of the simple MPDO
renormalization fixed-point argument from Appendix C.2 of
arXiv:1606.00608 (Cirac–Pérez-García–Schuch–Verstraete).

## Main declarations

- `MPOTensor.EtaStructure`: the quantum-Markov decomposition on the middle
  subsystem supplied by equality in strong subadditivity.
- `MPOTensor.isSSAEquality_tripartite_of_isSAL` and
  `MPOTensor.isSSAEquality_threeSite_of_isSAL`: saturation of the area law gives
  equality in strong subadditivity for the marginal used in Lemma C.2 and for
  its three-site specialization.
- `MPOTensor.sal_implies_eta_structure`: equality in strong subadditivity gives
  the local structure by the Hayashi equality characterization.
- `MPOTensor.exists_etaStructure_reducedBlockState_three_of_isSAL`: the
  first-three-site marginal of every chain of length at least four has this
  local structure.
- `MPOTensor.exists_etaStructure_reducedBlockState_of_isSAL`: its specialization
  to the four-site chain.
- `MPOTensor.etaOperators`: the type of families of neighboring operators
  `η_{k,h}` over a fixed Hayashi decomposition.

## The later steps of Appendix C.2

Lemma C.4 constructs the operators `η_{k,h}` by applying local inverse maps,
which exist because the simple tensor is injective. The comparison of
`MPOTensor.inverseMapThreeSiteContraction_eq` with the Hayashi sectors gives a
factorization of the tensor `K` whose neighboring operators satisfy, for every
`N`,
\[
  \widetilde\sigma^{(N)}(K)
    = \bigoplus_{k_1,\ldots,k_N}\bigotimes_{n=1}^N \eta_{k_n,k_{n+1}}.
\]
The factorization has a coherently positive choice, and
`MPOTensor.nonempty_commutingForm_of_isSAL` assembles its neighboring
operators into the common two-site bond of Proposition C.8 from injectivity and
SAL alone.

The proof of Lemma C.5 asserts that a primitive nonnegative matrix `T` whose
positive powers have constant trace has rank one. This is false; an explicit
3 × 3 matrix is in `TNLean/Archive/PerronFrobeniusRankOneCounterexample.lean`.
The zero-correlation-length identity gives the relations
`MPOTensor.closedSectorTraceMatrix_normalized_relations` for the trace matrix of the
inverse-map sector tensors, and normality gives the rank-one coefficients of Case I,
`MPOTensor.exists_physicalSectorFactorization_rank_one_coefficients_of_isSAL_of_literal_ZCL`.
The source assertion and the corrected statements are discussed in
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>.

## References

- [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, Lemmas C.2, C.4, and C.5
- Hayashi, *Quantum Information: An Introduction*, Springer 2006, Theorem 5.24
- Ruskai, JMP 43, 4358 (2002)
- Hayden, Jozsa, Petz, Winter, Commun. Math. Phys. 246, 359–374 (2004)
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

namespace MPOTensor

section GlobalToLocalSAL

variable {d D : ℕ}


/-- Saturation of the area law gives equality in strong subadditivity for the
three-region marginal used in the proof of Lemma C.2.

The regions have lengths \(1\), \(1\), and \(N-3\). Thus the entropy identity is
\(S_{N-1} + S_1 = S_2 + S_{N-2}\), which is equivalent to \(I_1 = I_2\) after
cancelling the full-chain entropy \(S_N\).

Source: arXiv:1606.00608, Appendix C.2, Lemma Lsigma3. -/
theorem isSSAEquality_tripartite_of_isSAL (M : MPOTensor d D) (hSAL : IsSAL M)
    {N : ℕ} (hN : 4 ≤ N) :
    let hM : (mpo M N).PosSemidef := (Classical.choose hSAL) N (by omega)
    let h3 : 1 + 1 + (N - 3) ≤ N := by omega
    let ρ_ABC := (M.reducedBlockState N (1 + 1 + (N - 3)) h3).submatrix
      (tripartiteSplitEquiv d 1 1 (N - 3)).symm
      (tripartiteSplitEquiv d 1 1 (N - 3)).symm
    IsSSAEquality ρ_ABC
      ((reducedBlockState_posSemidef M N (1 + 1 + (N - 3)) h3 hM).submatrix _).1 := by
  classical
  dsimp only
  rw [IsSSAEquality]
  let hMpdo : IsMPDO M := Classical.choose hSAL
  have hNpos : 0 < N := by omega
  rcases Classical.choose_spec hSAL with ⟨_, hstep⟩
  have hEq := hstep N 1 (by omega) (by omega)
  simp only [mutualInfoChain_eq] at hEq
  have hEABC := vonNeumannEntropy_tripartiteSplit_eq_blockEntropy M
    (N := N) (a := 1) (b := 1) (c := N - 3) (by omega) (hMpdo N hNpos)
  have hEC := vonNeumannEntropy_traceC_eq_blockEntropy M
    (N := N) (a := 1) (b := 1) (c := N - 3) (by omega) (hMpdo N hNpos)
  have hEAC := vonNeumannEntropy_traceAC_eq_blockEntropy M
    (N := N) (a := 1) (b := 1) (c := N - 3) (by omega) (hMpdo N hNpos)
  have hEA := vonNeumannEntropy_traceA_eq_blockEntropy M
    (N := N) (a := 1) (b := 1) (c := N - 3) (by omega) (hMpdo N hNpos)
  rw [hEABC, hEAC, hEC, hEA]
  rw [blockEntropy_congr M N (show 1 + 1 + (N - 3) = N - 1 by omega)
      (by omega) (Nat.sub_le N 1) (hMpdo N hNpos),
    blockEntropy_congr M N (show 1 + (N - 3) = N - (1 + 1) by omega)
      (by omega) (Nat.sub_le N (1 + 1)) (hMpdo N hNpos)]
  linarith [hEq]

/-- Saturation of the area law gives equality in strong subadditivity for the
three-site reduced state of the four-site periodic chain.

Source: arXiv:1606.00608, Appendix C.2, Lemma Lsigma3. -/
theorem isSSAEquality_threeSite_of_isSAL (M : MPOTensor d D) (hSAL : IsSAL M) :
    let hM : (mpo M 4).PosSemidef := (Classical.choose hSAL) 4 (by omega)
    let h3 : 1 + 1 + (4 - 3) ≤ 4 := by omega
    let ρ_ABC := (M.reducedBlockState 4 (1 + 1 + (4 - 3)) h3).submatrix
      (tripartiteSplitEquiv d 1 1 (4 - 3)).symm
      (tripartiteSplitEquiv d 1 1 (4 - 3)).symm
    IsSSAEquality ρ_ABC
      ((reducedBlockState_posSemidef M 4 (1 + 1 + (4 - 3)) h3 hM).submatrix _).1 := by
  simpa using isSSAEquality_tripartite_of_isSAL M hSAL (N := 4) (by omega)

end GlobalToLocalSAL

section LocalSAL

variable {dA dB dC : ℕ}

/-- The local `η`-structure used in the simple MPDO argument, formalized as the
quantum-Markov decomposition on the middle subsystem produced by equality in
strong subadditivity. -/
abbrev EtaStructure
    (ρ_ABC : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ) : Type :=
  HayashiMarkovDecomposition ρ_ABC

/-- **Lemma C.2, local entropy form**: saturation of the area law implies the local
`η`-structure.

We formalize the SAL input at the exact local point where the paper invokes it:
for the normalized three-site reduced state `ρ_ABC`, SAL gives equality in
strong subadditivity. The Hayashi equality characterization then yields the
quantum-Markov decomposition on the middle subsystem. -/
theorem sal_implies_eta_structure
    (ρ_ABC : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ)
    (hρ_dm : ρ_ABC.PosSemidef ∧ ρ_ABC.trace = 1)
    (hSAL : IsSSAEquality ρ_ABC hρ_dm.1.isHermitian) :
    Nonempty (EtaStructure ρ_ABC) :=
  Matrix.hayashi_ssa_equality_characterization_forward ρ_ABC hρ_dm hSAL

/-- **Lemma Lsigma3.** If `K` satisfies saturation of the area law, then the first-three-site
marginal of every periodic chain of length at least four admits a quantum Markov
decomposition on the middle site.

The decomposition is obtained first for the marginal on the first (N-1) sites,
with consecutive regions of lengths (1), (1), and (N-3), and is then
preserved while the last (N-4) sites of the third region are traced out.

Source: arXiv:1606.00608, Appendix C.2, Lemma Lsigma3, lines 1351--1371. -/
theorem exists_etaStructure_reducedBlockState_three_of_isSAL
    {d D : ℕ} (K : MPOTensor d D) (hSAL : IsSAL K) {N : ℕ} (hN : 4 ≤ N) :
    Nonempty
      (EtaStructure
        ((K.reducedBlockState N 3 (by omega)).submatrix
          (fun p : Fin d × Fin d × Fin d ↦ ![p.1, p.2.1, p.2.2])
          (fun p : Fin d × Fin d × Fin d ↦ ![p.1, p.2.1, p.2.2]))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  let N := 4 + n
  let hM : (mpo K N).PosSemidef := (Classical.choose hSAL) N (by omega)
  let hNm1 : 1 + 1 + (N - 3) ≤ N := by omega
  let ρflat :=
    (K.reducedBlockState N (1 + 1 + (N - 3)) hNm1).submatrix
      (tripartiteSplitEquiv d 1 1 (N - 3)).symm
      (tripartiteSplitEquiv d 1 1 (N - 3)).symm
  let eSite : Fin d ≃ Fin (d ^ 1) :=
    (Equiv.funUnique (Fin 1) (Fin d)).symm.trans finFunctionFinEquiv
  let E := eSite.prodCongr (eSite.prodCongr (Equiv.refl (Fin (d ^ (N - 3)))))
  have hρflatPos : ρflat.PosSemidef := by
    exact (reducedBlockState_posSemidef K N (1 + 1 + (N - 3)) hNm1 hM).submatrix _
  have hρflatTrace : ρflat.trace = 1 := by
    dsimp only [ρflat]
    rw [Matrix.trace_submatrix_equiv]
    exact MPOTensor.reducedBlockState_trace K N (1 + 1 + (N - 3)) hNm1
      ((Classical.choose_spec hSAL).1 N (by omega))
  have hEqFlat : IsSSAEquality ρflat hρflatPos.isHermitian := by
    simpa [ρflat, hM] using isSSAEquality_tripartite_of_isSAL K hSAL hN
  have hEqSite :
      IsSSAEquality (ρflat.submatrix E E) (hρflatPos.isHermitian.submatrix E) :=
    isSSAEquality_submatrix_prodEquiv ρflat hρflatPos.isHermitian
      eSite eSite (Equiv.refl _) hEqFlat
  have hρsiteTrace : (ρflat.submatrix E E).trace = 1 := by
    rw [Matrix.trace_submatrix_equiv]
    exact hρflatTrace
  have hηLarge : Nonempty (EtaStructure (ρflat.submatrix E E)) :=
    sal_implies_eta_structure (ρflat.submatrix E E)
      ⟨hρflatPos.submatrix E, hρsiteTrace⟩ hEqSite
  let eC : Fin (d ^ (N - 3)) ≃ Fin d × (Fin (N - 4) → Fin d) :=
    finFunctionFinEquiv.symm |>.trans
      (Equiv.arrowCongr (finCongr (show N - 3 = 1 + (N - 4) by omega)) (Equiv.refl _)) |>.trans
      (MPOTensor.blockSplitEquiv d 1 (N - 4)) |>.trans
      (finFunctionFinEquiv.prodCongr (Equiv.refl _)) |>.trans
      (eSite.symm.prodCongr (Equiv.refl _))
  have hηSmall := Entropy.exists_quantumMarkovDecomposition_rightMarginalAlong
    eC (ρflat.submatrix E E) hηLarge
  have hstate : Entropy.rightMarginalAlong eC (ρflat.submatrix E E) =
      (K.reducedBlockState N 3 (by omega)).submatrix
        (fun p : Fin d × Fin d × Fin d ↦ ![p.1, p.2.1, p.2.2])
        (fun p : Fin d × Fin d × Fin d ↦ ![p.1, p.2.1, p.2.2]) := by
    ext p q
    simp only [Entropy.rightMarginalAlong, Matrix.submatrix_apply]
    simp only [ρflat, Matrix.submatrix_apply]
    have hconfig (r : Fin d × Fin d × Fin d) (x : Fin (N - 4) → Fin d) :
        (tripartiteSplitEquiv d 1 1 (N - 3)).symm
              (E (r.1, r.2.1, eC.symm (r.2.2, x))) ∘
            Fin.cast (show 3 + (N - 4) = 1 + 1 + (N - 3) by omega) =
          Fin.append ![r.1, r.2.1, r.2.2] x := by
      dsimp only [tripartiteSplitEquiv, E, eC, eSite, N]
      simp only [Equiv.symm_trans, Equiv.prodCongr_symm, Equiv.refl_symm,
        Equiv.prodCongr_apply, Equiv.coe_trans, Equiv.funUnique_symm_apply,
        Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Function.comp_apply,
        Equiv.symm_apply_apply, Equiv.symm_symm, Equiv.coe_refl, Prod.map_apply,
        id_eq, Nat.succ_eq_add_one]
      rw [MPOTensor.blockSplitEquiv_symm_apply, MPOTensor.blockSplitEquiv_symm_apply,
        MPOTensor.blockSplitEquiv_symm_apply]
      funext i
      refine Fin.addCases (fun j : Fin 3 ↦ ?_) (fun j : Fin (N - 4) ↦ ?_) i
      · fin_cases j <;>
          simp [Fin.append, Fin.addCases, Equiv.arrowCongr, Function.comp_def]
      · simp only [Nat.reduceAdd, Fin.append, Equiv.arrowCongr, Equiv.coe_refl,
          finCongr_symm, Function.comp_def, finCongr_apply,
          Equiv.refl_symm, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.addCases,
          Fin.val_cast, Order.lt_one_iff, uniqueElim_const, Fin.cast_cast,
          eq_rec_constant, Function.comp_apply, Fin.val_natAdd, Order.lt_two_iff,
          Fin.val_castLT, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
          ↓reduceDIte, Fin.cast_eq_self, Fin.val_subNat, add_lt_iff_neg_left,
          not_lt_zero, Fin.cast_natAdd, Fin.subNat_addNat]
        split
        · omega
        · split
          · omega
          · apply congrArg x
            apply Fin.ext
            simp only [Fin.val_subNat, Fin.val_cast, Fin.val_natAdd]
            omega
    simp_rw [reducedBlockState_cast K
      (show 3 + (N - 4) = 1 + 1 + (N - 3) by omega) hNm1]
    simp_rw [hconfig]
    simpa only [Nat.add_zero] using
      (collapse_last K (N := N) (a := 3) (b := 0) (c := N - 4)
        (show 3 + 0 + (N - 4) ≤ N by omega)
        ![p.1, p.2.1, p.2.2] ![q.1, q.2.1, q.2.2])
  rwa [hstate] at hηSmall

/-- **Four-site specialization of Lemma Lsigma3.** If `K` saturates the area
law, then the three-site marginal of its normalized four-site periodic
state admits a quantum Markov decomposition on the middle site.

Source: arXiv:1606.00608, Appendix C.2, Lemma Lsigma3, lines 1351--1363;
normalization convention at lines 792--793.

This is the (N=4) specialization of
`exists_etaStructure_reducedBlockState_three_of_isSAL`. -/
theorem exists_etaStructure_reducedBlockState_of_isSAL
    {d D : ℕ} (K : MPOTensor d D) (hSAL : IsSAL K) :
    Nonempty
      (EtaStructure
        ((K.reducedBlockState 4 3 (by omega)).submatrix
          (fun p : Fin d × Fin d × Fin d ↦ ![p.1, p.2.1, p.2.2])
          (fun p : Fin d × Fin d × Fin d ↦ ![p.1, p.2.1, p.2.2]))) := by
  exact exists_etaStructure_reducedBlockState_three_of_isSAL K hSAL (N := 4) (by omega)

/-- The type of explicit neighboring operator families `η_{k,h}` over a fixed
Hayashi decomposition.

For each pair of sectors `(k, h)`, the operator `η_{k,h}` acts on the
neighboring bond space `B_kᴿ ⊗ B_hᴸ`, the matrix algebra with row and column
indices `Fin (hη.dR k) × Fin (hη.dL h)`. -/
abbrev etaOperators
    {ρ_ABC : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ}
    (hη : EtaStructure ρ_ABC) : Type :=
  (k h : Fin hη.m) →
    Matrix (Fin (hη.dR k) × Fin (hη.dL h))
      (Fin (hη.dR k) × Fin (hη.dL h)) ℂ

end LocalSAL

end MPOTensor
