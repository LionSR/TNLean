/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import QICLean.Entropy.StrongSubadditivity.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Strong subadditivity for contiguous blocks of an MPDO

This file develops the strong-subadditivity (SSA) inequality specialised to a
tripartite split of a configuration on `a + b + c` contiguous spins, as the core
analytic step toward the mutual-information monotonicity of arXiv:1606.00608,
Proposition (`PropILILp1`, line 801).

The proved SSA theorem (`strong_subadditivity_general`) is stated on a flat product
index `Fin dA × Fin dB × Fin dC`. The `tripartiteSplitEquiv` cast carries a
configuration `Fin (a + b + c) → Fin d` onto `Fin (d^a) × Fin (d^b) × Fin (d^c)`,
and `ssa_cast_ineq` transports SSA through that cast (the entropy of the cast
state equals the entropy of the original, by reindex invariance). `traceC_corr`
identifies the tripartite trace over the last factor with the contiguous-block
reduction keeping the first `a + b` spins.

Translation invariance of the block reduced state (`window_block_entropy`) also
identifies the two marginals of the normalized state across a contiguous cut
with block reduced states. This gives `MPOTensor.mutualInfoChain_eq`: the
mutual information `MPOTensor.mutualInfoChain`, defined as a bipartite mutual
information, equals the source formula `I_L = S_L + S_{N-L} - S_N`.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Proposition
  (`PropILILp1`, line 801), Appendix proof (line 1319), and the mutual
  information of lines 792--797.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

/-- The cast carrying a configuration on `a + b + c` contiguous spins onto the
flat product `Fin (d^a) × Fin (d^b) × Fin (d^c)` used by the
strong-subadditivity theorem: split into the three contiguous segments, then
flatten each. -/
noncomputable def tripartiteSplitEquiv (d a b c : ℕ) :
    (Fin (a + b + c) → Fin d) ≃ Fin (d ^ a) × Fin (d ^ b) × Fin (d ^ c) :=
  (MPOTensor.blockSplitEquiv d (a + b) c).trans
    (((MPOTensor.blockSplitEquiv d a b).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans
        (finFunctionFinEquiv.prodCongr
          (finFunctionFinEquiv.prodCongr finFunctionFinEquiv))))

/-- **Strong subadditivity through the contiguous-block cast.** For a trace-one
positive semidefinite state `σ` on `a + b + c` spins, casting to the flat
product index and applying the proved SSA theorem yields
`S(σ) + S(tr_AC) ≤ S(tr_C) + S(tr_A)`, where the partial traces are taken of the
cast state. -/
theorem ssa_cast_ineq {d a b c : ℕ}
    (σ : Matrix (Fin (a + b + c) → Fin d) (Fin (a + b + c) → Fin d) ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    vonNeumannEntropy σ hσ.1
      + vonNeumannEntropy (Matrix.traceAC_ABC (σ.submatrix (tripartiteSplitEquiv d a b c).symm
            (tripartiteSplitEquiv d a b c).symm))
          (Matrix.traceAC_ABC_isHermitian (hσ.submatrix _).1)
    ≤ vonNeumannEntropy (Matrix.traceC_ABC (σ.submatrix (tripartiteSplitEquiv d a b c).symm
            (tripartiteSplitEquiv d a b c).symm))
          (Matrix.traceC_ABC_isHermitian (hσ.submatrix _).1)
      + vonNeumannEntropy (Matrix.traceA_ABC (σ.submatrix (tripartiteSplitEquiv d a b c).symm
            (tripartiteSplitEquiv d a b c).symm))
          (Matrix.traceA_ABC_isHermitian (hσ.submatrix _).1) := by
  set E := tripartiteSplitEquiv d a b c with hE
  have hcast : (σ.submatrix E.symm E.symm).PosSemidef ∧ (σ.submatrix E.symm E.symm).trace = 1 :=
    ⟨hσ.submatrix E.symm, by rw [Matrix.trace_submatrix_equiv]; exact htr⟩
  have ssa := strong_subadditivity_general (σ.submatrix E.symm E.symm) hcast
  rwa [vonNeumannEntropy_submatrix_equiv E.symm σ hσ.1] at ssa

/-- The tripartite trace over the last factor of the cast state is the
contiguous-block reduction keeping the first `a + b` spins (reindexed by the
bi-split cast). -/
theorem traceC_corr {d a b c : ℕ}
    (σ : Matrix (Fin (a + b + c) → Fin d) (Fin (a + b + c) → Fin d) ℂ) :
    Matrix.traceC_ABC (σ.submatrix (tripartiteSplitEquiv d a b c).symm
        (tripartiteSplitEquiv d a b c).symm)
      = (MPOTensor.blockReducedState d (a + b) c σ).submatrix
          (biSplitEquiv d a b).symm (biSplitEquiv d a b).symm := by
  ext ab1 ab2
  simp only [Matrix.traceC_ABC, Matrix.submatrix_apply, MPOTensor.blockReducedState,
    Matrix.partialTraceRight_apply, tripartiteSplitEquiv, biSplitEquiv,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id_eq]
  exact Fintype.sum_equiv finFunctionFinEquiv.symm _ _ (fun _ => rfl)

/-- **Prefix consistency for the reduced block state.** Reducing the first
`a + b + c` spins of the normalized MPO and then keeping the first `a + b` of
those agrees with directly keeping the first `a + b` spins. This identifies the
`traceC`-side of `ssa_cast_ineq` (which keeps the first `a + b` of the `a+b+c`
block) with the `a + b` block entropy. -/
theorem reducedBlockState_prefix {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ}
    (h3 : a + b + c ≤ N) :
    MPOTensor.blockReducedState d (a + b) c (MPOTensor.reducedBlockState M N (a + b + c) h3)
      = MPOTensor.reducedBlockState M N (a + b) ((Nat.le_add_right _ c).trans h3) := by
  rw [MPOTensor.reducedBlockState, MPOTensor.blockReducedState_comp]
  have h : (a + b) + (c + (N - (a + b + c))) = (a + b) + (N - (a + b)) := by omega
  rw [← MPOTensor.blockReducedState_submatrix_finCongr h, MPOTensor.reducedBlockState]
  congr 1

/-! ## Translation invariance of the block reduced state -/

/-- The normalized periodic MPDO is invariant under a `p`-fold cyclic shift of
both configurations. -/
theorem normalizedMPO_comp_finRotate_pow {d D : ℕ} (M : MPOTensor d D) (N p : ℕ)
    (C C' : Fin N → Fin d) :
    MPOTensor.normalizedMPO M N (C ∘ (finRotate N : Fin N → Fin N)^[p])
        (C' ∘ (finRotate N : Fin N → Fin N)^[p])
      = MPOTensor.normalizedMPO M N C C' := by
  have h := MPOTensor.mpo_submatrix_finRotate_pow M N p
  simp only [MPOTensor.normalizedMPO, Matrix.smul_apply]
  congr 1
  have key := congrFun (congrFun h C) C'
  simpa only [Matrix.submatrix_apply] using key

/-- Appending `u` to a suffix-reindexed config equals reindexing the whole
append: `append u (w ∘ cast) ∘ cast = append u w ∘ cast`. -/
theorem append_glue {d N m k k' : ℕ} (u : Fin m → Fin d) (w : Fin k → Fin d)
    (h1 : k' = k) (h2 : N = m + k') (h3 : N = m + k) :
    (Fin.append u (w ∘ Fin.cast h1)) ∘ Fin.cast h2
      = (Fin.append u w) ∘ Fin.cast h3 := by
  rw [Fin.append_cast_right]
  funext i
  simp only [Function.comp_apply, Fin.cast_cast]

/-- **Translation invariance of the block reduced state (windowed form).** The
reduced state keeping an `m`-block with `p` spins traced out before it and `s`
spins after equals the reduced state keeping the first `m` spins (arXiv:1606.00608,
Prop 4.5 appendix: the entropy of a contiguous block depends only on its length). -/
theorem window_block_entropy {d D : ℕ} (M : MPOTensor d D) {N p m s : ℕ} (hB : N = p + m + s)
    (u v : Fin m → Fin d) :
    ∑ x : Fin p → Fin d, ∑ z : Fin s → Fin d,
        MPOTensor.normalizedMPO M N (Fin.append (Fin.append x u) z ∘ Fin.cast hB)
          (Fin.append (Fin.append x v) z ∘ Fin.cast hB)
      = M.reducedBlockState N m (by omega) u v := by
  rw [MPOTensor.reducedBlockState_eq_sum]
  set E : (Fin p → Fin d) × (Fin s → Fin d) ≃ (Fin (N - m) → Fin d) :=
    (Equiv.prodComm _ _).trans
      ((MPOTensor.blockSplitEquiv d s p).symm.trans
        (Equiv.arrowCongr (finCongr (show s + p = N - m by omega)) (Equiv.refl (Fin d)))) with hE
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
  have hEval : E (x, z) = (Fin.append z x) ∘ Fin.cast (show N - m = s + p by omega) := by
    simp only [hE, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      MPOTensor.blockSplitEquiv_symm_apply]
    rfl
  rw [hEval,
    append_glue u (Fin.append z x) (show N - m = s + p by omega)
      (show N = m + (N - m) by omega) (show N = m + (s + p) by omega),
    append_glue v (Fin.append z x) (show N - m = s + p by omega)
      (show N = m + (N - m) by omega) (show N = m + (s + p) by omega),
    MPOTensor.window_eq_prefix_rotate x u z (show N = m + (s + p) by omega) hB,
    MPOTensor.window_eq_prefix_rotate x v z (show N = m + (s + p) by omega) hB,
    normalizedMPO_comp_finRotate_pow]

/-! ## The mutual information as a sum of block entropies -/

namespace MPOTensor

variable {d D : ℕ}

private theorem append_sub_self {K : ℕ} {n : Type*} (u : Fin K → n)
    (g : Fin (K - K) → n) (h : K = K + (K - K)) :
    Fin.append u g ∘ Fin.cast h = u := by
  rw [Fin.append_right_nil u g (Nat.sub_self K)]
  funext i
  simp

/-- Keeping all `N` sites of the normalized MPO leaves the state unchanged. -/
theorem reducedBlockState_full (M : MPOTensor d D) (N : ℕ) :
    reducedBlockState M N N (le_refl N) = normalizedMPO M N := by
  ext i j
  simp only [reducedBlockState, MPOTensor.blockReducedState, Matrix.partialTraceRight_apply,
    Matrix.submatrix_apply, MPOTensor.blockSplitEquiv_symm_apply, blockReindexEquiv,
    Equiv.arrowCongr_symm, Equiv.refl_symm, finCongr_symm]
  let : Unique (Fin (N - N) → Fin d) :=
    { default := fun i ↦ (Fin.cast (Nat.sub_self N) i).elim0
      uniq := fun _ ↦ funext fun i ↦ (Fin.cast (Nat.sub_self N) i).elim0 }
  rw [Fintype.sum_unique]
  have hi :
      ((finCongr (Nat.add_sub_cancel' (le_refl N))).arrowCongr (Equiv.refl (Fin d)))
          (Fin.append i default) =
        Fin.append i default ∘ Fin.cast (Nat.add_sub_cancel' (le_refl N)).symm := rfl
  have hj :
      ((finCongr (Nat.add_sub_cancel' (le_refl N))).arrowCongr (Equiv.refl (Fin d)))
          (Fin.append j default) =
        Fin.append j default ∘ Fin.cast (Nat.add_sub_cancel' (le_refl N)).symm := rfl
  rw [hi, hj, append_sub_self, append_sub_self]

/-- The first marginal at the contiguous cut is the first-`L` reduced state,
up to the standard flattening of configurations.

Source: arXiv:1606.00608, lines 792--797 and Appendix C, lines 1338--1340. -/
theorem bipartitionedNormalizedMPO_traceRight (M : MPOTensor d D) (N L : ℕ)
    (hL : L ≤ N) :
    Matrix.partialTraceRight
        (bipartitionedNormalizedMPO M N L (N - L) (by omega)) =
      (reducedBlockState M N L hL).submatrix finFunctionFinEquiv.symm
        finFunctionFinEquiv.symm := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, bipartitionedNormalizedMPO, Matrix.submatrix_apply,
    chainBipartitionEquiv, biSplitEquiv, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, MPOTensor.blockSplitEquiv_symm_apply,
    Equiv.arrowCongr_symm, Equiv.refl_symm, finCongr_symm]
  rw [MPOTensor.reducedBlockState_eq_sum]
  let f : (Fin (N - L) → Fin d) → ℂ := fun w ↦
    normalizedMPO M N
      ((Fin.append (finFunctionFinEquiv.symm i) w) ∘
        Fin.cast (show N = L + (N - L) by omega))
      ((Fin.append (finFunctionFinEquiv.symm j) w) ∘
        Fin.cast (show N = L + (N - L) by omega))
  change (∑ x : Fin (d ^ (N - L)), f (finFunctionFinEquiv.symm x)) = ∑ w, f w
  exact Fintype.sum_equiv finFunctionFinEquiv.symm _ f (fun _ ↦ rfl)

/-- The second marginal at the contiguous cut is the reduced state on `N-L`
sites, up to the standard flattening of configurations. Translation invariance
moves the final `N-L` sites to the beginning of the periodic chain.

Source: arXiv:1606.00608, lines 792--797 and Appendix C, lines 1338--1340. -/
theorem bipartitionedNormalizedMPO_traceLeft (M : MPOTensor d D) (N L : ℕ)
    (hL : L ≤ N) :
    Matrix.partialTraceLeft
        (bipartitionedNormalizedMPO M N L (N - L) (by omega)) =
      (reducedBlockState M N (N - L) (Nat.sub_le N L)).submatrix
        finFunctionFinEquiv.symm finFunctionFinEquiv.symm := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, bipartitionedNormalizedMPO, Matrix.submatrix_apply,
    chainBipartitionEquiv, biSplitEquiv, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, MPOTensor.blockSplitEquiv_symm_apply,
    Equiv.arrowCongr_symm, Equiv.refl_symm, finCongr_symm]
  let f : (Fin L → Fin d) → ℂ := fun x ↦
    normalizedMPO M N
      ((Fin.append x (finFunctionFinEquiv.symm i)) ∘
        Fin.cast (show N = L + (N - L) by omega))
      ((Fin.append x (finFunctionFinEquiv.symm j)) ∘
        Fin.cast (show N = L + (N - L) by omega))
  change (∑ x : Fin (d ^ L), f (finFunctionFinEquiv.symm x)) = _
  rw [Fintype.sum_equiv finFunctionFinEquiv.symm _ f (fun _ ↦ rfl)]
  have key :=
    window_block_entropy M (p := L) (m := N - L) (s := 0)
      (show N = L + (N - L) + 0 by omega)
      (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)
  rw [← key]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Fintype.sum_unique]
  dsimp only [f]
  congr 1 <;> funext k
  all_goals rw [Fin.append_right_nil _ _ rfl]
  all_goals simp only [Function.comp_apply, Fin.cast_eq_self]

/-- **The mutual information as block entropies**, the source formula
`I_L = S_L + S_{N-L} - S_N` (arXiv:1606.00608, line 797).

The bipartite mutual information of `MPOTensor.mutualInfoChain` has the entropy
of the last `N - L` spins as its second term; translation invariance of the
periodic operator identifies it with the block entropy `S_{N-L}` of the first
`N - L` spins.

Source: arXiv:1606.00608, lines 792--797 and Appendix C, lines 1338--1340. -/
theorem mutualInfoChain_eq (M : MPOTensor d D) (N L : ℕ) (hL : L ≤ N)
    (hM : (mpo M N).PosSemidef) :
    mutualInfoChain M N L hL hM
      = blockEntropy M N L hL hM
        + blockEntropy M N (N - L) (Nat.sub_le N L) hM
        - blockEntropy M N N (le_refl N) hM := by
  simp only [mutualInfoChain, blockEntropy, _root_.mutualInformation]
  have hright :
      vonNeumannEntropy
          (Matrix.partialTraceRight
            (bipartitionedNormalizedMPO M N L (N - L) (by omega)))
          (Matrix.partialTraceRight_isHermitian
            ((normalizedMPO_isHermitian M N hM).submatrix
              (chainBipartitionEquiv d N L (N - L) (by omega)).symm)) =
        vonNeumannEntropy (reducedBlockState M N L hL)
          (reducedBlockState_isHermitian M N L hL hM) := by
    rw [vonNeumannEntropy_congr (bipartitionedNormalizedMPO_traceRight M N L hL) _
      ((reducedBlockState_isHermitian M N L hL hM).submatrix _),
      vonNeumannEntropy_submatrix_equiv]
  have hleft :
      vonNeumannEntropy
          (Matrix.partialTraceLeft
            (bipartitionedNormalizedMPO M N L (N - L) (by omega)))
          (Matrix.partialTraceLeft_isHermitian
            ((normalizedMPO_isHermitian M N hM).submatrix
              (chainBipartitionEquiv d N L (N - L) (by omega)).symm)) =
        vonNeumannEntropy (reducedBlockState M N (N - L) (Nat.sub_le N L))
          (reducedBlockState_isHermitian M N (N - L) (Nat.sub_le N L) hM) := by
    rw [vonNeumannEntropy_congr (bipartitionedNormalizedMPO_traceLeft M N L hL) _
      ((reducedBlockState_isHermitian M N (N - L) (Nat.sub_le N L) hM).submatrix _),
      vonNeumannEntropy_submatrix_equiv]
  have hfull :
      vonNeumannEntropy (reducedBlockState M N N (le_refl N))
          (reducedBlockState_isHermitian M N N (le_refl N) hM) =
        vonNeumannEntropy (normalizedMPO M N) (normalizedMPO_isHermitian M N hM) :=
    vonNeumannEntropy_congr (reducedBlockState_full M N) _ _
  have hjoint :
      vonNeumannEntropy
          (bipartitionedNormalizedMPO M N L (N - L) (by omega))
          ((normalizedMPO_isHermitian M N hM).submatrix
            (chainBipartitionEquiv d N L (N - L) (by omega)).symm) =
        vonNeumannEntropy (normalizedMPO M N) (normalizedMPO_isHermitian M N hM) :=
    vonNeumannEntropy_submatrix_equiv
      (chainBipartitionEquiv d N L (N - L) (by omega)).symm
      (normalizedMPO M N) (normalizedMPO_isHermitian M N hM)
  rw [hright, hleft, hfull, hjoint]

end MPOTensor

/-! ## Block-entropy correspondences and Proposition 4.5 -/

section Prop45
open Function MPOTensor

/-- Collapsing the last `c` spins: summing the `(a+b+c)`-block reduced state over
the last `c` spins gives the `(a+b)`-block reduced state. -/
theorem collapse_last {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N)
    (U V : Fin (a + b) → Fin d) :
    ∑ y : Fin c → Fin d,
        M.reducedBlockState N (a + b + c) h3 (Fin.append U y) (Fin.append V y)
      = M.reducedBlockState N (a + b) ((Nat.le_add_right _ c).trans h3) U V := by
  rw [← reducedBlockState_prefix M h3, MPOTensor.blockReducedState, partialTraceRight_apply]
  simp only [Matrix.submatrix_apply, MPOTensor.blockSplitEquiv_symm_apply]

/-- Flattened-index form of `collapse_last`: the sum ranges over `Fin (d ^ c)`. -/
theorem collapse_last' {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N)
    (U V : Fin (a + b) → Fin d) :
    ∑ c' : Fin (d ^ c),
        M.reducedBlockState N (a + b + c) h3
          (Fin.append U (finFunctionFinEquiv.symm c'))
          (Fin.append V (finFunctionFinEquiv.symm c'))
      = M.reducedBlockState N (a + b) ((Nat.le_add_right _ c).trans h3) U V := by
  rw [← collapse_last M h3 U V]
  exact Fintype.sum_equiv finFunctionFinEquiv.symm _ _ (fun _ => rfl)

/-- Collapsing the first `a` spins (translation invariance): summing the
`(a+b)`-block reduced state over the first `a` spins gives the `b`-block reduced
state. -/
theorem collapse_first {d D : ℕ} (M : MPOTensor d D) {N a b : ℕ} (hab : a + b ≤ N)
    (B1 B2 : Fin b → Fin d) :
    ∑ a' : Fin (d ^ a),
        M.reducedBlockState N (a + b) hab
          (Fin.append (finFunctionFinEquiv.symm a') B1)
          (Fin.append (finFunctionFinEquiv.symm a') B2)
      = M.reducedBlockState N b (by omega) B1 B2 := by
  rw [← window_block_entropy M (show N = a + b + (N - (a + b)) by omega) B1 B2]
  rw [Fintype.sum_equiv finFunctionFinEquiv.symm _
    (fun x => M.reducedBlockState N (a + b) hab (Fin.append x B1) (Fin.append x B2))
    (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [MPOTensor.reducedBlockState_eq_sum]

/-- **traceC correspondence.** Tracing the third tripartite factor of the cast
reduced state recovers the `(a+b)`-block reduced state. -/
theorem traceC_mat {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N) :
    Matrix.traceC_ABC ((M.reducedBlockState N (a + b + c) h3).submatrix
        (tripartiteSplitEquiv d a b c).symm (tripartiteSplitEquiv d a b c).symm)
      = (M.reducedBlockState N (a + b) ((Nat.le_add_right _ c).trans h3)).submatrix
          (biSplitEquiv d a b).symm (biSplitEquiv d a b).symm := by
  rw [traceC_corr, reducedBlockState_prefix]

/-- The entropy of the tripartite reindexing of an \((a+b+c)\)-site reduced
state is its block entropy. -/
theorem vonNeumannEntropy_tripartiteSplit_eq_blockEntropy
    {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N)
    (hM : (mpo M N).PosSemidef) :
    vonNeumannEntropy
        ((M.reducedBlockState N (a + b + c) h3).submatrix
          (tripartiteSplitEquiv d a b c).symm
          (tripartiteSplitEquiv d a b c).symm)
        ((reducedBlockState_posSemidef M N (a + b + c) h3 hM).submatrix _).1
      = M.blockEntropy N (a + b + c) h3 hM := by
  rw [vonNeumannEntropy_submatrix_equiv]
  rfl

/-- Tracing the third factor of a tripartite reduced state gives the block
entropy of the first \(a+b\) sites. -/
theorem vonNeumannEntropy_traceC_eq_blockEntropy
    {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N)
    (hM : (mpo M N).PosSemidef) :
    vonNeumannEntropy
        (Matrix.traceC_ABC
          ((M.reducedBlockState N (a + b + c) h3).submatrix
            (tripartiteSplitEquiv d a b c).symm
            (tripartiteSplitEquiv d a b c).symm))
        (Matrix.traceC_ABC_isHermitian
          ((reducedBlockState_posSemidef M N (a + b + c) h3 hM).submatrix _).1)
      = M.blockEntropy N (a + b) ((Nat.le_add_right _ c).trans h3) hM := by
  rw [vonNeumannEntropy_congr (traceC_mat M h3) _
    (((reducedBlockState_isHermitian M N (a + b) _ hM)).submatrix _),
    vonNeumannEntropy_submatrix_equiv]
  rfl

/-- **traceAC correspondence.** Tracing the first and third tripartite factors of
the cast reduced state recovers the middle `b`-block reduced state (translation
invariance moves the middle block to the front). -/
theorem traceAC_mat {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N) :
    ∃ e : Fin (d ^ b) ≃ (Fin b → Fin d),
      Matrix.traceAC_ABC ((M.reducedBlockState N (a + b + c) h3).submatrix
        (tripartiteSplitEquiv d a b c).symm (tripartiteSplitEquiv d a b c).symm)
      = (M.reducedBlockState N b (le_trans (by omega) h3)).submatrix e e := by
  refine ⟨finFunctionFinEquiv.symm, ?_⟩
  ext b1 b2
  simp only [Matrix.submatrix_apply, Matrix.traceAC_ABC, tripartiteSplitEquiv,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id_eq, MPOTensor.blockSplitEquiv_symm_apply]
  rw [Finset.sum_congr rfl (fun a' _ => collapse_last' M h3
    (Fin.append (finFunctionFinEquiv.symm a') (finFunctionFinEquiv.symm b1))
    (Fin.append (finFunctionFinEquiv.symm a') (finFunctionFinEquiv.symm b2)))]
  rw [collapse_first M (by omega)]

/-- Tracing the first and third factors of a tripartite reduced state gives the
block entropy of the middle \(b\) sites. -/
theorem vonNeumannEntropy_traceAC_eq_blockEntropy
    {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N)
    (hM : (mpo M N).PosSemidef) :
    vonNeumannEntropy
        (Matrix.traceAC_ABC
          ((M.reducedBlockState N (a + b + c) h3).submatrix
            (tripartiteSplitEquiv d a b c).symm
            (tripartiteSplitEquiv d a b c).symm))
        (Matrix.traceAC_ABC_isHermitian
          ((reducedBlockState_posSemidef M N (a + b + c) h3 hM).submatrix _).1)
      = M.blockEntropy N b (le_trans (by omega) h3) hM := by
  obtain ⟨e, hEq⟩ := traceAC_mat M h3
  rw [vonNeumannEntropy_congr hEq _
    (((reducedBlockState_isHermitian M N b _ hM)).submatrix _),
    vonNeumannEntropy_submatrix_equiv]
  rfl

/-- Reduced block state is invariant under a length-cast of the kept config. -/
theorem reducedBlockState_cast {d D : ℕ} (M : MPOTensor d D) {N k k' : ℕ} (h : k' = k)
    (hk : k ≤ N) (W W' : Fin k → Fin d) :
    M.reducedBlockState N k hk W W'
      = M.reducedBlockState N k' (by omega) (W ∘ Fin.cast h) (W' ∘ Fin.cast h) := by
  subst h; rfl

/-- Reassociating the length of three appended configurations does not change
that configuration. -/
theorem append_assoc_cast {d a b c : ℕ} (A' : Fin a → Fin d) (B1 : Fin b → Fin d)
    (C1 : Fin c → Fin d) :
    (Fin.append (Fin.append A' B1) C1) ∘ Fin.cast (show a + (b + c) = a + b + c by omega)
      = Fin.append A' (Fin.append B1 C1) := by
  rw [Fin.append_assoc]
  funext i
  simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]

/-- **traceA correspondence.** Tracing the first tripartite factor of the cast
reduced state recovers the `(b+c)`-block reduced state (translation invariance
moves the kept suffix block to the front). -/
theorem traceA_mat {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N) :
    ∃ e : Fin (d ^ b) × Fin (d ^ c) ≃ (Fin (b + c) → Fin d),
      Matrix.traceA_ABC ((M.reducedBlockState N (a + b + c) h3).submatrix
        (tripartiteSplitEquiv d a b c).symm (tripartiteSplitEquiv d a b c).symm)
      = (M.reducedBlockState N (b + c) (le_trans (by omega) h3)).submatrix e e := by
  refine ⟨(finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm).trans
    (MPOTensor.blockSplitEquiv d b c).symm, ?_⟩
  ext bc1 bc2
  obtain ⟨b1, c1⟩ := bc1
  obtain ⟨b2, c2⟩ := bc2
  simp only [Matrix.submatrix_apply, Matrix.traceA_ABC, tripartiteSplitEquiv,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id_eq, MPOTensor.blockSplitEquiv_symm_apply,
    Equiv.trans_apply]
  rw [Finset.sum_congr rfl (fun a' _ => by
    rw [reducedBlockState_cast M (show a + (b + c) = a + b + c by omega),
      append_assoc_cast, append_assoc_cast])]
  rw [collapse_first M (a := a) (b := b + c) (by omega)]

/-- Tracing the first factor of a tripartite reduced state gives the block
entropy of the final \(b+c\) sites. -/
theorem vonNeumannEntropy_traceA_eq_blockEntropy
    {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N)
    (hM : (mpo M N).PosSemidef) :
    vonNeumannEntropy
        (Matrix.traceA_ABC
          ((M.reducedBlockState N (a + b + c) h3).submatrix
            (tripartiteSplitEquiv d a b c).symm
            (tripartiteSplitEquiv d a b c).symm))
        (Matrix.traceA_ABC_isHermitian
          ((reducedBlockState_posSemidef M N (a + b + c) h3 hM).submatrix _).1)
      = M.blockEntropy N (b + c) (le_trans (by omega) h3) hM := by
  obtain ⟨e, hEq⟩ := traceA_mat M h3
  rw [vonNeumannEntropy_congr hEq _
    (((reducedBlockState_isHermitian M N (b + c) _ hM)).submatrix _),
    vonNeumannEntropy_submatrix_equiv]
  rfl

/-- Block entropy is congruent in the block length. -/
theorem blockEntropy_congr {d D : ℕ} (M : MPOTensor d D) (N : ℕ) {j k : ℕ} (h : j = k)
    (hj : j ≤ N) (hk : k ≤ N) (hM : (mpo M N).PosSemidef) :
    M.blockEntropy N j hj hM = M.blockEntropy N k hk hM := by
  subst h; rfl

/-- **Strong subadditivity in block-entropy form.** For contiguous segments of
sizes `a`, `b`, `c` fitting in the chain, the block entropies obey
`S_{a+b+c} + S_b ≤ S_{a+b} + S_{b+c}`. This is one application of strong
subadditivity to the normalized MPDO state (arXiv:1606.00608, Prop 4.5 appendix). -/
theorem ssa_block_entropy {d D : ℕ} (M : MPOTensor d D) {N a b c : ℕ} (h3 : a + b + c ≤ N)
    (hM : (mpo M N).PosSemidef) (htr : (mpo M N).trace ≠ 0) :
    M.blockEntropy N (a + b + c) h3 hM + M.blockEntropy N b (le_trans (by omega) h3) hM
      ≤ M.blockEntropy N (a + b) ((Nat.le_add_right _ c).trans h3) hM
        + M.blockEntropy N (b + c) (le_trans (by omega) h3) hM := by
  set σ := M.reducedBlockState N (a + b + c) h3 with hσdef
  have hσ : σ.PosSemidef := reducedBlockState_posSemidef M N (a + b + c) h3 hM
  have htr1 : σ.trace = 1 := MPOTensor.reducedBlockState_trace M N (a + b + c) h3 htr
  have ssa := ssa_cast_ineq σ hσ htr1
  have hEσ : vonNeumannEntropy σ hσ.1 = M.blockEntropy N (a + b + c) h3 hM :=
    vonNeumannEntropy_congr rfl _ _
  have hEC := vonNeumannEntropy_traceC_eq_blockEntropy M h3 hM
  have hEAC := vonNeumannEntropy_traceAC_eq_blockEntropy M h3 hM
  have hEA := vonNeumannEntropy_traceA_eq_blockEntropy M h3 hM
  rw [hEσ, hEC, hEAC, hEA] at ssa
  linarith [ssa]

/-- **Proposition 4.5 (arXiv:1606.00608): monotonicity of the mutual information.**
For a normalizable periodic MPDO state and `2 * L + 1 ≤ N`, the mutual information
of an `L`-block is nondecreasing: `I_L ≤ I_{L+1}`. This condition contains the
source range `1 ≤ L < ⌊N / 2⌋`. -/
theorem mutualInfoChain_monotone {d D : ℕ} (M : MPOTensor d D) {N L : ℕ} (hN : 2 * L + 1 ≤ N)
    (hM : (mpo M N).PosSemidef) (htr : (mpo M N).trace ≠ 0) :
    M.mutualInfoChain N L (by omega) hM
      ≤ M.mutualInfoChain N (L + 1) (by omega) hM := by
  have key := ssa_block_entropy M (a := 1) (b := L) (c := N - 2 * L - 1) (by omega) hM htr
  rw [blockEntropy_congr M N (show 1 + L + (N - 2 * L - 1) = N - L by omega) _
        (Nat.sub_le N L) hM,
      blockEntropy_congr M N (show (1 : ℕ) + L = L + 1 by omega) _ (by omega) hM,
      blockEntropy_congr M N (show L + (N - 2 * L - 1) = N - (L + 1) by omega) _
        (Nat.sub_le N (L + 1)) hM] at key
  simp only [MPOTensor.mutualInfoChain_eq]
  linarith [key]

/-- Block entropies are nonnegative. -/
theorem blockEntropy_nonneg {d D : ℕ} (M : MPOTensor d D) {N m : ℕ} (hm : m ≤ N)
    (hM : (mpo M N).PosSemidef) (htr : (mpo M N).trace ≠ 0) :
    0 ≤ M.blockEntropy N m hm hM :=
  vonNeumannEntropy_nonneg_of_posSemidef_trace_one
    (reducedBlockState_posSemidef M N m hm hM)
    (MPOTensor.reducedBlockState_trace M N m hm htr)

/-- **Nonnegativity of the mutual information.** For a normalizable periodic MPDO state,
the mutual information of any block is nonnegative, $0 \le I_L$. This is subadditivity of
the von Neumann entropy applied to the bipartition into the first `L` and last `N - L`
spins (strong subadditivity with a trivial middle subsystem). -/
theorem mutualInfoChain_nonneg {d D : ℕ} (M : MPOTensor d D) {N L : ℕ} (hL : L ≤ N)
    (hM : (mpo M N).PosSemidef) (htr : (mpo M N).trace ≠ 0) :
    0 ≤ M.mutualInfoChain N L hL hM := by
  have key := ssa_block_entropy M (a := L) (b := 0) (c := N - L) (by omega) hM htr
  rw [blockEntropy_congr M N (show L + 0 + (N - L) = N by omega) _ (le_refl N) hM,
    blockEntropy_congr M N (show L + 0 = L by omega) _ hL hM,
    blockEntropy_congr M N (show 0 + (N - L) = N - L by omega) _ (Nat.sub_le N L) hM] at key
  have hS0 : 0 ≤ M.blockEntropy N 0 (Nat.zero_le N) hM := blockEntropy_nonneg M _ hM htr
  simp only [MPOTensor.mutualInfoChain_eq]
  linarith [key, hS0]

/-- **Symmetry of the mutual information across the cut.** The mutual information of the
first `L` spins equals that of their complement: `I_L = I_{N-L}`. Immediate from the
symmetric formula `I_L = S_L + S_{N-L} - S_N` of `MPOTensor.mutualInfoChain_eq`. -/
theorem mutualInfoChain_symm {d D : ℕ} (M : MPOTensor d D) {N L : ℕ} (hL : L ≤ N)
    (hM : (mpo M N).PosSemidef) :
    M.mutualInfoChain N L hL hM = M.mutualInfoChain N (N - L) (Nat.sub_le N L) hM := by
  simp only [MPOTensor.mutualInfoChain_eq]
  rw [blockEntropy_congr M N (show N - (N - L) = L by omega) (Nat.sub_le N (N - L)) hL hM]
  ring

/-- The block entropy of the empty block vanishes, $S_0 = 0$. The reduced state of zero
spins is a one-dimensional density matrix, whose entropy is zero. -/
theorem blockEntropy_zero {d D : ℕ} (M : MPOTensor d D) (N : ℕ)
    (hM : (mpo M N).PosSemidef) (htr : (mpo M N).trace ≠ 0) :
    M.blockEntropy N 0 (Nat.zero_le N) hM = 0 := by
  have hPSD : (reducedBlockState M N 0 (Nat.zero_le N)).PosSemidef :=
    reducedBlockState_posSemidef M N 0 (Nat.zero_le N) hM
  have hTr : (reducedBlockState M N 0 (Nat.zero_le N)).trace = 1 :=
    MPOTensor.reducedBlockState_trace M N 0 (Nat.zero_le N) htr
  apply vonNeumannEntropy_eq_zero_of_rank_le_one hPSD hTr
  simpa using Matrix.rank_le_card_width (reducedBlockState M N 0 (Nat.zero_le N))

/-- The mutual information of the empty block vanishes, $I_0 = 0$. -/
theorem mutualInfoChain_zero {d D : ℕ} (M : MPOTensor d D) (N : ℕ)
    (hM : (mpo M N).PosSemidef) (htr : (mpo M N).trace ≠ 0) :
    M.mutualInfoChain N 0 (Nat.zero_le N) hM = 0 := by
  simp only [MPOTensor.mutualInfoChain_eq, Nat.sub_zero]
  rw [blockEntropy_zero M N hM htr]
  ring

end Prop45
