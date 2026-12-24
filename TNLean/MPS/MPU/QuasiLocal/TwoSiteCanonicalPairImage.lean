/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.StarSubalgebra.Equiv
public import TNLean.QCA.LocalAlgebra.LocalAlgebra
public import TNLean.MPS.MPU.QuasiLocal.TwoSiteBlockedLocalAction
public import TNLean.MPS.MPU.QuasiLocal.TwoSiteOutputSupport
public import TNLean.QCA.SupportAlgebra.SiteChainGNVWIndex
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import QICLean.Algebra.Matrix.KroneckerEmbed
public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Algebra.StarSubalgebra.CommutingProduct
public import QICLean.Algebra.Kronecker.CommutingDecomposition
public import QICLean.Algebra.Kronecker.SupportAlgebra
public import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
public import QICLean.Algebra.MatrixAlgebra.SkolemNoetherUnitary

/-!
# The actual canonical QCA pair image of supplied MPU gates

The computed finite two-link family is identified with the canonical
ordered even-pair image of the actually blocked automorphism. This is
an equality of actual images; no support-factor presentation is supplied.

Source: arXiv:1703.09188, Appendix, lines 2313–2334.

**Local fix (Appendix gate orientation):** The finite factor uses the
actual forward direction of v stated in the main text. Its matrix size
and positive rational index are unchanged by correcting the printed
adjoint order; see `docs/paper-gaps/mpu_qca_index_normalization.tex`.
-/

@[expose] public section

open scoped Matrix

namespace SpinChain

open SpinSystem

/-- Configurations of the pair of sites `-1` and `0`. -/
noncomputable def leftPairZeroConfigEquiv (d k : ℕ) :
    ((Fin k → Fin d) × (Fin k → Fin d)) ≃
      Config (Fin k → Fin d) (leftPair 0) :=
  (consecutivePairConfigEquiv (Fin k → Fin d) (-1) :
    ((Fin k → Fin d) × (Fin k → Fin d)) ≃
      Config (Fin k → Fin d) ({-1, -1 + 1} : Finset ℤ))

/-- Configurations of the pair of sites `1` and `2`. -/
noncomputable def rightPairZeroConfigEquiv (d k : ℕ) :
    ((Fin k → Fin d) × (Fin k → Fin d)) ≃
      Config (Fin k → Fin d) (rightPair 0) :=
  (consecutivePairConfigEquiv (Fin k → Fin d) 1 :
    ((Fin k → Fin d) × (Fin k → Fin d)) ≃
      Config (Fin k → Fin d) ({1, 1 + 1} : Finset ℤ))

private theorem intervalZeroPairRegion : finiteChainRegion 0 2 = evenPair 0 := by
  ext z
  simp only [finiteChainRegion, Finset.mem_Ico, evenPair, Finset.mem_insert,
    Finset.mem_singleton]
  omega

private theorem intervalFourSubsetPairUnion :
    finiteChainRegion (-1) 4 ⊆ leftPair 0 ∪ rightPair 0 := by
  intro z hz
  simp only [finiteChainRegion, Finset.mem_Ico] at hz
  simp only [leftPair, rightPair, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem pairUnionSubsetIntervalFour :
    leftPair 0 ∪ rightPair 0 ⊆ finiteChainRegion (-1) 4 := by
  intro z hz
  simp only [leftPair, rightPair, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hz
  simp only [finiteChainRegion, Finset.mem_Ico]
  omega

private theorem actualFourOutputConfig (d k : ℕ)
    (x : Config (Fin k → Fin d) (leftPair 0) × Config (Fin k → Fin d) (rightPair 0)) :
    (finiteChainConfigEquiv (Fin k → Fin d) 4 (-1)).symm
      (Config.restrict intervalFourSubsetPairUnion
        ((Config.disjointUnionEquiv (disjoint_leftPair_rightPair 0)).symm x)) =
      (MPOTensor.originalSiteHeisenbergOutputBlockEquiv (Fin k → Fin d))
        (((leftPairZeroConfigEquiv d k).prodCongr (rightPairZeroConfigEquiv d k)).symm x) := by
  rcases x with ⟨xL, xR⟩
  funext i
  fin_cases i <;> rfl

private theorem bipartite_output_eq_interval (d k : ℕ) [NeZero d]
    (A : Matrix (((Fin k → Fin d) × (Fin k → Fin d)) × ((Fin k → Fin d) × (Fin k → Fin d)))
      (((Fin k → Fin d) × (Fin k → Fin d)) × ((Fin k → Fin d) × (Fin k → Fin d))) ℂ) :
    SpinSystem.bipartiteMatrixToQuasiLocalObservable (X := fun _ : ℤ ↦ Fin k → Fin d)
        (disjoint_leftPair_rightPair 0)
      (Matrix.reindex ((leftPairZeroConfigEquiv d k).prodCongr (rightPairZeroConfigEquiv d k))
        ((leftPairZeroConfigEquiv d k).prodCongr (rightPairZeroConfigEquiv d k)) A) =
      quasiLocalIntervalObservable (Fin k → Fin d) (-1) 4
        (Matrix.reindex (MPOTensor.originalSiteHeisenbergOutputBlockEquiv (Fin k → Fin d))
          (MPOTensor.originalSiteHeisenbergOutputBlockEquiv (Fin k → Fin d)) A) := by
  classical
  rw [quasiLocalIntervalObservable_apply,
    ← quasiLocalObservable_localInclusion (fun _ ↦ Fin k → Fin d) intervalFourSubsetPairUnion]
  change quasiLocalObservable (Fin k → Fin d) (leftPair 0 ∪ rightPair 0) _ = _
  apply congrArg (quasiLocalObservable (Fin k → Fin d) (leftPair 0 ∪ rightPair 0))
  apply EquivLike.injective (bipartiteLocalAlgebraEquiv (disjoint_leftPair_rightPair 0))
  erw [StarAlgEquiv.apply_symm_apply]
  ext row col
  have hcomp :
      (Config.splitEquiv intervalFourSubsetPairUnion
        ((Config.disjointUnionEquiv (disjoint_leftPair_rightPair 0)).symm row)).2 =
      (Config.splitEquiv intervalFourSubsetPairUnion
        ((Config.disjointUnionEquiv (disjoint_leftPair_rightPair 0)).symm col)).2 := by
    funext z
    exact ((Finset.mem_sdiff.mp z.property).2
      (pairUnionSubsetIntervalFour (Finset.mem_sdiff.mp z.property).1)).elim
  rw [bipartiteLocalAlgebraEquiv_apply]
  erw [localInclusion_apply_split]
  rw [ite_eq_left hcomp, mul_one]
  change A _ _ = A
    ((MPOTensor.originalSiteHeisenbergOutputBlockEquiv (Fin k → Fin d)).symm
      ((finiteChainConfigEquiv (Fin k → Fin d) 4 (-1)).symm _))
    ((MPOTensor.originalSiteHeisenbergOutputBlockEquiv (Fin k → Fin d)).symm
      ((finiteChainConfigEquiv (Fin k → Fin d) 4 (-1)).symm _))
  rw [actualFourOutputConfig, actualFourOutputConfig,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable {d D ℓ r : ℕ} [NeZero d] {U : MPOTensor d D}
  (hU : MPOTensor.IsMPU U) (k : ℕ) (hk : 0 < k) [NeZero k]
  {u : Matrix (Fin ℓ × Fin r) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ}
  {v : Matrix ((Fin k → Fin d) × (Fin k → Fin d)) (Fin r × Fin ℓ) ℂ}
  (S : MPOTensor.TwoSiteStandardFormData ((U.blockOp k).blockOp 2) u v)

theorem actual_evenPairLocalImage_zero :
    SpinSystem.PropagatesWithin.evenPairLocalImage
      (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU k hk S) 0 =
      (MPOTensor.twoLinkOutputMap u v S.u_unitary S.v_unitary).range.map
        (Matrix.reindexStarAlgEquiv ℂ ℂ
          ((leftPairZeroConfigEquiv d k).prodCongr
            (rightPairZeroConfigEquiv d k))).toStarAlgHom := by
  classical
  let β := Fin k → Fin d
  let ω := blockedAutomorphism (Fin d) k (bufferedMPUQuasiLocalAut hU k hk S)
  let E₂ := (finTwoArrowEquiv β).symm
  let F := (quasiLocalIntervalObservable β 0 2).comp
    (Matrix.reindexStarAlgEquiv ℂ ℂ E₂).toStarAlgHom
  let E := (leftPairZeroConfigEquiv d k).prodCongr (rightPairZeroConfigEquiv d k)
  let Φ := MPOTensor.twoLinkOutputMap u v S.u_unitary S.v_unitary
  have hInputRange : F.range = (quasiLocalObservable β (evenPair 0)).range := by
    have hRaw : F.range = (quasiLocalObservable β (finiteChainRegion 0 2)).range := by
      ext z
      constructor
      · rintro ⟨A, rfl⟩
        exact ⟨(intervalCoordinates β 0 2).symm (Matrix.reindex E₂ E₂ A), rfl⟩
      · rintro ⟨B, rfl⟩
        refine ⟨(Matrix.reindexStarAlgEquiv ℂ ℂ E₂).symm
          (intervalCoordinates β 0 2 B), ?_⟩
        change quasiLocalIntervalObservable β 0 2
          ((Matrix.reindexStarAlgEquiv ℂ ℂ E₂)
            ((Matrix.reindexStarAlgEquiv ℂ ℂ E₂).symm (intervalCoordinates β 0 2 B))) = _
        rw [StarAlgEquiv.apply_symm_apply, quasiLocalIntervalObservable_apply,
          StarAlgEquiv.symm_apply_apply]
        rfl
    rw [intervalZeroPairRegion] at hRaw
    exact hRaw
  have hAction (A : Matrix (β × β) (β × β) ℂ) :
      ω (F A) = SpinSystem.bipartiteMatrixToQuasiLocalObservable (X := fun _ : ℤ ↦ β)
          (disjoint_leftPair_rightPair 0)
        (Matrix.reindex E E (Φ A)) := by
    change ω (quasiLocalIntervalObservable β 0 2 (Matrix.reindex E₂ E₂ A)) = _
    rw [blocked_bufferedMPUQuasiLocalAut_pair_interval hU k hk S 0 A]
    change quasiLocalIntervalObservable β (-1) 4
      (Matrix.reindex (MPOTensor.originalSiteHeisenbergOutputBlockEquiv β)
        (MPOTensor.originalSiteHeisenbergOutputBlockEquiv β)
        (MPOTensor.twoLinkOutputObservable u v A)) = _
    rw [MPOTensor.twoLinkOutputMap_apply]
    exact (bipartite_output_eq_interval d k (MPOTensor.twoLinkOutputObservable u v A)).symm
  apply StarSubalgebra.map_injective
    (SpinSystem.bipartiteMatrixToQuasiLocalObservable_injective (X := fun _ : ℤ ↦ β)
      (disjoint_leftPair_rightPair 0))
  rw [SpinSystem.PropagatesWithin.evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable]
  ext z
  constructor
  · rintro ⟨B, rfl⟩
    have hmem : quasiLocalObservable β (evenPair 0) B ∈ F.range := by
      rw [hInputRange]
      exact ⟨B, rfl⟩
    obtain ⟨A, hA⟩ := hmem
    refine ⟨Matrix.reindex E E (Φ A), ⟨Φ A, ⟨A, rfl⟩, rfl⟩, ?_⟩
    exact (hAction A).symm.trans (congrArg ω hA)
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨Z, hZ, rfl⟩ := hY
    obtain ⟨A, rfl⟩ := hZ
    have hmem : F A ∈ (quasiLocalObservable β (evenPair 0)).range := by
      rw [← hInputRange]
      exact ⟨A, rfl⟩
    obtain ⟨B, hB⟩ := hmem
    exact ⟨B, (congrArg ω hB).trans (hAction A)⟩

/-- The actual canonical even support factor of the blocked MPU action
has its derived ℓ-dimensional full-matrix presentation. Neither a
support-factor presentation nor a rank identity is supplied as a premise.
Source: arXiv:1703.09188, Appendix, lines 2322–2334. -/
noncomputable def blocked_bufferedMPUQuasiLocalAut_evenSupportEquiv_zero :
    ↥(SpinSystem.PropagatesWithin.evenSupportAlgebra
      (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU k hk S) 0) ≃⋆ₐ[ℂ]
      Matrix (Fin ℓ) (Fin ℓ) ℂ := by
  change ↥(Matrix.leftSupportAlgebra
    (SpinSystem.PropagatesWithin.evenPairLocalImage
      (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU k hk S) 0)) ≃⋆ₐ[ℂ] _
  rw [actual_evenPairLocalImage_zero hU k hk S,
    Matrix.leftSupportAlgebra_map_matrixReindexStarAlgEquiv]
  exact (StarSubalgebra.equivMapOfInjective _
    (Matrix.reindexStarAlgEquiv ℂ ℂ (leftPairZeroConfigEquiv d k)).toStarAlgHom
    (Matrix.reindexStarAlgEquiv ℂ ℂ (leftPairZeroConfigEquiv d k)).injective).symm.trans
      (MPOTensor.twoLinkLeftSupportEquiv u v S.u_unitary S.v_unitary S.phys_nonempty S.right_pos)

/-- The actual support matrix size at the fixed even cut is ℓ.
Source: arXiv:1703.09188, Appendix, line 2333. -/
theorem blocked_bufferedMPUQuasiLocalAut_supportAlgebraMatrixSize_zero :
    SpinSystem.PropagatesWithin.supportAlgebraMatrixSize
      (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU k hk S) 0 = ℓ := by
  simpa only [mul_zero] using
    SpinSystem.PropagatesWithin.supportAlgebraMatrixSize_even_eq_of_equiv
      (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU k hk S) 0
      (blocked_bufferedMPUQuasiLocalAut_evenSupportEquiv_zero hU k hk S)

/-- The positive rational GNVW index of the actually blocked MPU action
is ℓ/d^k. This uses the actual finite pair image and its derived least
support algebra, not an assumed support presentation.
Source: arXiv:1703.09188, Appendix eq:original-index, lines 2329–2334. -/
theorem coe_gnvwIndex_blocked_bufferedMPUQuasiLocalAut :
    (SpinSystem.PropagatesWithin.gnvwIndex
      (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU k hk S) : ℚ) =
        (ℓ : ℚ) / (Fintype.card (Fin k → Fin d) : ℚ) := by
  rw [SpinSystem.PropagatesWithin.coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv
    (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU k hk S) 0
    (blocked_bufferedMPUQuasiLocalAut_evenSupportEquiv_zero hU k hk S)]

/-- The same actual positive rational index is d^k/r, by the dimension
identity of the supplied unitary gate. Source: arXiv:1703.09188,
Definition def:index and Appendix, lines 681–688 and 2329–2334. -/
theorem coe_gnvwIndex_blocked_bufferedMPUQuasiLocalAut_eq_phys_div_right :
    (SpinSystem.PropagatesWithin.gnvwIndex
      (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU k hk S) : ℚ) =
        (Fintype.card (Fin k → Fin d) : ℚ) / (r : ℚ) := by
  rw [coe_gnvwIndex_blocked_bufferedMPUQuasiLocalAut hU k hk S]
  exact S.left_div_phys_eq_phys_div_right

end SpinChain
