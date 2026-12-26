/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Index.RepresentativeIndex
public import TNLean.MPS.MPU.QuasiLocal.QuasiLocalAction
public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormOpenWord
public import TNLean.QCA.Margolus.MargolusConstantGates
public import TNLean.QCA.Automorphism.BlockingQCA
import TNLean.MPS.MPU.QuasiLocal.TwoSiteCanonicalPairImage
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative

/-!
# The logarithmic MPU index and the actual QCA index

At an actual simple-block standard form, the derived canonical support
factor gives the positive rational QCA index. The existing canonical MPU
index is its negative base-two logarithm. Canonical replacement preserves
both actual objects: the public MPU index and the induced physical QCA.
Thus every positive-dimensional MPU has a derived nearest-neighbour
blocked presentation satisfying the source comparison.

Also includes the Margolus local-rule identification for a supplied standard
form (`PropagatesWithin.twoLinkOutputObservable_eq_constantMargolusGateRule`
and `PropagatesWithin.exists_standardFormTensor_actual_margolus_rule`).

**Local fix:** In `canonicalMPU_index_eq_neg_logb_gnvwIndex` and
`exists_blocked_mpu_index_comparison`, the sign and coefficient follow the
source definition one half of the logarithmic rank difference. The Appendix's
extra factor two and reversed dagger placement are corrected in
`docs/paper-gaps/mpu_qca_index_normalization.tex`.

Source: CPSV17, arXiv:1703.09188, `StandardForm`, lines 603--622, `def:index`,
lines 681--688, and Appendix `eq:original-index`, lines 2308--2334;
Schumacher--Werner, quant-ph/0405174, `bruleU`/`bruleV` and `locMarg`,
lines 980--1008 and 1033--1041.
-/

@[expose] public section

namespace SpinChain

open SpinSystem

variable {d D : ℕ} [NeZero d] {U : MPOTensor d D}

private theorem gnvwIndex_congr {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ω ω' : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (heq : ω = ω')
    (h : PropagatesWithin ω (Finset.Icc (-1) 1))
    (h' : PropagatesWithin ω' (Finset.Icc (-1) 1)) :
    SpinSystem.PropagatesWithin.gnvwIndex h = SpinSystem.PropagatesWithin.gnvwIndex h' := by
  cases heq
  rfl

/-- An actual canonical simple block gives nearest-neighbour propagation
for the blocked named MPU automorphism. Its support presentation is derived.
Source: CPSV17, Appendix, lines 2313--2334. -/
theorem canonicalMPU_blocked_propagatesWithin
    (hU : MPOTensor.IsMPUCanonicalFormII U) (k : ℕ) (hk : 0 < k) [NeZero k]
    (hS : MPOTensor.IsMPUSimple (U.blockOp k)) :
    PropagatesWithin (blockedAutomorphism (Fin d) k (mpuQuasiLocalEquiv hU.isMPU))
      (Finset.Icc (-1) 1) := by
  let S := (hU.blockOp k hk).twoSiteStandardFormData hS
  rw [mpuQuasiLocalEquiv_eq_bufferedMPUQuasiLocalAut hU.isMPU k hk S]
  exact blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU.isMPU k hk S

/-- The source MPU index equals the negative base-two logarithm of the
actual positive-rational QCA index at a concrete simple-block scale.
The actual least support algebra and its size are derived.
Source: CPSV17, def:index, lines 681--688; Appendix, lines 2329--2334. -/
theorem canonicalMPU_index_eq_neg_logb_gnvwIndex
    (hU : MPOTensor.IsMPUCanonicalFormII U) (k : ℕ) (hk : 0 < k) [NeZero k]
    (hS : MPOTensor.IsMPUSimple (U.blockOp k)) :
    hU.index = -Real.logb 2
      ((SpinSystem.PropagatesWithin.gnvwIndex
        (canonicalMPU_blocked_propagatesWithin hU k hk hS) : ℚ) : ℝ) := by
  let S := (hU.blockOp k hk).twoSiteStandardFormData hS
  have hEq := mpuQuasiLocalEquiv_eq_bufferedMPUQuasiLocalAut hU.isMPU k hk S
  have hratio : ((SpinSystem.PropagatesWithin.gnvwIndex
      (canonicalMPU_blocked_propagatesWithin hU k hk hS) : ℚ) : ℝ) =
      (MPOTensor.leftRank (U.blockOp k) : ℝ) / (d ^ k : ℕ) := by
    have hidx := gnvwIndex_congr (congrArg (blockedAutomorphism (Fin d) k) hEq)
      (canonicalMPU_blocked_propagatesWithin hU k hk hS)
      (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU.isMPU k hk S)
    rw [hidx]
    have hr := coe_gnvwIndex_blocked_bufferedMPUQuasiLocalAut hU.isMPU k hk S
    have hrReal : ((SpinSystem.PropagatesWithin.gnvwIndex
        (blocked_bufferedMPUQuasiLocalAut_propagatesWithin hU.isMPU k hk S) : ℚ) : ℝ) =
        (MPOTensor.leftRank (U.blockOp k) : ℝ) /
          (Fintype.card (Fin k → Fin d) : ℝ) := by
      rw [hr]
      push_cast
      rfl
    have hdim : (Fintype.card (Fin k → Fin d) : ℝ) = (d ^ k : ℕ) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
    simpa only [hdim] using hrReal
  rw [hratio]
  have hidx := hU.index_eq_neg_logb_leftRank_div hk hS
  simpa only [Fintype.card_fin] using hidx

/-- Every positive-dimensional MPU has an actual bounded blocking of its
named QCA whose GNVW index computes the public representative-defined MPU
index. The canonical representative, simple block, support factors and
nearest-neighbour propagation are all derived internally.
Source: CPSV17, canonical replacement, lines 319--356; def:index,
lines 681--688; Appendix eq:original-index, lines 2329--2334. -/
theorem exists_blocked_mpu_index_comparison [NeZero D] (hU : MPOTensor.IsMPU U) :
    ∃ (k : ℕ) (hk : 0 < k), k ≤ D * D ∧
      let : NeZero k := ⟨hk.ne'⟩
      ∃ hprop : PropagatesWithin (blockedAutomorphism (Fin d) k (mpuQuasiLocalEquiv hU))
          (Finset.Icc (-1) 1),
        hU.index = -Real.logb 2 ((SpinSystem.PropagatesWithin.gnvwIndex hprop : ℚ) : ℝ) := by
  classical
  obtain ⟨E, _, V, hV, hED, hMpo⟩ := hU.exists_reduced_cfii_representative
  obtain ⟨k, hk, hkE, hS, _, _⟩ := hV.exists_twoSiteStandardFormData_blockOp
  let : NeZero k := ⟨hk.ne'⟩
  have heq : mpuQuasiLocalEquiv hU = mpuQuasiLocalEquiv hV.isMPU :=
    mpuQuasiLocalEquiv_eq_of_mpo_eq hU hV.isMPU
      (fun N hN => (hMpo N (Nat.zero_lt_of_lt hN)).symm)
  have hblocked := congrArg (blockedAutomorphism (Fin d) k) heq
  have hprop : PropagatesWithin (blockedAutomorphism (Fin d) k (mpuQuasiLocalEquiv hU))
      (Finset.Icc (-1) 1) := by
    rw [hblocked]
    exact canonicalMPU_blocked_propagatesWithin hV k hk hS
  refine ⟨k, hk, hkE.trans (Nat.mul_le_mul hED hED), hprop, ?_⟩
  have hidx := gnvwIndex_congr hblocked hprop
    (canonicalMPU_blocked_propagatesWithin hV k hk hS)
  rw [hidx, hU.index_eq_canonical_representative hV hMpo]
  exact canonicalMPU_index_eq_neg_logb_gnvwIndex hV k hk hS

end SpinChain

section MargolusTensorLocalRule

open scoped Matrix Kronecker BigOperators

namespace SpinChain.PropagatesWithin

open SpinSystem
open SpinSystem.PropagatesWithin

variable {d : ℕ} [NeZero d]
  {ω : QuasiLocalAlgebra (Fin d) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (Fin d)}
  (hω : PropagatesWithin ω (Finset.Icc (-1) 1))

/-- The standard-form four-half-site matrix, in actual neighbouring
pair coordinates, is the literal constant Margolus output rule. This
identity holds for any gates with the indicated factor dimensions;
unitarity and an assumed circuit equality are unnecessary.
Source: Schumacher--Werner locMarg, lines 980--1008; CPSV17 StandardForm,
lines 603--622. -/
theorem twoLinkOutputObservable_eq_constantMargolusGateRule
    (u : Matrix (Fin (supportAlgebraMatrixSize hω 0) ×
      Fin (supportAlgebraMatrixSize hω 1)) (Fin d × Fin d) ℂ)
    (v : Matrix (Fin d × Fin d) (Fin (supportAlgebraMatrixSize hω 1) ×
      Fin (supportAlgebraMatrixSize hω 0)) ℂ)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    bipartiteMatrixToQuasiLocalObservable (disjoint_leftPair_rightPair 0)
        (Matrix.reindex
          ((consecutivePairConfigEquiv (Fin d) (-1)).prodCongr
            (consecutivePairConfigEquiv (Fin d) 1))
          ((consecutivePairConfigEquiv (Fin d) (-1)).prodCongr
            (consecutivePairConfigEquiv (Fin d) 1))
          (MPOTensor.twoLinkOutputObservable u v A)) =
      constantMargolusGateRule hω v (u * A * uᴴ) := by
  classical
  let e := (consecutivePairConfigEquiv (Fin d) (-1)).prodCongr
    (consecutivePairConfigEquiv (Fin d) 1)
  let H := (bipartiteMatrixToQuasiLocalObservable (X := fun _ : ℤ ↦ Fin d)
    (disjoint_leftPair_rightPair 0)).comp (Matrix.reindexStarAlgEquiv ℂ ℂ e).toStarAlgHom
  have hleft (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
      quasiLocalTranslation ℤ (Fin d) (-2)
          (matrixToQuasiLocalObservable (Fin d) (rightPair 0)
            (Matrix.reindex (consecutivePairConfigEquiv (Fin d) 1)
              (consecutivePairConfigEquiv (Fin d) 1) B)) =
        matrixToQuasiLocalObservable (Fin d) (leftPair 0)
          (Matrix.reindex (consecutivePairConfigEquiv (Fin d) (-1))
            (consecutivePairConfigEquiv (Fin d) (-1)) B) := by
    exact quasiLocalTranslation_consecutivePair (Fin d) (-2) 1 B
  have hproduct (B C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
      H (B ⊗ₖ C) =
        matrixToQuasiLocalObservable (Fin d) (leftPair 0)
            (Matrix.reindex (consecutivePairConfigEquiv (Fin d) (-1))
              (consecutivePairConfigEquiv (Fin d) (-1)) B) *
          matrixToQuasiLocalObservable (Fin d) (rightPair 0)
            (Matrix.reindex (consecutivePairConfigEquiv (Fin d) 1)
              (consecutivePairConfigEquiv (Fin d) 1) C) := by
    have hreindex : Matrix.reindex e e (B ⊗ₖ C) =
        Matrix.reindex (consecutivePairConfigEquiv (Fin d) (-1))
            (consecutivePairConfigEquiv (Fin d) (-1)) B ⊗ₖ
          Matrix.reindex (consecutivePairConfigEquiv (Fin d) 1)
            (consecutivePairConfigEquiv (Fin d) 1) C := by
      ext x y
      rfl
    change bipartiteMatrixToQuasiLocalObservable (X := fun _ : ℤ ↦ Fin d)
      (disjoint_leftPair_rightPair 0) (Matrix.reindex e e (B ⊗ₖ C)) = _
    exact (congrArg (bipartiteMatrixToQuasiLocalObservable (X := fun _ : ℤ ↦ Fin d)
      (disjoint_leftPair_rightPair 0)) hreindex).trans
        (bipartiteMatrixToQuasiLocalObservable_kronecker (disjoint_leftPair_rightPair 0) _ _)
  change H (MPOTensor.twoLinkOutputObservable u v A) = _
  rw [MPOTensor.twoLinkOutputObservable_eq_sum_kronecker]
  simp only [map_sum, map_smul, hproduct, ← hleft, constantMargolusGateRule]

/-- A nearest-neighbour translation-covariant QCA supplies an explicit
standard-form tensor whose four-half-site output is its actual local
rule at every translate. The tensor and its MPU property are constructed.
This local statement precedes identification with the completed action
on the twice-blocked physical alphabet.
Source: CPSV17, Appendix line 2308 and StandardForm, lines 603--622;
Schumacher--Werner bruleU/bruleV and translation compatibility,
lines 980--1001 and 1033--1041. -/
theorem exists_standardFormTensor_actual_margolus_rule (hcov : TranslationCovariant ω) :
    ∃ (u : Matrix (Fin (supportAlgebraMatrixSize hω 0) ×
          Fin (supportAlgebraMatrixSize hω 1)) (Fin d × Fin d) ℂ)
      (v : Matrix (Fin d × Fin d) (Fin (supportAlgebraMatrixSize hω 1) ×
          Fin (supportAlgebraMatrixSize hω 0)) ℂ)
      (_S : MPOTensor.TwoSiteStandardFormData (MPOTensor.standardFormTensorOfGates u v) u v),
      MPOTensor.IsMPU (MPOTensor.standardFormTensorOfGates u v) ∧
      ∀ (t : ℤ) (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
        ω (quasiLocalTranslation ℤ (Fin d) t (matrixToQuasiLocalObservable (Fin d) (evenPair 0)
          (Matrix.reindex (consecutivePairConfigEquiv (Fin d) 0)
            (consecutivePairConfigEquiv (Fin d) 0) A))) =
          quasiLocalTranslation ℤ (Fin d) t
            (bipartiteMatrixToQuasiLocalObservable (disjoint_leftPair_rightPair 0)
              (Matrix.reindex
                ((consecutivePairConfigEquiv (Fin d) (-1)).prodCongr
                  (consecutivePairConfigEquiv (Fin d) 1))
                ((consecutivePairConfigEquiv (Fin d) (-1)).prodCongr
                  (consecutivePairConfigEquiv (Fin d) 1))
                (MPOTensor.twoLinkOutputObservable u v A))) := by
  obtain ⟨u, v, hu, hv, _, _, hlocal⟩ := exists_fixed_margolus_unitary_gates hω hcov
  refine ⟨u, v, MPOTensor.standardFormTensorOfGatesData u v hu hv,
    MPOTensor.isMPU_standardFormTensorOfGates u v hu hv, ?_⟩
  intro t A
  rw [hlocal, twoLinkOutputObservable_eq_constantMargolusGateRule]

end SpinChain.PropagatesWithin

end MargolusTensorLocalRule
