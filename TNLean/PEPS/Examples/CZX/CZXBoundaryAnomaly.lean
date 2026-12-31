/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.CZX.CZXReviewTensor
public import TNLean.MPS.CanonicalForm.SimpleMPO.Vectorized
public import TNLean.MPS.Examples.CZX.Gauging.CZXTensor
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.AssociatorCohomology
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.AssociatorOrderTwo
public import TNLean.Algebra.QubitBasics
import TNLean.MPS.Examples.CZX.Gauging.CZXPermutedBlocks
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.PhysicalTwistAnomaly
import QICLean.Algebra.Combinatorics.ZModIntCast

/-!
# CZX: the boundary symmetry of the CZX PEPS carries the nontrivial three-cocycle

**Source.** arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex`.
Line 2516: "As explained in Section~\ref{sec:3:2D-SPT}, the CZX model belongs to the
non-trivial SPT sector of a global on-site $\mathbb{Z}_2$ symmetry."
Line 2584: "As explained in Section \ref{sec:3:2D-SPT}, the reason behind the fact that the
CZX model is a non-trivial SPT phase is the existence of a non trivial MPU symmetry in the
associated PEPS determined by a nontrivial 3-cocycle. This MPU is given by the tensor
$$\ket{0}\bra{1} \otimes |0)(+|+ \ket{1}\bra{0}\otimes |1)(-|\ ,$$"
Section `sec:3:2D-SPT`, line 1464: "To be consistent, the MPOs $O_g$ should form a
representation of the group $G$: $O_g.O_h=O_{gh}$."
Lines 2600--2601: "we arrive at the following canonical form for the MPO
$B^{ij}= (-1)\delta_{ij}$, which globally means ${O}(A)^2=(-1)^N I$."

**Formalized here.** Blocking the review's printed CZX matrix product operator tensor over two
sites defines a `ℤ₂` family `czxBoundaryFamily` (`e ↦ 1`, `g ↦` the two-site-blocked review
tensor) whose generator on `n` blocked sites agrees with the review's operator on `2 n` spins
(`mpo_reviewCZXTensor_eq_reindex`). This family is a normal representation of `ℤ₂`, and for
every choice of its fusion tensors the anomaly three-cocycle is not cohomologous to the trivial
one; its class in `H³(ℤ₂, ℂˣ)` is nonzero. Region-level realizations on simple dual-boundary
regions, rectangles, L-shapes, and cylinders live in `CZXSimpleRegionDensity`,
`CZXRectangleBoundary`, `CZXSimpleRegionLShape`, and `CZXCylinderBoundary`.

The anomaly is transported from the once-blocked decorated CZX tensor
`MPOTensor.CZX.tensor`, whose anomaly is `MPOTensor.CZX.not_isMulCoboundary₃_omega`. With
`S = diag(1, i)`, the change of physical basis by `S ⊗ S` takes the blocked review tensor to
`-MPOTensor.CZX.tensor` (`pairTwist_czxPhaseGate_blockTwo_reviewCZXTensor`), and the sign is the
character `x ↦ (-1)^x` of `ℤ₂`. Both operations leave the anomaly three-cochain unchanged
(`MPOTensor.GroupFamily.FusionData.omega_physicalTwist`,
`MPOTensor.GroupFamily.FusionData.omega_smulTensor`).

**Local fix (two-site blocking):** the review's operator `O(A)` satisfies `O(A)^2 = (-1)^N I`
(line 2601), so on a chain of odd length `e ↦ 1`, `g ↦ O(A)` is not the representation that
line 1464 requires and its three-cocycle is not defined there. Pairing consecutive boundary
spins into blocked sites (as the review blocks sites at lines 1451 and 2508) yields an operator
that squares to the identity at every blocked length and equals `O(A)` on any even-perimeter
boundary. Documented in `docs/paper-gaps/rmp_peps_czx_boundary_chain.tex`.

## Main definitions

* `TNLean.PEPS.czxBoundaryFamily`: the `ℤ₂` family of the blocked boundary operator.
* `TNLean.PEPS.czxBoundaryPairing`: the pairing of `2 n` boundary spins into `n` blocked sites.

## Main results

* `TNLean.PEPS.czxBoundaryFamily_isNormalRepresentation`: the family represents `ℤ₂`.
* `TNLean.PEPS.not_isMulCoboundary₃_omega_czxBoundaryFamily`,
  `TNLean.PEPS.czxBoundaryFamily_anomalyClass_ne_zero`: the anomaly class is nontrivial.
* `TNLean.PEPS.mpo_reviewCZXTensor_eq_reindex`: identification of `O_{2n}(A)` with the `n`-site
  blocked generator.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ScalarCohomology
open MPOTensor MPOTensor.GroupFamily

namespace TNLean.PEPS

/-! ### The blocked boundary family -/

/-- **The `ℤ₂` family of the CZX boundary symmetry**: the identity tensor for `e` and the
review's CZX tensor blocked over two sites for the generator.

Source: arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex` lines 2584--2591 (the CZX
MPU), with the two-site blocking of line 2508. -/
def czxBoundaryFamily : GroupFamily (Multiplicative (ZMod 2)) (Fin 4) :=
  orderTwoFamily (idTensor 4)
    (reindexPhysical (finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm)
      (CZXCompression.reviewCZXTensor.blockOp 2))

/-- The phase gate `S ⊗ S = diag(1, i, i, -1)` on a blocked pair of qubits, `S = diag(1, i)`. -/
def czxPhaseGate : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, Complex.I, Complex.I, -1]

theorem czxPhaseGate_unitary : star czxPhaseGate * czxPhaseGate = 1 := by
  rw [czxPhaseGate, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [Complex.conj_I]

/-- **The change of basis by `S ⊗ S`** takes the blocked review tensor to minus the
once-blocked decorated CZX tensor of arXiv:2502.20257, `eq:MPU_CZX`. -/
theorem pairTwist_czxPhaseGate_blockTwo_reviewCZXTensor :
    pairTwist czxPhaseGate (czxPhaseGate.map (starRingEnd ℂ))
        (reindexPhysical (finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm)
          (CZXCompression.reviewCZXTensor.blockOp 2)) = -CZX.tensor := by
  have hphase (a b : Fin 2) :
      (![1, Complex.I, Complex.I, -1] : Fin 4 → ℂ) (finProdFinEquiv (m := 2) (n := 2) (a, b)) =
        Complex.I ^ (a.val + b.val) := by
    fin_cases a <;> fin_cases b <;> simp [finProdFinEquiv]
  have hz (a b : Fin 2) (h : a ≠ b.rev) : CZXCompression.reviewCZXTensor (a, b) = 0 := by
    ext l r
    rw [CZXCompression.reviewCZXTensor_apply, ite_eq_right_iff.2 fun h' ↦ absurd h'.1 h]
    rfl
  have hsite (a b : Fin 2) : CZX.decoratedSiteTensor (a, b) =
      ((-1 : ℂ) ^ a.val) • CZXCompression.reviewCZXTensor (a, b) := by
    ext l r
    rw [Matrix.smul_apply, CZXCompression.reviewCZXTensor_apply]
    fin_cases a <;> fin_cases b <;> fin_cases l <;> fin_cases r <;>
      simp [CZX.decoratedSiteTensor, Fin.rev]
  funext ⟨i, j⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨⟨c, d⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective j
  have hb : ∀ p q : Fin 4,
      reindexPhysical (finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm)
          (CZXCompression.reviewCZXTensor.blockOp 2) (p, q) =
        CZXCompression.reviewCZXTensor (((finProdFinEquiv (m := 2) (n := 2)).symm p).1,
            ((finProdFinEquiv (m := 2) (n := 2)).symm q).1) *
          CZXCompression.reviewCZXTensor (((finProdFinEquiv (m := 2) (n := 2)).symm p).2,
            ((finProdFinEquiv (m := 2) (n := 2)).symm q).2) := by
    intro p q
    simp [reindexPhysical]
  simp only [pairTwist, czxPhaseGate, Matrix.map_apply, Matrix.diagonal_apply,
    apply_ite (starRingEnd ℂ), map_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.neg_apply, CZX.tensor_apply_pair, hb, Equiv.symm_apply_apply,
    hphase, hsite]
  by_cases h₁ : a = c.rev
  · by_cases h₂ : b = d.rev
    · subst h₁ h₂
      rw [smul_mul_smul_comm, ← neg_smul, smul_smul]
      congr 1
      fin_cases c <;> fin_cases d <;> simp [Fin.rev, Complex.conj_I]
    · simp [hz b d h₂]
  · simp [hz a c h₁]

/-- The sign character `x ↦ (-1)^x` of `ℤ₂`. -/
def czxSign (x : Multiplicative (ZMod 2)) : ℂ := if Multiplicative.toAdd x = 0 then 1 else -1

theorem czxSign_mul (x y : Multiplicative (ZMod 2)) : czxSign x * czxSign y = czxSign (x * y) := by
  revert x y
  refine Multiplicative.forall_zmod_two (Multiplicative.forall_zmod_two ?_ ?_)
    (Multiplicative.forall_zmod_two ?_ ?_) <;>
    simp [czxSign, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem czxSign_ne_zero (x : Multiplicative (ZMod 2)) : czxSign x ≠ 0 := by
  unfold czxSign
  split_ifs <;> norm_num

/-- The boundary family after the change of basis by `S ⊗ S`. -/
private def twistedFamily : GroupFamily (Multiplicative (ZMod 2)) (Fin 4) :=
  czxBoundaryFamily.withTensor fun g ↦
    pairTwist czxPhaseGate (czxPhaseGate.map (starRingEnd ℂ)) (czxBoundaryFamily.tensor g)

/-- The decorated CZX family is the twisted boundary family times the sign character. -/
private theorem family_tensor_eq (g : Multiplicative (ZMod 2)) :
    CZX.family.tensor g = czxSign g • twistedFamily.tensor g := by
  revert g
  refine Multiplicative.forall_zmod_two ?_ ?_
  · change idTensor 4 = czxSign 1 •
      pairTwist czxPhaseGate (czxPhaseGate.map (starRingEnd ℂ)) (idTensor 4)
    rw [pairTwist_idTensor czxPhaseGate_unitary]
    simp [czxSign]
  · change CZX.tensor = czxSign (Multiplicative.ofAdd 1) •
      pairTwist czxPhaseGate (czxPhaseGate.map (starRingEnd ℂ))
        (reindexPhysical (finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm)
          (CZXCompression.reviewCZXTensor.blockOp 2))
    rw [pairTwist_czxPhaseGate_blockTwo_reviewCZXTensor]
    simp [czxSign]

private theorem twistedFamily_tensor_eq (g : Multiplicative (ZMod 2)) :
    twistedFamily.tensor g = czxSign g • CZX.family.tensor g := by
  revert g
  refine Multiplicative.forall_zmod_two ?_ ?_
  · change pairTwist czxPhaseGate (czxPhaseGate.map (starRingEnd ℂ)) (idTensor 4) =
      czxSign 1 • idTensor 4
    rw [pairTwist_idTensor czxPhaseGate_unitary]
    simp [czxSign]
  · change pairTwist czxPhaseGate (czxPhaseGate.map (starRingEnd ℂ))
        (reindexPhysical (finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm)
          (CZXCompression.reviewCZXTensor.blockOp 2)) =
      czxSign (Multiplicative.ofAdd 1) • CZX.tensor
    rw [pairTwist_czxPhaseGate_blockTwo_reviewCZXTensor]
    simp [czxSign]

private theorem twistedFamily_isNormalRepresentation :
    twistedFamily.IsNormalRepresentation :=
  IsNormalRepresentation.withTensor_smul (F := CZX.family)
    (T := twistedFamily.tensor) CZX.family_isNormalRepresentation czxSign_mul czxSign_ne_zero
    twistedFamily_tensor_eq

/-- **The CZX boundary family is a normal representation of `ℤ₂`**: both tensors are normal
and the blocked operators satisfy `O_g O_h = O_{gh}` on every nonempty chain.

Source: arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex` line 1464 (the representation
law) and lines 2593--2601 (`O(A)^2 = (-1)^N I`, the identity at even length). -/
theorem czxBoundaryFamily_isNormalRepresentation :
    czxBoundaryFamily.IsNormalRepresentation := by
  have h := IsNormalRepresentation.withTensor_pairTwist (F := twistedFamily)
    twistedFamily_isNormalRepresentation (u := star czxPhaseGate) (T := czxBoundaryFamily.tensor)
    (by rw [star_star]; exact mul_eq_one_comm.1 czxPhaseGate_unitary)
    fun g ↦ (pairTwist_star_pairTwist czxPhaseGate_unitary (czxBoundaryFamily.tensor g)).symm
  exact h

/-- **The CZX boundary symmetry is anomalous**: for every choice of fusion tensors of the
blocked boundary family, the anomaly three-cocycle is not a multiplicative three-coboundary.

Source: arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex` line 2584 ("a non trivial
MPU symmetry in the associated PEPS determined by a nontrivial 3-cocycle"). -/
theorem not_isMulCoboundary₃_omega_czxBoundaryFamily (fd : czxBoundaryFamily.FusionData) :
    ¬ groupCohomology.IsMulCoboundary₃ fd.omega := by
  let fd₁ : twistedFamily.FusionData := fd.physicalTwist czxPhaseGate_unitary fun _ ↦ rfl
  let fd₂ : CZX.family.FusionData := fd₁.smulTensor czxSign_mul family_tensor_eq
  have h₁ : fd₁.omega = fd.omega :=
    FusionData.omega_physicalTwist czxBoundaryFamily_isNormalRepresentation fd _ _
  have h₂ : fd₂.omega = fd₁.omega :=
    FusionData.omega_smulTensor twistedFamily_isNormalRepresentation fd₁ _ czxSign_ne_zero _
  rw [← h₁, ← h₂]
  exact CZX.not_isMulCoboundary₃_omega fd₂

/-- The anomaly class of the CZX boundary symmetry in `H³(ℤ₂, ℂˣ)` is nonzero.

Source: arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex` line 2584. -/
theorem czxBoundaryFamily_anomalyClass_ne_zero :
    czxBoundaryFamily_isNormalRepresentation.anomalyClass ≠ 0 := fun h ↦
  not_isMulCoboundary₃_omega_czxBoundaryFamily
    czxBoundaryFamily_isNormalRepresentation.nonempty_fusionData.some
    ((FusionData.isMulCoboundary₃_omega_iff _ _).2 h)

/-! ### The physical boundary action -/

/-- The pairing of `m = 2 n` consecutive boundary spins into `n` blocked sites, the pair
`(c_{2k}, c_{2k+1})` being the blocked site `k` in the order `2 a + b`. -/
def czxBoundaryPairing (n m : ℕ) (hm : n * 2 = m) : (Fin n → Fin 4) ≃ (Fin m → Fin 2) :=
  ((Equiv.arrowCongr (Equiv.refl (Fin n))
      (finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm)).trans
      (Kraus.blockConfigEquiv (Fin 2) n 2)).trans
    (Equiv.arrowCongr (finCongr hm) (Equiv.refl (Fin 2)))

/-- The review's operator on `2 n` boundary spins is the operator of the generator of the
boundary family on `n` blocked sites. -/
theorem mpo_reviewCZXTensor_eq_reindex (n m : ℕ) (hm : n * 2 = m) :
    mpo CZXCompression.reviewCZXTensor m =
      Matrix.reindex (czxBoundaryPairing n m hm) (czxBoundaryPairing n m hm)
        (mpo (czxBoundaryFamily.tensor Multiplicative.zmodTwoGen) n) := by
  subst hm
  change _ = Matrix.reindex _ _
    (mpo (reindexPhysical (finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm)
      (CZXCompression.reviewCZXTensor.blockOp 2)) n)
  rw [mpo_reindexPhysical, mpo_blockOp]
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, czxBoundaryPairing,
    reindexPhysicalConfigEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply]
  rfl

end TNLean.PEPS
