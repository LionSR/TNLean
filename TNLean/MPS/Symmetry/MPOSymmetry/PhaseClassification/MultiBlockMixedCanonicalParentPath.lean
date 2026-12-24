/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.BlockInjectivePhaseClassification
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockFusionEndpointEmbedding
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockPointwisePhaseInvariance
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointReducingSectors
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointRightPeriodicGap
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGap
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGroundSpace
public import QICLean.Spectral.Gap.IsometricConjugationGap
public import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.Operator.Boundary.BoundaryCut
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointOpenKernel
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointPeriodicGap
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryParentHamiltonian
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# Three-stage canonical parent path on `JointMixedPhysical`

Constructs the three-stage piecewise-linear `MPOSymmetricGappedPath` and
`MultiBlockFusionPointwiseNormalMPSGroundPath s` joining the literal canonical two-site parents of
the left and right embedded multi-block endpoints directly on `JointMixedPhysical d₀ d₁ D₀ D₁`:

1. **Symmetry-generic left and right canonical-parent attachments (`jointMixedEndpointAttachment`,
   `jointMixedEndpointAttachmentLeftPath`, `jointMixedEndpointAttachmentRightPath`):** linear
   attachments `(1 - t) • h_end + t • k_end` on `[0, 1]` between the continuous extended endpoint
   interactions `jointMixedEndpointParentInteraction A₀ A₁ 0, 1` and the literal canonical two-site
   parents of `toTensorFromBlocks 1 (fun x ↦ rotatePhysical E_p (A_p x))`, obeying the two-sided
   periodic sandwich `H_N(h_end) ≤ H_N(c(t)) ≤ 3 • H_N(h_end)`, exact kernel, uniform gap, and
   periodic MPO commutation for any commuting symmetry family `J`.
2. **Three-stage constructive path (`jointMixedCanonicalParentAttachmentPath`,
   `jointMixedThreeStageAttachmentPath_toMultiBlockPointwise`,
   `jointMixedCanonicalParentAttachmentPath_toMultiBlockPointwise`):** glues the three stages into
   a `MPOSymmetricGappedPath` and upgrades any such path (unweighted or weighted) to a
   `MultiBlockFusionPointwiseNormalMPSGroundPath s` of bond bound
   `max 1 (Finset.univ.sup fun x ↦ D₀ x + D₁ x)`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331,
1690–1777).
-/

@[expose] public section

noncomputable section

open ManyBody ManyBody.Interaction MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

section CanonicalParentPath

/-- A positive semidefinite translation-invariant two-site interaction whose periodic kernel for
every `N ≥ 2` equals the range of `blockPeriodicMpvMapES A N` of positive dimension `s` has
`IsMultiBlockGroundSpace h A` at ground-state energy `0`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331). -/
theorem isMultiBlockGroundSpace_of_posSemidef_ker {d s : ℕ} {D : Fin s → ℕ} (hs : 0 < s)
    {h : MPOTensor.ChainOperator d 2} (hpos : h.PosSemidef)
    {A : ∀ x : Fin s, MPSTensor d (D x)}
    (hker : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h).hamiltonian) =
        (blockPeriodicMpvMapES A N).range)
    (hfin : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N h).hamiltonian)) = s) :
    IsMultiBlockGroundSpace h A := by
  intro N hN; have : NeZero N := ⟨by omega⟩
  have hHpos : (translationInvariant N h).hamiltonian.PosSemidef :=
    posSemidef_hamiltonian_translationInvariant hpos
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (translationInvariant N h).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    obtain ⟨v, hvmem, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show LinearMap.ker
      (Matrix.toEuclideanLin (translationInvariant N h).hamiltonian) ≠ ⊥ from
      fun hb ↦ by have hf := hfin N hN; rw [hb, finrank_bot] at hf; omega)
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, zero_smul]; exact LinearMap.mem_ker.mp hvmem, hvne⟩
  refine ⟨0, h0mem, fun z hz ↦ (RCLike.nonneg_iff.mp (show (0 : ℂ) ≤ z from
      (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hHpos).2 hz)).1, ?_⟩
  rw [ManyBody.groundSpace_zero]; exact hker N hN

/-- Symmetry of action multiplicities `M (dual a) x y = M a y x` under any bijective label duality
admitting matrix pairs `(P a y x, Q a y x)` with `(P a y x)ᵀ * Q a y x = κ a y x • 1` (`κ ≠ 0`).
Covers `DualBlockEndpointGaugeData w` for arbitrary positive weights `w`.
Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem dual_mult_eq_of_transpose_mul_smul_one {r s : ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (dual : Fin r → Fin r) (hdual : Function.Bijective dual)
    (P : ∀ a y x, Matrix (Fin (M a y x)) (Fin (M (dual a) x y)) ℂ)
    (Q : ∀ a y x, Matrix (Fin (M a y x)) (Fin (M (dual a) x y)) ℂ)
    (κ : Fin r → Fin s → Fin s → ℂ) (hκ : ∀ a y x, κ a y x ≠ 0)
    (hPQ : ∀ a y x, (P a y x)ᵀ * Q a y x = κ a y x • 1)
    (a : Fin r) (x y : Fin s) : M (dual a) x y = M a y x := by
  have hle : ∀ b u v, M (dual b) u v ≤ M b v u := fun b u v ↦ by
    have hinj : Function.Injective (Q b v u).mulVecLin := fun z₁ z₂ hz ↦ by
      have h1 := congrArg (((κ b v u)⁻¹ • (P b v u)ᵀ).mulVecLin) hz
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.smul_mul, hPQ b v u,
        smul_smul, inv_mul_cancel₀ (hκ b v u), one_smul, Matrix.one_mulVec] at h1
      exact h1
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hinj
  have hsum : ∑ b : Fin r, ∑ u : Fin s, ∑ v : Fin s, M (dual b) u v =
      ∑ b : Fin r, ∑ u : Fin s, ∑ v : Fin s, M b v u := by
    calc ∑ b : Fin r, ∑ u : Fin s, ∑ v : Fin s, M (dual b) u v
        = ∑ b : Fin r, ∑ u : Fin s, ∑ v : Fin s, M b u v :=
          Equiv.sum_comp (Equiv.ofBijective dual hdual)
            (fun b ↦ ∑ u : Fin s, ∑ v : Fin s, M b u v)
      _ = ∑ b : Fin r, ∑ u : Fin s, ∑ v : Fin s, M b v u :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hAll : ∀ b ∈ (Finset.univ : Finset (Fin r)),
      ∑ u : Fin s, ∑ v : Fin s, M (dual b) u v = ∑ u : Fin s, ∑ v : Fin s, M b v u :=
    (Finset.sum_eq_sum_iff_of_le fun b _ ↦ Finset.sum_le_sum fun u _ ↦
      Finset.sum_le_sum fun v _ ↦ hle b u v).mp hsum
  have hAll₂ : ∀ u ∈ (Finset.univ : Finset (Fin s)),
      ∑ v : Fin s, M (dual a) u v = ∑ v : Fin s, M a v u :=
    (Finset.sum_eq_sum_iff_of_le fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hle a u v).mp
      (hAll a (Finset.mem_univ a))
  exact (Finset.sum_eq_sum_iff_of_le fun v _ ↦ hle a x v).mp (hAll₂ x (Finset.mem_univ x))
    y (Finset.mem_univ y)

/-- Periodic commutation of the canonical two-site parent Hamiltonian of a multi-block MPS `B`
with every label `mpo (J a) N` of a `†`-closed MPO family acting biorthogonally on `B`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (lines 1240–1331). -/
theorem hamiltonian_parentInteraction_toTensorFromBlocks_commute_mpo_of_biorthogonal
    {r s d : ℕ} {D : Fin s → ℕ} {χ : Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (J : ∀ a : Fin r, MPOTensor d (χ a))
    (hstar : ∀ a (X : Matrix (Fin (χ a)) (Fin (χ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ b)) (Fin (χ b)) ℂ,
        (mpoWithBoundary (J a) X 2)ᴴ = mpoWithBoundary (J b) Y 2)
    (B : ∀ x : Fin s, MPSTensor d (D x))
    (VB : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WB : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hActB : ∀ a x, IsBiorthogonalDecomposition (actTensor (J a) (B x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ B q.1)
      (fun q ↦ VB a x q.1 q.2) (fun q ↦ WB a x q.1 q.2))
    (a : Fin r) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N (LinearMap.toMatrix' (parentInteraction
      (toTensorFromBlocks (μ := fun _ ↦ 1) B) 2))).hamiltonian (mpo (J a) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [← mpoWithBoundary_one]
  refine Commute.sum_left _ _ _ fun i _ ↦ ?_
  rw [translationInvariant_term_of_le _ hN i]
  exact placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _
    (fun X ↦ parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
      (fun b ↦ isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition
        (J b) B (VB b) (WB b) (hActB b)) (by norm_num) hstar a X)
    (Subalgebra.one_mem _)

private theorem mb_ofReal_nonneg {c : ℝ} (hc : 0 ≤ c) : (0 : ℂ) ≤ (c : ℂ) := by
  simpa [Complex.le_def] using hc

private theorem mb_smul_le_smul {d : ℕ} {A B : MPOTensor.ChainOperator d 2} {c : ℝ}
    (hc : 0 ≤ c) (h : A ≤ B) : (c : ℂ) • A ≤ (c : ℂ) • B := by
  rw [Matrix.le_iff] at h ⊢; rw [← smul_sub]; exact h.smul (mb_ofReal_nonneg hc)

private theorem mb_hamiltonian_translationInvariant_add {d N : ℕ} [NeZero N]
    (h₁ h₂ : MPOTensor.ChainOperator d 2) :
    (translationInvariant N (h₁ + h₂)).hamiltonian =
      (translationInvariant N h₁).hamiltonian + (translationInvariant N h₂).hamiltonian := by
  simp only [ManyBody.Interaction.hamiltonian, translationInvariant_term_add,
    Finset.sum_add_distrib]

private theorem mb_convex_norm_le_one {d : ℕ} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (hn₀ : ‖h₀‖ ≤ 1) (hn₁ : ‖h₁‖ ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖((1 - t : ℝ) : ℂ) • h₀ + (t : ℂ) • h₁‖ ≤ 1 := by
  calc ‖((1 - t : ℝ) : ℂ) • h₀ + (t : ℂ) • h₁‖
      ≤ ‖((1 - t : ℝ) : ℂ) • h₀‖ + ‖(t : ℂ) • h₁‖ := norm_add_le _ _
    _ ≤ (1 - t) * 1 + t * 1 := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hn₀ (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hn₁ ht.1)
    _ = 1 := by ring

private theorem mb_mpv_jointMixed_zero_eq_left {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (x : Fin s) {N : ℕ} (hN : 1 ≤ N) (σ : Fin N → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    mpv (jointMixedEndpointInterpolation A₀ A₁ 0 x) σ =
      mpv (jointMixedEndpointLeftTensor A₀ d₁ D₁ x) σ := by
  let V := Matrix.coordinateInclusion (Fin.castAddEmb (D₁ x) : Fin (D₀ x) ↪ Fin (D₀ x + D₁ x))
  have hP : bondInterpolationMatrix (D₀ x) (D₁ x) 0 = V * Vᴴ :=
    coordinateInclusion_first_projection_eq_bondWeight.symm
  have hcomp : ∀ p, Vᴴ * jointMixedEndpointBase A₀ A₁ x p * V =
      jointMixedEndpointLeftTensor A₀ d₁ D₁ x p := jointMixedEndpointBase_first_compression A₀ A₁ x
  have heval : ∀ (w : List (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))) (hw : w ≠ []),
      Kraus.evalWord (jointMixedEndpointInterpolation A₀ A₁ 0 x) w =
        jointMixedEndpointBase A₀ A₁ x (w.head hw) * V *
          Kraus.evalWord (jointMixedEndpointLeftTensor A₀ d₁ D₁ x) w.tail * Vᴴ := by
    intro w hw; induction w with
    | nil => exact (hw rfl).elim
    | cons a tl ih =>
      cases tl with
      | nil =>
        simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, List.head_cons,
          List.tail_cons, jointMixedEndpointInterpolation, hP, Matrix.mul_assoc]
      | cons b tl' =>
        have hne' : b :: tl' ≠ [] := List.cons_ne_nil _ _
        rw [Kraus.evalWord_cons, ih hne']
        simp only [List.head_cons, List.tail_cons, Kraus.evalWord_cons,
          jointMixedEndpointInterpolation, hP, ← hcomp b, Matrix.mul_assoc]
  have hne : List.ofFn σ ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
  rw [mpv, coeff, mpv, coeff, heval (List.ofFn σ) hne, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hcomp]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  subst hk; simp [List.ofFn_succ, Kraus.evalWord_cons]

/-- Linear attachment on `[0, 1]` from the extended joint mixed endpoint interaction
(`jointMixedEndpointParentInteraction A₀ A₁ 0` for `right = false`, or `1` for `right = true`) to
the literal canonical two-site parent interaction of the left (`rotatePhysical E₀ (A₀ ·)`) or right
(`rotatePhysical E₁ (A₁ ·)`) embedded endpoint blocks.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1690–1777). -/
def jointMixedEndpointAttachment {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (right : Bool) (t : ℝ) : MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2 :=
  if right then
    ((1 - t : ℝ) : ℂ) • jointMixedEndpointParentInteraction A₀ A₁ 1 +
      (t : ℂ) • LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x))) 2)
  else
    ((1 - t : ℝ) : ℂ) • jointMixedEndpointParentInteraction A₀ A₁ 0 +
      (t : ℂ) • LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x))) 2)

private theorem mb_attachment_left_props {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian ≤
        (translationInvariant N (jointMixedEndpointAttachment A₀ A₁ false t)).hamiltonian ∧
      LinearMap.ker (Matrix.toEuclideanLin
          (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian) =
        LinearMap.ker (Matrix.toEuclideanLin
          (translationInvariant N (jointMixedEndpointAttachment A₀ A₁ false t)).hamiltonian) ∧
      LinearMap.ker (Matrix.toEuclideanLin
          (translationInvariant N (jointMixedEndpointAttachment A₀ A₁ false t)).hamiltonian) =
        (blockPeriodicMpvMapES
          (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)) N).range ∧
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N
          (jointMixedEndpointAttachment A₀ A₁ false t)).hamiltonian)) = s := by
  have : NeZero N := ⟨by omega⟩
  have hrot : (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)) =
      jointMixedEndpointLeftTensor A₀ d₁ D₁ :=
    funext (rotatePhysical_jointMixedPhysicalEmbeddingLeft_eq A₀)
  let hExt := jointMixedEndpointParentInteraction A₀ A₁ 0
  let hCan := LinearMap.toMatrix' (parentInteraction
    (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointLeftTensor A₀ d₁ D₁)) 2)
  have hle : hExt ≤ hCan :=
    (jointMixedEndpointParentInteraction_zero_le_canonical_le_left A₀ A₁).1.trans
      (jointMixedEndpointParentInteraction_zero_le_canonical_le_left A₀ A₁).2
  have hAttEq : jointMixedEndpointAttachment A₀ A₁ false t =
      ((1 - t : ℝ) : ℂ) • hExt + (t : ℂ) • hCan := by
    simp only [jointMixedEndpointAttachment, Bool.false_eq_true, ↓reduceIte, hrot, hExt, hCan]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hlow_loc : hExt ≤ jointMixedEndpointAttachment A₀ A₁ false t := by
    rw [hAttEq]
    simpa only [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
      using add_le_add_right (mb_smul_le_smul ht.1 hle) (((1 - t : ℝ) : ℂ) • hExt)
  have hup_loc : jointMixedEndpointAttachment A₀ A₁ false t ≤ hCan := by
    rw [hAttEq]
    simpa only [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
      using add_le_add_left (mb_smul_le_smul h1t hle) ((t : ℂ) • hCan)
  have hlow := hamiltonian_translationInvariant_mono (N := N) hlow_loc
  have hup := hamiltonian_translationInvariant_mono (N := N) hup_loc
  have h3 : Matrix.toEuclideanLin (translationInvariant N
        (jointMixedEndpointAttachment A₀ A₁ false t)).hamiltonian ≤
      (3 : ℂ) • Matrix.toEuclideanLin (translationInvariant N hExt).hamiltonian := by
    have h3' : Matrix.toEuclideanLin (translationInvariant N hExt).hamiltonian +
        (2 : ℂ) • Matrix.toEuclideanLin (translationInvariant N hExt).hamiltonian =
        (3 : ℂ) • Matrix.toEuclideanLin (translationInvariant N hExt).hamiltonian := by
      rw [show (3 : ℂ) = 1 + 2 by norm_num, add_smul, one_smul]
    exact (Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hup).trans
      ((jointMixedEndpoint_periodic_comparison A₀ A₁ hN).2.trans
        ((add_le_add_right (jointMixedPeriodicPhasePenalty_le_twice A₀ A₁ hN) _).trans_eq h3'))
  have hP_pos : (Matrix.toEuclideanLin (translationInvariant N hExt).hamiltonian).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_translationInvariant
        (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ 0))
  have hQ_pos : (Matrix.toEuclideanLin (translationInvariant N
      (jointMixedEndpointAttachment A₀ A₁ false t)).hamiltonian).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr (posSemidef_hamiltonian_translationInvariant (by
      rw [hAttEq]
      exact ((posSemidef_jointMixedEndpointParentInteraction A₀ A₁ 0).smul
        (mb_ofReal_nonneg h1t)).add
        ((posSemidef_toMatrix'_parentInteraction _ 2).smul (mb_ofReal_nonneg ht.1))))
  have hkerEq := hP_pos.ker_eq_of_smul_le_of_le_smul hQ_pos one_pos one_pos
    (by norm_num : (0 : ℝ) < 3)
    (by simpa only [Complex.ofReal_one, one_smul] using
      Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hlow)
    (by simpa only [Complex.ofReal_one, one_smul, Complex.ofReal_ofNat] using h3)
  have hMapEq : blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ 0) N =
      blockPeriodicMpvMapES (jointMixedEndpointLeftTensor A₀ d₁ D₁) N := by
    ext c σ; simp only [blockPeriodicMpvMapES_apply]
    exact Finset.sum_congr rfl fun x _ ↦
      congrArg (c x * ·) (mb_mpv_jointMixed_zero_eq_left A₀ A₁ x (by omega) σ)
  have hExtKer : LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N hExt).hamiltonian) =
      (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ 0) N).range :=
    ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction
      A₀ A₁ h₀ h₁ hD₀ hD₁ 0 hN
  refine ⟨hlow, hkerEq, by rw [← hkerEq, hExtKer, hrot, hMapEq], by
    rw [← hkerEq]
    exact jointMixedEndpointParentInteraction_groundSpace_finrank A₀ A₁ h₀ h₁ hD₀ hD₁ 0 hN⟩

private theorem mb_attachment_left_gap {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (jointMixedEndpointAttachment A₀ A₁ false t)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨δM, hδM, hGapM⟩ :=
    exists_uniform_jointMixedEndpointParentInteraction_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  refine ⟨δM, hδM, fun t ht N hN μ hμ ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hlow, hker, _, _⟩ := mb_attachment_left_props A₀ A₁ h₀ h₁ hD₀ hD₁ ht hN
  have hExtPos : (Matrix.toEuclideanLin (translationInvariant N
      (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_translationInvariant
        (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ 0))
  simpa only [one_mul, div_one] using hExtPos.forall_hasEigenvalue_of_scaled_comparison
    one_pos one_pos (by simpa only [Complex.ofReal_one, one_smul] using
      Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hlow) hker (hGapM 0 N hN) μ hμ

private theorem mb_attachment_right_conj {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)) (t : ℝ) :
    Matrix.toEuclideanLin (jointMixedEndpointAttachment A₀ A₁ true t) =
      (physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁)
        2).toLinearEquiv.conj
        (Matrix.toEuclideanLin (jointMixedEndpointAttachment A₁ A₀ false t)) := by
  let U := physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) 2
  have hExt := jointMixedEndpointParentInteraction_eq_conj_reflect_swap A₀ A₁ 1
  simp only [sub_self] at hExt
  have hCan : Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1)
          (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x))) 2)) =
      U.toLinearEquiv.conj (Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1)
          (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₁ d₀ D₁ D₀) (A₁ x))) 2))) := by
    let e := (WithLp.linearEquiv 2 ℂ
      (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2 → ℂ)).symm.toLinearMap
    let e' := (WithLp.linearEquiv 2 ℂ
      (Cfg (jointMixedPhysicalDim d₁ d₀ D₁ D₀) 2 → ℂ)).symm.toLinearMap
    have hS : ((groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
          (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₁ d₀ D₁ D₀) (A₁ x))) 2).map
          e').map U.toLinearMap =
        (groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
          (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x))) 2).map
          e := by
      rw [map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
        map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero), Submodule.map_iSup]
      refine iSup_congr fun x ↦ ?_
      have htr : ∀ X : Matrix (Fin (D₁ x)) (Fin (D₁ x)) ℂ,
          U (e' (groundSpaceMap (rotatePhysical (jointMixedPhysicalEmbeddingLeft d₁ d₀ D₁ D₀)
              (A₁ x)) 2 X)) =
            e (groundSpaceMap (rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁)
              (A₁ x)) 2 X) := fun X ↦ by
        apply PiLp.ext; intro σ; simp only [U, physicalReindexLinearIsometryEquiv_apply_apply]
        change groundSpaceMap (rotatePhysical (jointMixedPhysicalEmbeddingLeft d₁ d₀ D₁ D₀)
            (A₁ x)) 2 X (fun k ↦ jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁ (σ k)) =
          groundSpaceMap (rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x))
            2 X σ
        simp only [groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
          Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one,
          rotatePhysical_jointMixedPhysicalEmbeddingLeft_eq,
          rotatePhysical_jointMixedPhysicalEmbeddingRight_eq_swap]
      ext w; constructor
      · rintro ⟨_, ⟨_, ⟨X, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨X, rfl⟩, (htr X).symm⟩
      · rintro ⟨_, ⟨X, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨X, rfl⟩, rfl⟩, htr X⟩
    rw [toEuclideanLin_toMatrix'_parentInteraction, toEuclideanLin_toMatrix'_parentInteraction]
    let P₁ := ((groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
      (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₁ d₀ D₁ D₀) (A₁ x))) 2).map
      e')ᗮ.starProjection.toLinearMap
    have hP₁ : P₁.IsSymmetricProjection := Submodule.isSymmetricProjection_starProjection _
    apply symmetricProjections_eq_of_ker_eq (Submodule.isSymmetricProjection_starProjection _)
    · refine ⟨LinearMap.ext fun u ↦ ?_, fun u v ↦ ?_⟩
      · change U (P₁ (U.symm (U (P₁ (U.symm u))))) = U (P₁ (U.symm u))
        rw [U.symm_apply_apply]
        simpa only [mul_apply_eq_comp] using congrArg U (LinearMap.congr_fun
          hP₁.isIdempotentElem.eq (U.symm u))
      · change ⟪U (P₁ (U.symm u)), v⟫_ℂ = ⟪u, U (P₁ (U.symm v))⟫_ℂ
        calc ⟪U (P₁ (U.symm u)), v⟫_ℂ = ⟪U (P₁ (U.symm u)), U (U.symm v)⟫_ℂ := by
              rw [U.apply_symm_apply]
          _ = ⟪P₁ (U.symm u), U.symm v⟫_ℂ := U.inner_map_map _ _
          _ = ⟪U.symm u, P₁ (U.symm v)⟫_ℂ := hP₁.isSymmetric _ _
          _ = ⟪U (U.symm u), U (P₁ (U.symm v))⟫_ℂ := (U.inner_map_map _ _).symm
          _ = ⟪u, U (P₁ (U.symm v))⟫_ℂ := by rw [U.apply_symm_apply]
    · rw [U.ker_eq_map_of_conj _ _ rfl, Submodule.ker_starProjection, Submodule.ker_starProjection,
        Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal, hS]
  simp only [jointMixedEndpointAttachment, ↓reduceIte, Bool.false_eq_true, map_add, map_smul,
    hExt, hCan, U]

/-- The straight line between two positive interactions of norm at most one, with a uniform gap and
commuting symmetries, as a symmetric gapped path. -/
def multiBlockConvexPath {r d : ℕ} {χ : Fin r → ℕ}
    (J : ∀ a : Fin r, MPOTensor d (χ a)) (h₀ h₁ : MPOTensor.ChainOperator d 2)
    (f : ℝ → MPOTensor.ChainOperator d 2)
    (hf : ∀ t, f t = ((1 - t : ℝ) : ℂ) • h₀ + (t : ℂ) • h₁)
    (hpos₀ : h₀.PosSemidef) (hpos₁ : h₁.PosSemidef) (hn₀ : ‖h₀‖ ≤ 1) (hn₁ : ‖h₁‖ ≤ 1)
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N (f t)).hamiltonian 0 δ)
    (hComm₀ : ∀ a (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N h₀).hamiltonian (mpo (J a) N))
    (hComm₁ : ∀ a (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N h₁).hamiltonian (mpo (J a) N)) :
    MPOSymmetricGappedPath J h₀ h₁ where
  interaction := f
  interaction_zero := by simp [hf]
  interaction_one := by simp [hf]
  hermitian t ht := by
    rw [hf]
    exact ((hpos₀.smul (mb_ofReal_nonneg (sub_nonneg.mpr ht.2))).add
      (hpos₁.smul (mb_ofReal_nonneg ht.1))).isHermitian
  norm_le_one t ht := by rw [hf]; exact mb_convex_norm_le_one hn₀ hn₁ ht
  continuous := by
    rw [show f = fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) • h₀ + (t : ℂ) • h₁ from funext hf]
    exact (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      continuous_const).add (Complex.continuous_ofReal.smul continuous_const)).continuousOn
  gap := let ⟨δ, hδ, hg⟩ := hgap; ⟨δ, hδ, fun t ht N hN ↦ ⟨0, hg t ht N hN⟩⟩
  symmetric t _ a N hN := by
    have : NeZero N := ⟨by omega⟩
    rw [hf, mb_hamiltonian_translationInvariant_add, hamiltonian_translationInvariant_smul,
      hamiltonian_translationInvariant_smul]
    exact ((hComm₀ a N hN).smul_left _).add_left ((hComm₁ a N hN).smul_left _)

/-- Symmetry-generic left canonical-parent linear attachment path on `[0, 1]` for any MPO family
`J` commuting periodically with both `jointMixedEndpointParentInteraction A₀ A₁ 0` and the
embedded left canonical two-site parent interaction.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1690–1777). -/
def jointMixedEndpointAttachmentLeftPath {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ : Fin r → ℕ}
    (J : ∀ a : Fin r, MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (χ a)) (hs : 0 < s)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hCommExt : ∀ a (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N
        (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian (mpo (J a) N))
    (hCommCan : ∀ a (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N (LinearMap.toMatrix' (parentInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1)
          (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)))
        2))).hamiltonian (mpo (J a) N)) :
    MPOSymmetricGappedPath J (jointMixedEndpointParentInteraction A₀ A₁ 0)
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x))) 2)) :=
  multiBlockConvexPath J _ _ (jointMixedEndpointAttachment A₀ A₁ false)
    (fun _ ↦ by simp [jointMixedEndpointAttachment])
    (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ 0)
    (posSemidef_toMatrix'_parentInteraction _ 2)
    (jointMixedEndpointParentInteraction_norm_le_one A₀ A₁ 0)
    (parentInteraction_toMatrix'_norm_le_one _ 2) (by
      obtain ⟨δ, hδ, hGap⟩ := mb_attachment_left_gap A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁
      refine ⟨δ, hδ, fun t ht N hN ↦ ?_⟩
      have : NeZero N := ⟨by omega⟩
      have hfin := (mb_attachment_left_props A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ ht hN).2.2.2
      refine ⟨?_, fun μ hμ ↦ by
        simpa only [Complex.ofReal_zero, zero_add] using hGap t ht N hN μ hμ⟩
      rw [ManyBody.groundSpace_zero]; intro hb; rw [hb, finrank_bot] at hfin; omega)
    hCommExt hCommCan

/-- Symmetry-generic right canonical-parent linear attachment path on `[0, 1]` for any MPO family
`J` commuting periodically with both `jointMixedEndpointParentInteraction A₀ A₁ 1` and the
embedded right canonical two-site parent interaction.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1690–1777). -/
def jointMixedEndpointAttachmentRightPath {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ : Fin r → ℕ}
    (J : ∀ a : Fin r, MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (χ a)) (hs : 0 < s)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hCommExt : ∀ a (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N
        (jointMixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian (mpo (J a) N))
    (hCommCan : ∀ a (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N (LinearMap.toMatrix' (parentInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1)
          (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x)))
        2))).hamiltonian (mpo (J a) N)) :
    MPOSymmetricGappedPath J (jointMixedEndpointParentInteraction A₀ A₁ 1)
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x))) 2)) :=
  multiBlockConvexPath J _ _ (jointMixedEndpointAttachment A₀ A₁ true)
    (fun _ ↦ by simp [jointMixedEndpointAttachment])
    (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ 1)
    (posSemidef_toMatrix'_parentInteraction _ 2)
    (jointMixedEndpointParentInteraction_norm_le_one A₀ A₁ 1)
    (parentInteraction_toMatrix'_norm_le_one _ 2) (by
      obtain ⟨δR, hδR, hGapR⟩ := mb_attachment_left_gap A₁ A₀ hSpan₁ hSpan₀ hD₁ hD₀
      refine ⟨δR, hδR, fun t ht N hN ↦ ?_⟩
      have : NeZero N := ⟨by omega⟩
      let U := physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) N
      have hconj := toEuclideanLin_hamiltonian_translationInvariant_physicalReindex_conj
        (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) (mb_attachment_right_conj A₀ A₁ t) N
      have hfin := (mb_attachment_left_props A₁ A₀ hSpan₁ hSpan₀ hD₁ hD₀ ht hN).2.2.2
      refine ⟨?_, fun μ hμ ↦ ?_⟩
      · rw [ManyBody.groundSpace_zero, U.ker_eq_map_of_conj _ _ hconj.symm]
        intro hb
        have hbot : LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
            (jointMixedEndpointAttachment A₁ A₀ false t)).hamiltonian) = ⊥ :=
          le_bot_iff.mp fun u hu ↦ by
            have hmem : U u ∈ (⊥ : Submodule ℂ _) := hb ▸ Submodule.mem_map_of_mem hu
            exact U.injective (by simpa only [Submodule.mem_bot, map_zero] using hmem)
        rw [hbot, finrank_bot] at hfin; omega
      · have hμ' : Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
            (jointMixedEndpointAttachment A₁ A₀ false t)).hamiltonian) μ := by
          rw [hconj] at hμ
          obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
          refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, fun h0 : U.symm v = 0 ↦
            hv.2 (by rw [← U.apply_symm_apply v, h0, map_zero])⟩
          rw [Module.End.mem_eigenspace_iff]
          have h1 := hv.apply_eq_smul
          change U (Matrix.toEuclideanLin _ (U.symm v)) = μ • v at h1
          simpa only [U.symm_apply_apply, map_smul] using congrArg U.symm h1
        simpa only [Complex.ofReal_zero, zero_add] using hGapR t ht N hN μ hμ')
    hCommExt hCommCan

/-- **Symmetry-generic pointwise unital-normal realization of a three-stage attachment path:**
upgrades any `MPOSymmetricGappedPath J` whose interaction at every `γ ∈ [0, 1]` is either a
left attachment, a right attachment, or an interior interaction with one-site spanning exact
`J`-covariant ground space of block dimensions `D₀ x + D₁ x` to a
`MultiBlockFusionPointwiseNormalMPSGroundPath s` of bond bound
`max 1 (Finset.univ.sup fun x ↦ D₀ x + D₁ x)`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1690–1777). -/
def jointMixedThreeStageAttachmentPath_toMultiBlockPointwise {r s d₀ d₁ : ℕ}
    {D₀ D₁ : Fin s → ℕ} {χ : Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ} (hs : 0 < s)
    {J : ∀ a : Fin r, MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (χ a)}
    {h₀ h₁ : MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2}
    (P : MPOSymmetricGappedPath J h₀ h₁)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (dual : Fin r → Fin r)
    (hAdjJ : ∀ a (N : ℕ), 2 ≤ N → (mpo (J a) N)ᴴ = mpo (J (dual a)) N)
    (hDualM : ∀ a x y, 0 < M a x y → 0 < M (dual a) y x)
    (hActL : ∃ (VL : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ a * D₀ x)) ℂ)
      (WL : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D₀ x)) (Fin (D₀ y)) ℂ),
      ∀ a x, IsBiorthogonalDecomposition
        (actTensor (J a) (rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)))
        (fun q : (y : Fin s) × Fin (M a x y) ↦
          rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ q.1))
        (fun q ↦ VL a x q.1 q.2) (fun q ↦ WL a x q.1 q.2))
    (hActR : ∃ (VR : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ a * D₁ x)) ℂ)
      (WR : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D₁ x)) (Fin (D₁ y)) ℂ),
      ∀ a x, IsBiorthogonalDecomposition
        (actTensor (J a) (rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x)))
        (fun q : (y : Fin s) × Fin (M a x y) ↦
          rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ q.1))
        (fun q ↦ VR a x q.1 q.2) (fun q ↦ WR a x q.1 q.2))
    (hCases : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      (∃ t ∈ Set.Icc (0 : ℝ) 1, P.interaction γ = jointMixedEndpointAttachment A₀ A₁ false t) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, P.interaction γ = jointMixedEndpointAttachment A₀ A₁ true t) ∨
      (∃ (C : ∀ x : Fin s, MPSTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D₀ x + D₁ x))
        (VC : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y + D₁ y)) (Fin (χ a * (D₀ x + D₁ x))) ℂ)
        (WC : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * (D₀ x + D₁ x))) (Fin (D₀ y + D₁ y)) ℂ),
        WordTupleSpanTop C 1 ∧ IsMultiBlockGroundSpace (P.interaction γ) C ∧
        (∀ a x, IsBiorthogonalDecomposition (actTensor (J a) (C x))
          (fun q : (y : Fin s) × Fin (M a x y) ↦ C q.1)
          (fun q ↦ VC a x q.1 q.2) (fun q ↦ WC a x q.1 q.2)))) :
    MultiBlockFusionPointwiseNormalMPSGroundPath s P where
  bondDimension := max 1 (Finset.univ.sup fun x ↦ D₀ x + D₁ x)
  bondDimension_pos := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  normal_ground_space γ hγ := by
    let Dmax := max 1 (Finset.univ.sup fun x ↦ D₀ x + D₁ x)
    obtain ⟨VL, WL, hActL⟩ := hActL
    obtain ⟨VR, WR, hActR⟩ := hActR
    have hSpanL : WordTupleSpanTop
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)) 1 := by
      rw [show (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)) =
        jointMixedEndpointLeftTensor A₀ d₁ D₁ from
          funext (rotatePhysical_jointMixedPhysicalEmbeddingLeft_eq A₀)]
      exact wordTupleSpanTop_jointMixedEndpointLeftTensor A₀ A₁ hSpan₀ hSpan₁
    have hSpanR : WordTupleSpanTop
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x)) 1 := by
      have h1 := wordTupleSpanTop_jointMixedEndpointLeftTensor A₁ A₀ hSpan₁ hSpan₀
      rw [WordTupleSpanTop, eq_top_iff] at h1 ⊢
      intro Z _
      refine Submodule.span_le.mpr ?_ (h1 (Submodule.mem_top : Z ∈ ⊤))
      rintro _ ⟨w, rfl⟩
      refine Submodule.subset_span
        ⟨fun i ↦ (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁).symm (w i), funext fun x ↦ ?_⟩
      simp only [wordTuple, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
        Kraus.evalWord_nil, Matrix.mul_one, rotatePhysical_jointMixedPhysicalEmbeddingRight_eq_swap,
        Equiv.apply_symm_apply]
    have hmk : ∀ {D' : Fin s → ℕ} (hD' : ∀ x, 0 < D' x) (hBnd : ∀ x, D' x ≤ Dmax)
        {h : MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2}
        (C : ∀ x : Fin s, MPSTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D' x))
        (hSpanC : WordTupleSpanTop C 1) (hGS : IsMultiBlockGroundSpace h C)
        (VC : ∀ a x y, Fin (M a x y) → Matrix (Fin (D' y)) (Fin (χ a * D' x)) ℂ)
        (WC : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D' x)) (Fin (D' y)) ℂ)
        (hActC : ∀ a x, IsBiorthogonalDecomposition (actTensor (J a) (C x))
          (fun q : (y : Fin s) × Fin (M a x y) ↦ C q.1)
          (fun q ↦ VC a x q.1 q.2) (fun q ↦ WC a x q.1 q.2)),
        ∃ (D : Fin s → ℕ), (∀ x, 0 < D x) ∧ (∀ x, D x ≤ Dmax) ∧
          ∃ (A : ∀ x : Fin s, MPSTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D x))
            (M' : Fin r → Fin s → Fin s → ℕ)
            (VA : ∀ a x y, Fin (M' a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
            (WA : ∀ a x y, Fin (M' a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
            (∀ x, Kraus.IsNormal (A x)) ∧ (∀ x, Kraus.IsUnital (A x)) ∧
            BlocksNotGaugePhaseEquiv A ∧ IsMultiBlockGroundSpace h A ∧
            (∀ a x, IsBiorthogonalDecomposition (actTensor (J a) (A x))
              (fun q : (y : Fin s) × Fin (M' a x y) ↦ A q.1)
              (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2)) := by
      intro D' hD' hBnd h C hSpanC hGS VC WC hActC
      obtain ⟨B, VB, WB, hBU, hBSep, hBRay, hActB⟩ :=
        exists_unital_normal_exact_action_of_periodicAdjoint hD' dual hAdjJ hDualM
          (fun x ↦ (hSpanC.isInjective_one x).isNormal)
          (hSpanC.blocksNotGaugePhaseEquiv hD') hActC
      exact ⟨D', hD', hBnd, B, M, VB, WB, fun x ↦ (hBU x).1, fun x ↦ (hBU x).2, hBSep,
        isMultiBlockGroundSpace_of_samePositiveMpvRay hGS hBRay, hActB⟩
    have hD0_le : ∀ x, D₀ x ≤ Dmax := fun x ↦
      (Nat.le_add_right (D₀ x) (D₁ x)).trans
        ((Finset.le_sup (f := fun y ↦ D₀ y + D₁ y) (Finset.mem_univ x)).trans (le_max_right _ _))
    have hD1_le : ∀ x, D₁ x ≤ Dmax := fun x ↦
      (Nat.le_add_left (D₁ x) (D₀ x)).trans
        ((Finset.le_sup (f := fun y ↦ D₀ y + D₁ y) (Finset.mem_univ x)).trans (le_max_right _ _))
    have hDsum_le : ∀ x, D₀ x + D₁ x ≤ Dmax := fun x ↦
      (Finset.le_sup (f := fun y ↦ D₀ y + D₁ y) (Finset.mem_univ x)).trans (le_max_right _ _)
    rcases hCases γ hγ with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩ | ⟨C, VC, WC, hSpanC, hGSC, hActC⟩
    · rw [heq]
      refine hmk hD₀ hD0_le _ hSpanL (isMultiBlockGroundSpace_of_posSemidef_ker hs (by
        simp only [jointMixedEndpointAttachment, Bool.false_eq_true, ↓reduceIte]
        exact ((posSemidef_jointMixedEndpointParentInteraction A₀ A₁ 0).smul
          (mb_ofReal_nonneg (sub_nonneg.mpr ht.2))).add
          ((posSemidef_toMatrix'_parentInteraction _ 2).smul (mb_ofReal_nonneg ht.1)))
        (fun N hN ↦ (mb_attachment_left_props A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ ht hN).2.2.1)
        (fun N hN ↦ (mb_attachment_left_props A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ ht hN).2.2.2))
        VL WL hActL
    · rw [heq]
      refine hmk hD₁ hD1_le _ hSpanR (isMultiBlockGroundSpace_of_posSemidef_ker hs (by
        simp only [jointMixedEndpointAttachment, ↓reduceIte]
        exact ((posSemidef_jointMixedEndpointParentInteraction A₀ A₁ 1).smul
          (mb_ofReal_nonneg (sub_nonneg.mpr ht.2))).add
          ((posSemidef_toMatrix'_parentInteraction _ 2).smul (mb_ofReal_nonneg ht.1)))
        (fun N hN ↦ by
          have : NeZero N := ⟨by omega⟩
          let U := physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) N
          have hconj := toEuclideanLin_hamiltonian_translationInvariant_physicalReindex_conj
            (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) (mb_attachment_right_conj A₀ A₁ t) N
          rw [U.ker_eq_map_of_conj _ _ hconj.symm,
            (mb_attachment_left_props A₁ A₀ hSpan₁ hSpan₀ hD₁ hD₀ ht hN).2.2.1]
          have hMap : ∀ c : EuclideanSpace ℂ (Fin s),
              U (blockPeriodicMpvMapES
                  (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₁ d₀ D₁ D₀) (A₁ x))
                  N c) =
                blockPeriodicMpvMapES
                  (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x))
                  N c := fun c ↦ by
            apply PiLp.ext; intro σ
            simp only [U, physicalReindexLinearIsometryEquiv_apply_apply,
              blockPeriodicMpvMapES_apply, rotatePhysical_jointMixedPhysicalEmbeddingLeft_eq]
            refine Finset.sum_congr rfl fun x _ ↦ congrArg (c x * ·) ?_
            simp only [mpv, coeff]
            have hl : ∀ l : List (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)),
                Kraus.evalWord (jointMixedEndpointLeftTensor A₁ d₀ D₀ x)
                  (l.map (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁)) =
                Kraus.evalWord (rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁)
                  (A₁ x)) l := fun l ↦ by
              induction l with
              | nil => rfl
              | cons a tl ih =>
                simp only [List.map_cons, Kraus.evalWord_cons, ih,
                  rotatePhysical_jointMixedPhysicalEmbeddingRight_eq_swap]
            exact congrArg Matrix.trace
              (by simpa only [List.map_ofFn, Function.comp_def] using hl (List.ofFn σ))
          apply le_antisymm
          · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, (hMap c).symm⟩
          · rintro _ ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, hMap c⟩)
        (fun N hN ↦ by
          have : NeZero N := ⟨by omega⟩
          let U := physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) N
          have hconj := toEuclideanLin_hamiltonian_translationInvariant_physicalReindex_conj
            (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) (mb_attachment_right_conj A₀ A₁ t) N
          rw [U.ker_eq_map_of_conj _ _ hconj.symm, LinearEquiv.finrank_map_eq U.toLinearEquiv]
          exact (mb_attachment_left_props A₁ A₀ hSpan₁ hSpan₀ hD₁ hD₀ ht hN).2.2.2))
        VR WR hActR
    · exact hmk (fun x ↦ Nat.add_pos_left (hD₀ x) (D₁ x)) hDsum_le C hSpanC hGSC VC WC hActC

/-- **Three-stage `MPOSymmetricGappedPath` joining literal embedded canonical two-site parents
on `JointMixedPhysical`:** under simultaneous one-site spanning `WordTupleSpanTop A₀ 1`,
`WordTupleSpanTop A₁ 1`, `0 < s`, positive bond dimensions, and `DualBlockEndpointGaugeData`, glues
the reversed left attachment, the continuous extended joint mixed path, and the right attachment.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1690–1777). -/
def jointMixedCanonicalParentAttachmentPath {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ} (hs : 0 < s)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (h₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (h₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (dual : Fin r → Fin r)
    (hg : ∀ a : Fin r, DualBlockEndpointGaugeData (fun _ ↦ 1)
      (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    MPOSymmetricGappedPath
      (fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x))) 2))
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x))) 2)) := by
  let J := fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
  let WFz₀ : ∀ a b c : Fin r, Fin 0 → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ :=
    fun _ _ _ μ ↦ μ.elim0
  let WFz₁ : ∀ a b c : Fin r, Fin 0 → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ :=
    fun _ _ _ μ ↦ μ.elim0
  have hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (J a) X 2)ᴴ = mpoWithBoundary (J b) Y 2 :=
    fun a X ↦ ⟨dual a, _, conjTranspose_mpoWithBoundary_jointMixedMPO_of_gauge (hg a) X 2⟩
  have hStageL := jointMixedEndpointAttachmentLeftPath J hs A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁
    (fun a _ hN ↦ hamiltonian_jointMixedEndpointParentInteraction_commute_mpo_of_dual_gauge dual
      A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁ h₀ h₁ hg
      (Set.left_mem_Icc.mpr zero_le_one) a hN)
    (fun a _ hN ↦ by
      obtain ⟨VL, WL, hActL, -⟩ := (multiBlockFusionEndpointEmbedding_jointMixedMPO_left A₀ O₀ O₁
        WFz₀ WFz₁ VA₀ VA₁ WA₀ WA₁).exists_exact_action_lMatrix_eq h₀
      exact hamiltonian_parentInteraction_toTensorFromBlocks_commute_mpo_of_biorthogonal
        J hstar _ VL WL hActL a hN)
  have hStageM : MPOSymmetricGappedPath J (jointMixedEndpointParentInteraction A₀ A₁ 0)
      (jointMixedEndpointParentInteraction A₀ A₁ 1) :=
    { interaction := jointMixedEndpointParentInteraction A₀ A₁
      interaction_zero := rfl
      interaction_one := rfl
      hermitian := fun γ _ ↦ (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ γ).isHermitian
      norm_le_one := fun γ _ ↦ jointMixedEndpointParentInteraction_norm_le_one A₀ A₁ γ
      continuous := (continuous_jointMixedEndpointParentInteraction A₀ A₁ hSpan₀ hSpan₁
        hD₀ hD₁).continuousOn
      gap := by
        obtain ⟨δM, hδM, hGapM⟩ :=
          exists_uniform_jointMixedEndpointParentInteraction_gap A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁
        refine ⟨δM, hδM, fun γ hγ N hN ↦ ?_⟩
        have : NeZero N := ⟨by omega⟩
        refine ⟨0, ?_, fun μ hμ ↦ by
          simpa only [Complex.ofReal_zero, zero_add] using hGapM ⟨γ, hγ⟩ N hN μ hμ⟩
        rw [ManyBody.groundSpace_zero]; intro hb
        have hf := jointMixedEndpointParentInteraction_groundSpace_finrank A₀ A₁ hSpan₀ hSpan₁
          hD₀ hD₁ ⟨γ, hγ⟩ hN
        rw [hb, finrank_bot] at hf; omega
      symmetric := fun γ hγ a N hN ↦
        hamiltonian_jointMixedEndpointParentInteraction_commute_mpo_of_dual_gauge dual A₀ A₁
          hSpan₀ hSpan₁ hD₀ hD₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁ h₀ h₁ hg hγ a hN }
  have hStageR := jointMixedEndpointAttachmentRightPath J hs A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁
    (fun a _ hN ↦ hamiltonian_jointMixedEndpointParentInteraction_commute_mpo_of_dual_gauge dual
      A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁ h₀ h₁ hg
      (Set.right_mem_Icc.mpr zero_le_one) a hN)
    (fun a _ hN ↦ by
      obtain ⟨VR, WR, hActR, -⟩ := (multiBlockFusionEndpointEmbedding_jointMixedMPO_right A₁ O₀ O₁
        WFz₀ WFz₁ VA₀ VA₁ WA₀ WA₁).exists_exact_action_lMatrix_eq h₁
      exact hamiltonian_parentInteraction_toTensorFromBlocks_commute_mpo_of_biorthogonal
        J hstar _ VR WR hActR a hN)
  exact hStageL.reverse.trans (hStageM.trans hStageR)

/-- **Pointwise unital-normal multi-block realization of
`jointMixedCanonicalParentAttachmentPath`:**
assuming `Function.Bijective dual`, realizes the three-stage canonical parent path as a
`MultiBlockFusionPointwiseNormalMPSGroundPath s` of bond-dimension bound
`max 1 (Finset.univ.sup fun x ↦ D₀ x + D₁ x)`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1690–1777). -/
def jointMixedCanonicalParentAttachmentPath_toMultiBlockPointwise {r s d₀ d₁ : ℕ}
    {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ} (hs : 0 < s)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (h₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (h₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (dual : Fin r → Fin r) (hdual : Function.Bijective dual)
    (hg : ∀ a : Fin r, DualBlockEndpointGaugeData (fun _ ↦ 1)
      (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    MultiBlockFusionPointwiseNormalMPSGroundPath s
      (jointMixedCanonicalParentAttachmentPath hs A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ O₀ O₁
        VA₀ VA₁ WA₀ WA₁ h₀ h₁ dual hg) := by
  let WFz₀ : ∀ a b c : Fin r, Fin 0 → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ :=
    fun _ _ _ μ ↦ μ.elim0
  let WFz₁ : ∀ a b c : Fin r, Fin 0 → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ :=
    fun _ _ _ μ ↦ μ.elim0
  have hAdjJ : ∀ a (N : ℕ), 2 ≤ N →
      (mpo (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N)ᴴ =
        mpo (jointMixedMPO (O₀ (dual a)) (O₁ (dual a)) (VA₀ (dual a)) (VA₁ (dual a))
          (WA₀ (dual a)) (WA₁ (dual a))) N := fun a N _ ↦ by
    have h1 := conjTranspose_mpoWithBoundary_jointMixedMPO_of_gauge (hg a) 1 N
    have hHG : mixedEndpointBondGauge (hg a).H₀ (hg a).H₁ (hg a).c⁻¹ *
          mixedEndpointBondGauge (hg a).G₀ (hg a).G₁ (hg a).c = 1 := by
      simpa only [inv_inv] using mixedEndpointBondGauge_mul (hg a).H₀ (hg a).H₁
        (hg a).G₀ (hg a).G₁ (inv_ne_zero (hg a).hc) (hg a).hHG₀ (hg a).hHG₁
    simpa only [mpoWithBoundary_one, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _),
      Matrix.mul_one, hHG] using h1
  have hDualM : ∀ a x y, 0 < M a x y → 0 < M (dual a) y x := fun a x y hm ↦ by
    rwa [dual_mult_eq_of_transpose_mul_smul_one dual hdual (fun b u v ↦ (hg b).M₀ u v)
      (fun b u v ↦ (hg b).N₁ u v) (fun b _ _ ↦ ((hg b).c)⁻¹)
      (fun b _ _ ↦ inv_ne_zero (hg b).hc)
      (fun b u v ↦ by simpa using (hg b).hMN₀₁ u v) a y x]
  refine jointMixedThreeStageAttachmentPath_toMultiBlockPointwise hs _ A₀ A₁ hSpan₀ hSpan₁
    hD₀ hD₁ dual hAdjJ hDualM
    (let ⟨VL, WL, hL, _⟩ := (multiBlockFusionEndpointEmbedding_jointMixedMPO_left A₀ O₀ O₁
      WFz₀ WFz₁ VA₀ VA₁ WA₀ WA₁).exists_exact_action_lMatrix_eq h₀; ⟨VL, WL, hL⟩)
    (let ⟨VR, WR, hR, _⟩ := (multiBlockFusionEndpointEmbedding_jointMixedMPO_right A₁ O₀ O₁
      WFz₀ WFz₁ VA₀ VA₁ WA₀ WA₁).exists_exact_action_lMatrix_eq h₁; ⟨VR, WR, hR⟩)
    fun γ _ ↦ ?_
  unfold jointMixedCanonicalParentAttachmentPath
  dsimp only
  rcases MPOSymmetricGappedPath.trans_mem _ _ γ with ⟨t, ht, heq⟩ | ⟨u, _, heq⟩
  · exact Or.inl ⟨1 - t, Set.Icc.one_sub_mem ht, heq⟩
  · rw [heq]
    rcases MPOSymmetricGappedPath.trans_mem _ _ u with ⟨t, ht, heq'⟩ | ⟨t, ht, heq'⟩
    · rw [heq']
      by_cases ht0 : t = 0
      · subst ht0; exact Or.inl ⟨0, Set.left_mem_Icc.mpr zero_le_one, by
          simp [jointMixedEndpointAttachment]⟩
      · by_cases ht1 : t = 1
        · subst ht1; exact Or.inr (Or.inl ⟨0, Set.left_mem_Icc.mpr zero_le_one, by
            simp [jointMixedEndpointAttachment]⟩)
        · have hIoo : t ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          exact Or.inr (Or.inr ⟨jointMixedEndpointInterpolation A₀ A₁ t,
            fun a x y μ ↦ blockMixedMPOAnalysis (VA₀ a x y μ) (VA₁ a x y μ),
            fun a x y μ ↦ blockMixedMPOSynthesis (WA₀ a x y μ) (WA₁ a x y μ),
            wordTupleSpanTop_jointMixedEndpointInterpolation A₀ A₁ hSpan₀ hSpan₁ hIoo,
            isMultiBlockGroundSpace_of_posSemidef_ker hs
              (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ t)
              (fun N hN ↦ ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction
                A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ ⟨t, ht⟩ hN)
              (fun N hN ↦ jointMixedEndpointParentInteraction_groundSpace_finrank A₀ A₁
                hSpan₀ hSpan₁ hD₀ hD₁ ⟨t, ht⟩ hN),
            fun a x ↦ isBiorthogonalDecomposition_jointMixedMPO_action
              (O₀ a) (O₁ a) A₀ A₁ (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) x (h₀ a x) (h₁ a x) t⟩)
    · exact Or.inr (Or.inl ⟨t, ht, heq'⟩)

end CanonicalParentPath

end MPSTensor.MPOSymmetry
