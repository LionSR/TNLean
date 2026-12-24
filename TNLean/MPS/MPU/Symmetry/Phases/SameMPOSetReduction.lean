/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.StandardFormInterpolation
public import TNLean.MPS.MPU.Symmetry.Phases.ConjugationEvenRankEquivalence
import TNLean.MPS.MPU.StandardForm.StandardFormCanonicalRepresentative
import Mathlib.LinearAlgebra.FreeModule.PID
import QICLean.Algebra.Hermitian.CornerCompression
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.MPU.CanonicalForm.VirtualUnitaryGauge
import TNLean.MPS.MPU.Equivalence.PhysicalMatrixBlocking
import TNLean.MPS.MPU.Simple.VirtualSandwichBlocking
import TNLean.MPS.MPU.StandardForm.SuppliedFourSpinSourceComparison
import TNLean.MPS.MPU.StandardForm.VirtualGaugePath
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationCaseInvariance
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationGaugeSign
import TNLean.MPS.MPU.Symmetry.Phases.StandardFormPathContinuity
import TNLean.MPS.MPU.Symmetry.Phases.SymmetryPathCriterion
import TNLean.MPS.Tensor.Gauge.CoisometryGauge
import TNLean.MPS.Tensor.Words.CyclicTrace
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import QICLean.Kraus.Transfer
import QICLean.Spectral.Eigenvalue.ShiftedTracePowerSpectrum

/-!
# Universal `SameMPOSet` reduction and MPO-path strict equivalence

Every MPU tensor generating the same positive-length periodic operators as a canonical-form
tensor `R` is joined to `padBond R` through tensors with identical positive-length periodic
operators (`IsMPU.joinedIn_sameMPOSet_padBond_of_mpo_eq`). Consequently, any continuous path of
symmetric MPU tensors matching the endpoint periodic operators establishes strict equivalence
(`strictlyEquivalentUnderSymmetry_of_mpo_path`), strict equivalence on a fixed alphabet is
transitive and symmetric (`trans_refl`, `symm_refl`), and the orthogonal/symplectic case of
Proposition `corconj` (arXiv:1703.09188, lines 1098--1149) is unconditionally invariant under
strict conjugation equivalence (`same_case_of_strictlyEquivalentUnderSymmetry_conjugation`).
See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

section UniversalSameMPOSet

variable {α β : Type*}

private theorem sameMPOSet_trans {D : ℕ} {A B C : MPTensor (β × β) (Fin D)}
    (h1 : JoinedIn (SameMPOSet A) A B) (h2 : JoinedIn (SameMPOSet B) B C) :
    JoinedIn (SameMPOSet A) A C :=
  have h : SameMPOSet B = SameMPOSet A := Set.ext fun _ ↦
    ⟨fun hX N hN ↦ (hX N hN).trans (h1.target_mem N hN),
     fun hX N hN ↦ (hX N hN).trans (h1.target_mem N hN).symm⟩
  h1.trans (h ▸ h2)

private def sumEquiv {n m D : ℕ} (hnm : n + m = D) : Fin n ⊕ Fin m ≃ Fin D :=
  finSumFinEquiv.trans (finCongr hnm)

private def blockDiag {n m D : ℕ} (hnm : n + m = D)
    (A : MPTensor (α × α) (Fin n)) (B : MPTensor (α × α) (Fin m)) : MPTensor (α × α) (Fin D) :=
  fun ij ↦ Matrix.reindex (sumEquiv hnm) (sumEquiv hnm) (Matrix.fromBlocks (A ij) 0 0 (B ij))

private theorem joinedIn_sameMPOSet_dropOffDiag {n m D : ℕ} (hnm : n + m = D)
    (A : MPTensor (α × α) (Fin n)) (C : α × α → Matrix (Fin n) (Fin m) ℂ)
    (B : MPTensor (α × α) (Fin m)) :
    JoinedIn (SameMPOSet fun ij ↦ Matrix.reindex (sumEquiv hnm) (sumEquiv hnm)
        (Matrix.fromBlocks (A ij) (C ij) 0 (B ij)))
      (fun ij ↦ Matrix.reindex (sumEquiv hnm) (sumEquiv hnm)
        (Matrix.fromBlocks (A ij) (C ij) 0 (B ij))) (blockDiag hnm A B) := by
  let e := sumEquiv hnm
  let f : ℂ → MPTensor (α × α) (Fin D) := fun s ij ↦
    Matrix.reindex e e (Matrix.fromBlocks (A ij) (s • C ij) 0 (B ij))
  have hc : Continuous f := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
    simp only [f, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases e.symm _ <;> cases e.symm _ <;> fun_prop
  have hmpo (s : ℂ) (N : ℕ) : mpo (f s) N = mpo (f 1) N := by
    refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
      ((continuous_mpo N).comp hc) continuous_const fun z hz ↦ ?_) s
    have hz0 : z ≠ 0 := hz
    let G := Matrix.reindex e e (Matrix.fromBlocks (z • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 0 1)
    let H := Matrix.reindex e e (Matrix.fromBlocks (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 0 1)
    have hHG : H * G = 1 := by
      simp [G, H, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
        Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz0, Matrix.fromBlocks_one]
    have hfz : f z = virtualSandwich G (f 1) H := funext fun ij ↦ by
      rw [virtualSandwich_apply]
      simp [f, G, H, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz0]
    change mpo (f z) N = mpo (f 1) N; rw [hfz, mpo_virtualSandwich G (f 1) H hHG]
  refine JoinedIn.ofLine (f := fun t : ℝ ↦ f ((1 - t : ℝ) : ℂ))
    (hc.comp (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).continuousOn
    (by funext _; simp [f, e]) (by funext _; simp [f, blockDiag, e]) ?_
  rintro _ ⟨t, -, rfl⟩ N _; simpa [f, e] using hmpo ((1 - t : ℝ) : ℂ) N

private theorem mpo_blockDiag {n m D : ℕ} (hnm : n + m = D)
    (A : MPTensor (α × α) (Fin n)) (B : MPTensor (α × α) (Fin m)) {N : ℕ} (hN : 0 < N) :
    mpo (blockDiag hnm A B) N = mpo A N + mpo B N := by
  have hev : ∀ (is js : List α), is ≠ [] → is.length = js.length →
      evalWord (blockDiag hnm A B) is js = Matrix.reindex (sumEquiv hnm) (sumEquiv hnm)
        (Matrix.fromBlocks (evalWord A is js) 0 0 (evalWord B is js)) := by
    intro is; induction is with
    | nil => intro _ h; exact absurd rfl h
    | cons i is ih =>
      intro js _ hlen; cases js with
      | nil => simp at hlen
      | cons j js => cases is with
        | nil => cases js with | nil => simp [evalWord, blockDiag] | cons _ _ => simp at hlen
        | cons _ _ =>
          rw [evalWord_cons, evalWord_cons, evalWord_cons, ih js (by simp) (by simpa using hlen)]
          simp [blockDiag, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
            Matrix.fromBlocks_multiply]
  ext σ τ; simp only [mpo_apply, mpoMatrixEntry, Matrix.add_apply]
  rw [hev _ _ (by cases N with | zero => omega | succ _ => simp [List.ofFn_succ]) (by simp),
    Matrix.trace_reindex]; simp [Matrix.trace, Matrix.diag]

private theorem mpo_eq_zero_of_no_nonzero_eig [Fintype α] [Nonempty α] {D : ℕ} [NeZero D]
    (B : MPTensor (α × α) (Fin D))
    (hno : ∀ μ : ℂ, μ ≠ 0 →
      ¬ Module.End.HasEigenvalue (Kraus.mapLM (normalizedFlattening B)) μ)
    (N : ℕ) (hN : 0 < N) : mpo B N = 0 := by
  let M := transferMatrix (Kraus.mapLM (normalizedFlattening B))
  have hchar : M.charpoly = Polynomial.X ^ Fintype.card (Fin D × Fin D) := by
    have hsp := IsAlgClosed.splits M.charpoly
    have hcard : M.charpoly.roots.card = Fintype.card (Fin D × Fin D) := by
      rw [← Matrix.charpoly_natDegree_eq_dim M]; exact hsp.natDegree_eq_card_roots.symm
    rw [hsp.eq_prod_roots_of_monic M.charpoly_monic, Multiset.eq_replicate.mpr ⟨hcard, fun z hz ↦ by
      by_contra hz0; apply hno z hz0
      rw [transferMatrix_hasEigenvalue_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
        Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]
      exact (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hz⟩]
    simp [Multiset.map_replicate, Multiset.prod_replicate]
  have htr0 : MPTensor.mpvOverlap (normalizedFlattening B) (normalizedFlattening B) N = 0 := by
    let e := (Fintype.equivFin (α × α)).symm
    have h1 := MPSTensor.trace_transferMatrix_transferMap_pow_eq_mpvOverlap
      (Kraus.reindexPhysical e (normalizedFlattening B)) N
    rw [Kraus.transferMap_reindexPhysical_equiv] at h1
    rw [show MPTensor.mpvOverlap (normalizedFlattening B) (normalizedFlattening B) N =
        MPTensor.mpvOverlap (Kraus.reindexPhysical e (normalizedFlattening B))
          (Kraus.reindexPhysical e (normalizedFlattening B)) N by
      simp only [MPTensor.mpvOverlap, MPTensor.mpv_reindexPhysical]
      exact ((Equiv.arrowCongr (Equiv.refl (Fin N)) e).sum_comp
        fun σ ↦ (normalizedFlattening B).mpv σ * star ((normalizedFlattening B).mpv σ)).symm, ← h1]
    exact (Matrix.isNilpotent_trace_of_isNilpotent ⟨Fintype.card (Fin D × Fin D), by
      rw [← pow_mul, mul_comm, pow_mul, show M ^ Fintype.card (Fin D × Fin D) = 0 by
        simpa [hchar] using Matrix.aeval_self_charpoly M, zero_pow hN.ne']⟩).eq_zero
  have hre0 : ∑ σ : Fin N → α × α,
      Complex.normSq (MPTensor.mpv (normalizedFlattening B) σ) = 0 := by
    have h := congrArg Complex.re htr0; simp only [MPTensor.mpvOverlap, Complex.re_sum,
      Complex.zero_re] at h
    simpa only [show ∀ z : ℂ, (z * star z).re = Complex.normSq z from fun z ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]] using h
  ext σ τ
  have h0 : Matrix.trace (Kraus.evalWord (fun ij ↦ ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) • B ij)
      (List.ofFn fun k ↦ (σ k, τ k))) = 0 := Complex.normSq_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hre0 _
      (Finset.mem_univ _)
  rw [Kraus.evalWord_smul, List.length_ofFn, Matrix.trace_smul, smul_eq_mul] at h0
  simpa [mpo_apply, mpoMatrixEntry, evalWord_ofFn, ← MPSTensor.evalWord_ofFn_eq_prod] using
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N <| inv_ne_zero <| Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)).ne')

private theorem transferMap_blockDiag_fromBlocks [Fintype α] {n m D : ℕ} (hnm : n + m = D)
    (W₁ : MPTensor (α × α) (Fin n)) (W₂ : MPTensor (α × α) (Fin m))
    (E₁ : Matrix (Fin n) (Fin n) ℂ) (E₂ : Matrix (Fin m) (Fin m) ℂ) :
    Kraus.mapLM (normalizedFlattening (blockDiag hnm W₁ W₂))
        (Matrix.reindex (sumEquiv hnm) (sumEquiv hnm) (Matrix.fromBlocks E₁ 0 0 E₂)) =
      Matrix.reindex (sumEquiv hnm) (sumEquiv hnm) (Matrix.fromBlocks
        (Kraus.mapLM (normalizedFlattening W₁) E₁) 0 0
        (Kraus.mapLM (normalizedFlattening W₂) E₂)) := by
  ext a b; obtain ⟨x, rfl⟩ := (sumEquiv hnm).surjective a
  obtain ⟨y, rfl⟩ := (sumEquiv hnm).surjective b
  simp only [Kraus.transferMap_apply, normalizedFlattening, blockDiag, Matrix.sum_apply,
    Matrix.reindex_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.smul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases x <;> cases y <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_zero, Finset.sum_const_zero]

private theorem joinedIn_sameMPOSet_dropRight {n m D : ℕ} (hnm : n + m = D)
    (A : MPTensor (α × α) (Fin n)) (B : MPTensor (α × α) (Fin m))
    (hB0 : ∀ N, 0 < N → mpo B N = 0) :
    JoinedIn (SameMPOSet (blockDiag hnm A B)) (blockDiag hnm A B)
      (MPOTensor.padBond A D (by omega)) := by
  let g : ℝ → MPTensor (α × α) (Fin D) := fun t ↦ blockDiag hnm A (((1 - t : ℝ) : ℂ) • B)
  have hg : Continuous g := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
    simp only [g, blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases (sumEquiv hnm).symm _ <;> cases (sumEquiv hnm).symm _ <;> fun_prop
  have hzero : blockDiag hnm A (0 : MPTensor (α × α) (Fin m)) =
      MPOTensor.padBond A D (by omega) := funext fun ⟨i, j⟩ ↦ by
    ext a b; obtain ⟨x, rfl⟩ := (sumEquiv hnm).surjective a
    obtain ⟨y, rfl⟩ := (sumEquiv hnm).surjective b
    cases x <;> cases y <;> simp [blockDiag, sumEquiv, MPOTensor.padBond_apply, Fin.is_lt,
      show ∀ k : Fin m, ¬ (n + (k : ℕ) < n) from fun _ ↦ by omega]
  refine JoinedIn.ofLine hg.continuousOn (by simp [g]) (by simp [g, hzero]) ?_
  rintro _ ⟨t, -, rfl⟩ N hN
  have hsm : mpo (((1 - t : ℝ) : ℂ) • B) N = 0 := by
    ext σ τ; have h0 := congrFun (congrFun (hB0 N hN) σ) τ
    simp only [mpo_apply, mpoMatrixEntry, Matrix.zero_apply, evalWord_ofFn,
      ← MPSTensor.evalWord_ofFn_eq_prod] at h0 ⊢
    change Matrix.trace (Kraus.evalWord (fun ij ↦ ((1 - t : ℝ) : ℂ) • B ij) _) = 0
    rw [Kraus.evalWord_smul, Matrix.trace_smul, smul_eq_mul, h0, mul_zero]
  rw [mpo_blockDiag hnm _ _ hN, hsm, add_zero, mpo_blockDiag hnm _ _ hN, hB0 N hN, add_zero]

/-- **Universal endpoint reduction inside `SameMPOSet`.** Every MPU tensor `W` generating the same
positive-length periodic operators as a canonical-form tensor `R` has bond dimension at least that
of `R` and is joined to `padBond R` through tensors with identical positive-length periodic
operators. -/
theorem IsMPU.joinedIn_sameMPOSet_padBond_of_mpo_eq [Fintype α] [DecidableEq α] [Nonempty α]
    {D D_R : ℕ} {W : MPTensor (α × α) (Fin D)} {R : MPTensor (α × α) (Fin D_R)}
    (hW : IsMPU W) (hR : MPTensor.IsMPUCanonicalForm R)
    (hmpo : ∀ N : ℕ, 0 < N → mpo W N = mpo R N) :
    ∃ hle : D_R ≤ D, JoinedIn (SameMPOSet W) W (MPOTensor.padBond R D hle) := by
  classical
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    have : NeZero D := hW.neZero_bond
    have hR_mpu : IsMPU R := fun N hN ↦ hmpo N (by omega) ▸ hW N hN
    have : NeZero D_R := hR_mpu.neZero_bond
    by_cases hirr : Kraus.IsIrreducibleFamily W
    · have hne : ∃ ij, W ij ≠ 0 := by
        by_contra h; push Not at h; have hu := Matrix.mem_unitaryGroup_iff.mp (hW 2 (by decide))
        rw [show mpo W 2 = 0 by ext σ τ; simp [funext h, mpo_apply, mpoMatrixEntry,
          List.ofFn_succ], Matrix.zero_mul] at hu
        exact absurd (congrFun (congrFun hu (fun _ ↦ Classical.arbitrary α))
          (fun _ ↦ Classical.arbitrary α)) (by simp)
      obtain ⟨X₁, ⟨hCF₁⟩⟩ := hW.exists_gauge_isMPUCanonicalFormII_of_isMPUCanonicalForm
        (MPSTensor.isMPUCanonicalForm_of_isIrreducibleFamily W hirr hne)
      obtain ⟨X₂, ⟨hCF₂⟩⟩ := hR_mpu.exists_gauge_isMPUCanonicalFormII_of_isMPUCanonicalForm hR
      obtain ⟨hdim, z, hz⟩ := hCF₁.exists_unitary_virtual_gauge_of_mpo_eq hCF₂ fun N hN ↦ by
        rw [mpo_virtualSandwich _ _ _ (Units.inv_mul X₁),
          mpo_virtualSandwich _ _ _ (Units.inv_mul X₂), hmpo N (by omega)]
      subst hdim; let G : GL (Fin D) ℂ := X₂⁻¹ * MPSTensor.unitaryGL z * X₁
      have hG_eq : MPOTensor.virtualSandwich (G : Matrix (Fin D) (Fin D) ℂ) W
          (G : Matrix (Fin D) (Fin D) ℂ)⁻¹ = R := funext fun ⟨i, j⟩ ↦ by
        rw [virtualSandwich_apply, Matrix.inv_eq_right_inv (Units.mul_inv G)]
        have hzij := hz i j; simp only [cast_eq, virtualSandwich_apply] at hzij
        have hX₂l : ((X₂⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
            (X₂ : Matrix (Fin D) (Fin D) ℂ) = 1 := Units.inv_mul X₂
        calc ((G : Matrix (Fin D) (Fin D) ℂ) * W (i, j) * ((G⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ))
            = ((X₂⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ) *
                ((X₂ : Matrix _ _ ℂ) * R (i, j) * ((X₂⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ)) *
                (X₂ : Matrix _ _ ℂ) := by
              rw [hzij]; simp only [G, mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc]; rfl
          _ = R (i, j) := by
              simp only [← Matrix.mul_assoc, hX₂l, Matrix.one_mul]
              rw [Matrix.mul_assoc, hX₂l, Matrix.mul_one]
      exact ⟨le_rfl, (MPOTensor.padBond_self R le_rfl).symm ▸ hG_eq ▸
        joinedIn_sameMPOSet_virtualSandwich W (Matrix.isUnit_det_of_invertible _)⟩
    · rw [Kraus.IsIrreducibleFamily, not_not] at hirr
      obtain ⟨P, hP, hP0, hP1, hLow⟩ := hirr
      obtain ⟨U, S, T, n, hn, eST, eS, hUU, hU'U, hPdiag_std, -, -, hntr, -⟩ :=
        ProjectionSpectralSplit.ofOrthogonalProjection P hP
      let m := Fintype.card T
      have hnm : n + m = D := by rw [hn]; simpa [m] using (Fintype.card_congr eST).symm
      have hn_pos : 0 < n := Nat.pos_iff_ne_zero.mpr fun h0 ↦ hP0 <|
        (isOrthogonalProjection_posSemidef hP).trace_eq_zero_iff.mp (by rw [← hntr, h0]; simp)
      have hm_pos : 0 < m := Nat.pos_iff_ne_zero.mpr fun h0 ↦ hP1 <| (sub_eq_zero.mp <|
        (isOrthogonalProjection_posSemidef hP.one_sub).trace_eq_zero_iff.mp (by
          rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, ← hntr, ← hnm, h0, add_zero,
            sub_self])).symm
      have : NeZero n := ⟨hn_pos.ne'⟩; have : NeZero m := ⟨hm_pos.ne'⟩
      let e := sumEquiv hnm
      let σ : Fin D ≃ Fin D := (eST.trans (Equiv.sumCongr eS (Fintype.equivFin T))).trans e
      let V : Matrix (Fin D) (Fin D) ℂ := Uᴴ.submatrix σ.symm (Equiv.refl _)
      have hVH : Vᴴ = U.submatrix (Equiv.refl _) σ.symm := by ext a b; simp [V]
      have hVVH : V * Vᴴ = 1 := by
        rw [hVH]; change Uᴴ.submatrix σ.symm (Equiv.refl _) * U.submatrix (Equiv.refl _) σ.symm = 1
        rw [Matrix.submatrix_mul_equiv, hU'U]; simp
      have hVHV : Vᴴ * V = 1 := by
        rw [hVH]; change U.submatrix (Equiv.refl _) σ.symm * Uᴴ.submatrix σ.symm (Equiv.refl _) = 1
        rw [Matrix.submatrix_mul_equiv, hUU]; simp
      have hVPV : V * P * Vᴴ = Matrix.reindex e e
          (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 0) := by
        have hstep : V * P * Vᴴ = Matrix.reindex σ σ (Uᴴ * P * U) := by
          rw [hVH, Matrix.reindex_apply]
          change Uᴴ.submatrix σ.symm (Equiv.refl _) * P.submatrix (Equiv.refl _) (Equiv.refl _) *
            U.submatrix (Equiv.refl _) σ.symm = _
          rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
        rw [hstep]
        ext a b; change Matrix.reindex eST eST (Uᴴ * P * U) _ _ = _
        rw [← Matrix.coe_reindexLinearEquiv (R := ℂ) (A := ℂ), hPdiag_std]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
        rcases ha : e.symm a with a' | a' <;> rcases hb : e.symm b with b' | b' <;>
          simp [ha, hb, Matrix.one_apply]
      let X (ij : α × α) := Matrix.reindex e.symm e.symm (V * W ij * Vᴴ)
      let W₁ : MPTensor (α × α) (Fin n) := fun ij ↦ (X ij).toBlocks₁₁
      let C (ij : α × α) := (X ij).toBlocks₁₂
      let W₂ : MPTensor (α × α) (Fin m) := fun ij ↦ (X ij).toBlocks₂₂
      have hTri : MPOTensor.virtualSandwich V W V⁻¹ = fun ij ↦
          Matrix.reindex e e (Matrix.fromBlocks (W₁ ij) (C ij) 0 (W₂ ij)) := funext fun ij ↦ by
        have h21 : (X ij).toBlocks₂₁ = 0 := by
          have h0 : (V * (1 - P) * Vᴴ) * (V * W ij * Vᴴ) * (V * P * Vᴴ) = 0 := by
            calc _ = V * ((1 - P) * (Vᴴ * V) * W ij * (Vᴴ * V) * P) * Vᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hVHV, Matrix.mul_one, Matrix.mul_one, hLow ij, Matrix.mul_zero,
                  Matrix.zero_mul]
          have hV1P : V * (1 - P) * Vᴴ = Matrix.reindex e e
              (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 0 0 1) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVVH, hVPV]
            ext a b; obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b
            cases x <;> cases y <;> simp [Matrix.one_apply]
          rw [hV1P, hVPV, show V * W ij * Vᴴ = Matrix.reindex e e (X ij) by simp [X],
            ← Matrix.fromBlocks_toBlocks (X ij)] at h0
          simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
            Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
            zero_add] at h0
          ext a b; simpa using congrFun (congrFun h0 (e (Sum.inr a))) (e (Sum.inl b))
        rw [virtualSandwich_apply, Matrix.inv_eq_right_inv hVVH,
          show V * W ij * Vᴴ = Matrix.reindex e e (X ij) by simp [X],
          ← Matrix.fromBlocks_toBlocks (X ij), h21]
      let W' := blockDiag hnm W₁ W₂
      have hJconj : JoinedIn (SameMPOSet W) W W' := sameMPOSet_trans
        (joinedIn_sameMPOSet_virtualSandwich W
          ((Matrix.isUnit_iff_isUnit_det V).mp ⟨⟨V, Vᴴ, hVVH, hVHV⟩, rfl⟩))
        (hTri.symm ▸ joinedIn_sameMPOSet_dropOffDiag hnm W₁ C W₂)
      have hW'_mpu : IsMPU W' := fun N hN ↦ (hJconj.target_mem N (by omega)).symm ▸ hW N hN
      have hnotBoth : ¬ ((∃ μ : ℂ, μ ≠ 0 ∧
            Module.End.HasEigenvalue (Kraus.mapLM (normalizedFlattening W₁)) μ) ∧
          (∃ ν : ℂ, ν ≠ 0 ∧
            Module.End.HasEigenvalue (Kraus.mapLM (normalizedFlattening W₂)) ν)) := by
        rintro ⟨⟨μ, hμ, hEv₁⟩, ⟨ν, hν, hEv₂⟩⟩
        obtain ⟨E₁, hE₁⟩ := hEv₁.exists_hasEigenvector
        obtain ⟨E₂, hE₂⟩ := hEv₂.exists_hasEigenvector
        let F₁ := Matrix.reindex e e (Matrix.fromBlocks E₁ 0 0 0)
        let F₂ := Matrix.reindex e e (Matrix.fromBlocks 0 0 0 E₂)
        have hF₁ne : F₁ ≠ 0 := fun h0 ↦ hE₁.2 <| by
          ext a b; simpa [F₁] using congrFun (congrFun h0 (e (Sum.inl a))) (e (Sum.inl b))
        have hF₂ne : F₂ ≠ 0 := fun h0 ↦ hE₂.2 <| by
          ext a b; simpa [F₂] using congrFun (congrFun h0 (e (Sum.inr a))) (e (Sum.inr b))
        have hL₁ : Kraus.mapLM (normalizedFlattening W') F₁ = μ • F₁ := by
          rw [transferMap_blockDiag_fromBlocks, show Kraus.mapLM (normalizedFlattening W₁)
              E₁ = μ • E₁ from by simpa [Module.End.mem_eigenspace_iff] using hE₁.1, map_zero]
          change _ = Matrix.reindex e e (μ • Matrix.fromBlocks E₁ 0 0 0)
          rw [Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_zero]
        have hL₂ : Kraus.mapLM (normalizedFlattening W') F₂ = ν • F₂ := by
          rw [transferMap_blockDiag_fromBlocks, show Kraus.mapLM (normalizedFlattening W₂)
              E₂ = ν • E₂ from by simpa [Module.End.mem_eigenspace_iff] using hE₂.1, map_zero]
          change _ = Matrix.reindex e e (ν • Matrix.fromBlocks 0 0 0 E₂)
          rw [Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_zero]
        let M' := transferMatrix (Kraus.mapLM (normalizedFlattening W'))
        have htr' : ∀ N, 1 < N → Matrix.trace (M' ^ N) = 1 :=
          fun N hN ↦ hW'_mpu.trace_transferMatrix_normalizedFlattening_pow_eq_one hN
        have hEq1 (z : ℂ) (hz : z ≠ 0) (F : Matrix (Fin D) (Fin D) ℂ)
            (hL : Kraus.mapLM (normalizedFlattening W') F = z • F) (hF : F ≠ 0) : z = 1 := by
          have hMat : Module.End.HasEigenvalue M'.toLin' z :=
            (transferMatrix_hasEigenvalue_iff _ _).mp (hasEigenvalue_of_eigenvector_eq _ _ F hL hF)
          have hSp : z ∈ spectrum ℂ M' := by
            simpa using Module.End.hasEigenvalue_iff_mem_spectrum.mp hMat
          exact Matrix.eq_one_of_mem_spectrum_of_forall_trace_pow_eq_one_of_one_lt M' htr' hSp hz
        obtain rfl := hEq1 μ hμ F₁ hL₁ hF₁ne; obtain rfl := hEq1 ν hν F₂ hL₂ hF₂ne
        obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.mp <|
          (LinearMap.finrank_eigenspace_le M'.toLin' (1 : ℂ)).trans_eq <| by
          rw [Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]
          exact Matrix.charpoly_rootMultiplicity_one_eq_one_of_forall_trace_pow_eq_one_of_one_lt
            M' htr'
        obtain ⟨c₁, hc₁⟩ := hv₀ ⟨F₁.vec, by
          rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
            transferMatrix_mulVec_eq, hL₁]
          simp⟩
        obtain ⟨c₂, hc₂⟩ := hv₀ ⟨F₂.vec, by
          rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
            transferMatrix_mulVec_eq, hL₂]
          simp⟩
        have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hF₁ne <| by
          ext a b
          have h1 := (congrFun (congrArg Subtype.val hc₁) (b, a)).symm
          rw [h0, zero_smul] at h1
          simpa [Matrix.vec] using h1
        apply hE₂.2; ext a b
        have h1 := congrFun (congrArg Subtype.val hc₁) (e (Sum.inr b), e (Sum.inr a))
        have h2 := congrFun (congrArg Subtype.val hc₂) (e (Sum.inr b), e (Sum.inr a))
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Matrix.vec, F₁, F₂,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] at h1 h2
        rw [← h2, (mul_eq_zero.mp h1).resolve_left hc₁0, mul_zero]; rfl
      have finish {k : ℕ} (hk : k < D) (A : MPTensor (α × α) (Fin k))
          (hJA : JoinedIn (SameMPOSet W) W (MPOTensor.padBond A D hk.le)) :
          ∃ hle : D_R ≤ D, JoinedIn (SameMPOSet W) W (MPOTensor.padBond R D hle) := by
        have hA_mpo : ∀ N, 0 < N → mpo A N = mpo R N := fun N hN ↦ by
          have : NeZero N := ⟨hN.ne'⟩
          rw [← mpo_padBond A hk.le N, hJA.target_mem N hN, hmpo N hN]
        obtain ⟨hle, ⟨η, hη⟩⟩ := ih k hk (fun N hN ↦ hA_mpo N (by omega) ▸ hR_mpu N hN) hA_mpo
        refine ⟨hle.trans hk.le, sameMPOSet_trans hJA
          ⟨(η.map (continuous_padBond D hk.le)).cast rfl (padBond_padBond _ _ _).symm,
            fun t N hN ↦ by have : NeZero N := ⟨hN.ne'⟩; simp [mpo_padBond, hη t N hN]⟩⟩
      by_cases h1 : ∃ μ : ℂ, μ ≠ 0 ∧
          Module.End.HasEigenvalue (Kraus.mapLM (normalizedFlattening W₁)) μ
      · exact finish (by omega) W₁ <| sameMPOSet_trans hJconj <|
          joinedIn_sameMPOSet_dropRight hnm W₁ W₂
            (mpo_eq_zero_of_no_nonzero_eig W₂ fun ν hν hEv ↦ hnotBoth ⟨h1, ⟨ν, hν, hEv⟩⟩)
      · push Not at h1
        let e' := sumEquiv (by omega : m + n = D)
        let τ : Fin D ≃ Fin D := e'.symm.trans ((Equiv.sumComm _ _).trans e)
        have hswap : bondReindex τ W' = blockDiag (by omega : m + n = D) W₂ W₁ := funext fun ij ↦ by
          ext a b; obtain ⟨x, rfl⟩ := e'.surjective a; obtain ⟨y, rfl⟩ := e'.surjective b
          cases x <;> cases y <;> simp [bondReindex, W', blockDiag, τ, e, e']
        exact finish (by omega) W₂ <| sameMPOSet_trans
          (sameMPOSet_trans hJconj (joinedIn_sameMPOSet_bondReindex W' τ))
          (hswap.symm ▸ joinedIn_sameMPOSet_dropRight (by omega : m + n = D) W₂ W₁
            (mpo_eq_zero_of_no_nonzero_eig W₁ h1))

/-- **Strict equivalence under a symmetry from any symmetric MPO path matching the endpoint
operators.** -/
theorem strictlyEquivalentUnderSymmetry_of_mpo_path [Fintype α] [DecidableEq α] [Nonempty α]
    {S : FiniteChainOperatorSymmetry α} (hpos : ∀ N ∈ S.applicable, 0 < N)
    {D₁ D₂ E : ℕ} {W₁ : MPTensor (α × α) (Fin D₁)} {W₂ : MPTensor (α × α) (Fin D₂)}
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (γ : unitInterval → MPTensor (α × α) (Fin E)) (hγ : Continuous γ)
    (hMPU : ∀ p, IsMPU (γ p)) (hinv : ∀ p, IsInvariantUnderSymmetry S (γ p))
    (h₀ : ∀ N : ℕ, 0 < N → mpo (γ 0) N = mpo W₁ N)
    (h₁ : ∀ N : ℕ, 0 < N → mpo (γ 1) N = mpo W₂ N) :
    StrictlyEquivalentUnderSymmetry S W₁ W₂ (Equiv.refl α) := by
  obtain ⟨hD₁, hJ₀⟩ := (hMPU 0).joinedIn_sameMPOSet_padBond_of_mpo_eq hcf₁ h₀
  obtain ⟨hD₂, hJ₁⟩ := (hMPU 1).joinedIn_sameMPOSet_padBond_of_mpo_eq hcf₂ h₁
  exact ⟨hcf₁, hcf₂, E, hD₁, hD₂,
    (hJ₀.symm.mono fun _ hX ↦ isMPU_and_isInvariant_of_mpo_eq hpos hX (hMPU 0) (hinv 0)).trans
      (JoinedIn.trans ⟨⟨⟨γ, hγ⟩, rfl, rfl⟩, fun p ↦ ⟨hMPU p, hinv p⟩⟩
        (hJ₁.mono fun _ hX ↦ isMPU_and_isInvariant_of_mpo_eq hpos hX (hMPU 1) (hinv 1)))⟩

/-- Transitivity of strict equivalence under a positive-length symmetry on one alphabet. -/
theorem StrictlyEquivalentUnderSymmetry.trans_refl [Fintype α] [DecidableEq α]
    {S : FiniteChainOperatorSymmetry α} (hpos : ∀ N ∈ S.applicable, 0 < N)
    {D₁ D₂ D₃ : ℕ} {W₁ : MPTensor (α × α) (Fin D₁)} {W₂ : MPTensor (α × α) (Fin D₂)}
    {W₃ : MPTensor (α × α) (Fin D₃)}
    (h₁₂ : StrictlyEquivalentUnderSymmetry S W₁ W₂ (Equiv.refl α))
    (h₂₃ : StrictlyEquivalentUnderSymmetry S W₂ W₃ (Equiv.refl α)) :
    StrictlyEquivalentUnderSymmetry S W₁ W₃ (Equiv.refl α) := by
  obtain ⟨hcf₁, -, E₁, ha₁, hb₁, ⟨γ₁, hγ₁⟩⟩ := h₁₂
  obtain ⟨-, hcf₃, E₂, ha₂, hb₂, ⟨γ₂, hγ₂⟩⟩ := h₂₃
  let E := max E₁ E₂
  have hpad {E₀ : ℕ} (h : E₀ ≤ E) (W : MPTensor (α × α) (Fin E₀)) (hM : IsMPU W)
      (hI : IsInvariantUnderSymmetry S W) := isMPU_and_isInvariant_of_mpo_eq hpos
    (fun N hN ↦ by have : NeZero N := ⟨hN.ne'⟩; exact mpo_padBond W h N) hM hI
  refine ⟨hcf₁, hcf₃, E, ha₁.trans (le_max_left _ _), hb₂.trans (le_max_right _ _), JoinedIn.trans
    (y := padBond W₂ E (hb₁.trans (le_max_left _ _)))
    ⟨(γ₁.map (continuous_padBond E (le_max_left _ _))).cast (padBond_padBond _ _ _).symm
        (padBond_padBond _ _ _).symm, fun t ↦ hpad (le_max_left _ _) _ (hγ₁ t).1 (hγ₁ t).2⟩
    ⟨(γ₂.map (continuous_padBond E (le_max_right _ _))).cast (padBond_padBond _ _ _).symm
        (padBond_padBond _ _ _).symm, fun t ↦ hpad (le_max_right _ _) _ (hγ₂ t).1 (hγ₂ t).2⟩⟩

/-- Symmetry of strict equivalence under a symmetry on one alphabet. -/
theorem StrictlyEquivalentUnderSymmetry.symm_refl [Fintype α] [DecidableEq α]
    {S : FiniteChainOperatorSymmetry α} {D₁ D₂ : ℕ}
    {W₁ : MPTensor (α × α) (Fin D₁)} {W₂ : MPTensor (α × α) (Fin D₂)}
    (h : StrictlyEquivalentUnderSymmetry S W₁ W₂ (Equiv.refl α)) :
    StrictlyEquivalentUnderSymmetry S W₂ W₁ (Equiv.refl α) :=
  let ⟨hcf₁, hcf₂, E, ha, hb, hJ⟩ := h; ⟨hcf₂, hcf₁, E, hb, ha, hJ.symm⟩

/-- **Unconditional Case I/II invariance under strict conjugation equivalence on pairs of sites.**
Source context: arXiv:1703.09188, Proposition `corconj` and Theorem `prop:conjsym-strict-equiv`
(lines 1098--1149, 1480--1546). -/
theorem same_case_of_strictlyEquivalentUnderSymmetry_conjugation [Fintype α] [DecidableEq α]
    {D₁ D₂ ℓ r : ℕ} {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u₁ u₂ : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v₁ v₂ : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S₁ : TwoSiteStandardFormData W₁ u₁ v₁) (S₂ : TwoSiteStandardFormData W₂ u₂ v₂)
    (hc₁ : ∀ N : ℕ, 0 < N → mpo W₁ N = (mpo W₁ N).map (starRingEnd ℂ))
    (hc₂ : ∀ N : ℕ, 0 < N → mpo W₂ N = (mpo W₂ N).map (starRingEnd ℂ))
    (hS : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α))
      W₁ W₂ (Equiv.refl _)) :
    (IsConjugationCaseI u₁ v₁ ∧ IsConjugationCaseI u₂ v₂) ∨
      (IsConjugationCaseII u₁ v₁ ∧ IsConjugationCaseII u₂ v₂) := by
  have : Nonempty α := S₁.phys_nonempty
  have : NeZero ℓ := ⟨S₁.left_pos.ne'⟩; have : NeZero r := ⟨S₁.right_pos.ne'⟩
  obtain ⟨K₁, R₁, ⟨hCF₁⟩, ⟨T₁⟩, -⟩ :=
    exists_isMPUCanonicalFormII_twoSiteStandardFormData u₁ v₁ S₁.u_unitary S₁.v_unitary
  obtain ⟨K₂, R₂, ⟨hCF₂⟩, ⟨T₂⟩, -⟩ :=
    exists_isMPUCanonicalFormII_twoSiteStandardFormData u₂ v₂ S₂.u_unitary S₂.v_unitary
  have hcR₁ (N : ℕ) (hN : 0 < N) : mpo R₁ N = (mpo R₁ N).map (starRingEnd ℂ) := by
    rw [T₁.mpo_eq_of_same_gates S₁ N hN]; exact hc₁ N hN
  have hcR₂ (N : ℕ) (hN : 0 < N) : mpo R₂ N = (mpo R₂ N).map (starRingEnd ℂ) := by
    rw [T₂.mpo_eq_of_same_gates S₂ N hN]; exact hc₂ N hN
  have hR₁R₂ :=
    ((strictlyEquivalentUnderSymmetry_of_mpo_path (fun _ hN ↦ hN) hCF₁.isMPUCanonicalForm hS.1
      (fun _ ↦ R₁) continuous_const (fun _ ↦ hCF₁.isMPU) (fun _ _ hN ↦ (hcR₁ _ hN).symm)
      (fun _ _ ↦ rfl) (fun N hN ↦ T₁.mpo_eq_of_same_gates S₁ N hN)).trans_refl
      (fun _ hN ↦ hN) hS).trans_refl (fun _ hN ↦ hN)
      (strictlyEquivalentUnderSymmetry_of_mpo_path (fun _ hN ↦ hN) hS.2.1 hCF₂.isMPUCanonicalForm
        (fun _ ↦ R₂) continuous_const (fun _ ↦ hCF₂.isMPU) (fun _ _ hN ↦ (hcR₂ _ hN).symm)
        (fun N hN ↦ T₂.mpo_eq_of_same_gates S₂ N hN) (fun _ _ ↦ rfl))
  obtain ⟨k', hk', ℓ', r', u, v, hu, hv, hu', hv', ⟨G₁⟩, ⟨G₂⟩, hinv⟩ :=
    exists_gate_path_of_strictlyEquivalentUnderSymmetry (fun _ hN ↦ hN)
      hCF₁ hCF₂ (T₁.isMPUSimple hCF₁) (T₂.isMPUSimple hCF₂) hR₁R₂
  have : NeZero ℓ' := ⟨G₁.left_pos.ne'⟩; have : NeZero r' := ⟨G₁.right_pos.ne'⟩
  have hcase p : IsConjugationCaseI (u p) (v p) ∨ IsConjugationCaseII (u p) (v p) := by
    have hp := hinv p; rw [conjugationSymmetry_block (by omega)] at hp
    have hG := isInvariantUnderSymmetry_conjugation_reindexPhysical
      (twoSiteDirectBlockEquiv (Fin 2 → α) k').symm hp
    rw [reindexPhysical_symm_reindexPhysical] at hG
    exact (standardFormTensorOfGatesData (u p) (v p) (hu' p)
      (hv' p)).isConjugationCase_of_conjugation fun N hN ↦ (hG hN).symm
  have hmatch {K : ℕ} {R : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin K)}
      (hCF : IsMPUCanonicalFormII R) {u₀ : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
      {v₀ : Matrix (α × α) (Fin r × Fin ℓ) ℂ} (T : TwoSiteStandardFormData R u₀ v₀)
      (hcR : ∀ N, 0 < N → mpo R N = (mpo R N).map (starRingEnd ℂ))
      {u' : Matrix (Fin ℓ' × Fin r') ((Fin k' → Fin 2 → α) × (Fin k' → Fin 2 → α)) ℂ}
      {v' : Matrix ((Fin k' → Fin 2 → α) × (Fin k' → Fin 2 → α)) (Fin r' × Fin ℓ') ℂ}
      (G : TwoSiteStandardFormData ((R.blockOp k').blockOp 2) u' v')
      (hcase' : IsConjugationCaseI u' v' ∨ IsConjugationCaseII u' v') :
      (IsConjugationCaseI u₀ v₀ ↔ IsConjugationCaseI u' v') ∧
        (IsConjugationCaseII u₀ v₀ ↔ IsConjugationCaseII u' v') := by
    have : NeZero K := hCF.neZero_bond
    obtain ⟨X, hX⟩ := hCF.exists_conjugation_gauge fun N hN ↦ hcR N (by omega)
    have hs := hCF.mul_map_star_eq_one_or_neg_one_of_conjugation_gauge X
      (blockOp_two_map_star_of_conjugation_gauge X.property hX)
    obtain ⟨hI, hII⟩ := T.isConjugationCase_iff_sign (T.isConjugationCase_of_conjugation hcR)
      X 1 (fun i j ↦ by simpa using hX i j) hs
    obtain ⟨hI', hII'⟩ := G.isConjugationCase_iff_sign hcase' X 1
      (blockOp_two_map_star_of_conjugation_gauge X.property
        (blockOp_map_star_of_conjugation_gauge X.property hX k')) hs
    exact ⟨hI.trans hI'.symm, hII.trans hII'.symm⟩
  obtain ⟨hI₁, hII₁⟩ := hmatch hCF₁ T₁ hcR₁ G₁ (hcase 0)
  obtain ⟨hI₂, hII₂⟩ := hmatch hCF₂ T₂ hcR₂ G₂ (hcase 1)
  rcases isConjugationCase_const_of_path hu (fun p ↦ (hu' p).2) hcase with h | h
  · exact Or.inl ⟨hI₁.mpr (h 0), hI₂.mpr (h 1)⟩
  · exact Or.inr ⟨hII₁.mpr (h 0), hII₂.mpr (h 1)⟩

end UniversalSameMPOSet

end MPOTensor
