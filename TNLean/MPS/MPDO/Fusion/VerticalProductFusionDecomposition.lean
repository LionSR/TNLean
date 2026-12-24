/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Coefficients.DiagonalChiFamily
public import TNLean.MPS.MPDO.Vertical.MatchedSectors
import QICLean.Kraus.IrreducibleAction
import TNLean.Algebra.IrreducibleIntertwiner
import TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Positive fusion decompositions of vertical product tensors

Let `M_α` be the normal tensors of a vertical canonical decomposition of a tensor `M` which is in
canonical form and generates density operators. The product of two sectors is a compression of the
vertically viewed two-site tensor, so it is a sum of orthogonal corners, each a positive multiple of
a normal tensor. By Schur's lemma each of these normal tensors is unitarily equivalent to one of the
normal tensors of the two-site decomposition. When the latter are matched with the `M_γ`, the
corners assemble to the fusion identity `U_{α,β} (M_α M_β) U_{α,β}ᴴ = ⨁_γ χ_{α,β,γ} ⊗ M_γ` with
positive diagonal matrices `χ_{α,β,γ}`.

**Local fix (Figure-11 fixed-pair support):** A fixed pair may have an empty active family, and no
unsupported corner is inserted. Documented in
`docs/paper-gaps/cpsv16_figure11_per_pair_support.tex`.

**Local fix (Figure-11 fusion coisometry):** The fusion map has retained-row orientation and is a
coisometry onto the active direct sum; its adjoint reconstructs the product exactly, including a
possible common zero corner. Documented in `docs/paper-gaps/cpsv16_figure11_fusion_coisometry.tex`.

## Main results

* `MPOTensor.CPSVVerticalDecomposition.exists_unitary_of_intertwiner`: a normal
  compression of the vertical tensor is unitarily equivalent to one of the normal tensors of a
  vertical decomposition.
* `MPOTensor.CPSVVerticalDecomposition.exists_isometry_mulTensor`: the product of two sectors is a
  corner of the two-site vertical tensor.
* `MPOTensor.CPSVVerticalDecomposition.exists_positiveFusionDecomposition`: the fusion identity.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Appendix C.4, lines 2009--2029
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker

namespace MPOTensor

namespace CPSVVerticalDecomposition

/-- Let `X` be an isometry with `M̃ X = X (c B)`, where `B` is normal and `c > 0`. Then `B` is
unitarily equivalent to one of the normal tensors of a vertical decomposition of `M`: some sector
gives a nonzero intertwiner, which is invertible by Schur's lemma.

Source: arXiv:1606.00608, Appendix C.4, lines 2020--2029. -/
theorem exists_unitary_of_intertwiner {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {M : MPTensor (α × α) (Fin D)} (dec : CPSVVerticalDecomposition M) (hC : M.IsCanonicalForm)
    (hM : IsMPDO M) {n : ℕ} {B : MPOTensor D n} (hB : B.IsNormalTensor) {c : ℂ} (hc : 0 < c)
    {X : Matrix α (Fin n) ℂ} (hX : Xᴴ * X = 1)
    (hint : ∀ v, verticalTensor M v * X = X * (c • B v)) :
    ∃ (k : Fin dec.labelCount) (U : Matrix (Fin n) (Fin (dec.bondDim k)) ℂ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ v, B v * U = U * dec.tensor k v := by
  classical
  obtain ⟨W, hiso, horth, hrec⟩ := dec.exists_sectors
  have hW : ∀ p v, (W p)ᴴ * verticalTensor M v =
      (dec.weight p.1 p.2 • dec.tensor p.1 v) * (W p)ᴴ := fun p v ↦ by
    rw [hrec, Matrix.mul_sum, Finset.sum_eq_single p (fun q _ hq ↦ by
      simp only [← Matrix.mul_assoc, horth p q hq.symm, Matrix.zero_mul]) (by simp)]
    simp only [← Matrix.mul_assoc, hiso, Matrix.one_mul]
  -- Some sector has a nonzero overlap with the range of `X`.
  obtain ⟨p, hp⟩ : ∃ p, (W p)ᴴ * X ≠ 0 := by
    by_contra! h0
    obtain ⟨v, hv⟩ := hB.exists_apply_ne_zero
    refine smul_ne_zero hc.ne' hv ?_
    rw [← Matrix.one_mul (c • B v), ← hX, Matrix.mul_assoc, ← hint, hrec, Matrix.sum_mul,
      Finset.sum_eq_zero fun p _ ↦ by rw [Matrix.mul_assoc, h0, Matrix.mul_zero], Matrix.mul_zero]
  have hA := dec.isBasisOfNormalTensors.blocks_normal p.1
  have hω := dec.weight_pos p.1 p.2
  let ζ : ℂ := c⁻¹ * dec.weight p.1 p.2
  have hζ : ζ ≠ 0 := mul_ne_zero (inv_ne_zero hc.ne') hω.ne'
  have hY : ∀ v, (W p)ᴴ * X * B v = (ζ • dec.tensor p.1) v * ((W p)ᴴ * X) := fun v ↦ by
    have h : (W p)ᴴ * X * (c • B v) = dec.weight p.1 p.2 • dec.tensor p.1 v * ((W p)ᴴ * X) := by
      rw [Matrix.mul_assoc, ← hint, ← Matrix.mul_assoc, hW, Matrix.mul_assoc]
    rw [Pi.smul_apply, mul_smul, Matrix.smul_mul, ← h, Matrix.mul_smul, inv_smul_smul₀ hc.ne']
  -- By Schur's lemma the overlap is invertible, so `B` and the sector have the same vectors.
  obtain h | ⟨Z, hYZ, hZY, -⟩ := Matrix.IsIrreducibleAction.eq_zero_or_exists_inverse_of_intertwines
    (Kraus.isIrreducibleAction_of_isIrreducibleFamily _ hB.no_invariant_proj)
    (fun S hS ↦ Kraus.isIrreducibleAction_of_isIrreducibleFamily _ hA.no_invariant_proj S
      fun v x hx ↦ by
        simpa [Matrix.smul_mulVec, smul_smul, hζ] using S.smul_mem ζ⁻¹ (hS v x hx)) hY
  · exact absurd h hp
  have hphase : MPSTensor.MPVBlockPhaseEquiv (dec.tensor p.1) B := by
    refine ⟨ζ, hζ, fun N _ σ ↦ ?_⟩
    rw [← MPSTensor.mpv_smul]
    calc (Kraus.evalWord B (List.ofFn σ)).trace
        = (Z * ((W p)ᴴ * X * Kraus.evalWord B (List.ofFn σ))).trace := by
          rw [← Matrix.mul_assoc, hZY, Matrix.one_mul]
      _ = (Kraus.evalWord (ζ • dec.tensor p.1) (List.ofFn σ)).trace := by
          rw [← Kraus.evalWord_intertwine _ _ _ fun v ↦ (hY v).symm, Matrix.trace_mul_comm,
            Matrix.mul_assoc, hYZ, Matrix.mul_one]
  refine ⟨p.1, IsVerticalCompression.exists_unitary hC hM hA hB hphase
    ⟨W p, _, hω, fun v ↦ ?_⟩
    (IsVerticalCompression.isSlicePositive ⟨X, c, hc, fun v ↦ ?_⟩ hM)⟩
  · rw [hW, Matrix.mul_assoc, hiso, Matrix.mul_one]
  · rw [Matrix.mul_assoc, hint, ← Matrix.mul_assoc, hX, Matrix.one_mul]

variable {d D : ℕ} {M : MPOTensor d D}

/-- The product of two normal tensors of a vertical decomposition of `M` is a compression of the
two-site vertical tensor by the tensor product of the isometries of two sectors, which moreover
reduces the two-site vertical tensor.

Source: arXiv:1606.00608, Appendix C.4, lines 2011--2025. -/
theorem exists_isometry_mulTensor (dec : CPSVVerticalDecomposition M) (k l : Fin dec.labelCount) :
    ∃ (V : Matrix (Fin 2 → Fin d) (Fin (dec.bondDim k * dec.bondDim l)) ℂ) (c : ℂ),
      0 < c ∧ Vᴴ * V = 1 ∧ ∀ v, verticalTensor (M.blockOp 2) v * V =
        V * (c • mulTensor (dec.tensor k) (dec.tensor l) v) := by
  classical
  obtain ⟨W, hiso, horth, hrec⟩ := dec.exists_sectors
  have hW : ∀ p v, verticalTensor M v * W p = W p * (dec.weight p.1 p.2 • dec.tensor p.1 v) :=
    fun p v ↦ by
      rw [hrec, Matrix.sum_mul, Finset.sum_eq_single p (fun q _ hq ↦ by
        simp only [Matrix.mul_assoc, horth q p hq, Matrix.mul_zero]) (by simp)]
      simp only [Matrix.mul_assoc, hiso, Matrix.mul_one]
  let p : (k : Fin dec.labelCount) × Fin (dec.multiplicity k) := ⟨k, 0, dec.multiplicity_pos k⟩
  let q : (k : Fin dec.labelCount) × Fin (dec.multiplicity k) := ⟨l, 0, dec.multiplicity_pos l⟩
  let e := (finTwoArrowEquiv (Fin d)).trans finProdFinEquiv
  let V₀ := (W p ⊗ₖ W q).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hV₀ : ∀ v, mulTensor (verticalTensor M) (verticalTensor M) v * V₀ = V₀ *
      ((dec.weight p.1 p.2 * dec.weight q.1 q.2) • mulTensor (dec.tensor k) (dec.tensor l) v) := by
    rintro ⟨i, j⟩
    rw [← Pi.smul_apply (_ * _) (mulTensor _ _), ← mulTensor_smul_smul]
    simp only [mulTensor_apply, V₀, Matrix.submatrix_mul_equiv, Matrix.sum_mul, Matrix.mul_sum,
      ← Matrix.mul_kronecker_mul, hW]
    rfl
  refine ⟨V₀.submatrix e id, _, mul_pos (dec.weight_pos p.1 p.2) (dec.weight_pos q.1 q.2), ?_,
    fun v ↦ ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    simp only [V₀, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hiso, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  · rw [verticalTensor_blockOp_two]
    exact (Matrix.submatrix_mul_equiv _ V₀ e e id).trans (congrArg (·.submatrix e id) (hV₀ v))

/-- **Positive fusion decomposition.** Let `M` be in canonical form and generate density operators,
and suppose that a vertical decomposition of `M` with normal tensors `M_γ` is matched with one of
two blocked sites. Then there are positive diagonal matrices `χ_{α,β,γ}` and coisometries
`U_{α,β}` with `M_α M_β = U_{α,β}ᴴ (⨁_γ χ_{α,β,γ} ⊗ M_γ) U_{α,β}`.

Source: arXiv:1606.00608, Appendix C.4, lines 2009--2029. -/
theorem exists_positiveFusionDecomposition (dec : CPSVVerticalDecomposition M)
    (dec₂ : CPSVVerticalDecomposition (M.blockOp 2)) (hC : M.IsCanonicalForm) (hM : IsMPDO M)
    (h : dec.Matched dec₂) :
    ∃ (chi : DiagonalChiFamily (Fin dec.labelCount))
      (U : ∀ α β : Fin dec.labelCount,
        Matrix ((γ : Fin dec.labelCount) × (Fin (chi.dim α β γ) × Fin (dec.bondDim γ)))
          (Fin (dec.bondDim α * dec.bondDim β)) ℂ),
      chi.PosEntries ∧ (∀ α β, U α β * (U α β)ᴴ = 1) ∧
      ∀ α β v, mulTensor (dec.tensor α) (dec.tensor β) v = (U α β)ᴴ *
        (Matrix.blockDiagonal' fun γ ↦ chi.matrix α β γ ⊗ₖ dec.tensor γ v) * U α β := by
  classical
  have hC₂ := isCanonicalForm_blockOp hC 2 two_pos
  have hM₂ := hM.blockOp 2 two_pos
  -- Each product of two sectors is a sum of corners carried by the one-site normal tensors.
  have hsectors : ∀ α β : Fin dec.labelCount, ∃ (r : ℕ) (label : Fin r → Fin dec.labelCount)
      (c : Fin r → ℂ) (Z : (k : Fin r) →
        Matrix (Fin (dec.bondDim α * dec.bondDim β)) (Fin (dec.bondDim (label k))) ℂ),
      (∀ k, 0 < c k) ∧ (∀ k, (Z k)ᴴ * Z k = 1) ∧ (∀ k l, k ≠ l → (Z k)ᴴ * Z l = 0) ∧
      ∀ v, mulTensor (dec.tensor α) (dec.tensor β) v =
        ∑ k, Z k * (c k • dec.tensor (label k) v) * (Z k)ᴴ := by
    intro α β
    obtain ⟨V₀, ω, hω, hV₀, hint₀⟩ := dec.exists_isometry_mulTensor α β
    obtain ⟨r, dim, μ, B, V, hμ, hB, hV, hVV, hint, hrec, -⟩ :=
      IsVerticalCompression.exists_normal_sectors (M := M.blockOp 2)
        (T := mulTensor (dec.tensor α) (dec.tensor β))
        ⟨V₀, ω, hω, fun v ↦ by
          rw [Matrix.mul_assoc, hint₀, ← Matrix.mul_assoc, hV₀, Matrix.one_mul]⟩
        hC₂ hM₂
    have hunit : ∀ k, ∃ (γ : Fin dec.labelCount) (U : Matrix (Fin (dim k)) (Fin (dec.bondDim γ)) ℂ),
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ v, B k v * U = U * dec.tensor γ v := fun k ↦ by
      obtain ⟨l, U, hU₁, hU₂, hU⟩ := dec₂.exists_unitary_of_intertwiner hC₂ hM₂ (hB k)
        (mul_pos hω (hμ k)) (X := V₀ * V k) (by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ V₀, hV₀,
            Matrix.one_mul, hV]) fun v ↦ by
          rw [← Matrix.mul_assoc, hint₀, Matrix.mul_assoc, Matrix.smul_mul, hint, mul_smul,
            Matrix.mul_assoc, Matrix.mul_smul (V k) ω]
      obtain ⟨f, hf⟩ := h
      obtain ⟨γ, rfl⟩ := f.surjective l
      obtain ⟨⟨U', hU'₁, hU'₂, hU'⟩, -⟩ := hf γ
      refine ⟨γ, U * U', ?_, ?_, fun v ↦ ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U', hU'₁, Matrix.one_mul,
          hU₁]
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U, hU₂, Matrix.one_mul,
          hU'₂]
      · rw [← Matrix.mul_assoc, hU, Matrix.mul_assoc, hU', Matrix.mul_assoc]
    choose label U hU₁ hU₂ hU using hunit
    refine ⟨r, label, μ, fun k ↦ V k * U k, hμ, fun k ↦ ?_, fun k l hkl ↦ ?_, fun v ↦ ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V k), hV,
        Matrix.one_mul, hU₂]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V l), hVV k l hkl,
        Matrix.zero_mul, Matrix.mul_zero]
    · rw [hrec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_smul (V k * U k), Matrix.mul_assoc (V k) (U k), ← hU,
        ← Matrix.mul_smul (V k), ← Matrix.smul_mul, ← Matrix.mul_assoc (V k),
        Matrix.conjTranspose_mul, ← Matrix.mul_assoc _ (U k)ᴴ, Matrix.mul_assoc _ (U k) (U k)ᴴ,
        hU₁, Matrix.mul_one]
  choose r label c Z hc hZ hZZ hrec using hsectors
  let chi : DiagonalChiFamily (Fin dec.labelCount) :=
    { dim := fun α β γ ↦ Fintype.card {k : Fin (r α β) // label α β k = γ}
      entry := fun α β γ t ↦ c α β ((Fintype.equivFin {k // label α β k = γ}).symm t) }
  refine ⟨chi, fun α β ↦ Matrix.sectorCoordinates (Z α β)
    (Matrix.sigmaFiberBlockEquiv (label α β) dec.bondDim).symm, fun α β γ t ↦ hc α β _,
    fun α β ↦ Matrix.sectorCoordinates_mul_conjTranspose _ (hZ α β) (hZZ α β), fun α β v ↦ ?_⟩
  rw [hrec, ← Matrix.conjTranspose_sectorCoordinates_mul_mul _
    (Matrix.sigmaFiberBlockEquiv (label α β) dec.bondDim).symm]
  congr 2
  exact Matrix.reindex_blockDiagonal'_sigmaFiberBlockEquiv (label α β) dec.bondDim (c α β)
    fun γ ↦ dec.tensor γ v

end CPSVVerticalDecomposition

end MPOTensor
