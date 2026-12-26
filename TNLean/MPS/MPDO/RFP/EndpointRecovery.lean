/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ProperIntervalMarkov
public import TNLean.MPS.MPDO.RFP.RFPViaTSGlobal
import QICLean.Channel.KrausMap.LocalizedKrausCPTP

/-!
# Interior recovery with both endpoints retained

The channels in Definition 4.1 of arXiv:1606.00608 act on every virtual
insertion. Hence the same interior contraction and refinement work on the
normalized ring and on any fixed linear postprocessing of the two ends of
the proper marginal. The endpoint operation need not preserve trace.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 3.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Matrix

/-- Linear operations on separate tensor factors commute, including when
either changes the dimension of its factor. -/
theorem tensorMapIdLM_idTensorMapLM {α β γ δ : Type*} [Finite α] [Finite γ]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (J : Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ)
    (X : Matrix (α × γ) (α × γ) ℂ) :
    tensorMapIdLM T (idTensorMapLM J X) = idTensorMapLM J (tensorMapIdLM T X) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite γ
  induction X using Matrix.induction_on' with
  | h_zero => simp only [map_zero]
  | h_add X Y hX hY => rw [map_add, map_add, map_add, map_add, hX, hY]
  | h_std_basis i j z =>
    have h : single i.1 j.1 z ⊗ₖ single i.2 j.2 (1 : ℂ) = single i j z := by
      rw [single_kronecker_single, mul_one]
    rw [← h]
    simp only [tensorMapIdLM_apply, idTensorMapLM_apply,
      tensorMapId_kronecker, idTensorMap_kronecker]

end Matrix

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

local notation:max "Op " n:arg => Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ
local notation "Ends" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Separate the interior from the ordered pair of first and last sites. -/
def interiorEndsEquiv (d n : ℕ) :
    (Fin (n + 2) → Fin d) ≃ (Fin n → Fin d) × (Fin d × Fin d) :=
  (finSuccArrowEquiv (Fin d) (n + 1)).trans
    ((Equiv.prodCongr (Equiv.refl _) (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin d).symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)))

private theorem undo_reindex {α β : Type*} (e : α ≃ β) (X : Matrix α α ℂ) :
    Matrix.equivReindexMap e.symm (Matrix.equivReindexMap e X) = X := by
  ext
  simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

/-- Apply a linear map jointly to the two endpoints, preserving the interior. -/
noncomputable def onEndpoints (n : ℕ) (J : Ends →ₗ[ℂ] Ends) :
    Op (n + 2) →ₗ[ℂ] Op (n + 2) :=
  Matrix.equivReindexMap (interiorEndsEquiv d n).symm ∘ₗ Matrix.idTensorMapLM J ∘ₗ
    Matrix.equivReindexMap (interiorEndsEquiv d n)

/-- Successive endpoint operations compose without changing the interior. -/
theorem onEndpoints_comp (n : ℕ) (J K : Ends →ₗ[ℂ] Ends) (X : Op (n + 2)) :
    onEndpoints n (K.comp J) X = onEndpoints n K (onEndpoints n J X) := by
  simp only [onEndpoints, Matrix.idTensorMapLM_comp, LinearMap.comp_apply]
  rw [show ∀ Y, Matrix.equivReindexMap (interiorEndsEquiv d n)
      (Matrix.equivReindexMap (interiorEndsEquiv d n).symm Y) = Y from
    undo_reindex (interiorEndsEquiv d n).symm]

private noncomputable def onInterior {n m : ℕ} (T : Op n →ₗ[ℂ] Op m) :
    Op (n + 2) →ₗ[ℂ] Op (m + 2) :=
  Matrix.equivReindexMap (interiorEndsEquiv d m).symm ∘ₗ Matrix.tensorMapIdLM T ∘ₗ
    Matrix.equivReindexMap (interiorEndsEquiv d n)

private theorem onInterior_isChannel {n m : ℕ} {T : Op n →ₗ[ℂ] Op m} (ht : IsChannel T) :
    IsChannel (onInterior T) :=
  isChannel_comp (isChannel_comp (Matrix.equivReindexMap_isChannel _)
    (Matrix.tensorMapIdLM_isChannel ht)) (Matrix.equivReindexMap_isChannel _)

private theorem onInterior_onEndpoints {n m : ℕ} (T : Op n →ₗ[ℂ] Op m)
    (J : Ends →ₗ[ℂ] Ends) (X : Op (n + 2)) :
    onInterior T (onEndpoints n J X) = onEndpoints m J (onInterior T X) := by
  simp only [onInterior, onEndpoints, LinearMap.comp_apply]
  have h {α β : Type} (e : α ≃ β) (Y : Matrix β β ℂ) :
      Matrix.equivReindexMap e (Matrix.equivReindexMap e.symm Y) = Y :=
    undo_reindex e.symm Y
  rw [h, h,
    Matrix.tensorMapIdLM_idTensorMapLM]

/-- Peeling off the outside letters gives a new virtual insertion. -/
theorem physCloseN_cons_snoc_apply (M : MPOTensor d D) (n : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) (u v : Fin n → Fin d) (a b k l : Fin d) :
    physCloseN M (n + 2) X (Fin.cons a (Fin.snoc u k)) (Fin.cons b (Fin.snoc v l)) =
      physCloseN M n (M (k, l) * X * M (a, b)) u v := by
  rw [physCloseN_apply, evalWord_ofFn_cons_snoc, physCloseN_apply,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (M (a, b))]
  simp only [Matrix.mul_assoc]

private theorem interior_slice (n : ℕ) (X : Matrix (Fin D) (Fin D) ℂ)
    (i j : Fin d × Fin d) :
    Matrix.bipartiteSlice
      (Matrix.equivReindexMap (interiorEndsEquiv d n) (physCloseN M (n + 2) X)) i j =
      physCloseN M n (M (i.2, j.2) * X * M (i.1, j.1)) := by
  ext u v
  change physCloseN M (n + 2) X (Fin.cons i.1 (Fin.snoc u i.2))
    (Fin.cons j.1 (Fin.snoc v j.2)) = _
  exact physCloseN_cons_snoc_apply M n X u v i.1 j.1 i.2 j.2

private theorem onInterior_physCloseN {n m : ℕ} {T : Op n →ₗ[ℂ] Op m}
    (ht : ∀ X, T (physCloseN M n X) = physCloseN M m X) (X : Matrix (Fin D) (Fin D) ℂ) :
    onInterior T (physCloseN M (n + 2) X) = physCloseN M (m + 2) X := by
  have he : Matrix.tensorMapIdLM T
      (Matrix.equivReindexMap (interiorEndsEquiv d n) (physCloseN M (n + 2) X)) =
      Matrix.equivReindexMap (interiorEndsEquiv d m) (physCloseN M (m + 2) X) := by
    ext ⟨u, i⟩ ⟨v, j⟩
    rw [Matrix.tensorMapIdLM_apply, Matrix.tensorMapId_apply, interior_slice, ht,
      ← interior_slice]
    rfl
  rw [onInterior, LinearMap.comp_apply, LinearMap.comp_apply, he, undo_reindex]

/-- Any positive length contracts to one site and can be restored by a
single pair of channels independent of the boundary insertion. -/
theorem IsRFPViaTS.exists_block_channels (h : IsRFPViaTS M) (n : ℕ) :
    ∃ (C : Op (n + 1) →ₗ[ℂ] Op 1) (R : Op 1 →ₗ[ℂ] Op (n + 1)),
      IsChannel C ∧ IsChannel R ∧
      (∀ X, C (physCloseN M (n + 1) X) = physCloseN M 1 X) ∧
      (∀ X, R (physCloseN M 1 X) = physCloseN M (n + 1) X) := by
  induction n with
  | zero => exact ⟨.id, .id, isChannel_id, isChannel_id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨S, T, hs, ht, hc, hr⟩ := exists_global_renormalization_maps M h
    obtain ⟨C, R, hC, hR, hC', hR'⟩ := ih
    refine ⟨_, _, isChannel_comp (coarsenFirstTwoSites_isChannel hs n) hC,
      isChannel_comp hR (refineFirstSite_isChannel ht n), ?_, ?_⟩
    · intro X
      rw [LinearMap.comp_apply, hc, hC']
    · intro X
      rw [LinearMap.comp_apply, hR', hr]

private theorem IsRFPViaTS.interior_action (h : IsRFPViaTS M)
    {n m : ℕ} {T : Op n →ₗ[ℂ] Op m} (ht : ∀ X, T (physCloseN M n X) = physCloseN M m X) :
    onInterior T (normalizedMPO M (n + 2)) = normalizedMPO M (m + 2) ∧
    ∀ J : Ends →ₗ[ℂ] Ends,
      onInterior T (onEndpoints n J (M.reducedBlockState (n + 3) (n + 2) (by omega))) =
      onEndpoints m J (M.reducedBlockState (m + 3) (m + 2) (by omega)) := by
  constructor
  · rw [normalizedMPO, normalizedMPO, h.trace_mpo_eq (by omega : 0 < n + 2),
      h.trace_mpo_eq (by omega : 0 < m + 2), ← physCloseN_identity_eq_mpo M (n + 2),
      ← physCloseN_identity_eq_mpo M (m + 2), map_smul, onInterior_physCloseN ht]
  · intro J
    rw [onInterior_onEndpoints, h.reducedBlockState_eq_physCloseN (Nat.lt_succ_self (n + 2)),
      h.reducedBlockState_eq_physCloseN (Nat.lt_succ_self (m + 2)), map_smul,
      onInterior_physCloseN ht]

/-- Joint recovery down to three sites. The same two channels work for
the periodic states and all endpoint operations on the proper marginals.
The open state of length `n + 3` is taken from a ring of length `n + 4`. -/
theorem IsRFPViaTS.exists_joint_channels (h : IsRFPViaTS M) (n : ℕ) :
    ∃ (C : Op (n + 3) →ₗ[ℂ] Op 3) (R : Op 3 →ₗ[ℂ] Op (n + 3)),
      IsChannel C ∧ IsChannel R ∧
      C (normalizedMPO M (n + 3)) = normalizedMPO M 3 ∧
      R (normalizedMPO M 3) = normalizedMPO M (n + 3) ∧
      ∀ J : Ends →ₗ[ℂ] Ends,
        let G := fun m ↦ onEndpoints (m + 1) J
          (M.reducedBlockState (m + 4) (m + 3) (by omega))
        C (G n) = G 0 ∧ R (G 0) = G n := by
  obtain ⟨C, R, hc, hr, hc', hr'⟩ := h.exists_block_channels n
  obtain ⟨h₁, h₂⟩ := h.interior_action hc'
  obtain ⟨h₃, h₄⟩ := h.interior_action hr'
  exact ⟨_, _, onInterior_isChannel hc, onInterior_isChannel hr, h₁, h₃, fun J ↦ ⟨h₂ J, h₄ J⟩⟩

end MPOTensor
