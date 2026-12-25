/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Word expansion of dimension-nondecreasing matrix spaces

Let `S ⊆ M_d(ℂ)` be a matrix subspace such that `dim U ≤ dim (S U)` for every subspace
`U ⊆ ℂ^d`; that is, `S` has no shrunk subspace. The same inequality then holds for the
subspaces of any number of copies of `ℂ^d`, by induction on the number of copies, and in
particular `dim K ≤ dim (S K)` for every matrix subspace `K`. Hence `S` has symmetric word
expansion.

A matrix space with neither a common right kernel nor a common left kernel either has this
property or sends some subspace `V` into a subspace `W` with `1 ≤ dim W < dim V < d`. In
dimension at most four this leaves few cases, so that word expansion of irreducible spaces does
not need a classification of the spaces of singular matrices.

Source context: arXiv:1708.00029, Theorem 4.1; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open scoped Matrix

namespace Matrix

section Extension

variable {E M W₁ W₂ : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  [FiniteDimensional ℂ M]

private theorem finrank_eq_map_add_comap (i : W₁ →ₗ[ℂ] M) (q : M →ₗ[ℂ] W₂)
    (hi : Function.Injective i) (hiq : LinearMap.range i = LinearMap.ker q)
    (U : Submodule ℂ M) :
    finrank ℂ U = finrank ℂ (U.map q) + finrank ℂ (U.comap i) := by
  have hrange : LinearMap.range (q.domRestrict U) = U.map q := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  have hker : finrank ℂ (LinearMap.ker (q.domRestrict U)) = finrank ℂ (U.comap i) := by
    rw [(Submodule.equivMapOfInjective i hi (U.comap i)).finrank_eq, Submodule.map_comap_eq, hiq,
      ← Submodule.finrank_map_subtype_eq U, LinearMap.ker_domRestrict,
      Submodule.map_comap_subtype, inf_comm]
  rw [← hrange, ← hker]
  exact (q.domRestrict U).finrank_range_add_finrank_ker.symm

/-- If a space of operators does not decrease the dimension of any subspace of `W₁` or of
`W₂`, it does not decrease the dimension of any subspace of an equivariant extension of
`W₂` by `W₁`. -/
private theorem finrank_le_map₂_of_extension
    (b : E →ₗ[ℂ] M →ₗ[ℂ] M) (b₁ : E →ₗ[ℂ] W₁ →ₗ[ℂ] W₁) (b₂ : E →ₗ[ℂ] W₂ →ₗ[ℂ] W₂)
    (i : W₁ →ₗ[ℂ] M) (q : M →ₗ[ℂ] W₂)
    (hi : Function.Injective i) (hiq : LinearMap.range i = LinearMap.ker q)
    (hbi : ∀ e w, b e (i w) = i (b₁ e w)) (hbq : ∀ e m, q (b e m) = b₂ e (q m))
    (S : Submodule ℂ E)
    (h₁ : ∀ U : Submodule ℂ W₁, finrank ℂ U ≤ finrank ℂ (Submodule.map₂ b₁ S U))
    (h₂ : ∀ U : Submodule ℂ W₂, finrank ℂ U ≤ finrank ℂ (Submodule.map₂ b₂ S U))
    (U : Submodule ℂ M) : finrank ℂ U ≤ finrank ℂ (Submodule.map₂ b S U) := by
  have : FiniteDimensional ℂ W₁ := FiniteDimensional.of_injective i hi
  rw [finrank_eq_map_add_comap i q hi hiq U,
    finrank_eq_map_add_comap i q hi hiq (Submodule.map₂ b S U)]
  refine Nat.add_le_add ((h₂ _).trans (Submodule.finrank_mono ?_))
    ((h₁ _).trans (Submodule.finrank_mono ?_))
  · rw [Submodule.map₂_le]
    rintro e he _ ⟨m, hm, rfl⟩
    exact ⟨b e m, Submodule.apply_mem_map₂ b he hm, hbq e m⟩
  · rw [Submodule.map₂_le]
    intro e he w hw
    rw [Submodule.mem_comap, ← hbi]
    exact Submodule.apply_mem_map₂ b he hw

end Extension

variable {d : ℕ}

/-- The columnwise action of a matrix on `n` copies of `ℂ^d`. -/
private noncomputable def columnAction (d n : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin n → Fin d → ℂ) →ₗ[ℂ] (Fin n → Fin d → ℂ) :=
  LinearMap.mk₂ ℂ (fun X u j ↦ X *ᵥ u j)
    (fun _ _ _ ↦ funext fun _ ↦ add_mulVec _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ smul_mulVec _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mulVec_add _ _ _)
    (fun c X u ↦ funext fun j ↦ mulVec_smul X c (u j))

/-- A matrix space that does not decrease the dimension of any subspace of `ℂ^d` does not
decrease the dimension of any subspace of `n` copies of `ℂ^d`. -/
private theorem finrank_le_map₂_columnAction (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : ∀ U : Submodule ℂ (Fin d → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ) S U)) :
    ∀ (n : ℕ) (U : Submodule ℂ (Fin n → Fin d → ℂ)),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (columnAction d n) S U)
  | 0, U => by rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _
  | n + 1, U => by
    refine finrank_le_map₂_of_extension (columnAction d (n + 1)) (mulVecBilin ℂ ℂ)
      (columnAction d n) (LinearMap.single ℂ (fun _ : Fin (n + 1) ↦ Fin d → ℂ) 0)
      (LinearMap.funLeft ℂ (Fin d → ℂ) Fin.succ)
      (Pi.single_injective (M := fun _ : Fin (n + 1) ↦ Fin d → ℂ) 0) ?_ ?_ ?_ S hS
      (finrank_le_map₂_columnAction S hS n) U
    · ext u
      refine ⟨?_, fun h ↦ ⟨u 0, ?_⟩⟩
      · rintro ⟨w, rfl⟩
        ext j : 1
        simp [LinearMap.funLeft]
      · ext j : 1
        refine Fin.cases (by simp) (fun k ↦ ?_) j
        simpa [LinearMap.funLeft] using (congrFun (LinearMap.mem_ker.mp h) k).symm
    · intro X w
      ext j : 1
      refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [columnAction]
    · intro X u
      rfl

/-- If `dim U ≤ dim (S U)` for every subspace `U ⊆ ℂ^d`, then `dim K ≤ dim (S K)` for every
matrix subspace `K ⊆ M_d(ℂ)`. -/
theorem finrank_le_mul_of_nondecreasing (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : ∀ U : Submodule ℂ (Fin d → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ) S U))
    (K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) : finrank ℂ K ≤ finrank ℂ ↥(S * K) := by
  let e : Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] (Fin d → Fin d → ℂ) :=
    transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ
  have h := finrank_le_map₂_columnAction S hS d (K.map e.toLinearMap)
  rw [LinearEquiv.finrank_map_eq] at h
  refine h.trans ?_
  rw [← LinearEquiv.finrank_map_eq e (S * K)]
  refine Submodule.finrank_mono (Submodule.map₂_le.mpr ?_)
  rintro X hX _ ⟨Y, hY, rfl⟩
  exact ⟨X * Y, Submodule.mul_mem_mul hX hY, rfl⟩

/-- A matrix space that does not decrease the dimension of any subspace of `ℂ^d` has
symmetric word expansion. -/
theorem hasWordExpansion_of_nondecreasing (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : ∀ U : Submodule ℂ (Fin d → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ) S U)) :
    HasWordExpansion S := by
  intro p hp K _
  have hpow (n : ℕ) : finrank ℂ K ≤ finrank ℂ ↥(S ^ n * K) := by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact ih.trans (finrank_le_mul_of_nondecreasing S hS _)
  refine (hpow (p - 1)).trans (Submodule.finrank_mono ?_)
  refine le_trans ?_ (le_iSup (fun a : Fin p ↦ S ^ (a : ℕ) * K * S ^ (p - 1 - (a : ℕ)))
    ⟨p - 1, by omega⟩)
  simp

/-- The vectors orthogonal to a subspace `W` of `ℂ^d` for the bilinear dot product form a
subspace of dimension `d - dim W`. -/
theorem exists_dotProduct_annihilator (W : Submodule ℂ (Fin d → ℂ)) :
    ∃ A : Submodule ℂ (Fin d → ℂ),
      (∀ y, y ∈ A ↔ ∀ w ∈ W, w ⬝ᵥ y = 0) ∧ finrank ℂ A + finrank ℂ W = d :=
  ⟨_, fun _ ↦ Iff.rfl, finrank_dotProduct_annihilator_add W⟩

/-- A subspace of `ℂ^d` of dimension less than `d` is annihilated by a nonzero vector. -/
theorem exists_dotProduct_eq_zero_of_finrank_lt (W : Submodule ℂ (Fin d → ℂ))
    (hW : finrank ℂ W < d) : ∃ y : Fin d → ℂ, y ≠ 0 ∧ ∀ w ∈ W, y ⬝ᵥ w = 0 := by
  obtain ⟨A, hA, h⟩ := exists_dotProduct_annihilator W
  obtain ⟨y, hy, hy0⟩ := A.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
    rw [hbot, finrank_bot] at h
    omega
  exact ⟨y, hy0, fun w hw ↦ (dotProduct_comm y w).trans ((hA y).mp hy w hw)⟩

/-- A matrix space with zero common right and left kernels either does not decrease the
dimension of any subspace, or sends some subspace `V` into a subspace `W` with
`1 ≤ dim W < dim V < d`. -/
theorem nondecreasing_or_exists_compression (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hR : ∀ x : Fin d → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hL : ∀ y : Fin d → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0) :
    (∀ U : Submodule ℂ (Fin d → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ) S U)) ∨
    ∃ V W : Submodule ℂ (Fin d → ℂ), 1 ≤ finrank ℂ W ∧ finrank ℂ W < finrank ℂ V ∧
      finrank ℂ V < d ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W := by
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  push Not at h
  obtain ⟨V, hV⟩ := h
  set W := Submodule.map₂ (mulVecBilin ℂ ℂ) S V
  have hmem : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W := fun M hM v hv ↦
    Submodule.apply_mem_map₂ (mulVecBilin ℂ ℂ) hM hv
  refine ⟨V, W, Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_, hV, ?_, hmem⟩
  · have hW : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hV0 : V = ⊥ := (Submodule.eq_bot_iff V).mpr fun v hv ↦ hR v fun M hM ↦ by
      simpa [hW] using hmem M hM v hv
    rw [hV0, finrank_bot] at hV
    exact Nat.not_lt_zero _ hV
  · have hle : finrank ℂ V ≤ d := by simpa using V.finrank_le
    refine lt_of_le_of_ne hle fun hd ↦ ?_
    have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hd)
    obtain ⟨y, hy0, hy⟩ := exists_dotProduct_eq_zero_of_finrank_lt W (hV.trans_eq hd)
    refine hy0 (hL y fun M hM ↦ dotProduct_eq_zero _ fun v ↦ ?_)
    rw [mulVec_transpose, ← dotProduct_mulVec]
    exact hy _ (hmem M hM v (hVtop ▸ Submodule.mem_top))

end Matrix
