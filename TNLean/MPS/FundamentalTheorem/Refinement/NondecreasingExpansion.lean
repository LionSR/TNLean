/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.RootChannelRankRefinement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Word expansion of dimension-nondecreasing matrix spaces

Let `S ⊆ M_d(ℂ)` be a matrix subspace such that `dim U ≤ dim (S U)` for every subspace
`U ⊆ ℂ^d`; that is, `S` has no shrunk subspace. The same inequality then holds for the
subspaces of any number of copies of `ℂ^d`, by induction on the number of copies, and in
particular `dim K ≤ dim (S K)` for every matrix subspace `K`. Hence `S` has symmetric word
expansion.

For a channel root whose Kraus span is `S` this bounds the Kraus rank of the root by that of
its powers. It is a sufficient condition for the root selection used in the converse of
arXiv:1708.00029, Theorem 4.1; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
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

end Matrix

namespace Channel

open Matrix

variable {ι : Type*} [Fintype ι] {D p : ℕ}

/-- If the Kraus operators of a completely positive map send every subspace `U ⊆ ℂ^D` onto a
space of dimension at least `dim U`, the Kraus rank of the map is at most that of each of its
positive powers. Source context: arXiv:1708.00029, Theorem 4.1, lines 812--818. -/
theorem choiRank_le_pow_of_nondecreasing (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hK : ∀ U : Submodule ℂ (Fin D → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ) (Kraus.wordSpan K 1) U))
    (hp : 0 < p) : choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) :=
  choiRank_le_pow_of_hasWordExpansion K (hasWordExpansion_of_nondecreasing _ hK) hp

/-- If the Kraus operators of a completely positive map send a subspace of dimension `a` into one
of dimension `b`, the kernel of the map has dimension at least `a ^ 2 - b ^ 2`: matrices
supported on the first subspace are sent to matrices supported on the second. -/
theorem sq_finrank_le_add_finrank_ker (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (U W : Submodule ℂ (Fin D → ℂ)) (hUW : ∀ i, ∀ u ∈ U, K i *ᵥ u ∈ W) :
    finrank ℂ U ^ 2 ≤ finrank ℂ W ^ 2 + finrank ℂ (LinearMap.ker (Kraus.mapLM K)) := by
  let bU := Module.finBasis ℂ U
  let bW := Module.finBasis ℂ W
  let V : Matrix (Fin D) (Fin (finrank ℂ U)) ℂ := of fun i j ↦ (bU j : Fin D → ℂ) i
  let Y : Matrix (Fin D) (Fin (finrank ℂ W)) ℂ := of fun i j ↦ (bW j : Fin D → ℂ) i
  let C (i : ι) : Matrix (Fin (finrank ℂ W)) (Fin (finrank ℂ U)) ℂ :=
    of fun k j ↦ bW.repr ⟨K i *ᵥ (bU j : Fin D → ℂ), hUW i _ (bU j).property⟩ k
  have hKV (i : ι) : K i * V = Y * C i := by
    ext x j
    have h := congrArg (fun w : W ↦ (w : Fin D → ℂ) x)
      (bW.sum_repr ⟨K i *ᵥ (bU j : Fin D → ℂ), hUW i _ (bU j).property⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    calc (K i * V) x j = (K i *ᵥ (bU j : Fin D → ℂ)) x := rfl
      _ = ∑ k, C i k j * Y x k := h.symm
      _ = (Y * C i) x j := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  obtain ⟨V', hV'⟩ : ∃ V' : Matrix (Fin (finrank ℂ U)) (Fin D) ℂ, V' * V = 1 := by
    have hli : LinearIndependent ℂ V.col :=
      bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    obtain ⟨g, hg⟩ := V.mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr hli))
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    rw [← Matrix.toMatrix'_mulVecLin V, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  let φ : Matrix (Fin (finrank ℂ U)) (Fin (finrank ℂ U)) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    mulRightLinearMap (Fin D) ℂ Vᴴ ∘ₗ mulLeftLinearMap (Fin (finrank ℂ U)) ℂ V
  let ψ : Matrix (Fin (finrank ℂ U)) (Fin (finrank ℂ U)) ℂ →ₗ[ℂ]
      Matrix (Fin (finrank ℂ W)) (Fin (finrank ℂ W)) ℂ :=
    ∑ i, mulRightLinearMap (Fin (finrank ℂ W)) ℂ (C i)ᴴ ∘ₗ
      mulLeftLinearMap (Fin (finrank ℂ U)) ℂ (C i)
  have hφ : Function.Injective φ := by
    intro X X' h
    have h' : V' * (V * X * Vᴴ) * V'ᴴ = V' * (V * X' * Vᴴ) * V'ᴴ :=
      congrArg (fun Z ↦ V' * Z * V'ᴴ) h
    have hred (Z : Matrix (Fin (finrank ℂ U)) (Fin (finrank ℂ U)) ℂ) :
        V' * (V * Z * Vᴴ) * V'ᴴ = Z := by
      calc V' * (V * Z * Vᴴ) * V'ᴴ = (V' * V) * Z * (V' * V)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Z := by rw [hV']; simp
    rwa [hred, hred] at h'
  have hφψ (X) : Kraus.mapLM K (φ X) = Y * ψ X * Yᴴ := by
    have hi (i : ι) : K i * (V * X * Vᴴ) * (K i)ᴴ = Y * (C i * X * (C i)ᴴ) * Yᴴ := by
      calc K i * (V * X * Vᴴ) * (K i)ᴴ = (K i * V) * X * (K i * V)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hKV]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [Kraus.mapLM_apply, Kraus.map, φ, ψ, LinearMap.comp_apply, mulRightLinearMap_apply,
      mulLeftLinearMap_apply, LinearMap.sum_apply, hi, Matrix.mul_sum, Matrix.sum_mul]
  have hle : (LinearMap.ker ψ).map φ ≤ LinearMap.ker (Kraus.mapLM K) := by
    rintro _ ⟨X, hX, rfl⟩
    rw [LinearMap.mem_ker, hφψ, LinearMap.mem_ker.mp hX]
    simp
  have hker := Submodule.finrank_mono hle
  rw [← (Submodule.equivMapOfInjective φ hφ _).finrank_eq] at hker
  have hrank := ψ.finrank_range_add_finrank_ker
  have hrange := (LinearMap.range ψ).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at hrank hrange
  nlinarith

/-- A trace-preserving completely positive map whose kernel has dimension at most two has
Kraus rank at most that of each of its positive powers. Source context: arXiv:1708.00029,
Theorem 4.1, lines 812--818. -/
theorem choiRank_le_pow_of_finrank_ker_le_two (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ i, (K i)ᴴ * K i = 1) (hker : finrank ℂ (LinearMap.ker (Kraus.mapLM K)) ≤ 2)
    (hp : 0 < p) : choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) := by
  refine choiRank_le_pow_of_nondecreasing K (fun U ↦ ?_) hp
  set W := Submodule.map₂ (mulVecBilin ℂ ℂ) (Kraus.wordSpan K 1) U with hW
  have hmem (i : ι) (u) (hu : u ∈ U) : K i *ᵥ u ∈ W :=
    Submodule.apply_mem_map₂ (mulVecBilin ℂ ℂ)
      (by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) hu
  have hsq := sq_finrank_le_add_finrank_ker K U W hmem
  by_contra! hlt
  rcases Nat.eq_zero_or_pos (finrank ℂ W) with h0 | hpos
  · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hU : U = ⊥ := by
      refine (Submodule.eq_bot_iff U).mpr fun u hu ↦ ?_
      have hz (i : ι) : K i *ᵥ u = 0 := by simpa [hWbot] using hmem i u hu
      calc u = (∑ i, (K i)ᴴ * K i) *ᵥ u := by rw [hTP, one_mulVec]
        _ = 0 := by simp [sum_mulVec, ← mulVec_mulVec, hz]
    rw [hU, finrank_bot] at hlt
    exact absurd hlt (Nat.not_lt_zero _)
  · nlinarith

end Channel

namespace MPSTensor

/-- A tensor whose transfer map is the `p`th power of a trace-preserving completely positive
map with kernel of dimension at most two is `p`-refinable on its own alphabet.

**Scope restriction (selected root):** the kernel bound is a hypothesis on the root, absent
from the source; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.

Source context: arXiv:1708.00029, Theorem 4.1, converse, lines 812--818. -/
theorem isPRefinable_of_channel_root_finrank_ker_le_two {d r D p : ℕ} (B : MPSTensor d D)
    (A : MPSTensor r D) (hp : 0 < p) (hTP : ∑ i, (A i)ᴴ * A i = 1)
    (hpow : Kraus.mapLM B = Kraus.mapLM A ^ p)
    (hker : finrank ℂ (LinearMap.ker (Kraus.mapLM A)) ≤ 2) : IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp ⟨r, A, fun X ↦ by simp⟩ hpow
    (hpow ▸ Channel.choiRank_le_pow_of_finrank_ker_le_two A hTP hker hp)

end MPSTensor
