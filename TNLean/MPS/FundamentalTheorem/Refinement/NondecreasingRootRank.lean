/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.NondecreasingExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.RootChannelRankRefinement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Root rank of channels without a shrunk subspace

If the Kraus operators of a completely positive map `F` send no subspace of `ℂ^D` into a
subspace of smaller dimension, the Kraus rank of `F` is at most that of each of its positive
powers. A subspace `U` sent into a smaller one satisfies `2 dim U ≤ dim ker F + 1`, so the
bound holds for every channel whose kernel has dimension at most two.

It is a sufficient condition for the root selection used in the converse of
arXiv:1708.00029, Theorem 4.1; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open scoped Matrix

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

/-- If the Kraus operators of a completely positive map send a subspace `U` into a subspace of
smaller dimension, then `2 * dim U ≤ dim ker + 1`. -/
theorem two_mul_finrank_le_finrank_ker_add_one (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (U W : Submodule ℂ (Fin D → ℂ)) (hUW : ∀ i, ∀ u ∈ U, K i *ᵥ u ∈ W)
    (hlt : finrank ℂ W < finrank ℂ U) :
    2 * finrank ℂ U ≤ finrank ℂ (LinearMap.ker (Kraus.mapLM K)) + 1 := by
  have hsq := sq_finrank_le_add_finrank_ker K U W hUW
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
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
  by_contra! hlt
  have hU := two_mul_finrank_le_finrank_ker_add_one K U W hmem hlt
  have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hUbot : U = ⊥ := (Submodule.eq_bot_iff U).mpr fun u hu ↦ by
    have hz (i : ι) : K i *ᵥ u = 0 := by simpa [hWbot] using hmem i u hu
    calc u = (∑ i, (K i)ᴴ * K i) *ᵥ u := by rw [hTP, one_mulVec]
      _ = 0 := by simp [sum_mulVec, ← mulVec_mulVec, hz]
  rw [hUbot, finrank_bot] at hlt
  exact Nat.not_lt_zero _ hlt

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
