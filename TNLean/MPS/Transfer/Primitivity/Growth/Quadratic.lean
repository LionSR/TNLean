/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Assembly
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Exact-length spanning by `D² − 1` letters

For `D ≥ 2`, any family spanning the full matrix algebra at some
positive length does so at every length at least `D² − 1`.
The argument works over any field. It sharpens the `D² + 2D − 3`
bound of Shitov, Annales Henri Poincaré (2026),
doi:10.1007/s00023-026-01728-6.

The first deterministic position costs fewer letters than the number of
persistent heads. Instead of shortening a periodic middle, count the
dimensions visible in the corresponding column quotients. Each head
already contributes one dimension at length zero.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

/-- With an ordered alphabet, all exact powers from `D² − 1` on are full. -/
theorem span_pow_eq_top {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (A : ι → End F V)
    {N k : ℕ} (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : Submodule.span F (Set.range A) ^ N = ⊤)
    (hk : finrank F V ^ 2 - 1 ≤ k) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  classical
  obtain ⟨h, hf, hp, hs⟩ :=
    exists_steady_heads (by omega) (columns_of_one hN (he.ge Submodule.mem_top))
  let : Fintype (Head A h) := Fintype.ofFinite _
  have hh := card_persistentPrefixes_le A h
  change Nat.card (Head A h) ≤ finrank F V at hh
  rw [Nat.card_eq_fintype_card] at hh hp
  have hd' : finrank F V ≤ finrank F V ^ 2 := by nlinarith
  have hle : h ≤ k := by omega
  rw [← Nat.add_sub_of_le hle]
  refine full_of_steady_heads hd hN he hs ?_
  have hr := Nat.mul_le_mul_left (finrank F V) (sum_rank_headMap_le
    (Finset.univ : Finset (Head A h)))
  rw [← pow_two] at hr
  omega

/-- The exact-length spanning bound for a subspace of endomorphisms over any field. -/
theorem pow_eq_top (S : Submodule F (End F V)) {N k : ℕ} (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hk : finrank F V ^ 2 - 1 ≤ k) :
    S ^ k = ⊤ := by
  let b := Module.finBasis F S
  let A := S.subtype ∘ b
  have hS : Submodule.span F (Set.range A) = S := by
    rw [show A = S.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, Submodule.range_subtype]
  simpa only [hS] using span_pow_eq_top A hd hN (by rwa [hS]) hk

/-- Transport exact fullness between matrices and endomorphisms. -/
theorem matrix_pow_eq_top_iff {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule F (Matrix I I F)) (n : ℕ) :
    S ^ n = ⊤ ↔ (S.map (Matrix.toLinAlgEquiv' (R := F) (n := I)).toLinearMap) ^ n = ⊤ := by
  let e : Matrix I I F ≃ₐ[F] End F (I → F) := Matrix.toLinAlgEquiv'
  have ht : (⊤ : Submodule F (Matrix I I F)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  have hm : (S ^ n).map e.toLinearMap = (S.map e.toLinearMap) ^ n :=
    Submodule.map_pow S e.toAlgHom n
  change _ ↔ (S.map e.toLinearMap) ^ n = ⊤
  rw [← hm, ← ht]
  exact (Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective).eq_iff.symm

/-- The exact-length spanning bound for matrix spaces, independent of the basis. -/
theorem matrix_pow_eq_top {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule F (Matrix I I F)) {N k : ℕ} (hd : 2 ≤ Fintype.card I)
    (hN : 0 < N) (he : S ^ N = ⊤) (hk : Fintype.card I ^ 2 - 1 ≤ k) :
    S ^ k = ⊤ := by
  rw [matrix_pow_eq_top_iff] at he ⊢
  apply pow_eq_top _ (by simpa using hd) hN he
  simpa using hk

end MPSTensor.WordGrowth
