/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausAction
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Subspace rank-nullity and projection invariance

Contains subspace rank-nullity (`Submodule.finrank_map_add_finrank_inf_ker`), a subspace of
prescribed dimension between two given ones (`Submodule.exists_le_le_finrank_eq`), and projection
invariance
(`Channel.lower_eq_zero_of_proj_invariant`), used for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem mul_mem_mul mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators Pointwise

/-! ## Section 1: Subspace rank-nullity -/

namespace Submodule

/-- Rank-nullity on a finite-dimensional subspace:
`finrank K (M.map f) + finrank K (M ⊓ ker f) = finrank K M`. -/
theorem finrank_map_add_finrank_inf_ker {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (M : Submodule K V) :
    finrank K (M.map f) + finrank K (M ⊓ ker f : Submodule K V) = finrank K M := by
  have hEq : (ker (f.comp M.subtype)).map M.subtype = M ⊓ ker f := by
    ext x; simp [mem_ker, Submodule.mem_inf]; tauto
  rw [← hEq, Submodule.finrank_map_subtype_eq,
    ← show range (f.comp M.subtype) = M.map f by rw [LinearMap.range_comp, M.range_subtype]]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- Between two finite-dimensional subspaces there is a subspace of every intermediate dimension. -/
theorem exists_le_le_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {U T : Submodule ℂ V} (hUT : U ≤ T) {k : ℕ}
    (hU : finrank ℂ U ≤ k) (hk : k ≤ finrank ℂ T) :
    ∃ U' : Submodule ℂ V, U ≤ U' ∧ U' ≤ T ∧ finrank ℂ U' = k := by
  obtain ⟨m, hm⟩ : ∃ m, k - finrank ℂ U = m := ⟨k - finrank ℂ U, rfl⟩
  induction m generalizing U with
  | zero => exact ⟨U, le_rfl, hUT, by omega⟩
  | succ m ih =>
      have hlt : finrank ℂ U < finrank ℂ T := by omega
      obtain ⟨x, hxT, hxU⟩ : ∃ x ∈ T, x ∉ U := by
        by_contra h; push Not at h
        have hEq : U = T := le_antisymm hUT h; rw [hEq] at hlt; exact lt_irrefl _ hlt
      have hx0 : x ≠ 0 := fun h0 => hxU (h0 ▸ U.zero_mem)
      have hInf : U ⊓ ℂ ∙ x = ⊥ := eq_bot_iff.mpr fun y ⟨hyU, hyx⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
        by_cases hc : c = 0; · simp [hc]
        · exfalso; exact hxU (by simpa [hc] using U.smul_mem c⁻¹ hyU)
      have hDim1 : finrank ℂ (U ⊔ ℂ ∙ x : Submodule ℂ V) = finrank ℂ U + 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U (ℂ ∙ x)
        rw [hInf, finrank_bot, add_zero, finrank_span_singleton hx0] at h; exact h
      obtain ⟨U', hU₁U', hU'T, hU'k⟩ := ih (sup_le hUT (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr hxT))) (by omega) (by omega)
      exact ⟨U', le_sup_left.trans hU₁U', hU'T, hU'k⟩

end Submodule

/-! ## Section 2: Projection invariance for Kraus families -/

namespace Channel

/-- If an orthogonal projection `P` satisfies `(1 - P) * 𝔼_K(P) * (1 - P) = 0`, then every Kraus
operator `K i` leaves the range of `P` invariant: `(1 - P) * K i * P = 0`. -/
theorem lower_eq_zero_of_proj_invariant {ι : Type*} [Fintype ι] {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {P : Matrix (Fin D) (Fin D) ℂ}
    (hPh : Pᴴ = P) (hPsq : P * P = P)
    (hInv : (1 - P) * Kraus.mapLM K P * (1 - P) = 0) : ∀ i, (1 - P) * K i * P = 0 :=
  Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero (fun m => (1 - P) * K m * P) <| by
    rw [Finset.sum_congr rfl fun m _ => show ((1 - P) * K m * P) * ((1 - P) * K m * P)ᴴ =
        (1 - P) * (K m * P * (K m)ᴴ) * (1 - P) by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hPh]; simp only [mul_assoc]; rw [← mul_assoc P P, hPsq],
      ← Matrix.sum_mul, ← Matrix.mul_sum]; exact hInv

end Channel
