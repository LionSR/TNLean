/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.NondecreasingExpansion
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankTwoCompression
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Low-dimensional word expansion and arbitrary-dimension skew-symmetric expansion

Establishes dimension-independent word expansion for irreducible complex matrix subspaces of
dimension at most `4` and for arbitrary-dimension left-right skew-symmetric subspaces, advancing
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.wordExpand_succ`, `Matrix.pow_mul_ne_zero_of_irreducible`, and
   `Matrix.mul_pow_ne_zero_of_irreducible`: recursive expansion of `wordExpand` and irreducibility
   non-annihilation on both sides.
2. `Matrix.two_le_finrank_mul_add_mul_of_irreducible` /
   `Matrix.two_le_finrank_wordExpand_of_irreducible` and
   `Matrix.three_le_finrank_mul_add_mul_of_irreducible` /
   `Matrix.three_le_finrank_wordExpand_of_irreducible`: universal dimension lower bounds `≥ 2` and
   `≥ 3` under symmetric multiplication by any irreducible subspace (`d ≥ 2`).
3. `Matrix.four_le_finrank_pow_of_irreducible` (all `d ∈ ℕ`, `p > 0`): every irreducible subspace
   `S ≤ M_d(ℂ)` with `dim S ≥ 4` satisfies `dim (S ^ p) ≥ 4`, proved via rectangular rank-`≤ 2`
   `(n - 1, 1)`-compression at `m = 3`, `n ≥ 4`.
4. `Matrix.hasWordExpansion_of_irreducible_finrank_le_four` (all `d ∈ ℕ`): every irreducible
   subspace `S ≤ M_d(ℂ)` with `dim S ≤ 4` satisfies `HasWordExpansion S`.
5. `Matrix.hasWordExpansion_of_equiv_skew` (`d ≥ 3`): full `HasWordExpansion` for
   `P⁻¹ * Skew_d(ℂ) * Q⁻¹`, which decreases the dimension of no subspace.

**Scope restriction (low-dimensional and skew-symmetric word expansion):** Establishes arbitrary-`d`
`HasWordExpansion` for irreducible subspaces of dimension `≤ 4` and left-right `Skew_d(ℂ)`
subspaces (`d ≥ 3`) for arXiv:1708.00029, Theorem 4.1; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mul_mem_mul mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace Matrix

/-! ## Section 1: Recursive `wordExpand` and irreducibility non-annihilation -/

/-- Recursive decomposition `wordExpand S K (p + 1) = S * wordExpand S K p + wordExpand S K p * S`
for every `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem wordExpand_succ {R : Type*} [Ring R] [Algebra ℂ R]
    (S K : Submodule ℂ R) {p : ℕ} (hp : 0 < p) :
    wordExpand S K (p + 1) = S * wordExpand S K p + wordExpand S K p * S := by
  have hMulSub (A B C D : Submodule ℂ R) (hAC : A ≤ C) (hBD : B ≤ D) : A * B ≤ C * D :=
    Submodule.mul_le.mpr fun _ ha _ hb => mul_mem_mul (hAC ha) (hBD hb)
  have hLeft (a : Fin p) : S * (S ^ (a : ℕ) * K * S ^ (p - 1 - (a : ℕ))) =
      S ^ (a.succ : ℕ) * K * S ^ (p + 1 - 1 - (a.succ : ℕ)) := by
    rw [show p + 1 - 1 - (a.succ : ℕ) = p - 1 - (a : ℕ) by simp; omega, Fin.val_succ,
      pow_succ', mul_assoc, mul_assoc, mul_assoc]
  rw [Submodule.add_eq_sup]
  refine le_antisymm (iSup_le fun b => ?_) (sup_le ?_ ?_)
  · refine Fin.cases ?_ (fun a => ?_) b
    · have hterm : S ^ (0 : ℕ) * K * S ^ (p + 1 - 1 - 0) = (S ^ (0 : ℕ) * K * S ^ (p - 1)) * S := by
        rw [Nat.add_sub_cancel, Nat.sub_zero]
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, ← mul_assoc]
      exact le_trans (hterm ▸ hMulSub _ _ _ _
        (le_iSup (fun i : Fin p => S ^ (i : ℕ) * K * S ^ (p - 1 - (i : ℕ))) ⟨0, hp⟩) le_rfl)
        le_sup_right
    · exact le_trans ((hLeft a).symm ▸ hMulSub _ _ _ _ le_rfl
        (le_iSup (fun i : Fin p => S ^ (i : ℕ) * K * S ^ (p - 1 - (i : ℕ))) a)) le_sup_left
  · refine Submodule.mul_le.mpr fun x hx y hy =>
      (iSup_le fun a z hz => le_iSup
        (fun i : Fin (p + 1) => S ^ (i : ℕ) * K * S ^ (p + 1 - 1 - (i : ℕ))) a.succ
        (hLeft a ▸ mul_mem_mul hx hz) :
        wordExpand S K p ≤ (wordExpand S K (p + 1)).comap (LinearMap.mulLeft ℂ x)) hy
  · refine Submodule.mul_le.mpr fun y hy x hx =>
      (iSup_le fun a z hz => by
        have hEq : (S ^ (a : ℕ) * K * S ^ (p - 1 - (a : ℕ))) * S =
            S ^ (a.castSucc : ℕ) * K * S ^ (p + 1 - 1 - (a.castSucc : ℕ)) := by
          rw [show p + 1 - 1 - (a.castSucc : ℕ) = (p - 1 - (a : ℕ)) + 1 by simp; omega,
            Fin.val_castSucc, pow_succ, mul_assoc]
        exact le_iSup (fun i : Fin (p + 1) => S ^ (i : ℕ) * K * S ^ (p + 1 - 1 - (i : ℕ)))
          a.castSucc (hEq ▸ mul_mem_mul hz hx) :
        wordExpand S K p ≤ (wordExpand S K (p + 1)).comap (LinearMap.mulRight ℂ x)) hy

/-- Left non-annihilation by powers of an irreducible subspace `S ≤ M_d(ℂ)` (`d ≥ 2`).
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem pow_mul_ne_zero_of_irreducible {d : ℕ} (hd : 2 ≤ d)
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ (n : ℕ) {A : Matrix (Fin d) (Fin d) ℂ}, A ≠ 0 →
      ∃ X ∈ (S ^ n : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)), X * A ≠ 0
  | 0, A, hA => ⟨1, by rw [pow_zero, Submodule.one_eq_span]; exact Submodule.subset_span rfl,
      by simpa using hA⟩
  | n + 1, A, hA => by
      obtain ⟨Y, hY, hYA⟩ := pow_mul_ne_zero_of_irreducible hd hIrr n hA
      obtain ⟨v, hv⟩ : ∃ v : Fin d → ℂ, (Y * A) *ᵥ v ≠ 0 := by_contra fun h => hYA <| by
        push Not at h; ext i j
        simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i
      obtain ⟨X, hXS, hXv⟩ : ∃ X ∈ S, X *ᵥ ((Y * A) *ᵥ v) ≠ 0 := by_contra fun h => hv <| by
        push Not at h; exact no_right_ker_of_irreducible hd hIrr _ h
      refine ⟨X * Y, ?_, fun h0 => hXv (by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h0, Matrix.zero_mulVec])⟩
      rw [pow_succ']; exact mul_mem_mul hXS hY

/-- Right non-annihilation by powers of an irreducible subspace `S ≤ M_d(ℂ)` (`d ≥ 2`).
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem mul_pow_ne_zero_of_irreducible {d : ℕ} (hd : 2 ≤ d)
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ (n : ℕ) {A : Matrix (Fin d) (Fin d) ℂ}, A ≠ 0 →
      ∃ X ∈ (S ^ n : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)), A * X ≠ 0
  | 0, A, hA => ⟨1, by rw [pow_zero, Submodule.one_eq_span]; exact Submodule.subset_span rfl,
      by simpa using hA⟩
  | n + 1, A, hA => by
      obtain ⟨Y, hY, hAY⟩ := mul_pow_ne_zero_of_irreducible hd hIrr n hA
      obtain ⟨y, hy⟩ : ∃ y : Fin d → ℂ, (A * Y)ᵀ *ᵥ y ≠ 0 := by_contra fun h => hAY <| by
        push Not at h; ext i j
        have h1 := congrFun (h (Pi.single i 1)) j
        rwa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply] at h1
      obtain ⟨X, hXS, hXy⟩ : ∃ X ∈ S, Xᵀ *ᵥ ((A * Y)ᵀ *ᵥ y) ≠ 0 := by_contra fun h => hy <| by
        push Not at h; exact no_left_ker_of_irreducible hd hIrr _ h
      refine ⟨Y * X, ?_, fun h0 => hXy (by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_assoc, h0,
          Matrix.transpose_zero, Matrix.zero_mulVec])⟩
      rw [pow_succ]; exact mul_mem_mul hY hXS

/-! ## Section 2: Universal dimension lower bounds `≥ 2` and `≥ 3` -/

/-- For any irreducible subspace `S ≤ M_d(ℂ)` (`d ≥ 2`) and any subspace `M ≤ M_d(ℂ)` with
`dim M ≥ 2`, `dim (S * M + M * S) ≥ 2`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem two_le_finrank_mul_add_mul_of_irreducible {d : ℕ} (hd : 2 ≤ d)
    {S M : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hM : 2 ≤ finrank ℂ M) :
    2 ≤ finrank ℂ (S * M + M * S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
  by_contra hlt; push Not at hlt
  set T : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := S * M + M * S
  have h1 : ∃ Y₁ ∈ M, Y₁ ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (p := M)
    fun hbot => by rw [hbot, finrank_bot] at hM; omega
  obtain ⟨Y₁, hY₁M, hY₁ne⟩ := h1
  obtain ⟨X₀, hX₀S, hCne⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hY₁ne; rw [pow_one] at hX₀S
  set C := X₀ * Y₁; have hCT : C ∈ T := mem_sup_left (mul_mem_mul hX₀S hY₁M)
  have hTeq : ℂ ∙ C = T := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hCT))
    (by rw [finrank_span_singleton hCne]; have h1 : 1 ≤ finrank ℂ T := by
          rw [← finrank_span_singleton (K := ℂ) hCne]
          exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hCT))
        omega)
  obtain ⟨X₂, hX₂S, hCX₂⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hCne; rw [pow_one] at hX₂S
  let R : M →ₗ[ℂ] T := ⟨⟨fun Y => ⟨Y.val * X₂, mem_sup_right (mul_mem_mul Y.property hX₂S)⟩,
    fun _ _ => Subtype.ext (Matrix.add_mul _ _ _)⟩,
    fun _ _ => Subtype.ext (Matrix.smul_mul _ _ _)⟩
  obtain ⟨Y₀, hY₀ker, hY₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ker R) fun hbot => by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot); omega
  have hY₀X₂ : Y₀.val * X₂ = 0 := congrArg Subtype.val (mem_ker.mp hY₀ker)
  obtain ⟨X₁, hX₁S, hX₁Y₀⟩ :=
    pow_mul_ne_zero_of_irreducible hd hIrr 1 (show Y₀.val ≠ 0 from fun h => hY₀ne (Subtype.ext h))
  rw [pow_one] at hX₁S
  have hMem : X₁ * Y₀.val ∈ T := mem_sup_left (mul_mem_mul hX₁S Y₀.property)
  rw [← hTeq] at hMem; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMem
  have hc0 : c ≠ 0 := fun h0 => hX₁Y₀ (by rw [← hc, h0, zero_smul])
  exact hCX₂ ((smul_eq_zero.mp (show c • (C * X₂) = 0 by
    rw [← Matrix.smul_mul, hc, Matrix.mul_assoc, hY₀X₂, Matrix.mul_zero])).resolve_left hc0)

/-- For any irreducible `S ≤ M_d(ℂ)` (`d ≥ 2`), `dim K ≥ 2` implies `dim (wordExpand S K p) ≥ 2`
for every `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem two_le_finrank_wordExpand_of_irreducible {d : ℕ} (hd : 2 ≤ d)
    {S K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hK : 2 ≤ finrank ℂ K) : ∀ {p : ℕ}, 0 < p → 2 ≤ finrank ℂ (wordExpand S K p)
  | 0, hp => (Nat.lt_irrefl 0 hp).elim
  | 1, _ => by rwa [wordExpand_one]
  | p + 2, _ => by
      rw [wordExpand_succ S K (Nat.succ_pos p)]
      exact two_le_finrank_mul_add_mul_of_irreducible hd hIrr
        (two_le_finrank_wordExpand_of_irreducible hd hIrr hK (Nat.succ_pos p))

/-- For any irreducible subspace `S ≤ M_d(ℂ)` (`d ≥ 2`) and any subspace `M ≤ M_d(ℂ)` with
`dim M ≥ 3`, `dim (S * M + M * S) ≥ 3`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem three_le_finrank_mul_add_mul_of_irreducible {d : ℕ} (hd : 2 ≤ d)
    {S M : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hM : 3 ≤ finrank ℂ M) :
    3 ≤ finrank ℂ (S * M + M * S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
  by_contra hlt; push Not at hlt
  set T : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := S * M + M * S
  have hTge2 : 2 ≤ finrank ℂ T := two_le_finrank_mul_add_mul_of_irreducible hd hIrr (by omega)
  have hT2 : finrank ℂ T = 2 := by omega
  let ΦR : S →ₗ[ℂ] (T →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
    ⟨⟨fun X => ⟨⟨fun C => C.val * X.val, fun _ _ => Matrix.add_mul _ _ _⟩,
        fun _ _ => Matrix.smul_mul _ _ _⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [Matrix.mul_add]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp⟩
  have hRankR (X : S) : finrank ℂ (range (ΦR X)) ≤ 1 := by
    let RX : M →ₗ[ℂ] T := ⟨⟨fun Y => ⟨Y.val * X.val,
        mem_sup_right (mul_mem_mul Y.property X.property)⟩,
      fun _ _ => Subtype.ext (Matrix.add_mul _ _ _)⟩,
      fun _ _ => Subtype.ext (Matrix.smul_mul _ _ _)⟩
    obtain ⟨Y, hYker, hYne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ker RX) fun hbot => by
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot); omega
    have hYX : Y.val * X.val = 0 := congrArg Subtype.val (mem_ker.mp hYker)
    obtain ⟨Z, hZS, hZYne⟩ :=
      pow_mul_ne_zero_of_irreducible hd hIrr 1 (show Y.val ≠ 0 from fun h => hYne (Subtype.ext h))
    rw [pow_one] at hZS
    let C : T := ⟨Z * Y.val, mem_sup_left (mul_mem_mul hZS Y.property)⟩
    have hKer1 : 1 ≤ finrank ℂ (ker (ΦR X)) := by
      rw [← finrank_span_singleton (K := ℂ) (show C ≠ 0 from fun h => hZYne (congrArg (·.val) h))]
      exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_ker.mpr <| by
        change (Z * Y.val) * X.val = 0; rw [Matrix.mul_assoc, hYX, Matrix.mul_zero])))
    have hr := LinearMap.finrank_range_add_finrank_ker (ΦR X); omega
  obtain ⟨DR, hDRne, hDR⟩ : ∃ DR : Matrix (Fin d) (Fin d) ℂ, DR ≠ 0 ∧
      ∀ X ∈ S, ∀ C ∈ T, C * X ∈ ℂ ∙ DR := by
    rcases rank_le_one_dichotomy_linearMap (range ΦR) (by rintro _ ⟨X, rfl⟩; exact hRankR X) with
      ⟨DR, hDRne, hImg⟩ | ⟨V, hV, hKer⟩
    · exact ⟨DR, hDRne, fun X hX C hC => hImg (ΦR ⟨X, hX⟩) ⟨⟨X, hX⟩, rfl⟩ ⟨⟨C, hC⟩, rfl⟩⟩
    · exfalso
      obtain ⟨C, hCV, hCne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
        fun hbot => by rw [hbot, finrank_bot] at hV; omega
      obtain ⟨X, hXS, hCXne⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1
        (show C.val ≠ 0 from fun h => hCne (Subtype.ext h))
      rw [pow_one] at hXS; exact hCXne (hKer (ΦR ⟨X, hXS⟩) ⟨⟨X, hXS⟩, rfl⟩ C hCV)
  let ΦL : S →ₗ[ℂ] (T →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
    ⟨⟨fun X => ⟨⟨fun C => X.val * C.val, fun _ _ => Matrix.mul_add _ _ _⟩,
        fun _ _ => Matrix.mul_smul _ _ _⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [Matrix.add_mul]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp⟩
  have hRankL (X : S) : finrank ℂ (range (ΦL X)) ≤ 1 := by
    let LX : M →ₗ[ℂ] T := ⟨⟨fun Y => ⟨X.val * Y.val,
        mem_sup_left (mul_mem_mul X.property Y.property)⟩,
      fun _ _ => Subtype.ext (Matrix.mul_add _ _ _)⟩,
      fun _ _ => Subtype.ext (Matrix.mul_smul _ _ _)⟩
    obtain ⟨Y, hYker, hYne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ker LX) fun hbot => by
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot); omega
    have hXY : X.val * Y.val = 0 := congrArg Subtype.val (mem_ker.mp hYker)
    obtain ⟨W, hWS, hYWne⟩ :=
      mul_pow_ne_zero_of_irreducible hd hIrr 1 (show Y.val ≠ 0 from fun h => hYne (Subtype.ext h))
    rw [pow_one] at hWS
    let C : T := ⟨Y.val * W, mem_sup_right (mul_mem_mul Y.property hWS)⟩
    have hKer1 : 1 ≤ finrank ℂ (ker (ΦL X)) := by
      rw [← finrank_span_singleton (K := ℂ) (show C ≠ 0 from fun h => hYWne (congrArg (·.val) h))]
      exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_ker.mpr <| by
        change X.val * (Y.val * W) = 0; rw [← Matrix.mul_assoc, hXY, Matrix.zero_mul])))
    have hr := LinearMap.finrank_range_add_finrank_ker (ΦL X); omega
  obtain ⟨DL, hDLne, hDL⟩ : ∃ DL : Matrix (Fin d) (Fin d) ℂ, DL ≠ 0 ∧
      ∀ X ∈ S, ∀ C ∈ T, X * C ∈ ℂ ∙ DL := by
    rcases rank_le_one_dichotomy_linearMap (range ΦL) (by rintro _ ⟨X, rfl⟩; exact hRankL X) with
      ⟨DL, hDLne, hImg⟩ | ⟨V, hV, hKer⟩
    · exact ⟨DL, hDLne, fun X hX C hC => hImg (ΦL ⟨X, hX⟩) ⟨⟨X, hX⟩, rfl⟩ ⟨⟨C, hC⟩, rfl⟩⟩
    · exfalso
      obtain ⟨C, hCV, hCne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
        fun hbot => by rw [hbot, finrank_bot] at hV; omega
      obtain ⟨X, hXS, hXCne⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1
        (show C.val ≠ 0 from fun h => hCne (Subtype.ext h))
      rw [pow_one] at hXS; exact hXCne (hKer (ΦL ⟨X, hXS⟩) ⟨⟨X, hXS⟩, rfl⟩ C hCV)
  obtain ⟨X₂, hX₂S, hDLX₂⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hDLne; rw [pow_one] at hX₂S
  let ψ : T →ₗ[ℂ] (ℂ ∙ DR) :=
    ⟨⟨fun C => ⟨C.val * X₂, hDR X₂ hX₂S C.val C.property⟩,
      fun _ _ => Subtype.ext (Matrix.add_mul _ _ _)⟩,
      fun _ _ => Subtype.ext (Matrix.smul_mul _ _ _)⟩
  obtain ⟨C₀, hC₀ker, hC₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ker ψ) fun hbot => by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [finrank_span_singleton hDRne, hT2] at hle; omega
  have hC₀X₂ : C₀.val * X₂ = 0 := congrArg Subtype.val (mem_ker.mp hC₀ker)
  obtain ⟨X₁, hX₁S, hX₁C₀⟩ :=
    pow_mul_ne_zero_of_irreducible hd hIrr 1 (show C₀.val ≠ 0 from fun h => hC₀ne (Subtype.ext h))
  rw [pow_one] at hX₁S
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hDL X₁ hX₁S C₀.val C₀.property)
  have hc0 : c ≠ 0 := fun h0 => hX₁C₀ (by rw [← hc, h0, zero_smul])
  exact hDLX₂ ((smul_eq_zero.mp (show c • (DL * X₂) = 0 by
    rw [← Matrix.smul_mul, hc, Matrix.mul_assoc, hC₀X₂, Matrix.mul_zero])).resolve_left hc0)

/-- For any irreducible `S ≤ M_d(ℂ)` (`d ≥ 2`), `dim K ≥ 3` implies `dim (wordExpand S K p) ≥ 3`
for every `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem three_le_finrank_wordExpand_of_irreducible {d : ℕ} (hd : 2 ≤ d)
    {S K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hK : 3 ≤ finrank ℂ K) : ∀ {p : ℕ}, 0 < p → 3 ≤ finrank ℂ (wordExpand S K p)
  | 0, hp => (Nat.lt_irrefl 0 hp).elim
  | 1, _ => by rwa [wordExpand_one]
  | p + 2, _ => by
      rw [wordExpand_succ S K (Nat.succ_pos p)]
      exact three_le_finrank_mul_add_mul_of_irreducible hd hIrr
        (three_le_finrank_wordExpand_of_irreducible hd hIrr hK (Nat.succ_pos p))

/-! ## Section 3: Universal `dim S ≥ 4 ⇒ dim (S ^ p) ≥ 4` and `dim S ≤ 4 ⇒ HasWordExpansion S` -/

/-- **Arbitrary-dimension power lower bound at dimension four.** Every irreducible complex matrix
subspace `S ≤ M_d(ℂ)` (`d ∈ ℕ`) with `dim S ≥ 4` satisfies `dim (S ^ p) ≥ 4` for every `p > 0`.
At the first power `q + 1` with `dim S ^ (q + 1) = 3`, left multiplication makes `S` a space of
linear maps `S ^ q → S ^ (q + 1)` of rank at most two without a common kernel vector. Its ranges
cannot all lie in one plane, since together they span `S ^ (q + 1)`; so `S` maps a hyperplane `V`
of `S ^ q` into a line `ℂ C`. Right multiplication by some `X` with `C X ≠ 0` is injective on `V`,
hence onto `S ^ (q + 1)`, and then `S ^ (q + 2) ≤ ℂ (C X)`, contradicting `dim S ^ (q + 2) ≥ 3`.
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem four_le_finrank_pow_of_irreducible {d : ℕ}
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS : 4 ≤ finrank ℂ S) {p : ℕ} (hp : 0 < p) :
    4 ≤ finrank ℂ (S ^ p : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
  have hd : 2 ≤ d := by
    by_contra hlt; push Not at hlt
    have hle : finrank ℂ S ≤ d * d := by
      simpa [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] using
        Submodule.finrank_le S
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> omega
  by_contra hlt; push Not at hlt
  have hex : ∃ n : ℕ, 0 < n ∧
      finrank ℂ (S ^ n : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) < 4 := ⟨p, hp, hlt⟩
  classical
  let p₀ := Nat.find hex
  have hp₀ : 0 < p₀ ∧ finrank ℂ (S ^ p₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) < 4 :=
    Nat.find_spec hex
  have hp₀2 : 2 ≤ p₀ := by
    by_contra hlt2; have h4 := hp₀.2; rw [show p₀ = 1 by omega, pow_one] at h4; omega
  let q : ℕ := p₀ - 1
  have hM4 : 4 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
    by_contra hltq; push Not at hltq
    exact Nat.find_min hex (show q < p₀ by omega) ⟨by omega, hltq⟩
  set M : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := S ^ q
  set T : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := S ^ (q + 1)
  have hSM : S * M = T := (pow_succ' S q).symm; have hMS : M * S = T := (pow_succ S q).symm
  have hPow3 (k : ℕ) (hk : 0 < k) :
      3 ≤ finrank ℂ (S ^ k : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
    rw [← wordExpand_self_eq_pow S hk]
    exact three_le_finrank_wordExpand_of_irreducible hd hIrr (by omega) hk
  have hT3 : finrank ℂ T = 3 := by
    have hge : 3 ≤ finrank ℂ T := hPow3 (q + 1) (Nat.succ_pos q)
    have hlt' : finrank ℂ T < 4 :=
      (show T = S ^ p₀ by dsimp only [T]; rw [show q + 1 = p₀ by omega]) ▸ hp₀.2
    omega
  -- Left multiplication by `S`, as a space of linear maps from `M = S ^ q` to `T = S ^ (q + 1)`.
  let L : S →ₗ[ℂ] M →ₗ[ℂ] T := LinearMap.mk₂ ℂ
    (fun X Y ↦ ⟨X.val * Y.val, hSM ▸ mul_mem_mul X.property Y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (Matrix.add_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Matrix.smul_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _))
  have hL (X : S) (Y : M) : (L X Y).val = X.val * Y.val := rfl
  -- No nonzero element of `M` is killed by all of `S`.
  have hker : ∀ Y : M, (∀ ℓ ∈ range L, ℓ Y = 0) → Y = 0 := fun Y hY ↦ Subtype.ext <|
    by_contra fun hne ↦ by
      obtain ⟨X, hXS, hXY⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hne
      rw [pow_one] at hXS
      exact hXY (by simpa [hL] using congrArg Subtype.val (hY _ ⟨⟨X, hXS⟩, rfl⟩))
  -- Every element of `S` has rank at most two on `M`: an onto one would force
  -- `dim S ^ (q + 2) ≤ 2`.
  have hRank : ∀ ℓ ∈ range L, finrank ℂ (range ℓ) ≤ 2 := by
    rintro _ ⟨X, rfl⟩; by_contra hgt; push Not at hgt
    have hTop : range (L X) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [hT3]; exact hgt))
    obtain ⟨Y₀, hY₀ker, hY₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ker (L X))
      fun hbot ↦ by
        have hr := LinearMap.finrank_range_add_finrank_ker (L X)
        have hle := Submodule.finrank_le (range (L X))
        rw [hbot, finrank_bot] at hr; omega
    have hY₀ne' : Y₀.val ≠ 0 := fun h ↦ hY₀ne (Subtype.ext h)
    have hXY₀ : X.val * Y₀.val = 0 := by simpa [hL] using congrArg Subtype.val (mem_ker.mp hY₀ker)
    obtain ⟨W, hWS, hY₀Wne⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hY₀ne'
    rw [pow_one] at hWS
    have hPowLe : S ^ (q + 2) ≤ T.map (LinearMap.mulLeft ℂ X.val) := by
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ]
      refine Submodule.mul_le.mpr fun t ht Z hZ ↦ ?_
      obtain ⟨Y, hXY⟩ := (eq_top_iff.mp hTop) (Submodule.mem_top : (⟨t, ht⟩ : T) ∈ ⊤)
      exact ⟨Y.val * Z, hMS ▸ mul_mem_mul Y.property hZ, by
        change X.val * (Y.val * Z) = t * Z
        rw [← Matrix.mul_assoc, ← hL, hXY]⟩
    have hKer1 : 1 ≤ finrank ℂ (T ⊓ ker (LinearMap.mulLeft ℂ X.val) :
        Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
      rw [← finrank_span_singleton (K := ℂ) hY₀Wne]
      exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨hMS ▸ mul_mem_mul Y₀.property hWS, mem_ker.mpr (by
          change X.val * (Y₀.val * W) = 0; rw [← Matrix.mul_assoc, hXY₀, Matrix.zero_mul])⟩))
    have hrn := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ X.val) T
    have hge3 := hPow3 (q + 2) (Nat.succ_pos _); have hle2 := finrank_mono hPowLe; omega
  rcases exists_range_le_or_line_of_finrank_range_le_two hRank hM4 hker with
    ⟨W, hW, hRange⟩ | ⟨V, Λ, hV, hΛ, hVΛ⟩
  · -- All of `S * M = T` would lie in a space of dimension at most two.
    have hle : S * M ≤ W.map T.subtype := Submodule.mul_le.mpr fun X hX Y hY ↦
      ⟨L ⟨X, hX⟩ ⟨Y, hY⟩, hRange _ ⟨⟨X, hX⟩, rfl⟩ ⟨⟨Y, hY⟩, rfl⟩, rfl⟩
    have hT : (⊤ : Submodule ℂ T) ≤ W := fun t _ ↦ by
      obtain ⟨w, hw, hwt⟩ := hle (hSM.symm ▸ t.property : t.val ∈ S * M)
      rwa [show w = t from Subtype.ext hwt] at hw
    have := finrank_mono hT; rw [finrank_top] at this; omega
  -- Otherwise `S` maps a hyperplane `V` of `M` into a line `ℂ ∙ C` of `T`.
  obtain ⟨C, hCΛ, hCne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Λ)
    fun hb ↦ by rw [hb, finrank_bot] at hΛ; omega
  have hΛeq : Λ = ℂ ∙ C := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hCΛ))
    (by rw [finrank_span_singleton hCne, hΛ])).symm
  have hCne' : C.val ≠ 0 := fun h ↦ hCne (Subtype.ext h)
  have hSV (X : S) (Y : V) : ∃ c : ℂ, X.val * Y.val.val = c • C.val := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hΛeq ▸ hVΛ _ ⟨X, rfl⟩ Y.val Y.property)
    exact ⟨c, by rw [← hL, ← hc]; rfl⟩
  obtain ⟨Xstar, hXstarS, hCXstar⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hCne'
  rw [pow_one] at hXstarS
  -- Right multiplication by `Xstar` is injective on `V`, so `V` fills `T` after it.
  let R : V →ₗ[ℂ] T :=
    ⟨⟨fun Y ↦ ⟨Y.val.val * Xstar, hMS ▸ mul_mem_mul Y.val.property hXstarS⟩,
      fun _ _ ↦ Subtype.ext (Matrix.add_mul _ _ _)⟩,
      fun _ _ ↦ Subtype.ext (Matrix.smul_mul _ _ _)⟩
  have hRinj : Function.Injective R := (injective_iff_map_eq_zero R).mpr fun Y hY ↦ by
    by_contra hne
    have hne' : Y.val.val ≠ 0 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    obtain ⟨X, hXS, hXY⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hne'
    rw [pow_one] at hXS
    obtain ⟨c, hc⟩ := hSV ⟨X, hXS⟩ Y
    have hc0 : c ≠ 0 := by rintro rfl; exact hXY (by simpa using hc)
    have h0 : X * (Y.val.val * Xstar) = 0 := by
      rw [show Y.val.val * Xstar = 0 from congrArg Subtype.val hY, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, show X * Y.val.val = c • C.val from hc, Matrix.smul_mul] at h0
    exact hCXstar ((smul_eq_zero.mp h0).resolve_left hc0)
  have hRtop : range R = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    have := LinearMap.finrank_range_of_inj hRinj
    have := Submodule.finrank_le (range R)
    omega
  -- Hence `S ^ (q + 2) = S * T` lies in the line through `C * Xstar`.
  have hPow2Le : S ^ (q + 2) ≤ ℂ ∙ (C.val * Xstar) := by
    rw [show q + 2 = (q + 1) + 1 by omega, pow_succ']
    refine Submodule.mul_le.mpr fun Z hZ t ht ↦ ?_
    obtain ⟨Y, hY⟩ := (eq_top_iff.mp hRtop) (Submodule.mem_top : (⟨t, ht⟩ : T) ∈ ⊤)
    obtain ⟨c, hc⟩ := hSV ⟨Z, hZ⟩ Y
    rw [← show Y.val.val * Xstar = t from congrArg Subtype.val hY, ← Matrix.mul_assoc,
      show Z * Y.val.val = c • C.val from hc, Matrix.smul_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hle1 := (finrank_mono hPow2Le).trans (finrank_span_le_card {C.val * Xstar})
  have hge3 := hPow3 (q + 2) (Nat.succ_pos _)
  simp at hle1; omega

/-- **Arbitrary-dimension word expansion for irreducible subspaces of dimension at most `4`.**
Every irreducible complex subspace `S ≤ M_d(ℂ)` (`d ∈ ℕ`) with `dim S ≤ 4` satisfies
`HasWordExpansion S`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem hasWordExpansion_of_irreducible_finrank_le_four {d : ℕ}
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hDim : finrank ℂ S ≤ 4) : HasWordExpansion S := by
  by_cases hd : d ≤ 1
  · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · intro p _ K _; simp [Module.finrank_zero_of_subsingleton]
    · by_cases hBot : S = ⊥
      · intro p _ K hKS
        have hK : K = ⊥ := le_bot_iff.mp (hBot ▸ hKS)
        rw [hK, finrank_bot]; exact Nat.zero_le _
      · obtain ⟨G, hG, hGne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
        have hG00 : G 0 0 ≠ 0 := fun h0 => hGne (Matrix.ext fun i j => by
          fin_cases i; fin_cases j; exact h0)
        exact hasWordExpansion_of_unit_mem hG
          ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr (by simpa using hG00)))
  · intro p hp K hKS
    have hKleS : finrank ℂ K ≤ finrank ℂ S := finrank_mono hKS
    rcases (by omega : finrank ℂ K = 0 ∨ finrank ℂ K = 1 ∨ finrank ℂ K = 2 ∨
        finrank ℂ K = 3 ∨ finrank ℂ K = 4) with h0 | h1 | h2 | h3 | h4
    · rw [h0]; exact Nat.zero_le _
    · rw [h1]
      obtain ⟨A, hAK, hAne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K)
        fun hbot => by rw [hbot, finrank_bot] at h1; omega
      obtain ⟨X, hXS, hXA⟩ := pow_mul_ne_zero_of_irreducible (by omega) hIrr (p - 1) hAne
      have hMem : X * A ∈ wordExpand S K p := by
        refine le_iSup (fun a : Fin p => S ^ (a : ℕ) * K * S ^ (p - 1 - (a : ℕ)))
          ⟨p - 1, by omega⟩ ?_
        have hsub : p - 1 - (⟨p - 1, by omega⟩ : Fin p).val = 0 := by simp
        rw [hsub, pow_zero, Submodule.mul_one]; exact mul_mem_mul hXS hAK
      rw [← finrank_span_singleton (K := ℂ) hXA]
      exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hMem))
    · rw [h2]; exact two_le_finrank_wordExpand_of_irreducible (by omega) hIrr h2.ge hp
    · rw [h3]; exact three_le_finrank_wordExpand_of_irreducible (by omega) hIrr h3.ge hp
    · have hS4 : finrank ℂ S = 4 := by omega
      have hKeq : K = S := Submodule.eq_of_le_of_finrank_eq hKS (by omega)
      rw [hKeq, wordExpand_self_eq_pow S hp, hS4]
      exact four_le_finrank_pow_of_irreducible S hIrr hS4.ge hp

/-! ## Section 4: Arbitrary-dimension skew-symmetric word expansion (`d ≥ 3`) -/

/-- **Arbitrary-dimension word expansion for left-right skew-symmetric subspaces (`d ≥ 3`).**
For any invertible `P, Q ∈ M_d(ℂ)` (`d ≥ 3`), the subspace `S = P⁻¹ * Skew_d(ℂ) * Q⁻¹` satisfies
`HasWordExpansion S`: a subspace `U` with `S U ≠ ℂ^d` has dimension at most one.
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem hasWordExpansion_of_equiv_skew {d : ℕ} (hd : 3 ≤ d)
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hSkew : ∀ K : Matrix (Fin d) (Fin d) ℂ, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K) :
    HasWordExpansion S := by
  obtain ⟨⟨P, P', hPP', hP'P⟩, rfl⟩ := hP
  obtain ⟨⟨Q, Q', hQQ', hQ'Q⟩, rfl⟩ := hQ
  change ∀ K, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K at hSkew
  -- The matrices `P⁻¹ (E_ab - E_ba) Q⁻¹` belong to `S`.
  have hmem (a b : Fin d) :
      P' * (single a b 1 - single b a 1) * Q' ∈ S := by
    obtain ⟨M, hM, hK⟩ := (hSkew (single a b 1 - single b a 1)).mp (by
      rw [transpose_sub, transpose_single, transpose_single, neg_sub])
    rwa [← hK, show P' * (P * M * Q) * Q' = (P' * P) * M * (Q * Q') by
      simp only [Matrix.mul_assoc], hP'P, hQQ', Matrix.one_mul, Matrix.mul_one]
  have hact (a b : Fin d) (w : Fin d → ℂ) :
      (single a b (1 : ℂ) - single b a 1) *ᵥ w = Pi.single a (w b) - Pi.single b (w a) := by
    rw [sub_mulVec]
    ext i
    simp [single_mulVec, Function.update_apply, Pi.single_apply]
  refine hasWordExpansion_of_nondecreasing S fun U ↦ ?_
  by_contra! hlt
  set W := Submodule.map₂ (mulVecBilin ℂ ℂ) S U
  have hUd : finrank ℂ U ≤ d := by simpa using U.finrank_le
  obtain ⟨y, hy0, hy⟩ := exists_dotProduct_eq_zero_of_finrank_lt W (hlt.trans_le hUd)
  let z : Fin d → ℂ := y ᵥ* P'
  have hz0 : z ≠ 0 := fun h ↦ hy0 (by
    simpa [z, vecMul_vecMul, hP'P] using congrArg (· ᵥ* P) h)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hz0
  -- Every vector of `Q⁻¹ U` is proportional to `z`.
  have hprop (u : Fin d → ℂ) (hu : u ∈ U) (b : Fin d) :
      z a * (Q' *ᵥ u) b = z b * (Q' *ᵥ u) a := by
    have h := hy _ (Submodule.apply_mem_map₂ (mulVecBilin ℂ ℂ) (hmem a b) hu)
    rw [mulVecBilin_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hact,
      dotProduct_sub, dotProduct_single, dotProduct_single] at h
    exact sub_eq_zero.mp h
  have hUle : U ≤ ℂ ∙ (Q *ᵥ z) := fun u hu ↦ by
    refine Submodule.mem_span_singleton.mpr ⟨(Q' *ᵥ u) a / z a, ?_⟩
    have h : ((Q' *ᵥ u) a / z a) • z = Q' *ᵥ u := by
      ext b
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff ha]
      linear_combination -hprop u hu b
    rw [← mulVec_smul, h, mulVec_mulVec, hQQ', one_mulVec]
  have hU1 : finrank ℂ U ≤ 1 := (finrank_mono hUle).trans ((finrank_span_le_card _).trans (by simp))
  have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) fun h ↦ by
    rw [h, finrank_bot] at hlt; omega
  -- A nonzero vector is not annihilated by all skew-symmetric matrices.
  refine hu0 ?_
  have hu' : Q' *ᵥ u = 0 := by
    ext b
    obtain ⟨c, hc⟩ : ∃ c : Fin d, c ≠ b :=
      Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) b
    have h : _ ∈ W := Submodule.apply_mem_map₂ (mulVecBilin ℂ ℂ) (hmem c b) hu
    rw [hWbot, Submodule.mem_bot, mulVecBilin_apply, ← mulVec_mulVec, ← mulVec_mulVec, hact] at h
    have h' := congrArg (P *ᵥ ·) h
    simp only [mulVec_mulVec, hPP', one_mulVec, mulVec_zero] at h'
    simpa [hc, hc.symm] using congrFun h' c
  simpa [mulVec_mulVec, hQQ'] using congrArg (Q *ᵥ ·) hu'

end Matrix
