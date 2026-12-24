/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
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
5. `Matrix.mul_self_eq_top_of_equiv_skew`, `Matrix.finrank_le_mul_of_le_equiv_skew_of_rank_pred`,
   and `Matrix.hasWordExpansion_of_equiv_skew` (`d ≥ 3`): square surjectivity, rank-`(d - 1)`
   left-multiplication injectivity, and full `HasWordExpansion` for `P⁻¹ * Skew_d(ℂ) * Q⁻¹`.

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
for every `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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
`dim M ≥ 2`, `dim (S * M + M * S) ≥ 2`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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
for every `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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
`dim M ≥ 3`, `dim (S * M + M * S) ≥ 3`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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
for every `p > 0`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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

/-- Coordinate matrix of left multiplication `Y ↦ X * Y` from `M` to `T = S * M`, in the bases
`bM` of `M` and `bT` of `T`. -/
private noncomputable def leftMulCoordMatrix {d n r : ℕ}
    {S M T : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hSM : S * M = T) (bM : Module.Basis (Fin n) ℂ M) (bT : Module.Basis (Fin r) ℂ T) :
    S →ₗ[ℂ] Matrix (Fin r) (Fin n) ℂ :=
  ⟨⟨fun X => Matrix.of fun i j =>
      bT.equivFun ⟨X.val * (bM j).val, hSM ▸ mul_mem_mul X.property (bM j).property⟩ i,
    fun X Y => Matrix.ext fun i j => by
      change bT.equivFun _ i = bT.equivFun _ i + bT.equivFun _ i
      rw [show (⟨(X + Y).val * (bM j).val,
            hSM ▸ mul_mem_mul (X + Y).property (bM j).property⟩ : T) =
          ⟨X.val * (bM j).val, hSM ▸ mul_mem_mul X.property (bM j).property⟩ +
          ⟨Y.val * (bM j).val, hSM ▸ mul_mem_mul Y.property (bM j).property⟩ from
        Subtype.ext (Matrix.add_mul X.val Y.val (bM j).val), LinearEquiv.map_add]; rfl⟩,
    fun c X => Matrix.ext fun i j => by
      change bT.equivFun _ i = c * bT.equivFun _ i
      rw [show (⟨(c • X).val * (bM j).val,
            hSM ▸ mul_mem_mul (c • X).property (bM j).property⟩ : T) =
          c • ⟨X.val * (bM j).val, hSM ▸ mul_mem_mul X.property (bM j).property⟩ from
        Subtype.ext (Matrix.smul_mul c X.val (bM j).val), LinearEquiv.map_smul]; rfl⟩

private theorem leftMulCoordMatrix_mulVec {d n r : ℕ}
    {S M T : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hSM : S * M = T)
    (bM : Module.Basis (Fin n) ℂ M) (bT : Module.Basis (Fin r) ℂ T) (X : S) (v : Fin n → ℂ) :
    leftMulCoordMatrix hSM bM bT X *ᵥ v = bT.equivFun ⟨X.val * (bM.equivFun.symm v).val,
      hSM ▸ mul_mem_mul X.property (bM.equivFun.symm v).property⟩ := by
  have hEq : (⟨X.val * (bM.equivFun.symm v).val,
        hSM ▸ mul_mem_mul X.property (bM.equivFun.symm v).property⟩ : T) =
      ∑ j : Fin n, v j •
        (⟨X.val * (bM j).val, hSM ▸ mul_mem_mul X.property (bM j).property⟩ : T) := by
    apply Subtype.ext; change X.val * (bM.equivFun.symm v).val = _
    rw [show (bM.equivFun.symm v).val = ∑ j : Fin n, v j • (bM j).val from by
      rw [bM.equivFun_symm_apply v, Submodule.coe_sum]; rfl, Matrix.mul_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hsum := map_sum bT.equivFun.toLinearMap (fun j ↦ v j •
    (⟨X.val * (bM j).val, hSM ▸ mul_mem_mul X.property (bM j).property⟩ : T)) Finset.univ
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.map_smul] at hsum
  rw [hEq, hsum]; ext i
  simp [Matrix.mulVec, dotProduct, leftMulCoordMatrix, Finset.sum_apply, mul_comm]

/-- **Arbitrary-dimension power lower bound at dimension four.** Every irreducible complex matrix
subspace `S ≤ M_d(ℂ)` (`d ∈ ℕ`) with `dim S ≥ 4` satisfies `dim (S ^ p) ≥ 4` for every `p > 0`.
Proved by applying rectangular rank-`≤ 2` `(n - 1, 1)`-compression at `m = 3`, `n ≥ 4` to the
left-multiplication action of `S` from `S ^ q` to `S ^ (q + 1)` at the minimal counterexample.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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
  set n : ℕ := finrank ℂ M
  let bM := Module.finBasisOfFinrankEq ℂ M rfl; let bT := Module.finBasisOfFinrankEq ℂ T hT3
  let Φ : S →ₗ[ℂ] Matrix (Fin 3) (Fin n) ℂ := leftMulCoordMatrix hSM bM bT
  have hΦmulVec := leftMulCoordMatrix_mulVec hSM bM bT
  have hNoR : ∀ v : Fin n → ℂ, (∀ A ∈ range Φ, A *ᵥ v = 0) → v = 0 := fun v hv => by
    have hY0 : (bM.equivFun.symm v).val = 0 := by_contra fun hne => by
      obtain ⟨X, hXS, hXY⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hne; rw [pow_one] at hXS
      have h0 := hv (Φ ⟨X, hXS⟩) ⟨⟨X, hXS⟩, rfl⟩; rw [hΦmulVec] at h0
      exact hXY (congrArg Subtype.val (bT.equivFun.injective (h0.trans bT.equivFun.map_zero.symm)))
    rw [← bM.equivFun.apply_symm_apply v, show bM.equivFun.symm v = 0 from Subtype.ext hY0,
      LinearEquiv.map_zero]
  have hNoL : ∀ y : Fin 3 → ℂ, (∀ A ∈ range Φ, Aᵀ *ᵥ y = 0) → y = 0 := fun y hy => by
    let φ : T →ₗ[ℂ] ℂ :=
      ⟨⟨fun t => y ⬝ᵥ bT.equivFun t, fun _ _ => by rw [LinearEquiv.map_add, dotProduct_add]⟩,
        fun c t => by
          change y ⬝ᵥ bT.equivFun (c • t) = c • (y ⬝ᵥ bT.equivFun t)
          rw [LinearEquiv.map_smul, dotProduct_smul]⟩
    have hLe : S * M ≤ (ker φ).map T.subtype := Submodule.mul_le.mpr fun X hX Y hY =>
      ⟨⟨X * Y, hSM ▸ mul_mem_mul hX hY⟩, mem_ker.mpr <| by
        have hdot : y ⬝ᵥ (Φ ⟨X, hX⟩ *ᵥ bM.equivFun ⟨Y, hY⟩) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy _ ⟨⟨X, hX⟩, rfl⟩,
            zero_dotProduct]
        rwa [hΦmulVec, bM.equivFun.symm_apply_apply] at hdot, rfl⟩
    ext i
    have hti : (bT i).val ∈ S * M := hSM.symm ▸ (bT i).property
    obtain ⟨t', ht'ker, ht'eq⟩ := hLe hti
    have hi : y ⬝ᵥ bT.equivFun (bT i) = 0 :=
      (show t' = bT i from Subtype.ext ht'eq) ▸ mem_ker.mp ht'ker
    simpa [bT.equivFun_self, dotProduct] using hi
  have hRank : ∀ A ∈ range Φ, finrank ℂ (range A.mulVecLin) ≤ 2 := by
    rintro _ ⟨X, rfl⟩; by_contra hgt; push Not at hgt
    have hle3 : finrank ℂ (range (Φ X).mulVecLin) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (range (Φ X).mulVecLin)
    have hTop : range (Φ X).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have hSurj (t : T) : ∃ Y : M, X.val * Y.val = t.val := by
      obtain ⟨v, hv⟩ := (eq_top_iff.mp hTop : ⊤ ≤ range (Φ X).mulVecLin) (Submodule.mem_top :
        bT.equivFun t ∈ ⊤)
      refine ⟨bM.equivFun.symm v, ?_⟩
      change (Φ X) *ᵥ v = bT.equivFun t at hv; rw [hΦmulVec] at hv
      exact congrArg Subtype.val (bT.equivFun.injective hv)
    obtain ⟨v₀, hv₀ker, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ker (Φ X).mulVecLin)
      fun hbot => by
        have hr := LinearMap.finrank_range_add_finrank_ker (Φ X).mulVecLin
        rw [hbot, finrank_bot, Module.finrank_fin_fun] at hr; omega
    let Y₀ : M := bM.equivFun.symm v₀
    have hY₀ne : Y₀.val ≠ 0 := fun h0 => hv₀ne <| by
      rw [← bM.equivFun.apply_symm_apply v₀, show bM.equivFun.symm v₀ = 0 from Subtype.ext h0,
        LinearEquiv.map_zero]
    have hXY₀ : X.val * Y₀.val = 0 := by
      have h0 : Φ X *ᵥ v₀ = 0 := mem_ker.mp hv₀ker; rw [hΦmulVec] at h0
      exact congrArg Subtype.val (bT.equivFun.injective (h0.trans bT.equivFun.map_zero.symm))
    obtain ⟨W, hWS, hY₀Wne⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hY₀ne; rw [pow_one] at hWS
    have hPowLe : S ^ (q + 2) ≤ T.map (LinearMap.mulLeft ℂ X.val) := by
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ]
      refine Submodule.mul_le.mpr fun t ht Z hZ => ?_
      obtain ⟨Y, hXY⟩ := hSurj ⟨t, ht⟩
      exact ⟨Y.val * Z, hMS ▸ mul_mem_mul Y.property hZ, by
        change X.val * (Y.val * Z) = t * Z; rw [← Matrix.mul_assoc, hXY]⟩
    have hKer1 : 1 ≤ finrank ℂ (T ⊓ ker (LinearMap.mulLeft ℂ X.val) :
        Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
      rw [← finrank_span_singleton (K := ℂ) hY₀Wne]
      exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨hMS ▸ mul_mem_mul Y₀.property hWS, mem_ker.mpr (by
          change X.val * (Y₀.val * W) = 0; rw [← Matrix.mul_assoc, hXY₀, Matrix.zero_mul])⟩))
    have hrn := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ X.val) T
    have hge3 := hPow3 (q + 2) (Nat.succ_pos _); have hle2 := finrank_mono hPowLe; omega
  obtain ⟨V', W', hV', hW', hComp'⟩ :=
    rank_le_two_compressed_pred_one_rect (by norm_num) hM4 (range Φ) hNoR hNoL hRank
  obtain ⟨w₀, hw₀W, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W')
    fun hbot => by rw [hbot, finrank_bot] at hW'; omega
  have hW'eq : ℂ ∙ w₀ = W' := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀W))
    (by rw [finrank_span_singleton hw₀ne, hW'])
  let C : Matrix (Fin d) (Fin d) ℂ := (bT.equivFun.symm w₀).val
  have hCne : C ≠ 0 := fun h0 => hw₀ne <| by
    rw [← bT.equivFun.apply_symm_apply w₀, show bT.equivFun.symm w₀ = 0 from Subtype.ext h0,
      LinearEquiv.map_zero]
  let V : Submodule ℂ M := V'.map bM.equivFun.symm.toLinearMap
  have hVdim : finrank ℂ V = n - 1 :=
    (Submodule.equivMapOfInjective _ bM.equivFun.symm.injective V').symm.finrank_eq.trans hV'
  have hSV : ∀ X ∈ S, ∀ Y ∈ V, X * Y.val ∈ ℂ ∙ C := fun X hX Y hYV => by
    obtain ⟨v, hvV', rfl⟩ := mem_map.mp hYV
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hW'eq.symm ▸ hComp' _ ⟨⟨X, hX⟩, rfl⟩ v hvV')
    rw [hΦmulVec] at hc
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      change c • (bT.equivFun.symm w₀).val = _
      rw [← SetLike.val_smul, ← LinearEquiv.map_smul, hc, LinearEquiv.symm_apply_apply]
      rfl⟩
  obtain ⟨i₀, j₀, hCij⟩ : ∃ i₀ j₀ : Fin d, C i₀ j₀ ≠ 0 := by_contra fun h => hCne (Matrix.ext (by
    push Not at h; exact h))
  let η : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z i₀ j₀ / C i₀ j₀, fun _ _ => by simp [add_div]⟩, fun _ _ => by simp [mul_div_assoc]⟩
  have hηC : η C = 1 := by simp [η, div_self hCij]
  have hXYη (X : Matrix (Fin d) (Fin d) ℂ) (hX : X ∈ S) (Y : V) :
      X * Y.val.val = η (X * Y.val.val) • C := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSV X hX Y.val Y.property)
    rw [show η (X * Y.val.val) = c by rw [← hc, map_smul, hηC, smul_eq_mul, mul_one], hc]
  let k : ℕ := n - 1; let bV := Module.finBasisOfFinrankEq ℂ V hVdim
  let ev : S →ₗ[ℂ] (Fin k → ℂ) :=
    ⟨⟨fun X i => η (X.val * (bV i).val.val), fun _ _ => funext fun i => by simp [Matrix.add_mul]⟩,
      fun _ _ => funext fun i => by simp⟩
  have hevTop : range ev = ⊤ := by
    by_contra hne
    obtain ⟨ψ, hψne, hψker⟩ := (range ev).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let α : Fin k → ℂ := fun i => ψ (Pi.single i 1)
    have hψsum (w : Fin k → ℂ) : ψ w = ∑ i, α i * w i := by
      conv_lhs => rw [show w = ∑ i, w i • Pi.single i (1 : ℂ) from
        funext fun a => by simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by simp [α, mul_comm]
    let Ysum : V := ∑ i : Fin k, α i • bV i
    have hYsum0 : Ysum.val.val = 0 := by_contra fun hne' => by
      obtain ⟨X, hXS, hXY⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hne'; rw [pow_one] at hXS
      have h0 : ψ (ev ⟨X, hXS⟩) = 0 := mem_ker.mp (hψker ⟨⟨X, hXS⟩, rfl⟩); rw [hψsum] at h0
      have hη0 : η (X * Ysum.val.val) = 0 := by
        rw [show Ysum.val.val = ∑ i : Fin k, α i • (bV i).val.val by simp [Ysum], Matrix.mul_sum,
          map_sum]
        simpa [ev, Matrix.mul_smul, map_smul, smul_eq_mul] using h0
      exact hXY (by rw [hXYη X hXS Ysum, hη0, zero_smul])
    have hα0 :=
      Fintype.linearIndependent_iff.mp bV.linearIndependent α (Subtype.ext (Subtype.ext hYsum0))
    exact hψne <| LinearMap.ext fun w => by rw [hψsum]; simp [hα0]
  choose Xdual hXdual using fun a : Fin k =>
    (eq_top_iff.mp hevTop : ⊤ ≤ range ev) (Submodule.mem_top : (Pi.single a 1 : Fin k → ℂ) ∈ ⊤)
  obtain ⟨Xstar, hXstarS, hCXstar⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hCne
  rw [pow_one] at hXstarS
  let Rstar : V →ₗ[ℂ] T :=
    ⟨⟨fun Y => ⟨Y.val.val * Xstar, hMS ▸ mul_mem_mul Y.val.property hXstarS⟩,
      fun _ _ => Subtype.ext (Matrix.add_mul _ _ _)⟩,
      fun _ _ => Subtype.ext (Matrix.smul_mul _ _ _)⟩
  have hRstarInj : Function.Injective Rstar := (LinearMap.ker_eq_bot).mp <|
    (Submodule.eq_bot_iff _).mpr fun Y hYker => by
      have hYX : Y.val.val * Xstar = 0 := congrArg Subtype.val (mem_ker.mp hYker)
      have hYrepr : Y = ∑ i : Fin k, bV.repr Y i • bV i := (bV.sum_repr Y).symm
      have hcoeff (a : Fin k) : bV.repr Y a = 0 := by
        have h0 : (Xdual a).val * (Y.val.val * Xstar) = 0 := by rw [hYX, Matrix.mul_zero]
        have h1 : (Xdual a).val * Y.val.val = bV.repr Y a • C := by
          have hYval : Y.val.val = ∑ i : Fin k, bV.repr Y i • (bV i).val.val := by
            conv_lhs => rw [hYrepr]
            rw [Submodule.coe_sum, Submodule.coe_sum]; rfl
          rw [hYval, Matrix.mul_sum]
          calc ∑ i : Fin k, (Xdual a).val * (bV.repr Y i • (bV i).val.val)
              = ∑ i : Fin k, (bV.repr Y i * ev (Xdual a) i) • C :=
                  Finset.sum_congr rfl fun i _ => by
                    rw [Matrix.mul_smul, hXYη _ (Xdual a).property (bV i), smul_smul]; rfl
            _ = bV.repr Y a • C := by simp [hXdual a, Pi.single_apply]
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul] at h0
        exact (smul_eq_zero.mp h0).resolve_right hCXstar
      rw [hYrepr]; simp [hcoeff]
  have hRstarTop : range Rstar = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    have hle := Submodule.finrank_le (range Rstar)
    have hge := LinearMap.finrank_range_of_inj hRstarInj; rw [hVdim] at hge; omega
  have hPow2Le : S ^ (q + 2) ≤ ℂ ∙ (C * Xstar) := by
    rw [show q + 2 = (q + 1) + 1 by omega, pow_succ']
    refine Submodule.mul_le.mpr fun Z hZ t ht => ?_
    obtain ⟨Y, hYeq⟩ := (eq_top_iff.mp hRstarTop : ⊤ ≤ range Rstar)
      (Submodule.mem_top : (⟨t, ht⟩ : T) ∈ ⊤)
    have htEq : Y.val.val * Xstar = t := congrArg Subtype.val hYeq
    rw [← htEq, ← Matrix.mul_assoc, hXYη Z hZ Y, Matrix.smul_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hle1 : finrank ℂ (S ^ (q + 2) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) ≤ 1 :=
    (finrank_mono hPow2Le).trans (by rw [finrank_span_singleton hCXstar])
  have hge3 := hPow3 (q + 2) (Nat.succ_pos _); omega

/-- **Arbitrary-dimension word expansion for irreducible subspaces of dimension at most `4`.**
Every irreducible complex subspace `S ≤ M_d(ℂ)` (`d ∈ ℕ`) with `dim S ≤ 4` satisfies
`HasWordExpansion S`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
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

/-- **Arbitrary-dimension skew-symmetric square surjectivity (`d ≥ 3`).**
If `S ≤ M_d(ℂ)` (`d ≥ 3`) is left-right equivalent to `Skew_d(ℂ)`, then `S * S = ⊤`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem mul_self_eq_top_of_equiv_skew {d : ℕ} (hd : 3 ≤ d)
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hSkew : ∀ K : Matrix (Fin d) (Fin d) ℂ, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K) :
    (S * S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = ⊤ := by
  obtain ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩ := hP; obtain ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩ := hQ
  change ∀ K, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K at hSkew; by_contra hne
  obtain ⟨φ, hφne, hKer⟩ := (S * S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  let C₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => φ (Matrix.single j i 1)
  have hφeq (X : Matrix (Fin d) (Fin d) ℂ) : φ X = (C₀ * X).trace := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    have hsmul (i j : Fin d) : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
      ext a b; simp [Matrix.single_apply]
    simp only [hsmul, map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      C₀, Matrix.of_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hSkewSingle (a b : Fin d) : (Matrix.single a b (1 : ℂ) - Matrix.single b a 1)ᵀ =
      -(Matrix.single a b 1 - Matrix.single b a 1) := by
    ext x y; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.single_apply, and_comm]; ring
  let R := Qinv * Pinv; let Ri := P * Q; let C := Qinv * C₀ * Pinv
  have hRRi : R * Ri = 1 := by
    rw [show R * Ri = Qinv * (Pinv * P) * Q by simp [R, Ri, Matrix.mul_assoc], hPiP,
      Matrix.mul_one, hQiQ]
  have hRiR : Ri * R = 1 := by
    rw [show Ri * R = P * (Q * Qinv) * Pinv by simp [R, Ri, Matrix.mul_assoc], hQQi,
      Matrix.mul_one, hPPi]
  have hMemS {K : Matrix (Fin d) (Fin d) ℂ} (hK : Kᵀ = -K) : Pinv * K * Qinv ∈ S := by
    obtain ⟨M, hMS, hEq⟩ := (hSkew K).mp hK
    rwa [show Pinv * K * Qinv = M by rw [← hEq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP,
      Matrix.one_mul, Matrix.mul_assoc, hQQi, Matrix.mul_one]]
  let D := C * Riᵀ
  have hAnti (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᵀ = -B) : B * D + Dᵀ * B = 0 := by
    have hs : (R * B * C)ᵀ = R * B * C := by
      ext i j; let A : Matrix (Fin d) (Fin d) ℂ := Matrix.single j i 1 - Matrix.single i j 1
      have h0 : (C₀ * ((Pinv * A * Qinv) * (Pinv * B * Qinv))).trace = 0 := by
        rw [← hφeq]; exact mem_ker.mp (hKer (mul_mem_mul (hMemS (hSkewSingle j i)) (hMemS hB)))
      rw [show (C₀ * ((Pinv * A * Qinv) * (Pinv * B * Qinv))).trace = ((R * B * C) * A).trace by
            rw [show C₀ * ((Pinv * A * Qinv) * (Pinv * B * Qinv)) =
                (C₀ * Pinv * A) * (Qinv * Pinv * B * Qinv) by simp [Matrix.mul_assoc],
              Matrix.trace_mul_comm]; simp [R, C, Matrix.mul_assoc],
        show ((R * B * C) * A).trace = (R * B * C) i j - (R * B * C) j i by
          rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_single, Matrix.trace_mul_single]
          simp] at h0
      simpa [Matrix.transpose_apply] using (sub_eq_zero.mp h0).symm
    simp only [Matrix.transpose_mul, hB, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc] at hs
    have h1 := congrArg (fun M => Ri * M * Riᵀ) hs
    have hRT : Rᵀ * Riᵀ = 1 := by rw [← Matrix.transpose_mul, hRiR, Matrix.transpose_one]
    rw [show Ri * -(Cᵀ * B * Rᵀ) * Riᵀ = -(Dᵀ * B) by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hRT, Matrix.mul_one, D,
            Matrix.transpose_mul, Matrix.transpose_transpose],
        show Ri * (R * B * C) * Riᵀ = B * D by
          rw [show Ri * (R * B * C) * Riᵀ = (Ri * R) * B * (C * Riᵀ) by simp [Matrix.mul_assoc],
            hRiR, Matrix.one_mul]] at h1
    exact add_eq_zero_iff_eq_neg.mpr h1.symm
  have hE (a b r s : Fin d) :
      ((if r = a then D b s else 0) - (if r = b then D a s else 0)) +
      ((if s = b then D a r else 0) - (if s = a then D b r else 0)) = 0 := by
    have hmul1 (u v : Fin d) : (Matrix.single u v (1 : ℂ) * D) r s =
        if r = u then D v s else 0 := by
      rw [Matrix.mul_apply]; simp only [Matrix.single_apply]
      by_cases hru : r = u <;> simp [hru, Ne.symm]
    have hmul2 (u v : Fin d) : (Dᵀ * Matrix.single u v (1 : ℂ)) r s =
        if s = v then D u r else 0 := by
      rw [Matrix.mul_apply]; simp only [Matrix.single_apply, Matrix.transpose_apply]
      by_cases hsv : s = v <;> simp [hsv, Ne.symm]
    simpa [Matrix.sub_mul, Matrix.mul_sub, hmul1, hmul2] using
      congrFun (congrFun (hAnti _ (hSkewSingle a b)) r) s
  have hD0 : D = 0 := Matrix.ext fun i j => by
    have hex3 (a b : Fin d) (hab : a ≠ b) : ∃ k : Fin d, k ≠ a ∧ k ≠ b := by
      have hc : 0 < ((Finset.univ.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hc
      exact ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase i).card by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega)
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      obtain ⟨k, hki, hkj⟩ := hex3 i j hji.symm
      have e1 := hE i j i j; have e2 := hE i k i k; have e3 := hE j k j k
      simp only [↓reduceIte, hji.symm, hji, hki.symm, hki, hkj.symm, hkj, sub_zero] at e1 e2 e3
      exact (mul_eq_zero.mp (show (2 : ℂ) * D i i = 0 by
        linear_combination e1 + e2 - e3)).resolve_left two_ne_zero
    · obtain ⟨k, hki, hkj⟩ := hex3 i j hij; have hji : j ≠ i := Ne.symm hij
      have ek := hE k i k j
      simp only [↓reduceIte, hki, hji, hkj.symm, sub_zero, add_zero] at ek; exact ek
  have hC0 : C = 0 := by
    simpa [D, Matrix.mul_assoc, ← Matrix.transpose_mul, hRRi] using congrArg (· * Rᵀ) hD0
  have hC₀0 : C₀ = 0 := by
    simpa only [C, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qinv, hQQi, Matrix.one_mul, hPiP,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] using congrArg (fun M => Q * M * P) hC0
  exact hφne <| LinearMap.ext fun X => by rw [hφeq X, hC₀0, Matrix.zero_mul, Matrix.trace_zero]; rfl

/-- **Rank-`(d - 1)` left-multiplication expansion for skew-equivalent subspaces.**
If `S ≤ P⁻¹ * Skew_d(ℂ) * Q⁻¹` contains a matrix `A` of rank `d - 1`, then `dim K ≤ dim (S * K)`
for every `K ≤ S` (via left-multiplication injectivity of `A` on `K`). Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_mul_of_le_equiv_skew_of_rank_pred {d : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hSkew : ∀ M ∈ S, (P * M * Q)ᵀ = -(P * M * Q))
    {A : Matrix (Fin d) (Fin d) ℂ} (hAS : A ∈ S)
    (hRank : finrank ℂ (range A.mulVecLin) = d - 1)
    {K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤ finrank ℂ (S * K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [Module.finrank_zero_of_subsingleton]
  have hXrank : finrank ℂ (range (P * A * Q).mulVecLin) = d - 1 := by
    rw [Matrix.finrank_range_mulVecLin]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det Q (P * A) ((Matrix.isUnit_iff_isUnit_det Q).mp hQ),
      Matrix.rank_mul_eq_right_of_isUnit_det P A ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      ← Matrix.finrank_range_mulVecLin]
    exact hRank
  obtain ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩ := hP; obtain ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩ := hQ
  let X := P * A * Q
  have hKerDim : finrank ℂ (ker X.mulVecLin) = 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    rw [hXrank, Module.finrank_fin_fun] at hr; omega
  obtain ⟨v, hvKer, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ker X.mulVecLin)
    fun hbot => by rw [hbot, finrank_bot] at hKerDim; omega
  have hKerEq : ℂ ∙ v = ker X.mulVecLin := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvKer))
    (by rw [finrank_span_singleton hvNe, hKerDim])
  let f : K →ₗ[ℂ] (S * K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :=
    ⟨⟨fun Y => ⟨A * Y.val, mul_mem_mul hAS Y.property⟩,
        fun _ _ => Subtype.ext (Matrix.mul_add _ _ _)⟩,
      fun _ _ => Subtype.ext (Matrix.mul_smul _ _ _)⟩
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun Y₁ Y₂ hEq => ?_
  have hAY : A * (Y₁.val - Y₂.val) = 0 := by
    rw [Matrix.mul_sub, sub_eq_zero]; exact congrArg (·.val) hEq
  let B := P * (Y₁.val - Y₂.val) * Q
  have hBsk : Bᵀ = -B := hSkew (Y₁.val - Y₂.val) (S.sub_mem (hKS Y₁.property) (hKS Y₂.property))
  have hdiag (i : Fin d) : B i i = 0 := (mul_eq_zero.mp (show (2 : ℂ) * B i i = 0 by
    have h := congrFun (congrFun hBsk i) i; simp only [Matrix.transpose_apply, Matrix.neg_apply]
      at h; linear_combination h)).resolve_left two_ne_zero
  let R := Qinv * Pinv
  have hXRB : X * (R * B) = 0 := by
    rw [show X * (R * B) = P * (A * (Y₁.val - Y₂.val)) * Q by
      simp only [X, R, B, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qinv, hQQi, Matrix.one_mul,
        ← Matrix.mul_assoc Pinv P, hPiP], hAY, Matrix.mul_zero, Matrix.zero_mul]
  have hCol (c : Fin d) : ∃ lam : ℂ, (R * B) *ᵥ Pi.single c 1 = lam • v := by
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp <| hKerEq.symm ▸ (mem_ker.mpr <| by
      change X *ᵥ ((R * B) *ᵥ Pi.single c 1) = 0
      rw [Matrix.mulVec_mulVec, hXRB, Matrix.zero_mulVec])
    exact ⟨lam, hlam.symm⟩
  choose lam hlam using hCol
  have hBrc (r c : Fin d) : B r c = lam c * ((P * Q) *ᵥ v) r := by
    have hPQ : (P * Q) * (R * B) = B := by
      simp only [R, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qinv, hQQi, Matrix.one_mul,
        ← Matrix.mul_assoc P Pinv, hPPi]
    have h1 := congrFun (congrArg ((P * Q) *ᵥ ·) (hlam c)) r
    rw [Matrix.mulVec_mulVec, hPQ, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul] at h1; exact h1
  have hoff (i j : Fin d) : B j i = -B i j := congrFun (congrFun hBsk i) j
  have hB0 : B = 0 := Matrix.ext fun i j => mul_self_eq_zero.mp <| by
    rw [show B i j * B i j = -(B i j * B j i) by rw [hoff i j]; ring,
      show -(B i j * B j i) = -(B i i * B j j) by simp only [hBrc]; ring,
      hdiag i, zero_mul, neg_zero]
  have hsub0 : Y₁.val - Y₂.val = 0 := by
    have h1 := congrArg (fun M => Pinv * M * Qinv) hB0
    simpa only [B, Matrix.mul_assoc, ← Matrix.mul_assoc Pinv P, hPiP, Matrix.one_mul, hQQi,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] using h1
  exact Subtype.ext (sub_eq_zero.mp hsub0)

private def skewPairMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if (i : ℕ) + 1 = (j : ℕ) ∧ Even (i : ℕ) then (1 : ℂ)
    else if (j : ℕ) + 1 = (i : ℕ) ∧ Even (j : ℕ) then -1 else 0

private theorem skewPairMat_transpose (d : ℕ) : (skewPairMat d)ᵀ = -skewPairMat d := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPairMat, Matrix.of_apply]
  by_cases h1 : (j : ℕ) + 1 = (i : ℕ) ∧ Even (j : ℕ)
  · simp [h1, show ¬ ((i : ℕ) + 1 = (j : ℕ) ∧ Even (i : ℕ)) from fun h => by omega]
  · by_cases h2 : (i : ℕ) + 1 = (j : ℕ) ∧ Even (i : ℕ) <;> simp [h1, h2]

private theorem skewPairMat_mulVec_eq_zero_coord {d : ℕ} {v : Fin d → ℂ}
    (hv : skewPairMat d *ᵥ v = 0) (i : Fin d) (hi : Even (i : ℕ) → (i : ℕ) + 1 < d) :
    v i = 0 := by
  by_cases he : Even (i : ℕ)
  · let j : Fin d := ⟨i.val + 1, hi he⟩; have hrow := congrFun hv j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single i (fun k _ hki => by
      have hk1 : ¬ ((j : ℕ) + 1 = (k : ℕ) ∧ Even (j : ℕ)) := fun ⟨_, hje⟩ => by
        obtain ⟨m, hm⟩ := he; obtain ⟨n, hn⟩ := hje; dsimp [j] at hn; omega
      have hk2 : ¬ ((k : ℕ) + 1 = (j : ℕ) ∧ Even (k : ℕ)) := fun ⟨hke, _⟩ =>
        hki (Fin.ext (by dsimp [j] at hke; omega))
      simp [skewPairMat, hk1, hk2]) (fun h => absurd (Finset.mem_univ i) h)] at hrow
    have hnot : ¬ ((j : ℕ) + 1 = (i : ℕ) ∧ Even (j : ℕ)) := fun ⟨h, _⟩ => by dsimp [j] at h; omega
    have hyes : (i : ℕ) + 1 = (j : ℕ) ∧ Even (i : ℕ) := ⟨rfl, he⟩
    simp only [skewPairMat, Matrix.of_apply, hnot, hyes.1, hyes.2, and_self, ↓reduceIte,
      neg_mul, one_mul, neg_eq_zero] at hrow; exact hrow
  · have hi0 : 0 < (i : ℕ) := by_contra fun h0 =>
      he (by rw [show (i : ℕ) = 0 by omega]; exact ⟨0, rfl⟩)
    let j : Fin d := ⟨i.val - 1, by omega⟩
    have hje : Even (j : ℕ) := by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he; exact ⟨m, by dsimp [j]; omega⟩
    have hrow := congrFun hv j; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single i (fun k _ hki => by
      have hk1 : ¬ ((j : ℕ) + 1 = (k : ℕ) ∧ Even (j : ℕ)) := fun ⟨hke, _⟩ =>
        hki (Fin.ext (by dsimp [j] at hke; omega))
      have hk2 : ¬ ((k : ℕ) + 1 = (j : ℕ) ∧ Even (k : ℕ)) := fun ⟨hke, hke'⟩ => by
        obtain ⟨m, hm⟩ := hje; obtain ⟨n, hn⟩ := hke'; omega
      simp [skewPairMat, hk1, hk2]) (fun h => absurd (Finset.mem_univ i) h)] at hrow
    have hyes : (j : ℕ) + 1 = (i : ℕ) ∧ Even (j : ℕ) := ⟨by dsimp [j]; omega, hje⟩
    simp only [skewPairMat, Matrix.of_apply, hyes.1, hyes.2, and_self, ↓reduceIte, one_mul] at hrow
    exact hrow

/-- **Arbitrary-dimension word expansion for left-right skew-symmetric subspaces (`d ≥ 3`).**
For any invertible `P, Q ∈ M_d(ℂ)` (`d ≥ 3`), the subspace `S = P⁻¹ * Skew_d(ℂ) * Q⁻¹` satisfies
`HasWordExpansion S`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_equiv_skew {d : ℕ} (hd : 3 ≤ d)
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hSkew : ∀ K : Matrix (Fin d) (Fin d) ℂ, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K) :
    HasWordExpansion S := by
  obtain ⟨A, hAS, hPAQ⟩ := (hSkew (skewPairMat d)).mp (skewPairMat_transpose d)
  by_cases hdE : Even d
  · have hJunit : IsUnit (skewPairMat d) := Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy =>
      sub_eq_zero.mp <| funext fun i => skewPairMat_mulVec_eq_zero_coord
        (by rw [Matrix.mulVec_sub, hxy, sub_self]) i fun he => by
          obtain ⟨m, hm⟩ := hdE; obtain ⟨k, hk⟩ := he; omega
    obtain ⟨⟨P', Pinv, hPPi, hPiP⟩, rfl⟩ := hP; obtain ⟨⟨Q', Qinv, hQQi, hQiQ⟩, rfl⟩ := hQ
    have hAunit : IsUnit A := by
      rw [show A = Pinv * skewPairMat d * Qinv by rw [← hPAQ, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hPiP, Matrix.one_mul, Matrix.mul_assoc, hQQi, Matrix.mul_one]]
      exact IsUnit.mul (IsUnit.mul ⟨⟨Pinv, P', hPiP, hPPi⟩, rfl⟩ hJunit)
        ⟨⟨Qinv, Q', hQiQ, hQQi⟩, rfl⟩
    exact hasWordExpansion_of_unit_mem hAS hAunit
  · have hOdd : Odd d := Nat.not_even_iff_odd.mp hdE
    let ilast : Fin d := ⟨d - 1, by omega⟩
    have hKerEq : ker (skewPairMat d).mulVecLin = ℂ ∙ (Pi.single ilast 1 : Fin d → ℂ) := by
      ext v; simp only [mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · intro hv; refine ⟨v ilast, funext fun i => ?_⟩
        by_cases hi : i = ilast
        · subst hi; simp
        · simp only [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]; symm
          exact skewPairMat_mulVec_eq_zero_coord hv i fun _ => by
            have : (i : ℕ) ≠ d - 1 := fun h => hi (Fin.ext h); omega
      · rintro ⟨c, rfl⟩; rw [Matrix.mulVec_smul]; simp only [smul_eq_zero]; right
        ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
        have h1 : ¬ ((i : ℕ) + 1 = (ilast : ℕ) ∧ Even (i : ℕ)) := fun ⟨heq, he⟩ => by
          obtain ⟨m, hm⟩ := hOdd; obtain ⟨k, hk⟩ := he; dsimp [ilast] at heq; omega
        have h2 : ¬ ((ilast : ℕ) + 1 = (i : ℕ) ∧ Even (ilast : ℕ)) := fun ⟨heq, _⟩ => by
          dsimp [ilast] at heq; omega
        simp [skewPairMat, h1, h2]
    have hArank : finrank ℂ (range A.mulVecLin) = d - 1 := by
      have hEq : (P * A * Q).rank = A.rank := by
        rw [Matrix.rank_mul_eq_left_of_isUnit_det Q (P * A)
            ((Matrix.isUnit_iff_isUnit_det Q).mp hQ),
          Matrix.rank_mul_eq_right_of_isUnit_det P A ((Matrix.isUnit_iff_isUnit_det P).mp hP)]
      rw [Matrix.finrank_range_mulVecLin, ← hEq, hPAQ]
      have hr := LinearMap.finrank_range_add_finrank_ker (skewPairMat d).mulVecLin
      rw [hKerEq, finrank_span_singleton fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa using congrFun h ilast), Module.finrank_fin_fun] at hr
      rw [← Matrix.finrank_range_mulVecLin]; omega
    refine hasWordExpansion_of_unit_mem_pow (q := 2) (by norm_num)
      (by rw [pow_two, mul_self_eq_top_of_equiv_skew hd hP hQ hSkew]; exact Submodule.mem_top)
      isUnit_one fun m hm hle K hKS => ?_
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · rw [wordExpand_one]
    · rw [wordExpand_two]
      exact (finrank_le_mul_of_le_equiv_skew_of_rank_pred hP hQ
        (fun M hM => (hSkew (P * M * Q)).mpr ⟨M, hM, rfl⟩) hAS hArank hKS).trans
        (finrank_mono le_sup_left)

end Matrix
