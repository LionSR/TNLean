/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.RingTheory.FiniteLength
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Compression of matrix spaces of bounded rank

Let `S` be a space of linear maps of rank at most `r` without a common kernel vector, on a space of
dimension at least `r + 2`. An element of rank `r` and a second element of `S` generate a pencil,
and the rank of the second one on the kernel of the first and its rank modulo the range of the first
add up to at most `r`. When all ranks on kernels are at most one, the kernels of all elements of
rank `r` are mapped into one line. This gives the compression of spaces of rank at most two here and
of rank at most three in `RectRankThreeCompression`. Source context: de las
Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818.

1. `Matrix.rank_le_one_dichotomy_linearMap` and `Matrix.rank_le_one_dichotomy_rect`: every complex
   subspace of rank-`≤ 1` linear maps (or `p × q` matrices) has either a common 1-dimensional range
   or a common codimension-1 right kernel.
2. `Matrix.exists_line_of_finrank_map_ker_le_one` and `Matrix.exists_line_of_le_finrank_range_sup`:
   a subspace of codimension `r - 1` is mapped into a line, by a bound on the ranks on kernels or by
   two elements whose ranges span a space of dimension at least `2 r - 1`.
3. `Matrix.exists_units_mul_eq_diag_rect` and `Matrix.exists_units_mul_eq_diag11_rect`: left-right
   diagonal normal form for rectangular complex matrices of given rank.
4. `Matrix.submatrix_three_det_eq_zero_of_rank_le_two_rect`: vanishing of all `3 × 3` minors on
   rank-`≤ 2` rectangular matrices.
5. `Matrix.rank_le_two_compressed_pred_one_rect` (`m ≥ 3`, `n ≥ 4`) and
   `Matrix.allSingular_rank_le_two_compressed_pred_one` (`d ≥ 4`): every kernel-free subspace of
   rank-`≤ 2` matrices is `(n - 1, 1)`-compressed.

**Scope restriction (rank-`≤ 2` rectangular compression):** Supplies the arbitrary-dimension
rank-`≤ 2` compression foundation for arXiv:1708.00029, Theorem 4.1; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace Matrix

/-! ## Section 1: General rank-`≤ 1` dichotomy for linear maps and rectangular matrices -/

/-- Every complex subspace of rank-`≤ 1` linear maps `U →ₗ[ℂ] W` between finite-dimensional complex
vector spaces has either a common 1-dimensional range `ℂ ∙ a` or a common codimension-1 kernel
`V ≤ U` (`finrank ℂ V = finrank ℂ U - 1`). Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem rank_le_one_dichotomy_linearMap {U W : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (S : Submodule ℂ (U →ₗ[ℂ] W))
    (hRank : ∀ f ∈ S, finrank ℂ (range f) ≤ 1) :
    (∃ a : W, a ≠ 0 ∧ ∀ f ∈ S, range f ≤ ℂ ∙ a) ∨
    (∃ V : Submodule ℂ U, finrank ℂ V = finrank ℂ U - 1 ∧
      ∀ f ∈ S, ∀ v ∈ V, f v = 0) := by
  by_cases hBot : S = ⊥
  · right
    by_cases hU0 : finrank ℂ U = 0
    · exact ⟨⊥, by simp [hU0], fun f hf _ _ => by
        rw [show f = 0 from (Submodule.mem_bot (R := ℂ)).mp (hBot ▸ hf)]; simp⟩
    · let b := Module.finBasisOfFinrankEq ℂ U rfl
      let i0 : Fin (finrank ℂ U) := ⟨0, Nat.pos_of_ne_zero hU0⟩
      let φ : U →ₗ[ℂ] ℂ := b.coord i0
      refine ⟨ker φ, ?_, fun f hf _ _ => by
        rw [show f = 0 from (Submodule.mem_bot (R := ℂ)).mp (hBot ▸ hf)]; simp⟩
      have hr := LinearMap.finrank_range_add_finrank_ker φ
      have htop : range φ = ⊤ := eq_top_iff.mpr fun c _ =>
        ⟨c • b i0, by simp [φ, map_smul, b.coord_apply, b.repr_self]⟩
      rw [htop, finrank_top, Module.finrank_self] at hr; omega
  have hSp {f : U →ₗ[ℂ] W} (hf : f ∈ S) {u : U} (hu : f u ≠ 0) : (ℂ ∙ f u) = range f :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨u, rfl⟩))
      (by rw [finrank_span_singleton hu]
          exact (le_antisymm (hRank f hf) (Nat.pos_of_ne_zero fun h0 =>
            hu ((Submodule.mem_bot (R := ℂ)).mp
              (Submodule.finrank_eq_zero.mp h0 ▸ ⟨u, rfl⟩)))).symm)
  obtain ⟨A, hAS, hAne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
  obtain ⟨w, haw⟩ : ∃ w : U, A w ≠ 0 := by_contra fun h =>
    hAne (LinearMap.ext (by push Not at h; exact h))
  set a : W := A w
  by_cases hImg : ∀ B ∈ S, range B ≤ ℂ ∙ a
  · exact Or.inl ⟨a, haw, hImg⟩
  · right; push Not at hImg; obtain ⟨B₀, hB₀S, hB₀Img⟩ := hImg
    have hKer (B : U →ₗ[ℂ] W) (hBS : B ∈ S) (hBI : ¬ range B ≤ ℂ ∙ a) : ker A ≤ ker B := by
      obtain ⟨v, hbv⟩ : ∃ v : U, B v ∉ ℂ ∙ a := by_contra fun h =>
        hBI fun _ ⟨v, hv⟩ => by push Not at h; exact hv ▸ h v
      have hBsp := hSp hBS fun h => hbv (h ▸ Submodule.zero_mem _)
      intro x hxA; rw [mem_ker] at hxA ⊢; by_contra hBx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hBsp]; exact ⟨x, rfl⟩)
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (by rw [hBsp]; exact ⟨w, rfl⟩)
      have hu1 : (A + B) x = c • B v := by simp [hxA, hc]
      have hABsp := hSp (S.add_mem hAS hBS) (u := x) (hu1 ▸ smul_ne_zero
        (fun h0 => hBx (by rw [← hc, h0, zero_smul])) fun h => hbv (h ▸ Submodule.zero_mem _))
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by
        rw [hABsp]; exact ⟨w, show (A + B) w = a + d • B v by simp [a, hd]⟩)
      rw [hu1, smul_smul] at ht
      have ha : a = (t * c - d) • B v := by rw [sub_smul]; exact eq_sub_of_add_eq ht.symm
      exact hbv (Submodule.mem_span_singleton.mpr ⟨(t * c - d)⁻¹, by
        rw [ha, smul_smul, inv_mul_cancel₀ fun h0 => haw (by rw [ha, h0, zero_smul]), one_smul]⟩)
    have hKerDim : finrank ℂ (ker A) = finrank ℂ U - 1 := by
      have hr := LinearMap.finrank_range_add_finrank_ker A
      rw [← hSp hAS haw, finrank_span_singleton haw] at hr; omega
    refine ⟨ker A, hKerDim, fun C hCS x hxK => ?_⟩
    by_cases hC : range C ≤ ℂ ∙ a
    · have hBC : ¬ range (B₀ + C) ≤ ℂ ∙ a := fun hle => hB₀Img fun _ ⟨v, hv⟩ =>
        hv ▸ (show B₀ v = (B₀ + C) v - C v by simp) ▸
          Submodule.sub_mem _ (hle ⟨v, rfl⟩) (hC ⟨v, rfl⟩)
      have h1 : B₀ x = 0 := mem_ker.mp (hKer B₀ hB₀S hB₀Img hxK)
      simpa [h1] using mem_ker.mp (hKer _ (S.add_mem hB₀S hCS) hBC hxK)
    · exact mem_ker.mp (hKer C hCS hC hxK)

/-- **Rectangular rank-`≤ 1` dichotomy.** Every complex subspace `S ≤ M_{p × q}(ℂ)` of rank-`≤ 1`
matrices has either a common 1-dimensional column space `ℂ ∙ a` or a common codimension-1 right
kernel `V ≤ ℂ^q` (`finrank ℂ V = q - 1`). Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem rank_le_one_dichotomy_rect {p q : ℕ} (S : Submodule ℂ (Matrix (Fin p) (Fin q) ℂ))
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 1) :
    (∃ a : Fin p → ℂ, a ≠ 0 ∧ ∀ M ∈ S, range M.mulVecLin ≤ ℂ ∙ a) ∨
    (∃ V : Submodule ℂ (Fin q → ℂ), finrank ℂ V = q - 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v = 0) := by
  let e : Matrix (Fin p) (Fin q) ℂ ≃ₗ[ℂ] ((Fin q → ℂ) →ₗ[ℂ] (Fin p → ℂ)) := Matrix.toLin'
  rcases rank_le_one_dichotomy_linearMap (S.map e.toLinearMap) (by
      rintro _ ⟨M, hM, rfl⟩; exact hRank M hM) with ⟨a, ha0, ha⟩ | ⟨V, hV, hKer⟩
  · exact Or.inl ⟨a, ha0, fun M hM => ha (e M) (mem_map_of_mem hM)⟩
  · rw [Module.finrank_fin_fun] at hV
    exact Or.inr ⟨V, hV, fun M hM v hv => hKer (e M) (mem_map_of_mem hM) v hv⟩

/-! ## Section 2: Compression of spaces of bounded rank -/

section BoundedRank

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F]

/-- The rank of `A + t B` drops below the rank of `A` for only finitely many `t`. -/
private lemma finite_finrank_range_add_smul_lt (A B : E →ₗ[ℂ] F) :
    {t : ℂ | finrank ℂ (range (A + t • B)) < finrank ℂ (range A)}.Finite := by
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨p, hp⟩ := (range A).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let C : Module.End ℂ (range A) := p ∘ₗ B ∘ₗ s
  have hfin : {μ : ℂ | C.HasEigenvalue μ}.Finite := Module.End.finite_hasEigenvalue C
  refine (hfin.preimage (f := fun t : ℂ ↦ -t⁻¹)
    fun _ _ _ _ h ↦ inv_injective (neg_injective h)).subset fun t ht ↦ ?_
  have hA (v : range A) : p (A (s v)) = v := by
    have h1 : A (s v) = (range A).subtype v := congrArg Subtype.val (LinearMap.congr_fun hs v)
    rw [h1]; exact LinearMap.congr_fun hp v
  have hninj : ker (p ∘ₗ (A + t • B) ∘ₗ s) ≠ ⊥ := fun hbot ↦ by
    have h1 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hbot)
    have h2 : finrank ℂ (range (p ∘ₗ (A + t • B) ∘ₗ s)) ≤ finrank ℂ (range (A + t • B)) := by
      rw [LinearMap.range_comp]
      exact (Submodule.finrank_map_le _ _).trans (finrank_mono (LinearMap.range_comp_le_range _ _))
    exact absurd ht (by simp only [Set.mem_ofPred_eq]; omega)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hninj
  have hv' : v + t • C v = 0 := by simpa [C, hA] using hv
  have ht0 : t ≠ 0 := fun h ↦ hv0 (by simpa [h] using hv')
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩
  rw [neg_smul, eq_neg_iff_add_eq_zero, ← smul_right_injective _ ht0 |>.eq_iff]
  simpa [smul_smul, ht0, add_comm] using hv'

/-- The rank of `A + t B` drops below the rank of `B` for only finitely many `t`. -/
private lemma finite_finrank_range_add_smul_lt' (A B : E →ₗ[ℂ] F) :
    {t : ℂ | finrank ℂ (range (A + t • B)) < finrank ℂ (range B)}.Finite := by
  refine (((finite_finrank_range_add_smul_lt B A).preimage (f := (·⁻¹))
    inv_injective.injOn).union (Set.finite_singleton 0)).subset fun t ht ↦ ?_
  by_cases h0 : t = 0
  · exact Or.inr h0
  · refine Or.inl ?_
    have h : A + t • B = t • (B + t⁻¹ • A) := by simp [smul_smul, h0, add_comm]
    rw [Set.mem_ofPred_eq, h, LinearMap.range_smul _ _ h0] at ht; exact ht

/-- If the rank of `X + t M` never exceeds that of `X`, a vector in the range of `X + t M` for every
`t ≠ 0` lies in the range of `X`. -/
private lemma mem_range_of_forall_mem_range_add_smul {X M : E →ₗ[ℂ] F}
    (h : ∀ t : ℂ, finrank ℂ (range (X + t • M)) ≤ finrank ℂ (range X)) {z : F}
    (hz : ∀ t : ℂ, t ≠ 0 → z ∈ range (X + t • M)) : z ∈ range X := by
  by_contra hzX
  let A : E × ℂ →ₗ[ℂ] F := X.coprod (LinearMap.toSpanSingleton ℂ F z)
  let B : E × ℂ →ₗ[ℂ] F := M.coprod 0
  obtain ⟨t, ht⟩ := ((finite_finrank_range_add_smul_lt A B).union
    (Set.finite_singleton 0)).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_lt] at ht
  have hA : range A = range X ⊔ ℂ ∙ z := by
    rw [LinearMap.range_coprod, LinearMap.range_toSpanSingleton]
  have hAB : range (A + t • B) ≤ range (X + t • M) := by
    rintro _ ⟨⟨x, c⟩, rfl⟩
    have : (A + t • B) (x, c) = (X + t • M) x + c • z := by simp [A, B]; abel
    exact this ▸ add_mem ⟨x, rfl⟩ (Submodule.smul_mem _ _ (hz t ht.2))
  have hlt : finrank ℂ (range X) < finrank ℂ (range A) := hA ▸ Submodule.finrank_lt_finrank_of_lt
    (left_lt_sup.mpr fun hle ↦ hzX (hle (Submodule.mem_span_singleton_self z)))
  have := finrank_mono hAB; have := h t; omega

/-- If the rank of `X + t M` never exceeds that of `X`, the rank of `M` on the kernel of `X` and the
rank of `M` modulo the range of `X` add up to at most the rank of `X`. -/
theorem finrank_map_ker_add_finrank_sup_le {X M : E →ₗ[ℂ] F}
    (h : ∀ t : ℂ, finrank ℂ (range (X + t • M)) ≤ finrank ℂ (range X)) :
    finrank ℂ ((ker X).map M) + finrank ℂ (range X ⊔ range M : Submodule ℂ F) ≤
      2 * finrank ℂ (range X) := by
  have hU : (ker X).map M ≤ range X := by
    rintro _ ⟨n, hn, rfl⟩
    refine mem_range_of_forall_mem_range_add_smul h fun t ht ↦ ⟨t⁻¹ • n, ?_⟩
    simp [mem_ker.mp hn, smul_smul, ht]
  let W := ((ker X).map M).comap X
  have hWM : W.map M ≤ range X := by
    rintro _ ⟨w, ⟨n, hn, hnw⟩, rfl⟩
    refine mem_range_of_forall_mem_range_add_smul h fun t ht ↦
      ⟨-(t⁻¹ • t⁻¹ • n) + t⁻¹ • w, ?_⟩
    simp [mem_ker.mp hn, hnw, smul_smul, ht]
  have hWdim : finrank ℂ W = finrank ℂ ((ker X).map M) + finrank ℂ (ker X) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (X.domRestrict W)
    have h2 : range (X.domRestrict W) = (ker X).map M := by
      rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, inf_eq_right.mpr hU]
    have h3 : ker X ≤ W := fun x hx ↦ by
      simp only [W, Submodule.mem_comap, mem_ker.mp hx, zero_mem]
    have h4 : finrank ℂ (ker (X.domRestrict W)) = finrank ℂ (ker X) := by
      rw [LinearMap.ker_domRestrict]
      exact (Submodule.comapSubtypeEquivOfLe h3).finrank_eq
    rw [h2, h4] at h1; exact h1.symm
  obtain ⟨C, hC⟩ := W.exists_isCompl
  have hsup : range X ⊔ range M ≤ range X ⊔ C.map M := by
    refine sup_le le_sup_left ?_
    rw [LinearMap.range_eq_map, ← hC.sup_eq_top, Submodule.map_sup]
    exact sup_le_sup_right hWM _
  have h1 := finrank_mono hsup
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (range X) (C.map M)
  have h3 := Submodule.finrank_map_le M C
  have h4 := Submodule.finrank_add_eq_of_isCompl hC
  have h5 := X.finrank_range_add_finrank_ker
  omega

variable [FiniteDimensional ℂ F]

/-- Let `S` be a space of linear maps of rank at most `r` on a space of dimension at least `r + 2`,
without a common kernel vector, and let `X₀ ∈ S` have rank `r`. If for all but finitely many points
`X` of each line through `X₀` every element of `S` has rank at most one on `ker X`, then `S` maps a
subspace of codimension `r - 1` into a line. -/
private lemma exists_line_of_finite {S : Submodule ℂ (E →ₗ[ℂ] F)} {r : ℕ}
    (hr : ∀ X ∈ S, finrank ℂ (range X) ≤ r) (hdim : r + 2 ≤ finrank ℂ E)
    (hker : ∀ x, (∀ M ∈ S, M x = 0) → x = 0) {X₀ : E →ₗ[ℂ] F} (hX₀ : X₀ ∈ S)
    (hrank : finrank ℂ (range X₀) = r)
    (hgen : ∀ X ∈ S, {t : ℂ | ¬ ∀ M ∈ S, finrank ℂ ((ker (X₀ + t • X)).map M) ≤ 1}.Finite) :
    ∃ (V : Submodule ℂ E) (L : Submodule ℂ F), finrank ℂ V + r = finrank ℂ E + 1 ∧
      finrank ℂ L = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M v ∈ L := by
  have hkerdim {X : E →ₗ[ℂ] F} (h : finrank ℂ (range X) = r) :
      finrank ℂ (ker X) + r = finrank ℂ E := by
    have := X.finrank_range_add_finrank_ker; omega
  have hspan {x y : F} (h : y ∈ ℂ ∙ x) (hy : y ≠ 0) : (ℂ ∙ y) = ℂ ∙ x :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
      ((finrank_span_singleton (K := ℂ) hy).symm ▸
        (finrank_span_le_card ({x} : Set F)).trans (by simp))
  -- The kernel of an element of rank `r` is mapped into a line.
  have hline {X : E →ₗ[ℂ] F} (hX : finrank ℂ (range X) = r)
      (h1 : ∀ M ∈ S, finrank ℂ ((ker X).map M) ≤ 1) :
      ∃ a : F, a ≠ 0 ∧ ∀ M ∈ S, ∀ v ∈ ker X, M v ∈ ℂ ∙ a := by
    let res : (E →ₗ[ℂ] F) →ₗ[ℂ] (ker X →ₗ[ℂ] F) := LinearMap.lcomp ℂ F (ker X).subtype
    rcases rank_le_one_dichotomy_linearMap (S.map res) (by
      rintro _ ⟨M, hM, rfl⟩
      rw [show res M = M ∘ₗ (ker X).subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
      exact h1 M hM) with ⟨a, ha, hle⟩ | ⟨V, hV, hV0⟩
    · exact ⟨a, ha, fun M hM v hv ↦ hle _ (mem_map_of_mem hM) ⟨⟨v, hv⟩, rfl⟩⟩
    · have := hkerdim hX
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V) fun hb ↦ by
        rw [hb, finrank_bot] at hV; omega
      exact (hv0 (Subtype.ext (hker v fun M hM ↦ hV0 _ (mem_map_of_mem hM) v hv))).elim
  have hgen0 : ∀ M ∈ S, finrank ℂ ((ker X₀).map M) ≤ 1 := by
    obtain ⟨t, ht⟩ := (hgen 0 S.zero_mem).exists_notMem
    rwa [Set.mem_ofPred_eq, not_not, smul_zero, add_zero] at ht
  obtain ⟨a, ha, haS⟩ := hline hrank hgen0
  let V : Submodule ℂ E := ⨅ M ∈ S, (ℂ ∙ a).comap M
  have hVmem {v : E} : v ∈ V ↔ ∀ M ∈ S, M v ∈ ℂ ∙ a := by simp [V, Submodule.mem_iInf]
  have hle : ker X₀ ≤ V := fun v hv ↦ hVmem.mpr fun M hM ↦ haS M hM v hv
  have hlt : ker X₀ < V := by
    refine hle.lt_of_ne fun heq ↦ ?_
    obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ker X₀) fun hb ↦ by
      have := hkerdim hrank; rw [hb, finrank_bot] at this; omega
    refine hn0 (hker n fun M hM ↦ ?_)
    obtain ⟨t, ht⟩ := (((hgen M hM).union (finite_finrank_range_add_smul_lt X₀ M)).union
      (Set.finite_singleton 0)).exists_notMem
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_lt,
      not_not] at ht
    obtain ⟨⟨hgt, hrt⟩, ht0⟩ := ht
    set Z := X₀ + t • M
    have hZ : Z ∈ S := S.add_mem hX₀ (S.smul_mem t hM)
    have hZr : finrank ℂ (range Z) = r := le_antisymm (hr Z hZ) (hrank ▸ hrt)
    obtain ⟨b, hb, hbS⟩ := hline hZr hgt
    -- The two kernels meet, so the two lines agree.
    obtain ⟨v, ⟨hv0, hvZ⟩, hvne⟩ : ∃ v ∈ ker X₀ ⊓ ker Z, v ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ ?_
      have h1 := Submodule.finrank_map_add_finrank_inf_ker Z (ker X₀)
      have h2 := hgen0 Z hZ; have h3 := hkerdim hrank
      rw [hbot, finrank_bot] at h1; omega
    obtain ⟨N, hN, hNv⟩ : ∃ N ∈ S, N v ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hvne (hker v hcon)
    have hab : (ℂ ∙ b) = ℂ ∙ a := by
      rw [← hspan (hbS N hN v hvZ) hNv, ← hspan (haS N hN v hv0) hNv]
    have hZle : ker Z ≤ ker X₀ := fun x hx ↦
      heq ▸ hVmem.mpr fun M' hM' ↦ hab ▸ hbS M' hM' x hx
    have hZeq := Submodule.eq_of_le_of_finrank_eq hZle (by
      have := hkerdim hrank; have := hkerdim hZr; omega)
    have : Z n = 0 := mem_ker.mp (hZeq ▸ hn)
    simpa [Z, mem_ker.mp hn, ht0] using this
  obtain ⟨v, hvV, hv⟩ := exists_mem_notMem_of_lt hlt
  have h1 : finrank ℂ (ker X₀) < finrank ℂ (ker X₀ ⊔ ℂ ∙ v : Submodule ℂ E) :=
    Submodule.finrank_lt_finrank_of_lt
      (left_lt_sup.mpr fun hle' ↦ hv (hle' (Submodule.mem_span_singleton_self v)))
  have h2 := (Submodule.finrank_add_le_finrank_add_finrank (ker X₀) (ℂ ∙ v)).trans
    (Nat.add_le_add_left (finrank_span_le_card {v}) _)
  have h3 := hkerdim hrank
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
  refine ⟨ker X₀ ⊔ ℂ ∙ v, ℂ ∙ a, by omega, finrank_span_singleton ha, fun M hM w hw ↦
    hVmem.mp (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hvV) hw) M hM⟩

/-- **Compression of spaces of bounded rank, rank on kernels.** Let `S` be a space of linear maps of
rank at most `r` on a space of dimension at least `r + 2`, without a common kernel vector. If `S`
contains an element of rank `r` and every element of `S` has rank at most one on the kernel of each
such element, then `S` maps a subspace of codimension `r - 1` into a line. -/
theorem exists_line_of_finrank_map_ker_le_one {S : Submodule ℂ (E →ₗ[ℂ] F)} {r : ℕ}
    (hr : ∀ X ∈ S, finrank ℂ (range X) ≤ r) (hdim : r + 2 ≤ finrank ℂ E)
    (hker : ∀ x, (∀ M ∈ S, M x = 0) → x = 0) {X₀ : E →ₗ[ℂ] F} (hX₀ : X₀ ∈ S)
    (hrank : finrank ℂ (range X₀) = r)
    (h : ∀ X ∈ S, finrank ℂ (range X) = r → ∀ M ∈ S, finrank ℂ ((ker X).map M) ≤ 1) :
    ∃ (V : Submodule ℂ E) (L : Submodule ℂ F), finrank ℂ V + r = finrank ℂ E + 1 ∧
      finrank ℂ L = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M v ∈ L := by
  refine exists_line_of_finite hr hdim hker hX₀ hrank fun X hX ↦
    (finite_finrank_range_add_smul_lt X₀ X).subset fun t ht ↦ ?_
  by_contra hlt
  have hmem := S.add_mem hX₀ (S.smul_mem t hX)
  exact ht (h _ hmem (le_antisymm (hr _ hmem) (hrank ▸ not_lt.mp hlt)))

/-- **Compression of spaces of bounded rank, joint range.** Let `S` be a space of linear maps of
rank at most `r` on a space of dimension at least `r + 2`, without a common kernel vector. If the
ranges of some `X₀ ∈ S` of rank `r` and some `M₀ ∈ S` span a space of dimension at least `2 r - 1`,
then `S` maps a subspace of codimension `r - 1` into a line. -/
theorem exists_line_of_le_finrank_range_sup {S : Submodule ℂ (E →ₗ[ℂ] F)} {r : ℕ}
    (hr : ∀ X ∈ S, finrank ℂ (range X) ≤ r) (hdim : r + 2 ≤ finrank ℂ E)
    (hker : ∀ x, (∀ M ∈ S, M x = 0) → x = 0) {X₀ M₀ : E →ₗ[ℂ] F} (hX₀ : X₀ ∈ S)
    (hrank : finrank ℂ (range X₀) = r) (hM₀ : M₀ ∈ S)
    (hsup : 2 * r ≤ finrank ℂ (range X₀ ⊔ range M₀ : Submodule ℂ F) + 1) :
    ∃ (V : Submodule ℂ E) (L : Submodule ℂ F), finrank ℂ V + r = finrank ℂ E + 1 ∧
      finrank ℂ L = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M v ∈ L := by
  refine exists_line_of_finite hr hdim hker hX₀ hrank fun X hX ↦
    ((finite_finrank_range_add_smul_lt (X₀.coprod M₀) (X.coprod 0)).union
      (finite_finrank_range_add_smul_lt X₀ X)).subset fun t ht ↦ ?_
  by_contra hbad
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hbad
  obtain ⟨h1, h2⟩ := hbad
  refine ht fun M hM ↦ ?_
  set Z := X₀ + t • X
  have hZ : Z ∈ S := S.add_mem hX₀ (S.smul_mem t hX)
  have hZr : finrank ℂ (range Z) = r := le_antisymm (hr Z hZ) (hrank ▸ h2)
  have hZsup : 2 * r ≤ finrank ℂ (range Z ⊔ range M₀ : Submodule ℂ F) + 1 := by
    rw [show X₀.coprod M₀ + t • X.coprod 0 = Z.coprod M₀ by ext <;> simp [Z],
      LinearMap.range_coprod, LinearMap.range_coprod] at h1
    omega
  obtain ⟨s, hs⟩ := ((finite_finrank_range_add_smul_lt (Z.coprod M₀)
      ((0 : E →ₗ[ℂ] F).coprod M)).union (finite_finrank_range_add_smul_lt'
        (M₀ ∘ₗ (ker Z).subtype) (M ∘ₗ (ker Z).subtype))).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hs
  obtain ⟨hs1, hs2⟩ := hs
  rw [show Z.coprod M₀ + s • (0 : E →ₗ[ℂ] F).coprod M = Z.coprod (M₀ + s • M) by ext <;> simp,
    LinearMap.range_coprod, LinearMap.range_coprod] at hs1
  rw [← LinearMap.smul_comp, ← LinearMap.add_comp, LinearMap.range_comp, LinearMap.range_comp,
    Submodule.range_subtype] at hs2
  have hN : M₀ + s • M ∈ S := S.add_mem hM₀ (S.smul_mem s hM)
  have := finrank_map_ker_add_finrank_sup_le (X := Z) (M := M₀ + s • M) fun u ↦
    hZr ▸ hr _ (S.add_mem hZ (S.smul_mem u hN))
  omega

/-- **Spaces of rank at most two.** Let `S` be a space of linear maps of rank at most two on a space
of dimension at least four, without a common kernel vector. Either the ranges of all elements of `S`
lie in one space of dimension at most two, or `S` maps a hyperplane into a line. -/
theorem exists_range_le_or_line_of_finrank_range_le_two {S : Submodule ℂ (E →ₗ[ℂ] F)}
    (hr : ∀ X ∈ S, finrank ℂ (range X) ≤ 2) (hdim : 4 ≤ finrank ℂ E)
    (hker : ∀ x, (∀ M ∈ S, M x = 0) → x = 0) :
    (∃ W : Submodule ℂ F, finrank ℂ W ≤ 2 ∧ ∀ M ∈ S, range M ≤ W) ∨
      ∃ (V : Submodule ℂ E) (L : Submodule ℂ F), finrank ℂ V + 1 = finrank ℂ E ∧
        finrank ℂ L = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M v ∈ L := by
  by_cases h1 : ∀ X ∈ S, finrank ℂ (range X) ≤ 1
  · rcases rank_le_one_dichotomy_linearMap S h1 with ⟨a, ha, h⟩ | ⟨V, hV, h⟩
    · exact .inl ⟨ℂ ∙ a, by rw [finrank_span_singleton ha]; norm_num, h⟩
    · obtain ⟨x, hxV, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V) fun hb ↦ by
        rw [hb, finrank_bot] at hV; omega
      exact (hx (hker x fun M hM ↦ h M hM x hxV)).elim
  · push Not at h1; obtain ⟨A, hA, hA1⟩ := h1
    have hA2 : finrank ℂ (range A) = 2 := le_antisymm (hr A hA) hA1
    by_cases hW : ∀ M ∈ S, range M ≤ range A
    · exact .inl ⟨range A, hA2.le, hW⟩
    · push Not at hW; obtain ⟨B, hB, hAB⟩ := hW
      have hlt := Submodule.finrank_lt_finrank_of_lt (left_lt_sup.mpr hAB)
      obtain ⟨V, L, hV, hL, h⟩ := exists_line_of_le_finrank_range_sup hr hdim hker hA hA2 hB
        (by omega)
      exact .inr ⟨V, L, by omega, hL, h⟩

/-- **Spaces of rank at most three mapping a hyperplane into a proper subspace.** Let `S` be a space
of linear maps of rank at most three on a space of dimension at least five, without a common kernel
vector. Suppose `S` maps a hyperplane `H` into a subspace `I` that does not contain the range of
some element of `S`. Then `S` maps `H` into a space of dimension at most two, or a subspace of
codimension two into a line. -/
theorem exists_compressed_of_hyperplane {S : Submodule ℂ (E →ₗ[ℂ] F)}
    (hr : ∀ X ∈ S, finrank ℂ (range X) ≤ 3) (hdim : 5 ≤ finrank ℂ E)
    (hker : ∀ x, (∀ M ∈ S, M x = 0) → x = 0) {H : Submodule ℂ E}
    (hH : finrank ℂ H + 1 = finrank ℂ E) {I : Submodule ℂ F}
    (hI : ∀ M ∈ S, ∀ x ∈ H, M x ∈ I) {M₀ : E →ₗ[ℂ] F} (hM₀ : M₀ ∈ S) (hM₀I : ¬ range M₀ ≤ I) :
    (∃ W : Submodule ℂ F, finrank ℂ W ≤ 2 ∧ ∀ M ∈ S, ∀ x ∈ H, M x ∈ W) ∨
      ∃ (V : Submodule ℂ E) (L : Submodule ℂ F), finrank ℂ V + 2 = finrank ℂ E ∧
        finrank ℂ L = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M v ∈ L := by
  let res : (E →ₗ[ℂ] F) →ₗ[ℂ] (H →ₗ[ℂ] F) := LinearMap.lcomp ℂ F H.subtype
  have hres (M : E →ₗ[ℂ] F) : range (res M) = H.map M := by
    rw [show res M = M ∘ₗ H.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  -- An element whose range is not contained in `I` has rank at most two on `H`.
  have hrank {M : E →ₗ[ℂ] F} (hM : M ∈ S) (hMI : ¬ range M ≤ I) :
      finrank ℂ (range (res M)) ≤ 2 := by
    have hlt : H.map M < range M := LinearMap.map_le_range.lt_of_ne fun h ↦ hMI (h ▸ by
      rintro _ ⟨x, hx, rfl⟩; exact hI M hM x hx)
    have := Submodule.finrank_lt_finrank_of_lt hlt; have := hr M hM
    rw [hres]; omega
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := not_le_iff_exists_mem_notMem.mp hM₀I
  have hrank' : ∀ X ∈ S.map res, finrank ℂ (range X) ≤ 2 := by
    rintro _ ⟨M, hM, rfl⟩
    have hsub : {t : ℂ | M₀ x₀ + t • M x₀ ∈ I}.Finite := Set.Subsingleton.finite fun t ht u hu ↦ by
      by_contra htu
      have h1 : (t - u) • M x₀ ∈ I := by
        have := I.sub_mem ht hu; rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
      have h2 := (I.smul_mem_iff (sub_ne_zero.mpr htu)).mp h1
      exact hx₀ ((I.add_mem_iff_left (I.smul_mem t h2)).mp ht)
    obtain ⟨t, ht⟩ :=
      (hsub.union (finite_finrank_range_add_smul_lt' (res M₀) (res M))).exists_notMem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at ht
    refine ht.2.trans ?_
    rw [← map_smul, ← map_add]
    exact hrank (S.add_mem hM₀ (S.smul_mem t hM)) fun hle ↦ ht.1 (hle ⟨x₀, rfl⟩)
  rcases exists_range_le_or_line_of_finrank_range_le_two hrank' (by omega) (fun x hx ↦
      Subtype.ext (hker x fun M hM ↦ hx _ (mem_map_of_mem hM))) with ⟨W, hW, h⟩ | ⟨V, L, hV, hL, h⟩
  · exact .inl ⟨W, hW, fun M hM x hx ↦ h _ (mem_map_of_mem hM) ⟨⟨x, hx⟩, rfl⟩⟩
  · refine .inr ⟨V.map H.subtype, L, by rw [Submodule.finrank_map_subtype_eq]; omega, hL, ?_⟩
    rintro M hM _ ⟨v, hv, rfl⟩
    exact h _ (mem_map_of_mem hM) v hv

end BoundedRank

/-! ## Section 3: Rectangular left-right diagonal normal form and `3 × 3` minors -/

private theorem isUnit_of_isCompl_cols_gen {d r s : ℕ} (hrs : r + s = d)
    {U K : Submodule ℂ (Fin d → ℂ)} (hDisj : U ⊓ K = ⊥)
    {u : Fin r → (Fin d → ℂ)} {k : Fin s → (Fin d → ℂ)}
    (huM : ∀ i, u i ∈ U) (hkM : ∀ j, k j ∈ K)
    (huLi : LinearIndependent ℂ u) (hkLi : LinearIndependent ℂ k) :
    let e : Fin r ⊕ Fin s ≃ Fin d := finSumFinEquiv.trans (finCongr hrs)
    IsUnit (Matrix.of fun i j : Fin d => Sum.elim u k (e.symm j) i) := by
  intro e; refine Matrix.linearIndependent_col_iff_isUnit.mp ?_
  change LinearIndependent ℂ (fun j : Fin d => Sum.elim u k (e.symm j))
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : (∑ a : Fin r, c (e (.inl a)) • u a) + (∑ b : Fin s, c (e (.inr b)) • k b) = 0 := by
    rw [show (∑ a : Fin r, c (e (.inl a)) • u a) + (∑ b : Fin s, c (e (.inr b)) • k b) =
        ∑ x : Fin r ⊕ Fin s, c (e x) • Sum.elim u k x by rw [Fintype.sum_sum_type]; rfl]
    exact (Finset.sum_congr rfl fun x _ => by simp only [Equiv.symm_apply_apply]).trans
      ((Equiv.sum_comp e _).trans hc)
  have hU0 : (∑ a : Fin r, c (e (.inl a)) • u a) = 0 := (Submodule.mem_bot (R := ℂ)).mp <|
    hDisj ▸ ⟨Submodule.sum_mem _ fun a _ => U.smul_mem _ (huM a), eq_neg_of_add_eq_zero_left hsum ▸
      Submodule.neg_mem _ (Submodule.sum_mem _ fun b _ => K.smul_mem _ (hkM b))⟩
  have hU := Fintype.linearIndependent_iff.mp huLi (fun a => c (e (.inl a))) hU0
  have hK := Fintype.linearIndependent_iff.mp hkLi (fun b => c (e (.inr b)))
    (by rwa [hU0, zero_add] at hsum)
  intro j; rcases h : e.symm j with a | b
  · simpa [show e (.inl a) = j from by rw [← h, e.apply_symm_apply]] using hU a
  · simpa [show e (.inr b) = j from by rw [← h, e.apply_symm_apply]] using hK b

/-- **Rectangular left-right diagonal normal form.** Any matrix `A ∈ M_{m × n}(ℂ)` of rank `r`
satisfies `P * A * Q = diag(1, …, 1, 0, …, 0)` (`r` ones) for invertible `P ∈ M_m(ℂ)` and
`Q ∈ M_n(ℂ)`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem exists_units_mul_eq_diag_rect {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hRank : finrank ℂ (range A.mulVecLin) = r) :
    ∃ (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      IsUnit P ∧ IsUnit Q ∧
      P * A * Q = Matrix.of fun (i : Fin m) (j : Fin n) =>
        if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then (1 : ℂ) else 0 := by
  have hhr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hRank, Module.finrank_fin_fun] at hhr
  have hrm : r ≤ m := by
    simpa [hRank, Module.finrank_fin_fun] using Submodule.finrank_le (range A.mulVecLin)
  have hKdim : finrank ℂ (ker A.mulVecLin) = n - r := by omega
  obtain ⟨U, hKU⟩ := Submodule.exists_isCompl (ker A.mulVecLin)
  have hUdim : finrank ℂ U = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hKU
    rw [hKdim, Module.finrank_fin_fun] at h; omega
  let bU := Module.finBasisOfFinrankEq ℂ U hUdim
  let bK := Module.finBasisOfFinrankEq ℂ (ker A.mulVecLin) hKdim
  let u : Fin r → (Fin n → ℂ) := fun i => (bU i : Fin n → ℂ)
  let k : Fin (n - r) → (Fin n → ℂ) := fun j => (bK j : Fin n → ℂ)
  have huLi : LinearIndependent ℂ u := bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hkLi : LinearIndependent ℂ k :=
    bK.linearIndependent.map' (ker A.mulVecLin).subtype (Submodule.ker_subtype _)
  have hrs_n : r + (n - r) = n := by omega
  have hrs_m : r + (m - r) = m := by omega
  let en : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr hrs_n)
  let em : Fin r ⊕ Fin (m - r) ≃ Fin m := finSumFinEquiv.trans (finCongr hrs_m)
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Sum.elim u k (en.symm j) i
  have hQ : IsUnit Q := isUnit_of_isCompl_cols_gen hrs_n hKU.symm.inf_eq_bot
    (fun i => (bU i).property) (fun j => (bK j).property) huLi hkLi
  have hAuLi : LinearIndependent ℂ (fun i => A *ᵥ u i) :=
    Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp huLi c <|
      (Submodule.mem_bot (R := ℂ)).mp <| hKU.inf_eq_bot ▸
        ⟨mem_ker.mpr (by simpa [Matrix.mulVec_sum, Matrix.mulVec_smul] using hc),
        Submodule.sum_mem _ fun i _ => U.smul_mem _ (bU i).property⟩
  obtain ⟨W, hRW⟩ := Submodule.exists_isCompl (range A.mulVecLin)
  have hWdim : finrank ℂ W = m - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hRW
    rw [hRank, Module.finrank_fin_fun] at h; omega
  let bW := Module.finBasisOfFinrankEq ℂ W hWdim
  obtain ⟨⟨P₀, P₀i, hP₀P₀i, hP₀iP₀⟩, hP₀eq⟩ := isUnit_of_isCompl_cols_gen hrs_m hRW.inf_eq_bot
    (fun i => (⟨u i, rfl⟩ : A *ᵥ u i ∈ range A.mulVecLin)) (fun j => (bW j).property) hAuLi
    (bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  change P₀ = Matrix.of
    (fun i j => Sum.elim (fun i => A *ᵥ u i) (fun j => (bW j : Fin m → ℂ)) (em.symm j) i) at hP₀eq
  let Er : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun (i : Fin m) (j : Fin n) => if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then (1 : ℂ) else 0
  refine ⟨P₀i, Q, ⟨⟨P₀i, P₀, hP₀iP₀, hP₀P₀i⟩, rfl⟩, hQ, ?_⟩
  rw [Matrix.mul_assoc, show A * Q = P₀ * Er by
    ext i j; rcases h : en.symm j with a | b
    · have hjv : (j : ℕ) = (a : ℕ) := by
        simp [show j = en (.inl a) by rw [← h, en.apply_symm_apply], en]
      have hAQ : (A * Q) i j = (A *ᵥ u a) i := by
        simp [Matrix.mul_apply, Q, h, Matrix.mulVec, dotProduct]
      rw [hAQ, Matrix.mul_apply, Finset.sum_eq_single (em (.inl a)) (fun l _ hl => by
        simp only [Er, Matrix.of_apply]
        have hne : (l : ℕ) ≠ (j : ℕ) := fun heq => hl <| Fin.ext <| by simp [em, hjv, heq]
        simp [hne]) (fun hmem => absurd (Finset.mem_univ _) hmem)]
      have hemv : ((em (.inl a) : Fin m) : ℕ) = (a : ℕ) := by simp [em]
      simp [Er, hP₀eq, hemv, hjv, a.isLt]
    · have hge : ¬ (j : ℕ) < r := by
        simp [show j = en (.inr b) by rw [← h, en.apply_symm_apply], en]
      have hk0 : (A *ᵥ k b) i = 0 := congrFun (mem_ker.mp (bK b).property) i
      have hAQ : (A * Q) i j = 0 := by
        simpa [Matrix.mul_apply, Q, h, Matrix.mulVec, dotProduct] using hk0
      rw [hAQ, Matrix.mul_apply]; symm
      exact Finset.sum_eq_zero fun l _ => by
        simp only [Er, Matrix.of_apply]
        have hf : ¬ ((l : ℕ) = (j : ℕ) ∧ (l : ℕ) < r) := fun ⟨heq, hlt⟩ => hge (heq ▸ hlt)
        simp [hf],
    ← Matrix.mul_assoc, hP₀iP₀, Matrix.one_mul]

/-- Left-right normal form `diag(1, 1, 0, …)` for a rank-2 matrix in `M_{m × n}(ℂ)`.
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem exists_units_mul_eq_diag11_rect {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hRank : finrank ℂ (range A.mulVecLin) = 2) :
    ∃ (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      IsUnit P ∧ IsUnit Q ∧
      P * A * Q = Matrix.of fun (i : Fin m) (j : Fin n) =>
        if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 2 then (1 : ℂ) else 0 :=
  exists_units_mul_eq_diag_rect hRank

/-- Every `3 × 3` minor of a rank-`≤ 2` rectangular complex matrix vanishes.
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem submatrix_three_det_eq_zero_of_rank_le_two_rect {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hRank : finrank ℂ (range M.mulVecLin) ≤ 2) (r : Fin 3 → Fin m) (c : Fin 3 → Fin n) :
    (M.submatrix r c).det = 0 := by
  by_contra hne
  have hli := Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hliR : LinearIndependent ℂ (fun k : Fin 3 =>
      (⟨M *ᵥ Pi.single (c k) 1, ⟨Pi.single (c k) 1, rfl⟩⟩ : range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    refine Fintype.linearIndependent_iff.mp hli a (funext fun i => ?_)
    have hri := congrFun (congrArg Subtype.val ha) (r i)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single_one, ZeroMemClass.coe_zero, Pi.zero_apply] at hri
    simpa [Finset.sum_apply, Matrix.submatrix_apply] using hri
  have h3 := hliR.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3; omega

/-! ## Section 3: Rectangular rank-`≤ 2` `(n - 1, 1)`-compression (`m ≥ 3`, `n ≥ 4`) -/

/-- **Rectangular rank-`≤ 2` `(n - 1, 1)`-compression (`m ≥ 3`, `n ≥ 4`).** Every kernel-free
complex subspace `S ≤ M_{m × n}(ℂ)` whose elements all have rank at most `2` is
`(n - 1, 1)`-compressed: there exist `V ≤ ℂ^n` of dimension `n - 1` and `W ≤ ℂ^m` of dimension `1`
with `M *ᵥ v ∈ W` for all `M ∈ S` and `v ∈ V`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem rank_le_two_compressed_pred_one_rect {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n)
    (S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin m → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2) :
    ∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
      finrank ℂ V = n - 1 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W := by
  rcases exists_range_le_or_line_of_finrank_range_le_two
      (S := S.map (Matrix.toLin' (R := ℂ)).toLinearMap)
      (by rintro _ ⟨M, hM, rfl⟩; exact hRank M hM) (by simpa using hn)
      (fun x hx ↦ hNoR x fun M hM ↦ hx _ (mem_map_of_mem hM))
      with ⟨W, hW, h⟩ | ⟨V, L, hV, hL, h⟩
  · obtain ⟨U, hU, hUdim⟩ : ∃ U : Submodule ℂ (Fin m → ℂ),
        (∀ x, x ∈ U ↔ ∀ y ∈ W, y ⬝ᵥ x = 0) ∧ finrank ℂ U + finrank ℂ W = m :=
      ⟨_, fun _ ↦ Iff.rfl, finrank_dotProduct_annihilator_add _⟩
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) fun hb ↦ by
      rw [hb, finrank_bot] at hUdim; omega
    exact (hy0 (hNoL y fun M hM ↦ dotProduct_eq_zero _ fun x ↦ by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      exact (hU y).mp hy _ (h _ (mem_map_of_mem hM) ⟨x, rfl⟩))).elim
  · rw [Module.finrank_fin_fun] at hV
    exact ⟨V, L, by omega, hL, fun M hM ↦ h _ (mem_map_of_mem hM)⟩

/-- **Arbitrary-dimension square rank-`≤ 2` `(d - 1, 1)`-compression (`d ≥ 4`).** Every kernel-free
complex subspace `S ≤ M_d(ℂ)` whose elements all have rank at most `2` is `(d - 1, 1)`-compressed.
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem allSingular_rank_le_two_compressed_pred_one {d : ℕ} (hd : 4 ≤ d)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hNoR : ∀ x : Fin d → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin d → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2) :
    ∃ V W : Submodule ℂ (Fin d → ℂ),
      finrank ℂ V = d - 1 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W :=
  rank_le_two_compressed_pred_one_rect (by omega) hd S hNoR hNoL hRank

end Matrix
