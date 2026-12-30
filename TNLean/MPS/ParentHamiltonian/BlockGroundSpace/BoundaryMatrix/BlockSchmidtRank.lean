/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.MinimalCutRepresentationCuts
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.PGVWC07CutRank
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BlockIntersectionBoundaryDecomposition

/-!
# Saturation of the Schmidt bound for sums of trace states

The Schmidt rank is at most the smaller of the two simultaneous word-span
dimensions. With nonzero coefficients it reaches the full sum of squares
if and only if the word tuples span on both sides. This characterizes the
equality case in the rank argument of PGVWC07 (arXiv:quant-ph/0608197,
lines 2193–2204 and 911–931) without a canonical-form assumption.
-/

@[expose] public section

noncomputable section

open MPTensor ManyBody
open scoped BigOperators Matrix

namespace MPSTensor

/-- The dimension of a finite direct sum of subspaces is the sum of the dimensions. -/
theorem _root_.iSupIndep.finrank_iSup {K : Type*} [DivisionRing K]
    {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {V : ι → Submodule K E} (h : iSupIndep V) :
    Module.finrank K ↥(⨆ i, V i) = ∑ i, Module.finrank K (V i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hd : Disjoint (V i) (s.sup V) := by
      rw [Finset.sup_eq_iSup]
      exact h.disjoint_biSup (y := ↑s) hi
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih,
      ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot]
    simp

variable {α : Type*} {D R S r : ℕ} {dim : Fin r → ℕ}
  (A : (j : Fin r) → MPTensor α (Fin (dim j))) (c : Fin r → ℂ)

/-- The entire support is the image of the simultaneous complementary word
span. This holds even for zero weights, empty cuts and repeated blocks. -/
theorem span_append_sum_mpv_eq_map (R S : ℕ) :
    Submodule.span ℂ (Set.range fun τ : Fin S → α ↦ fun σ : Fin R → α ↦
      (∑ j, c j • mpv (A j) (N := R + S)) (Fin.append σ τ)) =
      (Submodule.span ℂ (Set.range (wordTuple A S))).map (weightedBlockBoundary A c R) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext τ σ
  simp [weightedBlockBoundary, LinearMap.lsum_apply, mpv, coeff, List.ofFn_fin_append,
    Kraus.evalWord_append, wordTuple]

/-- Each arc's simultaneous word-span dimension bounds the Schmidt rank.
This two-sided bound needs no injectivity, normalization or separation. -/
theorem cutRank_sum_mpv_le_min [Finite α] (R S : ℕ) :
    cutRank (interval (R + S) 0 R) (∑ j, c j • mpv (A j) (N := R + S)) ≤
      min (Module.finrank ℂ (Submodule.span ℂ (Set.range (wordTuple A R))))
        (Module.finrank ℂ (Submodule.span ℂ (Set.range (wordTuple A S)))) := by
  rw [MPSPreparation.cutRank_eq_finrank_span_append]
  refine le_min ?_ ?_
  · let M : Matrix (Fin R → α) (Fin S → α) ℂ :=
      Matrix.of fun σ τ ↦ (∑ j, c j • mpv (A j) (N := R + S)) (Fin.append σ τ)
    have hrow : M.row = fun σ : Fin R → α ↦ fun τ : Fin S → α ↦
        (∑ j, c j • mpv (A j) (N := S + R)) (Fin.append τ σ) := by
      funext σ τ
      simp only [M, Matrix.row_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, mpv,
        coeff, List.ofFn_fin_append, Kraus.evalWord_append]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) (Matrix.trace_mul_comm _ _)
    change Module.finrank ℂ (Submodule.span ℂ (Set.range M.col)) ≤ _
    rw [M.finrank_span_range_col, ← M.finrank_span_range_row, hrow, span_append_sum_mpv_eq_map]
    exact Submodule.finrank_map_le _ _
  · rw [span_append_sum_mpv_eq_map]
    exact Submodule.finrank_map_le _ _

/-- Exact support on the first `R` sites when every local vector has a
boundary that can be isolated in the complementary word span. -/
theorem span_append_sum_mpv_eq_iSup_of_mem_span_wordTuple
    (hc : ∀ j, c j ≠ 0)
    (h : ∀ j, ∀ ψ ∈ groundSpace (A j) R,
      ∃ X, Pi.single j X ∈ Submodule.span ℂ (Set.range (wordTuple A S)) ∧
        groundSpaceMap (A j) R X = ψ) :
    Submodule.span ℂ (Set.range fun τ : Fin S → α ↦ fun σ : Fin R → α ↦
      (∑ j, c j • mpv (A j) (N := R + S)) (Fin.append σ τ)) =
      ⨆ j, groundSpace (A j) R := by
  rw [span_append_sum_mpv_eq_map]
  apply le_antisymm
  · rintro _ ⟨X, _, rfl⟩
    simp only [weightedBlockBoundary, LinearMap.lsum_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self (groundSpaceMap (A j) R) (X j)))
  · refine iSup_le fun j ψ hψ ↦ ?_
    obtain ⟨X, hX, rfl⟩ := h j ψ hψ
    refine (Submodule.smul_mem_iff _ (hc j)).mp ⟨Pi.single j X, hX, ?_⟩
    rw [weightedBlockBoundary, LinearMap.lsum_piSingle, LinearMap.smul_apply]

/-- Equality in the simultaneous injective cut estimate of PGVWC07, proof
of the W-state corollary. The two lengths can be different. -/
theorem cutRank_sum_mpv_of_wordTupleSpanTop [Finite α] (hc : ∀ j, c j ≠ 0)
    (hR : WordTupleSpanTop A R) (hS : WordTupleSpanTop A S) :
    cutRank (interval (R + S) 0 R) (∑ j, c j • mpv (A j) (N := R + S)) =
      ∑ j, dim j ^ 2 := by
  have := Fintype.ofFinite α
  rw [MPSPreparation.cutRank_eq_finrank_span_append,
    span_append_sum_mpv_eq_iSup_of_mem_span_wordTuple A c hc (fun j ψ hψ ↦ by
      obtain ⟨X, rfl⟩ := hψ
      exact ⟨X, by rw [hS]; exact Submodule.mem_top, rfl⟩),
    iSupIndep.finrank_iSup (groundSpace_iSupIndep_of_wordTupleSpanTop A hR)]
  exact Finset.sum_congr rfl fun j _ ↦ groundSpace_finrank_eq_of_isNBlkInjective
    (isNBlkInjective_of_wordTupleSpanTop A hR j)

/-- For nonzero coefficients, attaining the sum of the squared virtual
dimensions is equivalent to simultaneous injectivity on each of the two arcs. -/
theorem cutRank_sum_mpv_eq_iff [Finite α] (hc : ∀ j, c j ≠ 0) :
    cutRank (interval (R + S) 0 R) (∑ j, c j • mpv (A j) (N := R + S)) =
      ∑ j, dim j ^ 2 ↔ WordTupleSpanTop A R ∧ WordTupleSpanTop A S := by
  refine ⟨fun h ↦ ?_, fun ⟨hR, hS⟩ ↦ cutRank_sum_mpv_of_wordTupleSpanTop A c hc hR hS⟩
  have ht (L : ℕ)
      (hL : ∑ j, dim j ^ 2 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (wordTuple A L)))) :
      WordTupleSpanTop A L := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [Module.finrank_pi_fintype]
    simpa [Module.finrank_matrix, sq] using hL
  have hm := cutRank_sum_mpv_le_min A c R S
  rw [h, le_min_iff] at hm
  exact ⟨ht _ hm.1, ht _ hm.2⟩

/-- At any length the two-bond Schmidt bound is sharp exactly when the tensor
is injective after blocking each arc. The case of zero virtual dimension is
included. Source for the forward rank computation: PGVWC07, C1 proposition,
lines 911–931. The converse follows from the two word-span bounds. -/
theorem cutRank_mpv_eq_sq_iff [Finite α] (B : MPTensor α (Fin D)) :
    cutRank (interval (R + S) 0 R) (mpv B (N := R + S)) = D ^ 2 ↔
      Kraus.IsNBlkInjective B R ∧ Kraus.IsNBlkInjective B S := by
  have h := cutRank_sum_mpv_eq_iff (R := R) (S := S) (fun _ : Fin 1 ↦ B)
    (fun _ ↦ 1) (by simp)
  simp only [Fin.sum_univ_one, one_smul] at h
  rw [h]
  exact ⟨fun ⟨hR, hS⟩ ↦ ⟨isNBlkInjective_of_wordTupleSpanTop _ hR 0,
    isNBlkInjective_of_wordTupleSpanTop _ hS 0⟩,
    fun ⟨hR, hS⟩ ↦ ⟨wordTupleSpanTop_const_of_isNBlkInjective hR,
      wordTupleSpanTop_const_of_isNBlkInjective hS⟩⟩

end MPSTensor
