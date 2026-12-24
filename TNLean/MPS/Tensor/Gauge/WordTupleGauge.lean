/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import QICLean.Algebra.Matrix.TraceFormDuality
public import QICLean.Kraus.Blocking

/-!
# Simultaneous word spans of a block family

For a finite family of tensors `A k` over one physical alphabet, a word `w` evaluates to the tuple
`(A k ^ w)_k` in the product of the block matrix algebras. This module studies the condition that
the tuples of the words of one length span the whole product algebra. The condition persists at
every larger length, separates tuples of matrices by their trace pairings with words, passes to
each member of the family and to the blocked family, and depends only on the gauge-phase classes
of the blocks.

## Main definitions

* `wordTuple` — simultaneous length-`L` word evaluation in every block.
* `WordTupleSpanTop` — the tuples span the full product matrix algebra.

## Main results

* `wordTupleSpanTop_of_ge` — a full simultaneous span at a positive length persists at every
  larger length.
* `isNBlkInjective_of_wordTupleSpanTop` — every member of the family is block injective at the
  same length.
* `block_matrices_eq_zero_of_wordTupleSpanTop_trace` — trace separation from a full
  simultaneous span.
* `wordTupleSpanTop_block_one` — blocking turns a length-`L` span into a one-letter span.
* `WordTupleSpanTop.of_gaugePhaseEquiv` — invariance under blockwise gauges and nonzero scalars.

## References

* Pérez-García, Verstraete, Wolf, Cirac, quant-ph/0608197, lines 742--763 and 1424--1456.
* Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608, lines 317--345.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {r : ℕ} {dim : Fin r → ℕ}

/-- The tuple of length-`L` word evaluations across all blocks. -/
def wordTuple
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (L : ℕ) (w : Fin L → α) :
    (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ :=
  fun k => Kraus.evalWord (A k) (List.ofFn w)

/-- Finite-length span condition on the product algebra of block matrices. -/
def WordTupleSpanTop
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (L : ℕ) : Prop :=
  Submodule.span ℂ (Set.range (wordTuple A L)) = ⊤

/-- The tuple-valued span of word evaluations is closed under pointwise matrix
multiplication, at the cost of adding word lengths. -/
theorem pointwise_mul_mem_span_wordTuple_add
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L S : ℕ}
    {M N : (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ}
    (hM : M ∈ Submodule.span ℂ (Set.range (wordTuple A L)))
    (hN : N ∈ Submodule.span ℂ (Set.range (wordTuple A S))) :
    (fun k : Fin r => M k * N k) ∈
      Submodule.span ℂ (Set.range (wordTuple A (L + S))) := by
  classical
  apply LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (B := LinearMap.mul ℂ _)
      (s := Set.range (wordTuple A L)) (t := Set.range (wordTuple A S))
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    apply Submodule.subset_span
    refine ⟨Fin.append u v, ?_⟩
    funext k
    simp [wordTuple, List.ofFn_fin_append, Kraus.evalWord_append]
  · exact hM
  · exact hN

/-- A full simultaneous word span at a positive length persists at every larger length: a tuple
that is a combination of words is a combination of first letters times arbitrary tuples.

Source: arXiv:quant-ph/0608197, lines 893--898; arXiv:2011.12127, Section IV.C,
lines 2114--2129. -/
theorem wordTupleSpanTop_of_ge (A : (k : Fin r) → MPTensor α (Fin (dim k))) {L n : ℕ}
    (hL : 0 < L) (hSpan : WordTupleSpanTop A L) (hLn : L ≤ n) : WordTupleSpanTop A n := by
  refine Nat.le_induction hSpan (fun m hm h ↦ ?_) n hLn
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold WordTupleSpanTop at h ⊢
  rw [eq_top_iff, ← h, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  have hmul := pointwise_mul_mem_span_wordTuple_add A
    (Submodule.subset_span (Set.mem_range_self (fun _ : Fin 1 ↦ w 0)))
    (show wordTuple A m (fun i ↦ w i.succ) ∈ Submodule.span ℂ (Set.range (wordTuple A (m + 1)))
      by rw [h]; exact Submodule.mem_top)
  rw [Nat.add_comm 1 (m + 1)] at hmul
  have hw : wordTuple A (m + 1) w =
      fun k ↦ wordTuple A 1 (fun _ ↦ w 0) k * wordTuple A m (fun i ↦ w i.succ) k := by
    funext k
    simp [wordTuple, List.ofFn_succ]
  rwa [hw]

/-- A single block injective at length `L` has the word-tuple span at length `L`. -/
theorem wordTupleSpanTop_const_of_isNBlkInjective {α : Type*} {D : ℕ} {A : MPTensor α (Fin D)}
    {L : ℕ} (hA : Kraus.IsNBlkInjective A L) : WordTupleSpanTop (fun _ : Fin 1 ↦ A) L := by
  have h := congrArg (Submodule.map
    (LinearEquiv.funUnique (Fin 1) ℂ (Matrix (Fin D) (Fin D) ℂ)).symm.toLinearMap) hA.span_eq_top
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at h

/-- A full simultaneous word span makes each member of the family block injective at the same
length. -/
theorem isNBlkInjective_of_wordTupleSpanTop (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L : ℕ} (hSpan : WordTupleSpanTop A L) (k : Fin r) : Kraus.IsNBlkInjective (A k) L := by
  have hRange : (Set.range fun w : Fin L → α ↦ Kraus.evalWord (A k) (List.ofFn w)) =
      LinearMap.proj (R := ℂ) (φ := fun k ↦ Matrix (Fin (dim k)) (Fin (dim k)) ℂ) k ''
        Set.range (wordTuple A L) := by
    rw [← Set.range_comp]; rfl
  rw [Kraus.IsNBlkInjective, Kraus.wordSpan, hRange, Submodule.span_image, hSpan,
    Submodule.map_top, LinearMap.range_eq_top]
  exact LinearMap.proj_surjective k

/-- If the letters of a family span the product of the matrix algebras, every member of the family
is injective. -/
theorem WordTupleSpanTop.isInjective_one {A : (k : Fin r) → MPTensor α (Fin (dim k))}
    (hSpan : WordTupleSpanTop A 1) (k : Fin r) : Kraus.IsInjective (A k) :=
  (Kraus.isInjective_iff_isNBlkInjective_one _).2 (isNBlkInjective_of_wordTupleSpanTop A hSpan k)

/-- If simultaneous word evaluations span the product algebra, then a block
matrix family whose trace pairing vanishes on those word evaluations is zero. -/
theorem block_matrices_eq_zero_of_wordTupleSpanTop_trace
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L : ℕ} (hSpan : WordTupleSpanTop A L)
    (Δ : (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ)
    (hΔ : ∀ w : Fin L → α,
      (∑ k : Fin r, Matrix.trace (Δ k * Kraus.evalWord (A k) (List.ofFn w))) = 0) :
    ∀ k, Δ k = 0 := by
  classical
  have hle : Submodule.span ℂ (Set.range (wordTuple A L)) ≤ LinearMap.ker
      (Matrix.piTraceForm (fun k : Fin r ↦ Fin (dim k)) Δ) := by
    apply Submodule.span_le.mpr
    rintro M ⟨w, rfl⟩
    change Matrix.piTraceForm (fun k : Fin r ↦ Fin (dim k)) Δ (wordTuple A L w) = 0
    simpa only [Matrix.piTraceForm_apply, wordTuple] using hΔ w
  have hzero : Δ = 0 := Matrix.eq_zero_of_forall_sum_trace_mul_eq_zero Δ
    (fun M ↦ hle (by rw [hSpan]; exact Submodule.mem_top))
  exact fun k ↦ congrFun hzero k

/-- Reindexing the common physical alphabet by an equivalence preserves the
simultaneous word-tuple span.

This is the index transport used in the simultaneous BNT blocking of
arXiv:1606.00608, lines 317--345. -/
theorem wordTupleSpanTop_reindexPhysical_equiv {α' : Type*}
    (e : α' ≃ α) (A : (k : Fin r) → MPTensor α (Fin (dim k))) (L : ℕ) :
    WordTupleSpanTop (fun k ↦ Kraus.reindexPhysical e (A k)) L ↔
      WordTupleSpanTop A L := by
  unfold WordTupleSpanTop
  have hRange :
      Set.range (wordTuple (fun k ↦ Kraus.reindexPhysical e (A k)) L) =
        Set.range (wordTuple A L) := by
    ext X
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨fun i ↦ e (w i), ?_⟩
      funext k
      simp [wordTuple, Kraus.evalWord_reindexPhysical, List.map_ofFn,
        Function.comp_def]
    · rintro ⟨w, rfl⟩
      refine ⟨fun i ↦ e.symm (w i), ?_⟩
      funext k
      simp [wordTuple, Kraus.evalWord_reindexPhysical, List.map_ofFn,
        Function.comp_def]
  rw [hRange]

/-- A simultaneous length-`L` word span becomes a simultaneous one-letter span after blocking `L`
physical sites. -/
theorem wordTupleSpanTop_block_one (B : (j : Fin r) → MPTensor α (Fin (dim j))) {L : ℕ}
    (hSpan : WordTupleSpanTop B L) : WordTupleSpanTop (fun j => Kraus.block (B j) L) 1 := by
  unfold WordTupleSpanTop at hSpan ⊢
  have hEq : wordTuple (fun j => Kraus.block (B j) L) 1 =
      wordTuple B L ∘ Equiv.funUnique (Fin 1) (Fin L → α) := by
    funext σ j
    simp [wordTuple, Kraus.evalWord, Equiv.funUnique]
  rw [hEq, Set.range_comp, (Equiv.funUnique (Fin 1) (Fin L → α)).surjective.range_eq,
    Set.image_univ, hSpan]

/-- The simultaneous word span of a family depends only on the gauge-phase classes of its members:
independent invertible gauges and nonzero scalars act on the length-`L` word tuples by an
invertible linear map of the product algebra.

In arXiv:quant-ph/0608197, lines 742--763, this passes between the given blocks and their
normalized representatives; no gauge is assumed unitary. -/
theorem WordTupleSpanTop.of_gaugePhaseEquiv {A B : (j : Fin r) → MPTensor α (Fin (dim j))}
    {L : ℕ} (hSpan : WordTupleSpanTop A L) (h : ∀ j, GaugePhaseEquiv (A j) (B j)) :
    WordTupleSpanTop B L := by
  choose X ζ hζ hX using h
  let φ : ((j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ) →ₗ[ℂ]
      ((j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :=
    LinearMap.pi fun j ↦ ζ j ^ L • ((LinearMap.mulLeft ℂ (X j : Matrix _ _ ℂ)).comp
      (LinearMap.mulRight ℂ (((X j)⁻¹ : GL (Fin (dim j)) ℂ) : Matrix _ _ ℂ))).comp
        (LinearMap.proj j)
  have hφ : Function.Surjective φ := fun M ↦
    ⟨fun j ↦ (ζ j ^ L)⁻¹ • ((((X j)⁻¹ : GL (Fin (dim j)) ℂ) :
        Matrix (Fin (dim j)) (Fin (dim j)) ℂ) * M j * (X j : Matrix (Fin (dim j)) _ ℂ)), by
      funext j
      simp [φ, Matrix.mul_assoc, hζ j]⟩
  have hRange : Set.range (wordTuple B L) = φ '' Set.range (wordTuple A L) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun w ↦ funext fun j ↦ ?_)
    simp [φ, wordTuple, evalWord_gaugePhase (X j) (ζ j) (hX j), Matrix.mul_assoc]
  unfold WordTupleSpanTop at hSpan ⊢
  rw [hRange, Submodule.span_image, hSpan, Submodule.map_top, LinearMap.range_eq_top.2 hφ]

end MPSTensor
