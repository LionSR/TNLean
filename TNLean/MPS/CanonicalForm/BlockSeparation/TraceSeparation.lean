/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BlockSeparation.PerCopyHorizontalCF
import QICLean.Algebra.Matrix.TraceFormDuality
import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Prod
import QICLean.Algebra.Matrix.MatrixTracePairing
import TNLean.MPS.Tensor.Physical.Blocking

/-!
# Finite-word trace separation for MPDO block families

The `HorizontalCFData` structure in `PerCopyHorizontalCF.lean` assumes
finite-word trace separation for its block family. This file gives finite-length
span, linear-independence, and selector criteria for that field.

1. A clean **abstract sufficient condition**: if, after blocking to some fixed
   length `L`, the word-evaluation tuples
   `w ↦ (k ↦ Kraus.evalWord (A k) (List.ofFn w))`
   span the full product algebra `∀ k, Matrix (Fin (dim k)) (Fin (dim k)) ℂ`,
   then finite-word trace separation follows from nondegeneracy of the product
   trace pairing.

2. A finite-dimensional **linear-independence criterion**: if the scalar word-entry
   family obtained by reading off every block matrix entry is linearly
   independent, then those tuple-valued word evaluations already span the full
   product algebra. This reduces finite-word trace separation to a concrete
   linear-algebra condition.

3. An abstract **block-injectivity selector-data criterion**: if each block is
   block-injective at some common length and a second finite family of words
   isolates the individual blocks (identity on one block, zero on the others),
   then concatenating the two families yields the preceding span condition.
   This is a self-contained *sufficient condition* for the block-separation step
   (Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, lines 340--345),
   which the paper itself obtains by citing David2006; the route
   here is an alternative, not a formalization of the paper's argument, and the
   underlying block-separation theorem is still the missing ingredient (see the
   summary below and `docs/paper-gaps/cpgsv17_bicf_block_separation.tex`).

4. A **pairwise-to-global selector reduction**: if every ordered pair of
   distinct blocks admits a finite word polynomial that is the identity on the
   first block and zero on the second, then multiplying these pairwise
   separators gives full block-selector words.

This isolates the missing ingredient more precisely: one still needs a proved
finite-length block-separation theorem producing either the pairwise separators
of item (4), the selector data of item (3), or equivalently the word-entry
linear independence of item (2), from canonical-form/BNT data.

## Pair separation under physical blocking

This file transports homogeneous pair trace separation through physical
blocking.  A blocked word of length `N` is identified with its flattened
ordinary word of length `N * p`.

The result is the finite-word transport used in the block-injectivity argument
of arXiv:1606.00608, lines 318--344.
-/

open MPTensor

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}

/-- A simultaneous one-letter span makes every member of the tensor family
injective.

This is the projection to one labelled block in the simultaneous block
injectivity statement of arXiv:1606.00608, lines 317--345. -/
theorem WordTupleSpanTop.isInjective_one
    {α : Type*} {A : (k : Fin r) → MPTensor α (Fin (dim k))}
    (hSpan : WordTupleSpanTop A 1) (j : Fin r) :
    Kraus.IsInjective (A j) := by
  classical
  unfold Kraus.IsInjective
  apply top_unique
  intro X _
  let Xj : (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ :=
    fun k ↦ if h : k = j then h ▸ X else 0
  have hXj : Xj ∈ Submodule.span ℂ (Set.range (wordTuple A 1)) := by
    rw [hSpan]
    exact Submodule.mem_top
  have hcomponent : Xj j ∈ Submodule.span ℂ (Set.range (A j)) := by
    exact Submodule.span_induction (p := fun Y _ ↦
        Y j ∈ Submodule.span ℂ (Set.range (A j)))
      (fun Y hY ↦ by
        rcases hY with ⟨w, rfl⟩
        apply Submodule.subset_span
        refine ⟨w 0, ?_⟩
        simp [wordTuple, List.ofFn_succ])
      (Submodule.zero_mem _)
      (fun Y Z _ _ hY hZ ↦ Submodule.add_mem _ hY hZ)
      (fun c Y _ hY ↦ Submodule.smul_mem _ c hY)
      hXj
  simpa [Xj] using hcomponent

/-- Index type for a matrix entry inside a block family. -/
abbrev BlockEntryIndex (dim : Fin r → ℕ) :=
  Σ k : Fin r, Fin (dim k) × Fin (dim k)

/-- The value of a tuple of block matrices at a chosen block entry. -/
def blockEntryValue
    (M : (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ)
    (x : BlockEntryIndex dim) : ℂ :=
  M x.1 x.2.1 x.2.2

/-- A simultaneous one-letter product-algebra span has a left inverse which
distinguishes the block label and both matrix indices.

This is the simultaneous inverse used after blocking in arXiv:1511.08090,
lines 269--277 and 427--431. -/
theorem WordTupleSpanTop.exists_one_letter_simultaneous_left_inverse
    {α : Type*} [Fintype α] {A : (k : Fin r) → MPTensor α (Fin (dim k))}
    (hSpan : WordTupleSpanTop A 1) :
    ∃ C : Matrix (BlockEntryIndex dim) α ℂ,
      ∀ (k j : Fin r) (x y : Fin (dim k))
        (x' y' : Fin (dim j)),
        (∑ i : α, C ⟨k, x, y⟩ i * A j i x' y') =
          if h : k = j then
            if _ : h ▸ x = x' then if _ : h ▸ y = y' then 1 else 0 else 0
          else 0 := by
  classical
  let target (k : Fin r) (x y : Fin (dim k)) :
      (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ :=
    fun j x' y' =>
      if h : k = j then
        if _ : h ▸ x = x' then if _ : h ▸ y = y' then 1 else 0 else 0
      else 0
  have htarget (k : Fin r) (x y : Fin (dim k)) :
      target k x y ∈ Submodule.span ℂ (Set.range (wordTuple A 1)) := by
    rw [hSpan]
    exact Submodule.mem_top
  have hcoeff (k : Fin r) (x y : Fin (dim k)) :
      ∃ c : (Fin 1 → α) → ℂ,
        ∑ w, c w • wordTuple A 1 w = target k x y :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (htarget k x y)
  choose coeff hcoeff_eq using hcoeff
  let e := (Equiv.funUnique (Fin 1) α).symm
  refine ⟨fun z i ↦ coeff z.1 z.2.1 z.2.2 (e i), ?_⟩
  intro k j x y x' y'
  change (∑ i : α, coeff k x y (e i) * A j i x' y') = _
  rw [show (∑ i : α, coeff k x y (e i) * A j i x' y') =
      ∑ w : Fin 1 → α, coeff k x y w * A j (w 0) x' y' by
    simpa [e] using Equiv.sum_comp e
      (fun w : Fin 1 → α ↦ coeff k x y w * A j (w 0) x' y')]
  have hentry := congrArg (fun M ↦ M j x' y') (hcoeff_eq k x y)
  simpa [wordTuple, target, Fintype.linearCombination_apply,
    Matrix.sum_apply, Matrix.smul_apply, List.ofFn_succ] using hentry

/-- A simultaneous left inverse in the ket--bra coordinates of an MPO tensor
family.  It selects the block label and both virtual matrix indices.

This is the inverse identity used in arXiv:1606.00608, Appendix C.2, lines
1666--1676, and in the complete zipper fusion data of arXiv:1511.08090,
lines 269--277. -/
def IsMPOBlockLeftInverse
    (M : (k : Fin r) → MPTensor (α × α) (Fin (dim k)))
    (C : Matrix (BlockEntryIndex dim) (α × α) ℂ) : Prop :=
  ∀ (k j : Fin r) (x y : Fin (dim k)) (x' y' : Fin (dim j)),
    (∑ i : α, ∑ l : α, C ⟨k, x, y⟩ (i, l) * M j (i, l) x' y') =
      if h : k = j then
        if _ : h ▸ x = x' then if _ : h ▸ y = y' then 1 else 0 else 0
      else 0

/-- The simultaneous one-letter inverse in the ket--bra coordinates of an MPO
tensor family.  Its orientation is the one used by the complete zipper fusion
data.

Source: arXiv:1511.08090, simultaneous inverse at lines 269--277, after the
common blocking at lines 427--431. -/
theorem WordTupleSpanTop.exists_mpo_block_left_inverse
    {M : (k : Fin r) → MPTensor (α × α) (Fin (dim k))}
    (hSpan : WordTupleSpanTop M 1) :
    ∃ C : Matrix (BlockEntryIndex dim) (α × α) ℂ,
      IsMPOBlockLeftInverse M C := by
  obtain ⟨C, hC⟩ := hSpan.exists_one_letter_simultaneous_left_inverse
  refine ⟨C, fun k j x y x' y' ↦ ?_⟩
  rw [← hC k j x y x' y', Fintype.sum_prod_type]

/-- The scalar word family obtained by reading off one chosen matrix entry of the
block-word tuple. -/
def wordEntryFamily
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (L : ℕ) : BlockEntryIndex dim → (Fin L → α) → ℂ :=
  fun x w => blockEntryValue (wordTuple A L w) x

/-- A finite family of homogeneous words whose trace pairings separate every
matrix tuple. This is a finite-word condition, not the literal one-letter
block-injective canonical form of arXiv:1606.00608, Definition `defnbi`,
lines 317--322. -/
def HasFiniteWordTraceSeparation
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) : Prop :=
  ∃ L : ℕ, ∀ (Δ : (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
    (∀ w : Fin L → α,
        (∑ k : Fin r, Matrix.trace (Δ k * Kraus.evalWord (A k) (List.ofFn w))) = 0) →
    ∀ k, Δ k = 0

omit [Fintype α] in
/-- A finite-length spanning hypothesis implies `HasFiniteWordTraceSeparation`. -/
theorem hasFiniteWordTraceSeparation_of_wordTupleSpanTop
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L : ℕ} (hSpan : WordTupleSpanTop A L) :
    HasFiniteWordTraceSeparation A := by
  refine ⟨L, ?_⟩
  intro Δ hΔ k
  exact block_matrices_eq_zero_of_wordTupleSpanTop_trace A hSpan Δ hΔ k

/-- A finite family of words which isolates each block: for every `k`, one can
form a linear combination of those word evaluations that equals the identity on
block `k` and vanishes on all other blocks. -/
def HasBlockSelectorWords {ι α : Type*} [Fintype α] {dim : ι → ℕ}
    (A : (k : ι) → MPTensor α (Fin (dim k)))
    (S : ℕ) : Prop :=
  ∀ k : ι, ∃ c : (Fin S → α) → ℂ,
    (∑ w : Fin S → α, c w • Kraus.evalWord (A k) (List.ofFn w)) = 1 ∧
    ∀ j : ι, j ≠ k →
      (∑ w : Fin S → α, c w • Kraus.evalWord (A j) (List.ofFn w)) = 0

/-- A length-`S` word polynomial which selects block `k` on a finite set of
other blocks. The tuple `M` lies in the span of simultaneous length-`S` word
evaluations, is the identity on `k`, and vanishes on every block in `targets`.

Taking `targets = Finset.univ.erase k` is the tuple-span form used to recover
coefficient-based `HasBlockSelectorWords`. Smaller target sets are useful for
assembling global selectors from pairwise block-separating word polynomials. -/
def HasBlockSelectorOn
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (k : Fin r) (S : ℕ) (targets : Finset (Fin r)) : Prop :=
  ∃ M : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
    M ∈ Submodule.span ℂ (Set.range (wordTuple A S)) ∧
      M k = 1 ∧
      ∀ j : Fin r, j ∈ targets → M j = 0

/-- Pairwise finite block separation: for each ordered pair of distinct blocks,
there is a length-`S` word polynomial that is the identity on the first block
and zero on the second. -/
def HasPairBlockSeparatingWords
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (S : ℕ) : Prop :=
  ∀ k j : Fin r, j ≠ k → HasBlockSelectorOn A k S {j}

/-- The simultaneous length-`S` word evaluation of two blocks. -/
def pairWordTuple {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (S : ℕ) (w : Fin S → α) :
    Matrix (Fin D₁) (Fin D₁) ℂ × Matrix (Fin D₂) (Fin D₂) ℂ :=
  (Kraus.evalWord A (List.ofFn w), Kraus.evalWord B (List.ofFn w))

/-- Finite-length product-algebra span for a single ordered pair of blocks. -/
def PairWordTupleSpanTop {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (S : ℕ) : Prop :=
  Submodule.span ℂ (Set.range (pairWordTuple A B S)) = ⊤

/-- Dual trace-separation criterion for a single ordered pair of blocks at a fixed
length.

This is the homogeneous finite-dimensional dual of pair product-span: no nonzero
pair of trace test matrices may annihilate all simultaneous length-`S` word
pairs.  The remaining BNT step is to prove such a finite `S` from block
non-equivalence. -/
def PairTraceSeparatingAt {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (S : ℕ) : Prop :=
  ∀ ΔA : Matrix (Fin D₁) (Fin D₁) ℂ,
    ∀ ΔB : Matrix (Fin D₂) (Fin D₂) ℂ,
      (∀ w : Fin S → α,
        Matrix.trace (ΔA * Kraus.evalWord A (List.ofFn w)) +
          Matrix.trace (ΔB * Kraus.evalWord B (List.ofFn w)) = 0) →
      ΔA = 0 ∧ ΔB = 0

omit [Fintype α] in
/-- Homogeneous pair trace separation is symmetric in the two blocks. -/
theorem pairTraceSeparatingAt_symm {D₁ D₂ : ℕ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {S : ℕ}
    (hSep : PairTraceSeparatingAt A B S) :
    PairTraceSeparatingAt B A S := by
  intro ΔB ΔA hRel
  obtain ⟨hA, hB⟩ := hSep ΔA ΔB fun w => by
    simpa [add_comm] using hRel w
  exact ⟨hB, hA⟩

omit [Fintype α] in
/-- Remove a propositional bond-dimension cast from the left block in
homogeneous pair trace separation. -/
theorem pairTraceSeparatingAt_uncast_left {D₁ D₁' D₂ : ℕ}
    (h : D₁ = D₁') {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {S : ℕ}
    (hSep : PairTraceSeparatingAt (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) h) A) B S) :
    PairTraceSeparatingAt A B S := by
  subst h
  simpa using hSep

omit [Fintype α] in
/-- Finite-word trace separation has a finite homogeneous word-tuple span
witness. -/
theorem exists_wordTupleSpanTop_of_hasFiniteWordTraceSeparation
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hSep : HasFiniteWordTraceSeparation A) :
    ∃ L : ℕ, WordTupleSpanTop A L := by
  classical
  rcases hSep with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  unfold WordTupleSpanTop
  apply Matrix.eq_top_of_pi_trace_separating
  intro Δ hZero
  apply funext
  refine hL Δ ?_
  intro w
  have hwmem : wordTuple A L w ∈ Submodule.span ℂ (Set.range (wordTuple A L)) :=
    Submodule.subset_span ⟨w, rfl⟩
  simpa [wordTuple] using hZero (wordTuple A L w) hwmem

omit [Fintype α] in
/-- Finite-word trace separation is equivalent to a homogeneous word-tuple span
at some finite length. -/
theorem hasFiniteWordTraceSeparation_iff_exists_wordTupleSpanTop [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) :
    HasFiniteWordTraceSeparation A ↔ ∃ L : ℕ, WordTupleSpanTop A L := by
  have : Fintype α := Fintype.ofFinite α
  exact ⟨exists_wordTupleSpanTop_of_hasFiniteWordTraceSeparation A, fun ⟨_, hSpan⟩ ↦
      hasFiniteWordTraceSeparation_of_wordTupleSpanTop A hSpan⟩

omit [Fintype α] in
/-- The pair trace-separation criterion is the dual form of pair product-span. -/
theorem pairWordTupleSpanTop_of_pairTraceSeparatingAt {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) {S : ℕ}
    (hSep : PairTraceSeparatingAt A B S) :
    PairWordTupleSpanTop A B S := by
  classical
  unfold PairWordTupleSpanTop
  apply Matrix.eq_top_of_prod_trace_separating
  rintro ⟨ΔA, ΔB⟩ hZero
  apply Prod.ext_iff.mpr
  refine hSep ΔA ΔB ?_
  intro w
  have hwmem : pairWordTuple A B S w ∈
      Submodule.span ℂ (Set.range (pairWordTuple A B S)) :=
    Submodule.subset_span ⟨w, rfl⟩
  simpa [pairWordTuple] using hZero (pairWordTuple A B S w) hwmem

omit [Fintype α] in
/-- Homogeneous pair product-span gives homogeneous trace separation. -/
theorem pairTraceSeparatingAt_of_pairWordTupleSpanTop {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) {S : ℕ}
    (hSpan : PairWordTupleSpanTop A B S) :
    PairTraceSeparatingAt A B S := by
  classical
  intro ΔA ΔB hΔ
  have hle : Submodule.span ℂ (Set.range (pairWordTuple A B S)) ≤
      LinearMap.ker (Matrix.prodTraceForm (Fin D₁) (Fin D₂) (ΔA, ΔB)) := by
    apply Submodule.span_le.mpr
    rintro M ⟨w, rfl⟩
    change Matrix.prodTraceForm (Fin D₁) (Fin D₂) (ΔA, ΔB) (pairWordTuple A B S w) = 0
    simpa only [Matrix.prodTraceForm_apply, pairWordTuple] using hΔ w
  exact Prod.mk.inj (Matrix.eq_zero_of_forall_trace_mul_add_eq_zero (ΔA, ΔB)
    (fun M ↦ hle (by rw [hSpan]; exact Submodule.mem_top)))

omit [Fintype α] in
/-- Homogeneous pair product-span is equivalent to homogeneous trace separation. -/
theorem pairWordTupleSpanTop_iff_pairTraceSeparatingAt [Finite α] {D₁ D₂ : ℕ}
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) {S : ℕ} :
    PairWordTupleSpanTop A B S ↔ PairTraceSeparatingAt A B S := by
  have : Fintype α := Fintype.ofFinite α
  exact ⟨pairTraceSeparatingAt_of_pairWordTupleSpanTop A B,
      pairWordTupleSpanTop_of_pairTraceSeparatingAt A B⟩

end MPSTensor

end

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*}

/-- Pair trace separation at original length `N * p` gives pair trace
separation at blocked length `N`.

This is the finite-word transport implicit in the passage from injective
representatives to block injectivity in arXiv:1606.00608, lines 318--344. -/
theorem pairTraceSeparatingAt_block
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (p N : ℕ) (hSep : PairTraceSeparatingAt A B (N * p)) :
    PairTraceSeparatingAt (Kraus.block A p) (Kraus.block B p) N := by
  intro ΔA ΔB hΔ
  apply hSep ΔA ΔB
  intro τ
  have h := hΔ ((Kraus.blockConfigEquiv α N p).symm τ)
  rwa [Kraus.evalWord_block, Kraus.evalWord_block, ← Kraus.ofFn_blockConfigEquiv,
    Equiv.apply_symm_apply] at h

end MPSTensor

end
