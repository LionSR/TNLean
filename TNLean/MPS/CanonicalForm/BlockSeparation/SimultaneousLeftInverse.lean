/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.WordTupleGauge

/-!
# Simultaneous left inverses of a family of tensors

If the tuples `(A_1^w, …, A_r^w)` of words of length `L` span the full product algebra
`⨁_k M_{D_k}(ℂ)`, then there is a matrix `C` with
`∑_w C_{(k,x,y),w} (A_j^w)_{x'y'} = δ_{kj} δ_{xx'} δ_{yy'}`, which reads off the block label and
both virtual indices. For a family of matrix product operator tensors the letter is a pair of
physical indices.

## Main statements

* `MPSTensor.WordTupleSpanTop.exists_simultaneous_left_inverse`: the simultaneous left inverse for
  words of a given length; `…exists_one_letter_simultaneous_left_inverse` and
  `…exists_mpo_block_left_inverse` are its forms for letters and for pairs of physical indices.

## References

* arXiv:1606.00608, lines 317--345, and Appendix C.2, lines 1666--1676.
* arXiv:1511.08090, lines 269--277 and 427--431.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}

/-- Index type for a matrix entry inside a block family. -/
abbrev BlockEntryIndex (dim : Fin r → ℕ) :=
  Σ k : Fin r, Fin (dim k) × Fin (dim k)

/-- A simultaneous length-`L` word span has a coefficient family which selects
one block label and one matrix entry.

This is the length-`L` form of the simultaneous inverse supplied by the
block-injective proposition at arXiv:1606.00608, lines 340--345. -/
theorem WordTupleSpanTop.exists_simultaneous_left_inverse
    {A : (k : Fin r) → MPTensor α (Fin (dim k))} {L : ℕ}
    (hSpan : WordTupleSpanTop A L) :
    ∃ C : Matrix (BlockEntryIndex dim) (Fin L → α) ℂ,
      ∀ (k j : Fin r) (x y : Fin (dim k))
        (x' y' : Fin (dim j)),
        (∑ w : Fin L → α,
          C ⟨k, x, y⟩ w * Kraus.evalWord (A j) (List.ofFn w) x' y') =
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
      target k x y ∈ Submodule.span ℂ (Set.range (wordTuple A L)) := by
    rw [hSpan]
    exact Submodule.mem_top
  have hcoeff (k : Fin r) (x y : Fin (dim k)) :
      ∃ c : (Fin L → α) → ℂ,
        ∑ w, c w • wordTuple A L w = target k x y :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (htarget k x y)
  choose C hC using hcoeff
  refine ⟨fun z w ↦ C z.1 z.2.1 z.2.2 w, ?_⟩
  intro k j x y x' y'
  have hentry := congrArg (fun M ↦ M j x' y') (hC k x y)
  simpa [wordTuple, target, Fintype.linearCombination_apply,
    Matrix.sum_apply, Matrix.smul_apply] using hentry

/-- A simultaneous one-letter product-algebra span has a left inverse which
distinguishes the block label and both matrix indices.

This is the simultaneous inverse used after blocking in arXiv:1511.08090,
lines 269--277 and 427--431. -/
theorem WordTupleSpanTop.exists_one_letter_simultaneous_left_inverse
    {A : (k : Fin r) → MPTensor α (Fin (dim k))} (hSpan : WordTupleSpanTop A 1) :
    ∃ C : Matrix (BlockEntryIndex dim) α ℂ,
      ∀ (k j : Fin r) (x y : Fin (dim k)) (x' y' : Fin (dim j)),
        (∑ i : α, C ⟨k, x, y⟩ i * A j i x' y') =
          if h : k = j then
            if _ : h ▸ x = x' then if _ : h ▸ y = y' then 1 else 0 else 0
          else 0 := by
  obtain ⟨C, hC⟩ := hSpan.exists_simultaneous_left_inverse
  refine ⟨fun z i ↦ C z fun _ ↦ i, fun k j x y x' y' ↦ ?_⟩
  rw [← hC k j x y x' y', ← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (Equiv.funUnique (Fin 1) α).symm i = fun _ ↦ i := rfl
  simp [hi]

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

/-- The joint physical map of the block tensor, with domain the direct sum of the block matrix
spaces. Source: arXiv:1010.3732, lines 575--584; arXiv:1606.00608, equation `eq:III_isometry`,
lines 549--554. -/
def blockPhysicalMatrix (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    Matrix α (BlockEntryIndex dim) ℂ :=
  fun i p => A p.1 i p.2.1 p.2.2

end MPSTensor
