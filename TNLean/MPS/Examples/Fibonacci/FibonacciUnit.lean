/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Fibonacci.Fibonacci
public import TNLean.MPS.Examples.Rings.GoldenRing
public import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
public import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation

/-!
# Fibonacci unit laws: `1 ⊗ 1 = 1` and `1 ⊗ τ = τ ⊗ 1 = τ` as compressions

**Source.** Bultinck, Mariën, Williamson, Sahinoglu, Haegeman and Verstraete 2017
(arXiv:1511.08090), Appendix D.1.1, `References/1511.08090/AnyonsPEPS.tex` lines 1241–1243: the
Fibonacci fusion rules `N_{11}^1 = N_{τ1}^τ = N_{1τ}^τ = N_{ττ}^1 = N_{ττ}^τ = 1`; line 1268:
the projector matrix product operator of bond dimension `5` consists of two blocks `B_1`, `B_τ`
of dimensions `2` and `3` that satisfy the Fibonacci fusion rules.
Review: arXiv:2011.12127, Appendix A, "The MPO for the Fibonacci model"
(`Papers/2011.12127/TN-Review-main.tex` lines 2613–2625).

**Formalized here.** The three unit entries `N_{11}^1 = N_{1τ}^τ = N_{τ1}^τ = 1` of the source's
claim that the blocks satisfy the fusion rules, as identities of periodic operators at every
positive length, via the multi-block compression theorem; `Examples/Fibonacci.lean` gives the
remaining entry `O_τ O_τ = O_1 + O_τ`. The stacked products have bond dimensions `4 = 2 + 2`
(`1 ⊗ 1 → 1`, the admissibility projector is idempotent) and `6 = 3 + 3` (`1 ⊗ τ → τ` and
`τ ⊗ 1 → τ`, the projector is the unit on the `τ` family). Each compresses onto a single block
with the recorded number of zero slots; every gauge and its inverse have entries in `ℤ[σ]`, and
the conjugated letters are block diagonal, so every extension splits.

**Local fix (provenance):** the source draws the operator tensor only as a diagram and prints no
numeric entries of `B_1`, `B_τ`; the blocks are those of `Examples/Fibonacci.lean`; documented in
`docs/paper-gaps/bmwshv17_fibonacci_block_entries_provenance.tex`.

**Local fix (positive length):** the source derives the fusion rules, among them the unit laws,
from the projector identity required for all `L` (`References/1511.08090/AnyonsPEPS.tex`
lines 152–160); at `L = 0` the periodic operators are the bond dimensions `2` and `3`, and
`O_1^0 O_1^0 = 4 ≠ 2`, `O_1^0 O_τ^0 = O_τ^0 O_1^0 = 6 ≠ 3`. The empty chain is read as a
degenerate case, and the unit laws are stated for every positive length; documented in
`docs/paper-gaps/bmwshv17_fibonacci_projector_positive_length.tex`.

## Main definitions

* `FibonacciCompression.fibOneOneStack`, `FibonacciCompression.fibOneTauStack`,
  `FibonacciCompression.fibTauOneStack`: the three stacked products.
* `FibonacciCompression.fibOneOne_compression`, `FibonacciCompression.fibOneTau_compression`,
  `FibonacciCompression.fibTauOne_compression`: their compression data.

## Main results

* `FibonacciCompression.fibOne_mul_fibOne`, `FibonacciCompression.fibOne_mul_fibTau`,
  `FibonacciCompression.fibTau_mul_fibOne`: the unit laws as identities of periodic operators at
  every positive system size.
* `FibonacciCompression.fibOneOne_remainder_eq_zero`,
  `FibonacciCompression.fibOneTau_remainder_eq_zero`,
  `FibonacciCompression.fibTauOne_remainder_eq_zero`: all three extensions split.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*

## Provenance

The three compression data and their exact-arithmetic verification were first recorded in
`Notes/OpenProblemsTN/checks/asym_fibonacci_categorical_data.md`, §3.1–3.3, and
`Notes/OpenProblemsTN/checks/asym_fibonacci_categorical_verify.py`. These are verification
records, not the source.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace FibonacciCompression

open GoldenInt MPSTensor

/-! ### The square of the admissibility projector -/

/-- The stacked product tensor of `1 ⊗ 1`, of bond dimension 4 (data file §3.1). -/
def fibOneOneStack : MPOTensor 2 4 := MPOTensor.mulTensor fibOne fibOne

/-- The golden matrices of the stacked product tensor of `1 ⊗ 1`, in the bond order of
`finProdFinEquiv` (data file §3.1). -/
def fibOneOneStackGolden : Fin 2 × Fin 2 → Matrix (Fin 4) (Fin 4) GoldenInt
  | (0, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (0, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩]

/-- The stacked letters over the golden integers are the recorded ones. -/
theorem mulGoldenTensor_eq_fibOneOneStackGolden : ∀ b, mulGoldenTensor fibOneGolden fibOneGolden b =
    fibOneOneStackGolden b := by
  decide_sparse

theorem fibOneOneStack_eq (a : Fin 2 × Fin 2) :
    fibOneOneStack a = complexOfGolden (fibOneOneStackGolden a) := by
  have h : fibOneOneStack a = complexOfGolden (mulGoldenTensor fibOneGolden fibOneGolden a) :=
    mulTensor_complexOfGolden fibOneGolden fibOneGolden a
  rw [h, mulGoldenTensor_eq_fibOneOneStackGolden]

/-- The inverse change of bond coordinates of `1 ⊗ 1`: its first 2 columns are the
sitewise right intertwiner onto the target block, the remaining 2 columns span the joint
kernel of the letters (data file §3.1). -/
def fibOneOneGaugeInvGolden : Matrix (Fin 4) (Fin 4) GoldenInt :=
  !![⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]

/-- The change of bond coordinates of `1 ⊗ 1` (data file §3.1). -/
def fibOneOneGaugeGolden : Matrix (Fin 4) (Fin 4) GoldenInt :=
  !![⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]

theorem fibOneOneGauge_mul_inv : fibOneOneGaugeGolden * fibOneOneGaugeInvGolden = 1 := by
  decide_sparse

theorem fibOneOneGaugeInv_mul : fibOneOneGaugeInvGolden * fibOneOneGaugeGolden = 1 := by
  decide_sparse

/-- The letters of the stacked product tensor of `1 ⊗ 1` in the block coordinates: block
diagonal, with the target block in the leading diagonal block and 2 one-by-one zero blocks
(data file §3.1). -/
def fibOneOneConjGolden : Fin 2 × Fin 2 → Matrix (Fin 4) (Fin 4) GoldenInt
  | (0, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (0, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]

/-- Every letter of the stacked product tensor of `1 ⊗ 1` carries the adapted basis into itself
block by block. -/
theorem fibOneOneStack_mul_gaugeInv (i : Fin 2 × Fin 2) :
    fibOneOneStackGolden i * fibOneOneGaugeInvGolden =
      fibOneOneGaugeInvGolden * fibOneOneConjGolden i := by
  revert i
  decide_sparse

private theorem fibOneOne_matched (i : Fin 2 × Fin 2) (p q : Fin 2) :
    fibOneOneConjGolden i (unitCoord 2 2 ⟨Sum.inl oneSlotMem, p⟩)
      (unitCoord 2 2 ⟨Sum.inl oneSlotMem, q⟩) = fibOneGolden i p q := by
  revert i
  revert p q
  decide +kernel

private theorem fibOneOne_unmatched (i : Fin 2 × Fin 2) (t : Fin 2) (p q : Fin 1) :
    fibOneOneConjGolden i (unitCoord 2 2 ⟨Sum.inr t, p⟩)
      (unitCoord 2 2 ⟨Sum.inr t, q⟩) = 0 := by
  revert i t p q
  decide +kernel

private theorem fibOneOne_offDiagonal (i : Fin 2 × Fin 2)
    (x y : BlockSpace (fun _ : Unit => 2) oneSlot 2) (h : x.1 ≠ y.1) :
    fibOneOneConjGolden i (unitCoord 2 2 x) (unitCoord 2 2 y) = 0 := by
  revert i x y
  decide +kernel

/-- **The multi-block asymmetric compression datum of `1 ⊗ 1`** (P5 note, Theorem 7.7,
clauses (i)-(iii); data file §3.1): the stacked product compresses onto the single block
`fibOne` with `z = 2` zero slots. -/
def fibOneOne_compression :
    MultiBlockCompression fibOneOneStack oneSlot (fun _ : Unit => fibOne) :=
  MultiBlockCompression.ofGolden 2 (unitOrd 2) (unitCoord 2 2) fibOneOneStackGolden
    fibOneOneStack_eq (fun _ => fibOneGolden) (fun _ _ => rfl) fibOneOneGaugeGolden
    fibOneOneGaugeInvGolden fibOneOneGauge_mul_inv fibOneOneGaugeInv_mul fibOneOneConjGolden
    fibOneOneStack_mul_gaugeInv
    (fun i => MultiBlockCompression.triangular_of_offDiag (by exact fibOneOne_offDiagonal i))
    (fun i s _ p q => by cases s; exact fibOneOne_matched i p q)
    (by exact fibOneOne_unmatched)

/-- **The remainder of the compression of `1 ⊗ 1` vanishes**: the extension splits (data file
§3.1). -/
theorem fibOneOne_remainder_eq_zero (i : Fin 2 × Fin 2) :
    fibOneOne_compression.remainder i = 0 := by
  unfold fibOneOne_compression
  exact MultiBlockCompression.remainder_ofRing fibOneOne_offDiagonal i

/-- **The admissibility projector is idempotent**, `O_1 O_1 = O_1`, as an identity of periodic
operators at every positive system size (data file §2, §3.1). -/
theorem fibOne_mul_fibOne (L : ℕ) (hL : 0 < L) :
    MPOTensor.mpo fibOne L * MPOTensor.mpo fibOne L = MPOTensor.mpo fibOne L := by
  have h := MPOTensor.mpo_mul_eq_sum_of_multiBlockCompression (C := fun _ : Unit => fibOne)
    fibOneOne_compression L hL
  rwa [Finset.sum_singleton] at h

/-! ### The projector times the `τ` family -/

/-- The stacked product tensor of `1 ⊗ τ`, of bond dimension 6 (data file §3.2). -/
def fibOneTauStack : MPOTensor 2 6 := MPOTensor.mulTensor fibOne fibTau

/-- The golden matrices of the stacked product tensor of `1 ⊗ τ`, in the bond order of
`finProdFinEquiv` (data file §3.2). -/
def fibOneTauStackGolden : Fin 2 × Fin 2 → Matrix (Fin 6) (Fin 6) GoldenInt
  | (0, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (0, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, -1, 0⟩]

/-- The stacked letters over the golden integers are the recorded ones. -/
theorem mulGoldenTensor_eq_fibOneTauStackGolden : ∀ b, mulGoldenTensor fibOneGolden fibTauGolden b =
    fibOneTauStackGolden b := by
  decide_sparse

theorem fibOneTauStack_eq (a : Fin 2 × Fin 2) :
    fibOneTauStack a = complexOfGolden (fibOneTauStackGolden a) := by
  have h : fibOneTauStack a = complexOfGolden (mulGoldenTensor fibOneGolden fibTauGolden a) :=
    mulTensor_complexOfGolden fibOneGolden fibTauGolden a
  rw [h, mulGoldenTensor_eq_fibOneTauStackGolden]

/-- The inverse change of bond coordinates of `1 ⊗ τ`: its first 3 columns are the
sitewise right intertwiner onto the target block, the remaining 3 columns span the joint
kernel of the letters (data file §3.2). -/
def fibOneTauGaugeInvGolden : Matrix (Fin 6) (Fin 6) GoldenInt :=
  !![⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, -2, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, -3, 0, -2⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 1⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩]

/-- The change of bond coordinates of `1 ⊗ τ` (data file §3.2). -/
def fibOneTauGaugeGolden : Matrix (Fin 6) (Fin 6) GoldenInt :=
  !![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩, ⟨1, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]

theorem fibOneTauGauge_mul_inv : fibOneTauGaugeGolden * fibOneTauGaugeInvGolden = 1 := by
  decide_sparse

theorem fibOneTauGaugeInv_mul : fibOneTauGaugeInvGolden * fibOneTauGaugeGolden = 1 := by
  decide_sparse

/-- The letters of the stacked product tensor of `1 ⊗ τ` in the block coordinates: block
diagonal, with the target block in the leading diagonal block and 3 one-by-one zero blocks
(data file §3.2). -/
def fibOneTauConjGolden : Fin 2 × Fin 2 → Matrix (Fin 6) (Fin 6) GoldenInt
  | (0, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (0, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]

/-- Every letter of the stacked product tensor of `1 ⊗ τ` carries the adapted basis into itself
block by block. -/
theorem fibOneTauStack_mul_gaugeInv (i : Fin 2 × Fin 2) :
    fibOneTauStackGolden i * fibOneTauGaugeInvGolden =
      fibOneTauGaugeInvGolden * fibOneTauConjGolden i := by
  revert i
  decide_sparse

private theorem fibOneTau_matched (i : Fin 2 × Fin 2) (p q : Fin 3) :
    fibOneTauConjGolden i (unitCoord 3 3 ⟨Sum.inl oneSlotMem, p⟩)
      (unitCoord 3 3 ⟨Sum.inl oneSlotMem, q⟩) = fibTauGolden i p q := by
  revert i
  revert p q
  decide +kernel

private theorem fibOneTau_unmatched (i : Fin 2 × Fin 2) (t : Fin 3) (p q : Fin 1) :
    fibOneTauConjGolden i (unitCoord 3 3 ⟨Sum.inr t, p⟩)
      (unitCoord 3 3 ⟨Sum.inr t, q⟩) = 0 := by
  revert i t p q
  decide +kernel

private theorem fibOneTau_offDiagonal (i : Fin 2 × Fin 2)
    (x y : BlockSpace (fun _ : Unit => 3) oneSlot 3) (h : x.1 ≠ y.1) :
    fibOneTauConjGolden i (unitCoord 3 3 x) (unitCoord 3 3 y) = 0 := by
  revert i x y
  decide +kernel

/-- **The multi-block asymmetric compression datum of `1 ⊗ τ`** (P5 note, Theorem 7.7,
clauses (i)-(iii); data file §3.2): the stacked product compresses onto the single block
`fibTau` with `z = 3` zero slots. -/
def fibOneTau_compression :
    MultiBlockCompression fibOneTauStack oneSlot (fun _ : Unit => fibTau) :=
  MultiBlockCompression.ofGolden 3 (unitOrd 3) (unitCoord 3 3) fibOneTauStackGolden
    fibOneTauStack_eq (fun _ => fibTauGolden) (fun _ _ => rfl) fibOneTauGaugeGolden
    fibOneTauGaugeInvGolden fibOneTauGauge_mul_inv fibOneTauGaugeInv_mul fibOneTauConjGolden
    fibOneTauStack_mul_gaugeInv
    (fun i => MultiBlockCompression.triangular_of_offDiag (by exact fibOneTau_offDiagonal i))
    (fun i s _ p q => by cases s; exact fibOneTau_matched i p q)
    (by exact fibOneTau_unmatched)

/-- **The remainder of the compression of `1 ⊗ τ` vanishes**: the extension splits (data file
§3.2). -/
theorem fibOneTau_remainder_eq_zero (i : Fin 2 × Fin 2) :
    fibOneTau_compression.remainder i = 0 := by
  unfold fibOneTau_compression
  exact MultiBlockCompression.remainder_ofRing fibOneTau_offDiagonal i

/-- **The admissibility projector is a left unit on the `τ` family**, `O_1 O_τ = O_τ`, as an
identity of periodic operators at every positive system size (data file §2, §3.2). -/
theorem fibOne_mul_fibTau (L : ℕ) (hL : 0 < L) :
    MPOTensor.mpo fibOne L * MPOTensor.mpo fibTau L = MPOTensor.mpo fibTau L := by
  have h := MPOTensor.mpo_mul_eq_sum_of_multiBlockCompression (C := fun _ : Unit => fibTau)
    fibOneTau_compression L hL
  rwa [Finset.sum_singleton] at h

/-! ### The `τ` family times the projector -/

/-- The stacked product tensor of `τ ⊗ 1`, of bond dimension 6 (data file §3.3). -/
def fibTauOneStack : MPOTensor 2 6 := MPOTensor.mulTensor fibTau fibOne

/-- The golden matrices of the stacked product tensor of `τ ⊗ 1`, in the bond order of
`finProdFinEquiv` (data file §3.3). -/
def fibTauOneStackGolden : Fin 2 × Fin 2 → Matrix (Fin 6) (Fin 6) GoldenInt
  | (0, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (0, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩]

/-- The stacked letters over the golden integers are the recorded ones. -/
theorem mulGoldenTensor_eq_fibTauOneStackGolden : ∀ b, mulGoldenTensor fibTauGolden fibOneGolden b =
    fibTauOneStackGolden b := by
  decide_sparse

theorem fibTauOneStack_eq (a : Fin 2 × Fin 2) :
    fibTauOneStack a = complexOfGolden (fibTauOneStackGolden a) := by
  have h : fibTauOneStack a = complexOfGolden (mulGoldenTensor fibTauGolden fibOneGolden a) :=
    mulTensor_complexOfGolden fibTauGolden fibOneGolden a
  rw [h, mulGoldenTensor_eq_fibTauOneStackGolden]

/-- The inverse change of bond coordinates of `τ ⊗ 1`: its first 3 columns are the
sitewise right intertwiner onto the target block, the remaining 3 columns span the joint
kernel of the letters (data file §3.3). -/
def fibTauOneGaugeInvGolden : Matrix (Fin 6) (Fin 6) GoldenInt :=
  !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
     ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 1, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩]

/-- The change of bond coordinates of `τ ⊗ 1` (data file §3.3). -/
def fibTauOneGaugeGolden : Matrix (Fin 6) (Fin 6) GoldenInt :=
  !![⟨1, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩;
     ⟨-1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩;
     ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩]

theorem fibTauOneGauge_mul_inv : fibTauOneGaugeGolden * fibTauOneGaugeInvGolden = 1 := by
  decide_sparse

theorem fibTauOneGaugeInv_mul : fibTauOneGaugeInvGolden * fibTauOneGaugeGolden = 1 := by
  decide_sparse

/-- The letters of the stacked product tensor of `τ ⊗ 1` in the block coordinates: block
diagonal, with the target block in the leading diagonal block and 3 one-by-one zero blocks
(data file §3.3). -/
def fibTauOneConjGolden : Fin 2 × Fin 2 → Matrix (Fin 6) (Fin 6) GoldenInt
  | (0, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (0, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 0) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | (1, 1) =>
    !![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩;
       ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]

/-- Every letter of the stacked product tensor of `τ ⊗ 1` carries the adapted basis into itself
block by block. -/
theorem fibTauOneStack_mul_gaugeInv (i : Fin 2 × Fin 2) :
    fibTauOneStackGolden i * fibTauOneGaugeInvGolden =
      fibTauOneGaugeInvGolden * fibTauOneConjGolden i := by
  revert i
  decide_sparse

private theorem fibTauOne_matched (i : Fin 2 × Fin 2) (p q : Fin 3) :
    fibTauOneConjGolden i (unitCoord 3 3 ⟨Sum.inl oneSlotMem, p⟩)
      (unitCoord 3 3 ⟨Sum.inl oneSlotMem, q⟩) = fibTauGolden i p q := by
  revert i
  revert p q
  decide +kernel

private theorem fibTauOne_unmatched (i : Fin 2 × Fin 2) (t : Fin 3) (p q : Fin 1) :
    fibTauOneConjGolden i (unitCoord 3 3 ⟨Sum.inr t, p⟩)
      (unitCoord 3 3 ⟨Sum.inr t, q⟩) = 0 := by
  revert i t p q
  decide +kernel

private theorem fibTauOne_offDiagonal (i : Fin 2 × Fin 2)
    (x y : BlockSpace (fun _ : Unit => 3) oneSlot 3) (h : x.1 ≠ y.1) :
    fibTauOneConjGolden i (unitCoord 3 3 x) (unitCoord 3 3 y) = 0 := by
  revert i x y
  decide +kernel

/-- **The multi-block asymmetric compression datum of `τ ⊗ 1`** (P5 note, Theorem 7.7,
clauses (i)-(iii); data file §3.3): the stacked product compresses onto the single block
`fibTau` with `z = 3` zero slots. -/
def fibTauOne_compression :
    MultiBlockCompression fibTauOneStack oneSlot (fun _ : Unit => fibTau) :=
  MultiBlockCompression.ofGolden 3 (unitOrd 3) (unitCoord 3 3) fibTauOneStackGolden
    fibTauOneStack_eq (fun _ => fibTauGolden) (fun _ _ => rfl) fibTauOneGaugeGolden
    fibTauOneGaugeInvGolden fibTauOneGauge_mul_inv fibTauOneGaugeInv_mul fibTauOneConjGolden
    fibTauOneStack_mul_gaugeInv
    (fun i => MultiBlockCompression.triangular_of_offDiag (by exact fibTauOne_offDiagonal i))
    (fun i s _ p q => by cases s; exact fibTauOne_matched i p q)
    (by exact fibTauOne_unmatched)

/-- **The remainder of the compression of `τ ⊗ 1` vanishes**: the extension splits (data file
§3.3). -/
theorem fibTauOne_remainder_eq_zero (i : Fin 2 × Fin 2) :
    fibTauOne_compression.remainder i = 0 := by
  unfold fibTauOne_compression
  exact MultiBlockCompression.remainder_ofRing fibTauOne_offDiagonal i

/-- **The admissibility projector is a right unit on the `τ` family**, `O_τ O_1 = O_τ`, as an
identity of periodic operators at every positive system size (data file §2, §3.3). -/
theorem fibTau_mul_fibOne (L : ℕ) (hL : 0 < L) :
    MPOTensor.mpo fibTau L * MPOTensor.mpo fibOne L = MPOTensor.mpo fibTau L := by
  have h := MPOTensor.mpo_mul_eq_sum_of_multiBlockCompression (C := fun _ : Unit => fibTau)
    fibTauOne_compression L hL
  rwa [Finset.sum_singleton] at h

end FibonacciCompression
