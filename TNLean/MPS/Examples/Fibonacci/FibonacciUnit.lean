/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Fibonacci.Fibonacci
public import TNLean.MPS.Examples.Rings.GoldenRing
public import TNLean.MPS.FundamentalTheorem.Compression.FusionTensors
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
with the recorded number of zero slots, through fusion tensors with entries in `ℤ[σ]`, and every
extension splits.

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

/-- The fusion tensor of `1 ⊗ 1`, onto the target block (data file §3.1). -/
def fibOneOneRight : Matrix (Fin 4) (Fin 2) GoldenInt :=
  !![1, 0;
     0, 0;
     0, 0;
     0, 1]

/-- The compression map of `1 ⊗ 1` (data file §3.1). -/
def fibOneOneLeft : Matrix (Fin 2) (Fin 4) GoldenInt :=
  !![1, 1, 1, 0;
     0, 0, 0, 1]

/-- **The multi-block asymmetric compression datum of `1 ⊗ 1`** (P5 note, Theorem 7.7,
clauses (i)-(iii); data file §3.1): the stacked product compresses onto the single block
`fibOne` with `z = 2` zero slots, and the remainder vanishes. -/
def fibOneOne_compression :
    MultiBlockCompression fibOneOneStack oneSlot (fun _ : Unit => fibOne) :=
  .ofRingFusionTensors goldenToComplex 2 rfl (mulGoldenTensor fibOneGolden fibOneGolden)
    (mulTensor_complexOfGolden _ _) (fun _ => fibOneGolden) (fun _ _ => rfl)
    (fun _ => fibOneOneRight) (fun _ => fibOneOneLeft) 1 (by simp)
    (by decide_sparse) (by decide_sparse)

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

/-- The fusion tensor of `1 ⊗ τ`, onto the target block (data file §3.2). -/
def fibOneTauRight : Matrix (Fin 6) (Fin 3) GoldenInt :=
  !![1, 0, 0;
     0, 0, 0;
     0, 0, 0;
     0, 0, 0;
     0, 1, 0;
     0, 0, 1]

/-- The compression map of `1 ⊗ τ` (data file §3.2). -/
def fibOneTauLeft : Matrix (Fin 3) (Fin 6) GoldenInt :=
  !![1, ⟨0, 1, 0, -1⟩, ⟨1, 0, -1, 0⟩, 1, 0, 0;
     0, ⟨1, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, 0, 1, 0;
     0, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩, 0, 0, 1]

/-- **The multi-block asymmetric compression datum of `1 ⊗ τ`** (P5 note, Theorem 7.7,
clauses (i)-(iii); data file §3.2): the stacked product compresses onto the single block
`fibTau` with `z = 3` zero slots, and the remainder vanishes. -/
def fibOneTau_compression :
    MultiBlockCompression fibOneTauStack oneSlot (fun _ : Unit => fibTau) :=
  .ofRingFusionTensors goldenToComplex 3 rfl (mulGoldenTensor fibOneGolden fibTauGolden)
    (mulTensor_complexOfGolden _ _) (fun _ => fibTauGolden) (fun _ _ => rfl)
    (fun _ => fibOneTauRight) (fun _ => fibOneTauLeft) 1 (by simp)
    (by decide_sparse) (by decide_sparse)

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

/-- The fusion tensor of `τ ⊗ 1`, onto the target block (data file §3.3). -/
def fibTauOneRight : Matrix (Fin 6) (Fin 3) GoldenInt :=
  !![0, 0, 0;
     1, 0, 0;
     0, 1, 0;
     0, 0, 0;
     0, 0, 0;
     0, 0, 1]

/-- The compression map of `τ ⊗ 1` (data file §3.3). -/
def fibTauOneLeft : Matrix (Fin 3) (Fin 6) GoldenInt :=
  !![⟨1, 0, -1, 0⟩, 1, 0, 0, ⟨0, 0, -1, 0⟩, 0;
     ⟨0, 0, 0, 1⟩, 0, 1, 1, ⟨0, 0, 0, 1⟩, 0;
     ⟨-1, 0, 1, 0⟩, 0, 0, 0, ⟨0, 0, 1, 0⟩, 1]

/-- **The multi-block asymmetric compression datum of `τ ⊗ 1`** (P5 note, Theorem 7.7,
clauses (i)-(iii); data file §3.3): the stacked product compresses onto the single block
`fibTau` with `z = 3` zero slots, and the remainder vanishes. -/
def fibTauOne_compression :
    MultiBlockCompression fibTauOneStack oneSlot (fun _ : Unit => fibTau) :=
  .ofRingFusionTensors goldenToComplex 3 rfl (mulGoldenTensor fibTauGolden fibOneGolden)
    (mulTensor_complexOfGolden _ _) (fun _ => fibTauGolden) (fun _ _ => rfl)
    (fun _ => fibTauOneRight) (fun _ => fibTauOneLeft) 1 (by simp)
    (by decide_sparse) (by decide_sparse)

/-- **The admissibility projector is a right unit on the `τ` family**, `O_τ O_1 = O_τ`, as an
identity of periodic operators at every positive system size (data file §2, §3.3). -/
theorem fibTau_mul_fibOne (L : ℕ) (hL : 0 < L) :
    MPOTensor.mpo fibTau L * MPOTensor.mpo fibOne L = MPOTensor.mpo fibTau L := by
  have h := MPOTensor.mpo_mul_eq_sum_of_multiBlockCompression (C := fun _ : Unit => fibTau)
    fibTauOne_compression L hL
  rwa [Finset.sum_singleton] at h

end FibonacciCompression
