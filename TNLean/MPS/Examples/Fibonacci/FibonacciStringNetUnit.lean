/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Fibonacci.FibonacciGSymbol
public import TNLean.MPS.Examples.Fibonacci.FibonacciUnit
public import TNLean.MPS.FundamentalTheorem.Compression.FlagGauge
import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation

/-!
# Fibonacci string-net: the unit compressions on both edge labels

**Source.** Bultinck, Mariën, Williamson, Sahinoglu, Haegeman and Verstraete 2017
(arXiv:1511.08090), Appendix D.1.1, `References/1511.08090/AnyonsPEPS.tex` lines 1262–1268: the
blocks `B_1`, `B_τ` of the string-net operator tensor, on the physical letters (plaquette, edge
label), satisfy the Fibonacci fusion rules.

**Formalized here.** The compression data of the products `1 ⊗ 1`, `1 ⊗ τ` and `τ ⊗ 1` of the
extended F-symbol blocks `fibBlockFull` (`FibonacciGSymbol.lean`) on the sixteen letters of the
stacked tensors, in bases that begin with the fusion tensors of `FibonacciUnit.lean`. In these
bases the letters are block diagonal at edge label `τ` and block upper triangular at edge label
`1`. Every clause is decided over `ℤ[σ]`.

## Main definitions

* `FibonacciCompression.fibOneOneFull_compression`,
  `FibonacciCompression.fibOneTauFull_compression`,
  `FibonacciCompression.fibTauOneFull_compression`: the three unit compression data.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace FibonacciCompression

open GoldenInt MPSTensor MPOTensor

/-! ### Fusion of the extended blocks

The stacked products of the extended blocks compress in bases that begin with the fusion tensors
of `Fibonacci.lean` and `FibonacciUnit.lean`. At edge label `τ` the letters are block diagonal in
these bases; at edge label `1` they are block upper triangular, with the edge-label-`1` letters of
the target blocks on the diagonal and further entries only in the columns of the zero slots, so
the remainder no longer vanishes but the trace identity of the compression still holds. -/

/-- A basis of the bond space of `1 ⊗ 1` adapted to its invariant flag: the fusion tensor
followed by a basis of the joint kernel of the letters at edge label `τ` (columns). -/
def fibOneOneFlagBasis : Matrix (Fin 4) (Fin 4) GoldenInt :=
  !![1, 0, 1, 1;
     0, 0, -1, 0;
     0, 0, 0, -1;
     0, 1, 0, 0]

/-- The inverse of `fibOneOneFlagBasis`. -/
def fibOneOneFlagBasisInv : Matrix (Fin 4) (Fin 4) GoldenInt :=
  !![1, 1, 1, 0;
     0, 0, 0, 1;
     0, -1, 0, 0;
     0, 0, -1, 0]

/-- The compression datum of `1 ⊗ 1` on the four physical letters, with a nonzero nilpotent
remainder at edge label `1`. -/
def fibOneOneFull_compression :
    MultiBlockCompression (MPOTensor.mulTensor fibOneFull fibOneFull) oneSlot
      (fun _ : Unit => fibOneFull) :=
  .ofRingFlag goldenToComplex 2 (oneSlotPos 2) (by decide +kernel) (by decide +kernel)
    (mulGoldenTensor fibOneFullGolden fibOneFullGolden) (mulTensor_complexOfGolden _ _)
    (fun _ => fibOneFullGolden) (fun _ _ => rfl) fibOneOneFlagBasisInv fibOneOneFlagBasis
    (by decide_sparse) (by decide_sparse)

/-- A basis of the bond space of `1 ⊗ τ` adapted to its invariant flag: the fusion tensor
followed by a basis of the joint kernel of the letters at edge label `τ` (columns). -/
def fibOneTauFlagBasis : Matrix (Fin 6) (Fin 6) GoldenInt :=
  !![1, 0, 0, 1, 1, 1;
     0, 0, 0, ⟨0, -2, 0, -1⟩, 0, ⟨0, -3, 0, -2⟩;
     0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, -1, 0;
     0, 1, 0, 0, 0, ⟨0, 1, 0, 1⟩;
     0, 0, 1, 0, 0, -1]

/-- The inverse of `fibOneTauFlagBasis`. -/
def fibOneTauFlagBasisInv : Matrix (Fin 6) (Fin 6) GoldenInt :=
  !![1, ⟨0, 1, 0, -1⟩, ⟨1, 0, -1, 0⟩, 1, 0, 0;
     0, ⟨1, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, 0, 1, 0;
     0, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩, 0, 0, 1;
     0, 0, -1, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     0, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩, 0, 0, 0]

/-- The compression datum of `1 ⊗ τ` on the four physical letters, with a nonzero nilpotent
remainder at edge label `1`. -/
def fibOneTauFull_compression :
    MultiBlockCompression (MPOTensor.mulTensor fibOneFull fibTauFull) oneSlot
      (fun _ : Unit => fibTauFull) :=
  .ofRingFlag goldenToComplex 3 (oneSlotPos 3) (by decide +kernel) (by decide +kernel)
    (mulGoldenTensor fibOneFullGolden fibTauFullGolden) (mulTensor_complexOfGolden _ _)
    (fun _ => fibTauFullGolden) (fun _ _ => rfl) fibOneTauFlagBasisInv fibOneTauFlagBasis
    (by decide_sparse) (by decide_sparse)

/-- A basis of the bond space of `τ ⊗ 1` adapted to its invariant flag: the fusion tensor
followed by a basis of the joint kernel of the letters at edge label `τ` (columns). -/
def fibTauOneFlagBasis : Matrix (Fin 6) (Fin 6) GoldenInt :=
  !![0, 0, 0, 0, 1, 1;
     1, 0, 0, 0, 0, ⟨-1, 0, 1, 0⟩;
     0, 1, 0, 1, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩;
     0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, ⟨0, 0, 1, 0⟩, 0;
     0, 0, 1, 0, 0, ⟨1, 0, -1, 0⟩]

/-- The inverse of `fibTauOneFlagBasis`. -/
def fibTauOneFlagBasisInv : Matrix (Fin 6) (Fin 6) GoldenInt :=
  !![⟨1, 0, -1, 0⟩, 1, 0, 0, ⟨0, 0, -1, 0⟩, 0;
     ⟨0, 0, 0, 1⟩, 0, 1, 1, ⟨0, 0, 0, 1⟩, 0;
     ⟨-1, 0, 1, 0⟩, 0, 0, 0, ⟨0, 0, 1, 0⟩, 1;
     0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, ⟨1, 0, 1, 0⟩, 0;
     1, 0, 0, 0, ⟨-1, 0, -1, 0⟩, 0]

/-- The compression datum of `τ ⊗ 1` on the four physical letters, with a nonzero nilpotent
remainder at edge label `1`. -/
def fibTauOneFull_compression :
    MultiBlockCompression (MPOTensor.mulTensor fibTauFull fibOneFull) oneSlot
      (fun _ : Unit => fibTauFull) :=
  .ofRingFlag goldenToComplex 3 (oneSlotPos 3) (by decide +kernel) (by decide +kernel)
    (mulGoldenTensor fibTauFullGolden fibOneFullGolden) (mulTensor_complexOfGolden _ _)
    (fun _ => fibTauFullGolden) (fun _ _ => rfl) fibTauOneFlagBasisInv fibTauOneFlagBasis
    (by decide_sparse) (by decide_sparse)

end FibonacciCompression
