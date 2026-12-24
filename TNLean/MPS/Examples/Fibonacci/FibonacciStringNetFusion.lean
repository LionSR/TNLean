/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Fibonacci.FibonacciStringNetUnit
public import TNLean.MPS.FundamentalTheorem.Compression.FlagGauge
import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace

/-!
# Fibonacci string-net: fusion rules on both edge labels

**Source.** Bultinck, Mariën, Williamson, Sahinoglu, Haegeman and Verstraete 2017
(arXiv:1511.08090), Appendix D.1.1, `References/1511.08090/AnyonsPEPS.tex` line 1268: the blocks
`B_1`, `B_τ` of the string-net operator tensor `G^{abc}_{def} √(v_a v_b v_c v_d)`
(lines 1257–1267) satisfy the Fibonacci fusion rules.

**Formalized here.** The compression datum of `τ ⊗ τ` of the extended F-symbol blocks on the sixteen
letters, in a basis that begins with the fusion tensors of `Fibonacci.lean`, with a nonzero
nilpotent remainder at edge label `1`; the Fibonacci fusion rules of the extended blocks; and,
through the diagonal bond similarity `mpo_fibStringNetTensor`, the source's fusion rules for its
tensor on the full alphabet of four physical letters (plaquette, edge label) per site, stated as an
instance of `MPOTensor.IsMPOFusionAlgebra` with the table `fibNim`.

## Main definitions

* `FibonacciCompression.fibTauTauFull_compression`: the compression datum of `τ ⊗ τ`.

## Main results

* `FibonacciCompression.isMPOFusionAlgebra_fibBlockFull`: the extended blocks satisfy the
  Fibonacci fusion rules.
* `FibonacciCompression.isMPOFusionAlgebra_fibStringNetTensor`: the source's blocks satisfy the
  Fibonacci fusion rules on both edge labels.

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

/-- The golden letters of the extended blocks, indexed by the label. -/
def fibBlockFullGolden : (s : Fin 2) → Fin 4 × Fin 4 →
    Matrix (Fin (fibBlockDim s)) (Fin (fibBlockDim s)) GoldenInt
  | 0 => fibOneFullGolden
  | 1 => fibTauFullGolden

theorem fibBlockFull_eq (s : Fin 2) (a : Fin 4 × Fin 4) :
    fibBlockFull s a = complexOfGolden (fibBlockFullGolden s a) := by
  fin_cases s <;> rfl

/-- A basis of the bond space of `τ ⊗ τ` adapted to its invariant flag: the
fusion tensors `V_1` and `V_τ` followed by a basis of the joint kernel of the letters at edge
label `τ` (columns). -/
def fibTauTauFlagBasis : Matrix (Fin 9) (Fin 9) GoldenInt :=
  !![0, 0, 0, 0, 0, 0, ⟨1, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, 1;
     ⟨0, 1, 0, 1⟩, 0, 0, 0, 0, 0, 0, 0, ⟨0, -2, 0, -1⟩;
     0, 0, ⟨-1, 0, -1, 0⟩, 0, 0, 0, 0, ⟨0, -1, 0, 0⟩, ⟨0, 0, 1, 0⟩;
     0, ⟨0, 1, 0, 0⟩, 0, 0, ⟨0, -1, 0, -1⟩, -1, ⟨0, -1, 0, -1⟩, 0, ⟨0, -1, 0, -1⟩;
     0, 0, 0, 0, 0, ⟨0, 2, 0, 1⟩, 0, ⟨0, -1, 0, -1⟩, ⟨2, 0, 1, 0⟩;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, ⟨-1, 0, -1, 0⟩, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 1, 0, 0, 0, 1]

/-- The inverse of `fibTauTauFlagBasis`. -/
def fibTauTauFlagBasisInv : Matrix (Fin 9) (Fin 9) GoldenInt :=
  !![⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, 0, 0, ⟨1, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, -1, 0, 0;
     0, 0, 0, ⟨0, 0, 0, 1⟩, 0, ⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, 0, ⟨0, 0, 1, 0⟩;
     ⟨1, 0, -2, 0⟩, 0, ⟨0, 0, -1, 0⟩, 0, ⟨-1, 0, 2, 0⟩, ⟨0, 0, 0, -1⟩, ⟨1, 0, -1, 0⟩, 0, 0;
     ⟨0, 0, 0, 1⟩, 0, 0, 0, ⟨0, 1, 0, -2⟩, ⟨1, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 0⟩, 0;
     ⟨-1, 0, 1, 0⟩, 0, 0, ⟨0, 0, 0, -1⟩, ⟨1, 0, -2, 0⟩, 0, 0, 0, ⟨1, 0, -1, 0⟩;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     ⟨0, 1, 0, 0⟩, 0, 0, 0, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, -1, 0, -1⟩, 0, 0;
     ⟨1, 0, -1, 0⟩, 0, 0, 0, ⟨-1, 0, 2, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩, 0, 0]

/-- The compression datum of `τ ⊗ τ` on the four physical letters, onto both extended blocks. -/
def fibTauTauFull_compression :
    MultiBlockCompression (MPOTensor.mulTensor fibTauFull fibTauFull) fibSlots fibBlockFull :=
  .ofRingFlag goldenToComplex 4 (Sum.elim (fun s => ![0, 2] s.val) fun t => 5 + t)
    (by decide +kernel) (by decide +kernel)
    (mulGoldenTensor fibTauFullGolden fibTauFullGolden) (mulTensor_complexOfGolden _ _)
    fibBlockFullGolden fibBlockFull_eq fibTauTauFlagBasisInv fibTauTauFlagBasis
    (by decide_sparse) (by decide_sparse)

/-- **The Fibonacci fusion rules of the extended blocks.** On the four physical letters
(plaquette, edge label), the periodic operators of the extended F-symbol blocks satisfy
`O_1 O_1 = O_1`, `O_1 O_τ = O_τ O_1 = O_τ` and `O_τ O_τ = O_1 + O_τ` at every positive length. -/
theorem isMPOFusionAlgebra_fibBlockFull : IsMPOFusionAlgebra fibBlockFull fibNim := by
  intro a b L hL
  match a, b with
  | 0, 0 =>
    simp only [fibBlockFull, fibNim, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
      Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_one, Nat.cast_zero, one_smul,
      zero_smul, add_zero]
    have h := mpo_mul_eq_sum_of_multiBlockCompression (C := fun _ : Unit => fibOneFull)
      fibOneOneFull_compression L hL
    rwa [Finset.sum_singleton] at h
  | 0, 1 =>
    simp only [fibBlockFull, fibNim, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_one, Nat.cast_zero, one_smul,
      zero_smul, zero_add]
    have h := mpo_mul_eq_sum_of_multiBlockCompression (C := fun _ : Unit => fibTauFull)
      fibOneTauFull_compression L hL
    rwa [Finset.sum_singleton] at h
  | 1, 0 =>
    simp only [fibBlockFull, fibNim, fibFusionMatrix, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_one, Nat.cast_zero, one_smul, zero_smul, zero_add]
    have h := mpo_mul_eq_sum_of_multiBlockCompression (C := fun _ : Unit => fibTauFull)
      fibTauOneFull_compression L hL
    rwa [Finset.sum_singleton] at h
  | 1, 1 =>
    have h := mpo_mul_eq_sum_of_multiBlockCompression (C := fibBlockFull)
      fibTauTauFull_compression L hL
    rw [show fibSlots = Finset.univ from rfl, Fin.sum_univ_two] at h
    simp only [fibNim, fibFusionMatrix, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_one, one_smul]
    exact h

/-- Source: arXiv:1511.08090, `AnyonsPEPS.tex` line 1268: the blocks `B_1`, `B_τ` of the
string-net operator tensor `G^{abc}_{def} √(v_a v_b v_c v_d)` satisfy the Fibonacci fusion rules,
on the full alphabet of four physical letters (plaquette, edge label) per site. This is
`isMPOFusionAlgebra_fibBlockFull` transported along `mpo_fibStringNetTensor`. -/
theorem isMPOFusionAlgebra_fibStringNetTensor :
    IsMPOFusionAlgebra fibStringNetTensor fibNim :=
  isMPOFusionAlgebra_fibBlockFull.of_mpo_eq_mul_mul (fun _ => 1) (fun _ => 1)
    (fun _ _ => Matrix.one_mul 1) fun a L _ => by
      rw [mpo_fibStringNetTensor, Matrix.one_mul, Matrix.mul_one]

end FibonacciCompression
