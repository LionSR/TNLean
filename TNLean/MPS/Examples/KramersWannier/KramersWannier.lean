/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.Data.Matrix.Basis
public import QICLean.Algebra.Matrix.MatrixSingleSpan
public import QICLean.Kraus.Injectivity
public import TNLean.MPS.Examples.KramersWannier.KramersWannierTensor
public import TNLean.MPS.FundamentalTheorem.Compression.ExplicitGauge
public import TNLean.MPS.FundamentalTheorem.Compression.FusionTensors
public import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
public import TNLean.MPS.Operator.Product.OperatorProduct

/-!
# Kramers–Wannier fusion `D~² = 2^L (1 + η) T` on the periodic Ising chain

**Source.** Aasen, Mong, Fendley 2016 (arXiv:1601.07185), §"The duality defect",
`References/1601.07185/source/Ising-Defects.tex` lines 994–1000: the duality-defect kernel
`⟨h'| D_σ |h⟩ = 2^{-L/2} (-1)^{∑_j (h_{j-1} + h_j) h'_{j-1/2}}` from the lattice to the dual
lattice; lines 1033–1039 and 1051–1056 (Eq. `fusionalgebra`): its square is
`D_σ² = 1 + D_ψ`, with `D_ψ` the spin flip. Seiberg, Shao 2023 (arXiv:2307.02534),
§"Non-invertible lattice translation of the transverse-field Ising model",
`References/2307.02534/source/Majoranadraft.tex` lines 2431–2437 (Eq. `noninvexplicit`): a
translation-invariant Kramers–Wannier operator `D` on one lattice;
lines 2468–2474 (Eq. `noninvfusion`): `D² = (1 + η) T / 2`, with `T` the lattice translation.

**Formalized here.** The unnormalized duality kernel on a periodic chain of `L` qubits,
`⟨s'| D~ |s⟩ = ∏_j (-1)^{s'_j (s_j + s_{j+1})}`, is the periodic trace of a bond-dimension-two
matrix product operator `W` (`kwTensor`); this is the source kernel with the factor `2^{-L/2}`
dropped and the dual site `j + 1/2` identified with the site `j`. Squaring gives, at the level of
the periodic operator, `D~² = 2^L (1 + η) T` where `η = ∏_j X_j` is the global spin flip and `T`
is the one-site left translation. Both `T` and `η T` are bond-dimension-two matrix product
operators whose four letters are literally the four matrix units of `M_2(ℂ)` (`shiftTensor`,
`flipShiftTensor`), hence normal already at word length one.

The stacked tensor `kwSquare` (bond dimension four, generating `D~²`) compresses, after an
explicit change of bond coordinates with a half-integer gauge matrix, onto the direct sum of
`2 · shiftTensor` and `2 · flipShiftTensor`: the conjugated letters are block *diagonal*, so
there are no left-over zero slots (`z = 0`) and the compression is genuinely split, with a
biorthogonal sitewise intertwiner pair for each of the two blocks.

For `L > 0`, the raw square acts as `2^{L+1} T` on the spin-flip-even subspace and
as zero on the spin-flip-odd subspace. The two virtual targets are translation and
flipped translation, not the physical even and odd subspaces.

Normalizations. Aasen–Mong–Fendley keep the factor `2^{-L/2}` and retain the primal and dual
lattices, so their square is `1 + D_ψ` with no translation. With the single-lattice convention
here, rescaling the raw kernel by `2^{-L/2}` gives square `(1 + η) T`. Seiberg–Shao instead use
the partial-isometry normalization `D² = (1 + η) T / 2`, corresponding at the level of this
square relation to rescaling the raw kernel by `2^{-(L+1)/2}`; their Pauli labels are exchanged
relative to ours, so their `η = ∏_j Z_j` is the spin flip written here as `∏_j X_j`.
Their underlying Majorana translations are invertible; the non-invertible operator in that
equation acts on the bosonic Ising chain.

## Main definitions

* `KWExample.kwTensor`: the bond-two duality kernel `W` (defined in
  `TNLean.MPS.Examples.KramersWannier.KramersWannierTensor`).
* `KWExample.shiftTensor`, `KWExample.flipShiftTensor`: the bond-two matrix-unit tensors
  generating the translation `T` and the flipped translation `η T` (defined in
  `TNLean.MPS.Examples.KramersWannier.KramersWannierTensor`).
* `KWExample.kwSquare`: the stacked product tensor `B^{s's} = ∑_m W^{s'm} ⊗ W^{ms}` of bond
  dimension four.
* `KWExample.kwSquareTargets`: the two weighted targets `2 · T` and `2 · η T`.

## Main results

* `KWExample.shiftMPS_isNormal`, `KWExample.flipShiftMPS_isNormal`: the two target blocks are
  normal already at word length one.
* `KWExample.kwSquare_compression`: the multi-block asymmetric compression datum, with `z = 0`.
* `KWExample.kwSquare_trace_evalWord`: the word-trace identity
  `tr(D~²)^w = 2^{|w|} (tr(T^w) + tr((η T)^w))`.
* `KWExample.kwSquare_dim_eq`: the dimension count `4 = 2 + 2 + 0`.
* `KWExample.kwSquare_remainder_eq_zero`: the remainder of the compression vanishes identically
  (the extension splits).
* `KWExample.kwSquare_mul_right`, `KWExample.left_mul_kwSquare`: the explicit sitewise
  intertwiner identities of the split case.

## References

- [arXiv:1601.07185](https://arxiv.org/abs/1601.07185) -- D. Aasen, R. S. K. Mong, P. Fendley,
  *Topological defects on the lattice I: The Ising model*
- [arXiv:2307.02534](https://arxiv.org/abs/2307.02534) -- N. Seiberg, S.-H. Shao,
  *Majorana chain and Ising model -- (non-invertible) translations, anomalies, and emanant
  symmetries*

## Provenance

The explicit tensor, gauge, and compression data were first recorded in
`Notes/OpenProblemsTN/checks/p5_more_examples_data.md`, §1, lines 39–150, and the compression
datum instantiates Theorem 7.7 (`thm:p5-asymmetric-compression`) of
`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, lines 495–569 (the
"construction note" of the declaration docstrings); these are verification records, not the
source.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker

namespace KWExample

open MPSTensor

/-! ### Normality of the two target blocks -/

/-- **The translation tensor is normal.** Its four letters are already the four matrix units of
`M_2(ℂ)` (construction note, §1.2). -/
theorem shiftMPS_isNormal : Kraus.IsNormal shiftTensor :=
  isNormal_of_complexOfRing_letter_eq_smul_single (Int.castRingHom ℂ) shiftIntTensor one_ne_zero
    (fun a => (one_smul ℂ _).symm) ![![(0, 0), (1, 0)], ![(0, 1), (1, 1)]] (fun _ _ => 1)
    (fun _ _ => by simp) (by decide)

/-- **The flipped-translation tensor is normal.** Its four letters are already the four matrix
units of `M_2(ℂ)` (construction note, §1.2). -/
theorem flipShiftMPS_isNormal : Kraus.IsNormal flipShiftTensor :=
  isNormal_of_complexOfRing_letter_eq_smul_single (Int.castRingHom ℂ) flipShiftIntTensor one_ne_zero
    (fun a => (one_smul ℂ _).symm) ![![(1, 0), (0, 0)], ![(1, 1), (0, 1)]] (fun _ _ => 1)
    (fun _ _ => by simp) (by decide)

/-! ### The stacked tensor of the square of the duality -/

/-- The stacked product tensor of `Dtilde^2`, of bond dimension four (construction note, §1.3). -/
def kwSquare : MPOTensor 2 4 := MPOTensor.mulTensor kwTensor kwTensor

/-! ### The two target blocks and the fusion tensors -/

/-- The slots of the compression: the translation and flipped-translation targets. -/
abbrev kwSquareSlots : Finset (Fin 2) := Finset.univ

/-- The bond dimension of each of the two slots. -/
abbrev kwSquareBlockDim : Fin 2 → ℕ := fun _ => 2

/-- The two target blocks: twice the translation tensor, and twice the flipped-translation
tensor (construction note, §1.3: `C_1 = 2T`, `C_2 = 2ηT`). -/
def kwSquareTargets : (s : Fin 2) → MPOTensor 2 (kwSquareBlockDim s)
  | 0 => (2 : ℂ) • shiftTensor
  | 1 => (2 : ℂ) • flipShiftTensor

private theorem complexOfInt_two_smul {m n : Type*} (M : Matrix m n ℤ) :
    complexOfInt ((2 : ℤ) • M) = (2 : ℂ) • complexOfInt M := by
  simpa using complexOfInt_zsmul 2 M

/-- The integer entries of the two target blocks. -/
def kwSquareTargetsInt :
    (s : Fin 2) → Fin 2 × Fin 2 → Matrix (Fin (kwSquareBlockDim s)) (Fin (kwSquareBlockDim s)) ℤ
  | 0 => fun a => (2 : ℤ) • shiftIntTensor a
  | 1 => fun a => (2 : ℤ) • flipShiftIntTensor a

theorem kwSquareTargets_eq (s : Fin 2) (a : Fin 2 × Fin 2) :
    kwSquareTargets s a = complexOfInt (kwSquareTargetsInt s a) := by
  fin_cases s
  · change (2 : ℂ) • complexOfInt (shiftIntTensor a) = _
    exact (complexOfInt_two_smul _).symm
  · change (2 : ℂ) • complexOfInt (flipShiftIntTensor a) = _
    exact (complexOfInt_two_smul _).symm

/-- The integer numerators `2 W_1`, `2 W_2` of the compressions out of the bond space
(construction note, §1.3). -/
def kwSquareLeftInt : Fin 2 → Matrix (Fin 2) (Fin 4) ℤ
  | 0 => !![1, 0, 1, 0; 0, 1, 0, -1]
  | 1 => !![1, 0, -1, 0; 0, 1, 0, 1]

/-- The integer entries of the compressions `V_1`, `V_2` into the bond space (construction note,
§1.3). -/
def kwSquareRightInt : Fin 2 → Matrix (Fin 4) (Fin 2) ℤ
  | 0 => !![1, 0; 0, 1; 1, 0; 0, -1]
  | 1 => !![1, 0; 0, 1; -1, 0; 0, 1]

/-! ### The compression datum -/

/-- **The multi-block asymmetric compression datum of the Kramers–Wannier square**
(construction note,
Theorem 7.7, clauses (i)–(iii)). There are no zero slots: `D~²` is fully split into `2T` and
`2ηT`. -/
def kwSquare_compression : MultiBlockCompression kwSquare kwSquareSlots kwSquareTargets :=
  .ofRingFusionTensors (Int.castRingHom ℂ) 0 rfl (mulIntTensor kwIntTensor kwIntTensor)
    (mulTensor_complexOfRing _ _ _) kwSquareTargetsInt kwSquareTargets_eq kwSquareRightInt
    kwSquareLeftInt 2 (by norm_num) (by decide) (by decide)

/-! ### Consequences -/

/-- **The word-trace identity `D~² = 2^L (1 + η) T`** at the level of traces
(construction note, §1.3). -/
theorem kwSquare_trace_evalWord (w : List (Fin 2 × Fin 2)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord kwSquare w) =
      (2 : ℂ) ^ w.length * (Matrix.trace (Kraus.evalWord shiftTensor w) +
        Matrix.trace (Kraus.evalWord flipShiftTensor w)) := by
  have h := kwSquare_compression.trace_evalWord_eq_sum w hw
  rw [show kwSquareSlots = Finset.univ from rfl, Fin.sum_univ_two] at h
  have hweighted : ∀ T : MPOTensor 2 2,
      Matrix.trace (Kraus.evalWord (fun i => (2 : ℂ) • T i) w) =
        (2 : ℂ) ^ w.length * Matrix.trace (Kraus.evalWord T w) := by
    intro T
    rw [Kraus.evalWord_smul, Matrix.trace_smul, smul_eq_mul]
  have h0 : Matrix.trace (Kraus.evalWord (kwSquareTargets 0) w) =
      (2 : ℂ) ^ w.length * Matrix.trace (Kraus.evalWord shiftTensor w) :=
    hweighted shiftTensor
  have h1 : Matrix.trace (Kraus.evalWord (kwSquareTargets 1) w) =
      (2 : ℂ) ^ w.length * Matrix.trace (Kraus.evalWord flipShiftTensor w) :=
    hweighted flipShiftTensor
  rw [h, h0, h1]
  ring

/-- **The dimension count**: `4 = 2 + 2 + 0` (construction note, Theorem 7.7(vii)). -/
theorem kwSquare_dim_eq : (4 : ℕ) = ∑ s ∈ kwSquareSlots, kwSquareBlockDim s + 0 :=
  kwSquare_compression.dim_eq

/-! ### The explicit compression pair and the vanishing remainder -/

/-- The compressions `W_1 = (1/2)[[1,0,1,0],[0,1,0,-1]]` and `W_2 = (1/2)[[1,0,-1,0],[0,1,0,1]]`
out of the bond space (construction note, §1.3). -/
def kwSquareLeft (s : Fin 2) : Matrix (Fin 2) (Fin 4) ℂ :=
  (2 : ℂ)⁻¹ • complexOfInt (kwSquareLeftInt s)

/-- The compressions `V_1 = [[1,0],[0,1],[1,0],[0,-1]]` and `V_2 = [[1,0],[0,1],[-1,0],[0,1]]`
into the bond space (construction note, §1.3). -/
def kwSquareRight (s : Fin 2) : Matrix (Fin 4) (Fin 2) ℂ := complexOfInt (kwSquareRightInt s)

theorem kwSquare_left_eq (s : Fin 2) :
    kwSquare_compression.left ⟨s, Finset.mem_univ s⟩ = kwSquareLeft s :=
  (MultiBlockCompression.left_ofFusionTensors _).trans (by simp [kwSquareLeft])

theorem kwSquare_right_eq (s : Fin 2) :
    kwSquare_compression.right ⟨s, Finset.mem_univ s⟩ = kwSquareRight s :=
  MultiBlockCompression.right_ofFusionTensors _

/-- **The remainder of the compression vanishes identically.** The extension is fully split:
the stacked tensor is gauge equivalent to the direct sum of `2T` and `2ηT` (construction
note, §1.3). -/
theorem kwSquare_remainder_eq_zero (a : Fin 2 × Fin 2) : kwSquare_compression.remainder a = 0 :=
  MultiBlockCompression.remainder_ofFusionTensors a

/-! ### The sitewise intertwiners (the split case) -/

/-- **The right sitewise intertwiners** (construction note, §1.3): `B^{s's} V_1 = V_1 (2T)^{s's}`
and `B^{s's} V_2 = V_2 (2ηT)^{s's}`. -/
theorem kwSquare_mul_right (a : Fin 2 × Fin 2) (s : Fin 2) :
    kwSquare a * kwSquareRight s = kwSquareRight s * kwSquareTargets s a := by
  rw [← kwSquare_right_eq]
  exact kwSquare_compression.mul_right_of_remainder_eq_zero (kwSquare_remainder_eq_zero a) _

/-- **The left sitewise intertwiners** (construction note, §1.3): `W_1 B^{s's} = (2T)^{s's} W_1`
and `W_2 B^{s's} = (2ηT)^{s's} W_2`. -/
theorem left_mul_kwSquare (a : Fin 2 × Fin 2) (s : Fin 2) :
    kwSquareLeft s * kwSquare a = kwSquareTargets s a * kwSquareLeft s := by
  rw [← kwSquare_left_eq]
  exact kwSquare_compression.left_mul_of_remainder_eq_zero (kwSquare_remainder_eq_zero a) _

/-- `W_1 V_1 = W_2 V_2 = 1`: the biorthogonal normalisation of the sitewise intertwiner pairs. -/
theorem kwSquareLeft_mul_right (s : Fin 2) : kwSquareLeft s * kwSquareRight s = 1 := by
  rw [← kwSquare_left_eq, ← kwSquare_right_eq]
  exact kwSquare_compression.left_mul_right_self _

end KWExample
