/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Z2Z2.AnomalousCondensationZ2Z2
public import TNLean.MPS.Examples.MultiBlock.OneSlotGauge
import QICLean.Algebra.Combinatorics.GeneralizeDecide

/-!
# Anomalous `ℤ/2 × ℤ/2` symmetry: the four non-split pair blocks of the condensation defect

**Source.** Construction of this development; no source prints these tensors.
Garre-Rubio, Lootens and Molnár (arXiv:2203.12563), Section "Examples of explicit MPSs and
MPO representations", subsubsection "Periodic boundary condition case",
`Papers/2203.12563/REsubmission.tex` lines 2202–2224, build periodic matrix product operator
representations of a finite group from a three-cocycle and print only the `ℤ/2` example
`U_g = ∏ CZ_{i,i+1} Z_i ∏ X_i`; Garre-Rubio and Schuch (arXiv:2405.00439), Section "The simplest
example", `Papers/2405.00439/MPU-DW.tex` lines 1123–1134, print only the CZX matrix product
unitary of `ℤ/2`. The `ℤ/2 × ℤ/2` tensors used here are built from the CZX letters and carry
the mixed (type-II) class `(-1)^{a_1 b_2 c_2}` of `H^3(ℤ/2 × ℤ/2, U(1))`.
The term *condensation defect* for the sum of the operators of a finite symmetry follows
Roumpedakis, Seifnashri and Shao (arXiv:2204.02407), Section "Higher gauging and condensation
defects", `References/2204.02407/source/condensation_draft.tex` lines 145–148, where it is the
sum over insertions of the symmetry defects; lines 1415–1417 of the same file note that for a
`ℤ/2` operator `U` the sum `P_+ = 1 + U` obeys `P_+ × P_+ = 2 P_+`.

**Formalized here.** The four pair blocks `M_g ⊗ M_h` with both `g, h ∈ {x, xy}`, the two
elements whose tensors carry the controlled-`Z` dressing, are the blocks in which the anomaly of
the `ℤ/2 × ℤ/2` symmetry shows. Each has bond dimension four and compresses onto the
one-dimensional target `λ(g,h) M_{gh}` with `z = 3` zero slots: the flag has two zero slots
below the target and one above, the gauge is a unimodular integer matrix, every product of four
remainder letters vanishes, and both sitewise intertwiner spaces vanish, exactly as in Example D
of the P5 note (`Notes/OpenProblemsTN/strategies/p5_asymmetric_compression_theorem.tex`,
`ex:p5ft-czx`). The block `(x, x)` is the stacked CZX tensor of that example with its letters
relabelled into the sixteen-letter pair alphabet.

The targets are `M_e` for `(x, x)`, `-M_y` for `(x, xy)`, `M_y` for `(xy, x)` and `-M_e` for
`(xy, xy)`, the signs being the periodic fusion signs `λ(g,h) = (-1)^{g_1 h_2}`.

Only the vanishing of the remainder words of length at least four is stated here, which is the
nilpotency clause of Theorem 7.7 with the bound `1 + z = 4`.

## Choice of explicit pair data

All four entries have source bond dimension four, target bond dimension one,
and the same flag position: the retained scalar is in the third coordinate.
They already share `MultiBlockCompression.ofScalarFlagFour`, its trace and
nilpotency consequences, and the integer minor criteria for both intertwiner
spaces. What varies is the target (`e`, `-y`, `y`, or `-e`), the four integer
gauges and inverses, the conjugated letters, and the explicit left and right
witnesses. An indexed construction would still need four tables for these
certificates. It would not remove a flag or intertwiner proof, since those are
already shared. Retain the named integer certificates and their direct checks;
the defect module obtains the generic sixteen-pair assembly from target normality
and the assembled word-trace identity.
The audit `docs/audits/2026-10-29_condensation_pair_certificates.md` records
the common flag position and the four distinct numerical certificates.

## Main results

* `Z2Z2Condensation.xXCompression`, `Z2Z2Condensation.xXyCompression`,
  `Z2Z2Condensation.xyXCompression`, `Z2Z2Condensation.xyXyCompression`: the four compression
  data of Theorem 7.7.
* `Z2Z2Condensation.xX_trace_evalWord`, ...: the word-trace identities
  `U_g U_h = λ(g,h)^L U_{gh}`.
* `Z2Z2Condensation.xX_isReduction`, ...: the explicit compression pairs read off from the
  gauges.
* `Z2Z2Condensation.xX_evalWord_remainder_eq_zero`, ...: the remainders are nilpotent of
  length four.
* `Z2Z2Condensation.xX_right_intertwiner_eq_zero`,
  `Z2Z2Condensation.xX_left_intertwiner_eq_zero`, ...: both sitewise intertwiner spaces of each
  block vanish.

## References

- [arXiv:2203.12563](https://arxiv.org/abs/2203.12563) -- J. Garre-Rubio, L. Lootens,
  A. Molnár, *Classifying phases protected by matrix product operator symmetries using matrix
  product states*
- [arXiv:2405.00439](https://arxiv.org/abs/2405.00439) -- J. Garre-Rubio, N. Schuch,
  *Fractional domain wall statistics in spin chains with anomalous symmetries*
- [arXiv:2204.02407](https://arxiv.org/abs/2204.02407) -- K. Roumpedakis, S. Seifnashri,
  S.-H. Shao, *Higher Gauging and Non-invertible Condensation Defects*

## Provenance

The gauges, flags and remainders were first recorded in
`Notes/OpenProblemsTN/checks/asym_z2z2_typeIII_data.md`, Sections 4 and 5, and checked exactly by
`Notes/OpenProblemsTN/checks/asym_z2z2_typeIII_verify.py`; they are verification records, not
the source. The data file (Section 4) also records each of these remainders as nonzero and
nilpotent of order three.
-/

@[expose] public section

open MPTensor

noncomputable section

open scoped Matrix

namespace Z2Z2Condensation

open MPSTensor

/-! ### The block `(x, x)` -/

/-- The stacked tensor of `U_x U_x`. -/
def xXStacked : MPOTensor 4 4 := MPOTensor.mulTensor xTensor xTensor

/-- The integer matrices of the stacked tensor of `U_x U_x` (data file, appendix). -/
def xXInt : Fin 4 × Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 0) => !![1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]
  | (1, 1) => !![0, 0, 0, 1; 0, 0, 0, -1; 0, 0, 0, -1; 0, 0, 0, 1]
  | (2, 2) => !![1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]
  | (3, 3) => !![0, 0, 0, 1; 0, 0, 0, -1; 0, 0, 0, -1; 0, 0, 0, 1]
  | _ => 0

private theorem xX_int (b : Fin 4 × Fin 4) : mulIntTensor xIntTensor xIntTensor b = xXInt b := by
  revert_decide_kernel b

theorem xXStacked_eq (a : Fin 4 × Fin 4) : xXStacked a = complexOfInt (xXInt a) := by
  rw [← xX_int]
  exact mulTensor_complexOfRing _ xIntTensor xIntTensor a

/-- The change of bond coordinates of the block `(x, x)` (data file, appendix). -/
def xXGaugeInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 1; 0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, -1]

/-- The inverse change of bond coordinates of the block `(x, x)`; its columns are the basis
adapted to the flag. -/
def xXGaugeInvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 1; 1, 0, -1, 0; 0, 1, -1, 0; 0, 0, 1, 0]

/-- The letters of the block `(x, x)` in the flag coordinates. -/
def xXConjInt : Fin 4 × Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 0) => !![0, 0, 2, 2; 0, 0, 2, 2; 0, 0, 1, 1; 0, 0, 0, 0]
  | (1, 1) => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | (2, 2) => !![0, 0, 2, 2; 0, 0, 2, 2; 0, 0, 1, 1; 0, 0, 0, 0]
  | (3, 3) => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | _ => 0

/-- **The compression datum of the block `(x, x)`**: the stacked tensor of `U_x U_x` compresses
onto the tensor of `U_e` with three zero slots (data file, Section 5; P5 note,
Theorem 7.7(i)–(iii)). -/
def xXCompression : MultiBlockCompression xXStacked oneSlot (fun _ => eTensor) :=
  MultiBlockCompression.ofScalarFlagFour xXInt eIntTensor xXStacked_eq eTensor_eq xXGaugeInt
    xXGaugeInvInt (by decide) (by decide) xXConjInt (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **`U_x U_x = U_e` at the level of word traces.** -/
theorem xX_trace_evalWord (w : List (Fin 4 × Fin 4)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord xXStacked w) = Matrix.trace (Kraus.evalWord eTensor w) :=
  xXCompression.trace_evalWord_oneSlot w hw

/-- The left compression witness of the block `(x, x)`: the third row of the gauge. -/
def xXLeft : Matrix (Fin 1) (Fin 4) ℂ := complexOfInt !![0, 0, 0, 1]

/-- The right compression witness of the block `(x, x)`: the third column of the inverse
gauge. -/
def xXRight : Matrix (Fin 4) (Fin 1) ℂ := complexOfInt !![1; -1; -1; 1]

theorem xX_left_eq : xXCompression.left oneSlotMem = xXLeft := by
  rw [xXCompression, MultiBlockCompression.left_ofScalarFlagFour]
  ext i j
  simp only [Matrix.of_apply, xXLeft, complexOfInt_apply, Int.cast_inj]
  revert i j
  decide

theorem xX_right_eq : xXCompression.right oneSlotMem = xXRight := by
  rw [xXCompression, MultiBlockCompression.right_ofScalarFlagFour]
  ext i j
  simp only [Matrix.of_apply, xXRight, complexOfInt_apply, Int.cast_inj]
  revert i j
  decide

/-- **The explicit compression pair of the block `(x, x)`** (P5 note, Theorem 7.7(iv)–(v)). -/
theorem xX_isReduction : IsReduction xXStacked eTensor xXLeft xXRight := by
  have h := xXCompression.isReduction oneSlotMem
  rwa [xX_left_eq, xX_right_eq] at h

/-- **Nilpotency of the remainder of the block `(x, x)`** (P5 note, Theorem 7.7(vi)). -/
theorem xX_evalWord_remainder_eq_zero (w : List (Fin 4 × Fin 4)) (hw : 4 ≤ w.length) :
    Kraus.evalWord xXCompression.remainder w = 0 :=
  xXCompression.evalWord_remainder_eq_zero w (by change (1 : ℕ) + 3 ≤ w.length; omega)

/-- **No nonzero right sitewise intertwiner in the block `(x, x)`** (data file, Section 5). -/
theorem xX_right_intertwiner_eq_zero (v : Fin 4 → ℂ)
    (h : ∀ i, xXStacked i *ᵥ v = eTensor i 0 0 • v) : v = 0 :=
  right_intertwiner_eq_zero_of_int xXInt eIntTensor xXStacked_eq eTensor_eq
    ![(0, 0), (0, 0), (0, 0), (1, 1)]
    ![1, 2, 3, 1] !![-1, 0, -1, 1; 1, 0, -1, 1; -1, 2, -1, 1; -1, 0, 1, 1] (-2) (by decide)
    (by decide +kernel) v h

/-- **No nonzero left sitewise intertwiner in the block `(x, x)`** (data file, Section 5). -/
theorem xX_left_intertwiner_eq_zero (u : Fin 4 → ℂ)
    (h : ∀ i, u ᵥ* xXStacked i = eTensor i 0 0 • u) : u = 0 :=
  left_intertwiner_eq_zero_of_int xXInt eIntTensor xXStacked_eq eTensor_eq
    ![(0, 0), (0, 0), (0, 0), (1, 1)]
    ![0, 1, 2, 0] !![0, 0, 0, -1; 0, -1, 0, 0; 0, 0, -1, 0; 1, 1, 1, 0] 1 (by decide)
    (by decide +kernel) u h

/-! ### The block `(x, xy)` -/

/-- The stacked tensor of `U_x U_xy`. -/
def xXyStacked : MPOTensor 4 4 := MPOTensor.mulTensor xTensor xyTensor

/-- The integer matrices of the stacked tensor of `U_x U_xy` (data file, appendix). -/
def xXyInt : Fin 4 × Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 1) => !![0, 1, 0, 0; 0, -1, 0, 0; 0, 1, 0, 0; 0, -1, 0, 0]
  | (1, 0) => !![0, 0, 1, 0; 0, 0, 1, 0; 0, 0, -1, 0; 0, 0, -1, 0]
  | (2, 3) => !![0, 1, 0, 0; 0, -1, 0, 0; 0, 1, 0, 0; 0, -1, 0, 0]
  | (3, 2) => !![0, 0, 1, 0; 0, 0, 1, 0; 0, 0, -1, 0; 0, 0, -1, 0]
  | _ => 0

private theorem xXy_int (b : Fin 4 × Fin 4) : mulIntTensor xIntTensor xyIntTensor b = xXyInt b := by
  revert_decide_kernel b

theorem xXyStacked_eq (a : Fin 4 × Fin 4) : xXyStacked a = complexOfInt (xXyInt a) := by
  rw [← xXy_int]
  exact mulTensor_complexOfRing _ xIntTensor xyIntTensor a

/-- The change of bond coordinates of the block `(x, xy)` (data file, appendix). -/
def xXyGaugeInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 1, 0; 0, 0, -1, 1; 0, 0, 1, 0; 0, 1, 1, 0]

/-- The inverse change of bond coordinates of the block `(x, xy)`. -/
def xXyGaugeInvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, -1, 0; 0, 0, -1, 1; 0, 0, 1, 0; 0, 1, 1, 0]

/-- The letters of the block `(x, xy)` in the flag coordinates. -/
def xXyConjInt : Fin 4 × Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 1) => !![0, 0, -2, 2; 0, 0, 2, -2; 0, 0, -1, 1; 0, 0, 0, 0]
  | (1, 0) => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]
  | (2, 3) => !![0, 0, -2, 2; 0, 0, 2, -2; 0, 0, -1, 1; 0, 0, 0, 0]
  | (3, 2) => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]
  | _ => 0

/-- **The compression datum of the block `(x, xy)`**: the stacked tensor of `U_x U_xy`
compresses onto the tensor of `U_y` carried with the weight `-1`, with three zero slots (data
file, Section 5; P5 note, Theorem 7.7(i)–(iii)). -/
def xXyCompression : MultiBlockCompression xXyStacked oneSlot (fun _ => (-1 : ℂ) • yTensor) :=
  MultiBlockCompression.ofScalarFlagFour xXyInt negYIntMPS xXyStacked_eq negYMPS_eq xXyGaugeInt
    xXyGaugeInvInt (by decide) (by decide) xXyConjInt (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **`U_x U_xy = (-1)^L U_y` at the level of word traces** (data file, Section 2). -/
theorem xXy_trace_evalWord (w : List (Fin 4 × Fin 4)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord xXyStacked w) =
      (-1 : ℂ) ^ w.length * Matrix.trace (Kraus.evalWord yTensor w) :=
  xXyCompression.trace_evalWord_oneSlot_smul w hw

/-- The left compression witness of the block `(x, xy)`. -/
def xXyLeft : Matrix (Fin 1) (Fin 4) ℂ := complexOfInt !![0, 0, 1, 0]

/-- The right compression witness of the block `(x, xy)`. -/
def xXyRight : Matrix (Fin 4) (Fin 1) ℂ := complexOfInt !![-1; -1; 1; 1]

theorem xXy_left_eq : xXyCompression.left oneSlotMem = xXyLeft := by
  rw [xXyCompression, MultiBlockCompression.left_ofScalarFlagFour]
  ext i j
  simp only [Matrix.of_apply, xXyLeft, complexOfInt_apply, Int.cast_inj]
  revert i j
  decide

theorem xXy_right_eq : xXyCompression.right oneSlotMem = xXyRight := by
  rw [xXyCompression, MultiBlockCompression.right_ofScalarFlagFour]
  ext i j
  simp only [Matrix.of_apply, xXyRight, complexOfInt_apply, Int.cast_inj]
  revert i j
  decide

/-- **The explicit compression pair of the block `(x, xy)`** (P5 note,
Theorem 7.7(iv)–(v)). -/
theorem xXy_isReduction : IsReduction xXyStacked ((-1 : ℂ) • yTensor) xXyLeft xXyRight := by
  have h := xXyCompression.isReduction oneSlotMem
  rwa [xXy_left_eq, xXy_right_eq] at h

/-- **Nilpotency of the remainder of the block `(x, xy)`** (P5 note, Theorem 7.7(vi)). -/
theorem xXy_evalWord_remainder_eq_zero (w : List (Fin 4 × Fin 4)) (hw : 4 ≤ w.length) :
    Kraus.evalWord xXyCompression.remainder w = 0 :=
  xXyCompression.evalWord_remainder_eq_zero w (by change (1 : ℕ) + 3 ≤ w.length; omega)

/-- **No nonzero right sitewise intertwiner in the block `(x, xy)`** (data file,
Section 5). -/
theorem xXy_right_intertwiner_eq_zero (v : Fin 4 → ℂ)
    (h : ∀ i, xXyStacked i *ᵥ v = ((-1 : ℂ) • yTensor) i 0 0 • v) : v = 0 :=
  right_intertwiner_eq_zero_of_int xXyInt negYIntMPS xXyStacked_eq negYMPS_eq
    ![(0, 1), (0, 1), (0, 1), (1, 0)]
    ![0, 2, 3, 0] !![-1, 1, 0, -1; -1, -1, 0, 1; 1, -1, 0, -1; -1, -1, -2, 1] (-2) (by decide)
    (by decide +kernel) v h

/-- **No nonzero left sitewise intertwiner in the block `(x, xy)`** (data file, Section 5). -/
theorem xXy_left_intertwiner_eq_zero (u : Fin 4 → ℂ)
    (h : ∀ i, u ᵥ* xXyStacked i = ((-1 : ℂ) • yTensor) i 0 0 • u) : u = 0 :=
  left_intertwiner_eq_zero_of_int xXyInt negYIntMPS xXyStacked_eq negYMPS_eq
    ![(0, 1), (0, 1), (0, 1), (1, 0)]
    ![0, 1, 2, 1] !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 1, -1, 1, 0] 1 (by decide)
    (by decide +kernel) u h

/-! ### The block `(xy, x)` -/

/-- The stacked tensor of `U_xy U_x`. -/
def xyXStacked : MPOTensor 4 4 := MPOTensor.mulTensor xyTensor xTensor

/-- The integer matrices of the stacked tensor of `U_xy U_x` (data file, appendix). -/
def xyXInt : Fin 4 × Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 1) => !![0, 0, 0, 1; 0, 0, 0, -1; 0, 0, 0, -1; 0, 0, 0, 1]
  | (1, 0) => !![1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]
  | (2, 3) => !![0, 0, 0, 1; 0, 0, 0, -1; 0, 0, 0, -1; 0, 0, 0, 1]
  | (3, 2) => !![1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]
  | _ => 0

private theorem xyX_int (b : Fin 4 × Fin 4) : mulIntTensor xyIntTensor xIntTensor b = xyXInt b := by
  revert_decide_kernel b

theorem xyXStacked_eq (a : Fin 4 × Fin 4) : xyXStacked a = complexOfInt (xyXInt a) := by
  rw [← xyX_int]
  exact mulTensor_complexOfRing _ xyIntTensor xIntTensor a

/-- The change of bond coordinates of the block `(xy, x)` (data file, appendix). -/
def xyXGaugeInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, 0, 0; -1, 0, 1, 0; -1, 0, 0, 0; 1, 0, 0, -1]

/-- The inverse change of bond coordinates of the block `(xy, x)`. -/
def xyXGaugeInvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, -1, 0; 1, 0, -1, 0; 0, 1, -1, 0; 0, 0, -1, -1]

/-- The letters of the block `(xy, x)` in the flag coordinates. -/
def xyXConjInt : Fin 4 × Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 1) => !![0, 0, 2, 2; 0, 0, 2, 2; 0, 0, 1, 1; 0, 0, 0, 0]
  | (1, 0) => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | (2, 3) => !![0, 0, 2, 2; 0, 0, 2, 2; 0, 0, 1, 1; 0, 0, 0, 0]
  | (3, 2) => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | _ => 0

/-- **The compression datum of the block `(xy, x)`**: the stacked tensor of `U_xy U_x`
compresses onto the tensor of `U_y` with three zero slots (data file, Section 5; P5 note,
Theorem 7.7(i)–(iii)). -/
def xyXCompression : MultiBlockCompression xyXStacked oneSlot (fun _ => yTensor) :=
  MultiBlockCompression.ofScalarFlagFour xyXInt yIntTensor xyXStacked_eq yTensor_eq xyXGaugeInt
    xyXGaugeInvInt (by decide) (by decide) xyXConjInt (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **`U_xy U_x = U_y` at the level of word traces.** -/
theorem xyX_trace_evalWord (w : List (Fin 4 × Fin 4)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord xyXStacked w) = Matrix.trace (Kraus.evalWord yTensor w) :=
  xyXCompression.trace_evalWord_oneSlot w hw

/-- The left compression witness of the block `(xy, x)`. -/
def xyXLeft : Matrix (Fin 1) (Fin 4) ℂ := complexOfInt !![-1, 0, 0, 0]

/-- The right compression witness of the block `(xy, x)`. -/
def xyXRight : Matrix (Fin 4) (Fin 1) ℂ := complexOfInt !![-1; -1; -1; -1]

theorem xyX_left_eq : xyXCompression.left oneSlotMem = xyXLeft := by
  rw [xyXCompression, MultiBlockCompression.left_ofScalarFlagFour]
  ext i j
  simp only [Matrix.of_apply, xyXLeft, complexOfInt_apply, Int.cast_inj]
  revert i j
  decide

theorem xyX_right_eq : xyXCompression.right oneSlotMem = xyXRight := by
  rw [xyXCompression, MultiBlockCompression.right_ofScalarFlagFour]
  ext i j
  simp only [Matrix.of_apply, xyXRight, complexOfInt_apply, Int.cast_inj]
  revert i j
  decide

/-- **The explicit compression pair of the block `(xy, x)`** (P5 note,
Theorem 7.7(iv)–(v)). -/
theorem xyX_isReduction : IsReduction xyXStacked yTensor xyXLeft xyXRight := by
  have h := xyXCompression.isReduction oneSlotMem
  rwa [xyX_left_eq, xyX_right_eq] at h

/-- **Nilpotency of the remainder of the block `(xy, x)`** (P5 note, Theorem 7.7(vi)). -/
theorem xyX_evalWord_remainder_eq_zero (w : List (Fin 4 × Fin 4)) (hw : 4 ≤ w.length) :
    Kraus.evalWord xyXCompression.remainder w = 0 :=
  xyXCompression.evalWord_remainder_eq_zero w (by change (1 : ℕ) + 3 ≤ w.length; omega)

/-- **No nonzero right sitewise intertwiner in the block `(xy, x)`** (data file,
Section 5). -/
theorem xyX_right_intertwiner_eq_zero (v : Fin 4 → ℂ)
    (h : ∀ i, xyXStacked i *ᵥ v = yTensor i 0 0 • v) : v = 0 :=
  right_intertwiner_eq_zero_of_int xyXInt yIntTensor xyXStacked_eq yTensor_eq
    ![(0, 1), (0, 1), (0, 1), (1, 0)]
    ![0, 1, 2, 1] !![1, 1, 0, -1; 1, 1, 0, 1; 1, -1, 2, 1; -1, 1, 0, -1] (-2) (by decide)
    (by decide +kernel) v h

/-- **No nonzero left sitewise intertwiner in the block `(xy, x)`** (data file, Section 5). -/
theorem xyX_left_intertwiner_eq_zero (u : Fin 4 → ℂ)
    (h : ∀ i, u ᵥ* xyXStacked i = yTensor i 0 0 • u) : u = 0 :=
  left_intertwiner_eq_zero_of_int xyXInt yIntTensor xyXStacked_eq yTensor_eq
    ![(0, 1), (0, 1), (0, 1), (1, 0)]
    ![0, 1, 2, 0] !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, -1, -1] (-1) (by decide)
    (by decide +kernel) u h

/-! ### The block `(xy, xy)` -/

/-- The stacked tensor of `U_xy U_xy`. -/
def xyXyStacked : MPOTensor 4 4 := MPOTensor.mulTensor xyTensor xyTensor

/-- The integer matrices of the stacked tensor of `U_xy U_xy` (data file, appendix). -/
def xyXyInt : Fin 4 × Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 0) => !![0, 0, 1, 0; 0, 0, 1, 0; 0, 0, -1, 0; 0, 0, -1, 0]
  | (1, 1) => !![0, 1, 0, 0; 0, -1, 0, 0; 0, 1, 0, 0; 0, -1, 0, 0]
  | (2, 2) => !![0, 0, 1, 0; 0, 0, 1, 0; 0, 0, -1, 0; 0, 0, -1, 0]
  | (3, 3) => !![0, 1, 0, 0; 0, -1, 0, 0; 0, 1, 0, 0; 0, -1, 0, 0]
  | _ => 0

private theorem xyXy_int (b : Fin 4 × Fin 4) :
    mulIntTensor xyIntTensor xyIntTensor b = xyXyInt b := by
  revert_decide_kernel b

theorem xyXyStacked_eq (a : Fin 4 × Fin 4) : xyXyStacked a = complexOfInt (xyXyInt a) := by
  rw [← xyXy_int]
  exact mulTensor_complexOfRing _ xyIntTensor xyIntTensor a

/-- The change of bond coordinates of the block `(xy, xy)` (data file, appendix). -/
def xyXyGaugeInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, 0; 0, -1, 0, 1; 0, 1, 0, 0; 0, 1, 1, 0]

/-- The inverse change of bond coordinates of the block `(xy, xy)`. -/
def xyXyGaugeInvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, -1, 0; 0, 0, 1, 0; 0, 0, -1, 1; 0, 1, 1, 0]

/-- The letters of the block `(xy, xy)` in the flag coordinates. -/
def xyXyConjInt : Fin 4 × Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 0) => !![0, 0, -2, 2; 0, 0, 2, -2; 0, 0, -1, 1; 0, 0, 0, 0]
  | (1, 1) => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]
  | (2, 2) => !![0, 0, -2, 2; 0, 0, 2, -2; 0, 0, -1, 1; 0, 0, 0, 0]
  | (3, 3) => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]
  | _ => 0

/-- **The compression datum of the block `(xy, xy)`**: the stacked tensor of `U_xy U_xy`
compresses onto the tensor of `U_e` carried with the weight `-1`, with three zero slots (data
file, Section 5; P5 note, Theorem 7.7(i)–(iii)). -/
def xyXyCompression : MultiBlockCompression xyXyStacked oneSlot (fun _ => (-1 : ℂ) • eTensor) :=
  MultiBlockCompression.ofScalarFlagFour xyXyInt negEIntMPS xyXyStacked_eq negEMPS_eq
    xyXyGaugeInt xyXyGaugeInvInt (by decide) (by decide) xyXyConjInt (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **`U_xy U_xy = (-1)^L U_e` at the level of word traces** (data file, Section 2): the
restriction of the symmetry to the diagonal element `xy` is the CZX symmetry of Example D. -/
theorem xyXy_trace_evalWord (w : List (Fin 4 × Fin 4)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord xyXyStacked w) =
      (-1 : ℂ) ^ w.length * Matrix.trace (Kraus.evalWord eTensor w) :=
  xyXyCompression.trace_evalWord_oneSlot_smul w hw

/-- The left compression witness of the block `(xy, xy)`. -/
def xyXyLeft : Matrix (Fin 1) (Fin 4) ℂ := complexOfInt !![0, 1, 0, 0]

/-- The right compression witness of the block `(xy, xy)`. -/
def xyXyRight : Matrix (Fin 4) (Fin 1) ℂ := complexOfInt !![-1; 1; -1; 1]

theorem xyXy_left_eq : xyXyCompression.left oneSlotMem = xyXyLeft := by
  rw [xyXyCompression, MultiBlockCompression.left_ofScalarFlagFour]
  ext i j
  simp only [Matrix.of_apply, xyXyLeft, complexOfInt_apply, Int.cast_inj]
  revert i j
  decide

theorem xyXy_right_eq : xyXyCompression.right oneSlotMem = xyXyRight := by
  rw [xyXyCompression, MultiBlockCompression.right_ofScalarFlagFour]
  ext i j
  simp only [Matrix.of_apply, xyXyRight, complexOfInt_apply, Int.cast_inj]
  revert i j
  decide

/-- **The explicit compression pair of the block `(xy, xy)`** (P5 note,
Theorem 7.7(iv)–(v)). -/
theorem xyXy_isReduction : IsReduction xyXyStacked ((-1 : ℂ) • eTensor) xyXyLeft xyXyRight := by
  have h := xyXyCompression.isReduction oneSlotMem
  rwa [xyXy_left_eq, xyXy_right_eq] at h

/-- **Nilpotency of the remainder of the block `(xy, xy)`** (P5 note, Theorem 7.7(vi)). -/
theorem xyXy_evalWord_remainder_eq_zero (w : List (Fin 4 × Fin 4)) (hw : 4 ≤ w.length) :
    Kraus.evalWord xyXyCompression.remainder w = 0 :=
  xyXyCompression.evalWord_remainder_eq_zero w (by change (1 : ℕ) + 3 ≤ w.length; omega)

/-- **No nonzero right sitewise intertwiner in the block `(xy, xy)`** (data file,
Section 5). -/
theorem xyXy_right_intertwiner_eq_zero (v : Fin 4 → ℂ)
    (h : ∀ i, xyXyStacked i *ᵥ v = ((-1 : ℂ) • eTensor) i 0 0 • v) : v = 0 :=
  right_intertwiner_eq_zero_of_int xyXyInt negEIntMPS xyXyStacked_eq negEMPS_eq
    ![(0, 0), (0, 0), (0, 0), (1, 1)]
    ![0, 1, 3, 0] !![1, -1, 0, 1; -1, 1, 0, 1; 1, 1, 0, -1; 1, 1, 2, -1] 2 (by decide)
    (by decide +kernel) v h

/-- **No nonzero left sitewise intertwiner in the block `(xy, xy)`** (data file,
Section 5). -/
theorem xyXy_left_intertwiner_eq_zero (u : Fin 4 → ℂ)
    (h : ∀ i, u ᵥ* xyXyStacked i = ((-1 : ℂ) • eTensor) i 0 0 • u) : u = 0 :=
  left_intertwiner_eq_zero_of_int xyXyInt negEIntMPS xyXyStacked_eq negEMPS_eq
    ![(0, 0), (0, 0), (0, 0), (1, 1)]
    ![0, 1, 2, 1] !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, -1, 1; 1, 1, -1, 0] 1 (by decide)
    (by decide +kernel) u h

end Z2Z2Condensation
