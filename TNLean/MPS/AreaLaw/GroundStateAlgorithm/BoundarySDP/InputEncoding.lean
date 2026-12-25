/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.BoundarySDP.InputEncoding
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.FiniteBoundarySelection

/-!
# Rational input representations and coordinate counts

This is part of the finite-precision analysis of the boundary optimization in
Landau, Vazirani and Vidick, arXiv:1307.5143v1, equation `eq:conv`.
-/

@[expose] public section

open Matrix BoundarySDP
open scoped Kronecker ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

variable {L q k : ℕ}

/-- Rational scalar-coordinate count for the structured compressed input.  The support
isometry is encoded by its `n m |S|` expansion coefficients rather than by all of its
ambient matrix entries. -/
def structuredCompressedSDPInputRationalCoordinateCount
    (S : Finset (LeftBlockVector L q k)) (m n r : ℕ) : ℕ :=
  2 * (boundarySupportCoordinateCoefficientCount S m n + n ^ 2 + r ^ 2 + 2)

/-- Bit-size bound for a structured compressed input whose rational coordinates have
common height at most `H`. -/
def structuredCompressedSDPInputBitSizeBound
    (S : Finset (LeftBlockVector L q k)) (m n r H : ℕ) : ℕ :=
  structuredCompressedSDPInputRationalCoordinateCount S m n r * (Nat.log2 H + 1)

/-- A rational encoding of the compressed input in support coordinates.  The ambient
isometry is represented by the coefficients of its bond slices in the retained family
`S`; the remaining data are the objective, boundary center, and two spectral shifts.

This is the arithmetic datum implicit in LVV13, `algo53.tex`, equation `eq:conv`,
lines 472--476.  Its height is kept explicit because a finite spanning family alone does
not control the conditioning of its coordinate map. -/
structure RationalStructuredCompressedSDPInputEncoding
    (S : Finset (LeftBlockVector L q k)) (m n r : ℕ)
    (c : Fin n → Fin m → S → ℂ) (K : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin r) (Fin r) ℂ) (ε εb : ℝ) where
  height : ℕ
  coefficient_height : ∀ j a s, HasRationalComplexCoordinatesOfHeight height (c j a s)
  objective_height : Matrix.HasRationalEntriesOfHeight height K
  boundary_height : Matrix.HasRationalEntriesOfHeight height X
  densityShift_height : HasRationalComplexCoordinatesOfHeight height (ε : ℂ)
  boundaryShift_height : HasRationalComplexCoordinatesOfHeight height (εb : ℂ)

/-- Separate rational-height bounds assemble into a structured compressed-input
encoding at their canonical common maximum. -/
def rationalStructuredCompressedSDPInputEncodingOfHeightBounds
    (S : Finset (LeftBlockVector L q k)) {m n r : ℕ}
    (c : Fin n → Fin m → S → ℂ) (K : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin r) (Fin r) ℂ) (ε εb : ℝ)
    {Hc HK HX Hε Hεb : ℕ}
    (hc : ∀ j a s, HasRationalComplexCoordinatesOfHeight Hc (c j a s))
    (hK : Matrix.HasRationalEntriesOfHeight HK K)
    (hX : Matrix.HasRationalEntriesOfHeight HX X)
    (hε : HasRationalComplexCoordinatesOfHeight Hε (ε : ℂ))
    (hεb : HasRationalComplexCoordinatesOfHeight Hεb (εb : ℂ)) :
    RationalStructuredCompressedSDPInputEncoding S m n r c K X ε εb where
  height := rationalStructuredCompressedSDPInputHeight Hc HK HX Hε Hεb
  coefficient_height j a s := (hc j a s).mono (le_max_left _ _)
  objective_height := hK.mono <| (le_max_left _ _).trans (le_max_right _ _)
  boundary_height := hX.mono <|
    (le_max_left _ _).trans <| (le_max_right _ _).trans (le_max_right _ _)
  densityShift_height := hε.mono <|
    (le_max_left _ _).trans <| (le_max_right _ _).trans <|
      (le_max_right _ _).trans (le_max_right _ _)
  boundaryShift_height := hεb.mono <|
    (le_max_right _ _).trans <| (le_max_right _ _).trans <|
      (le_max_right _ _).trans (le_max_right _ _)

end TNLean.MPS.AreaLaw
