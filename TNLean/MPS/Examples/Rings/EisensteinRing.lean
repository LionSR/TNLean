/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.Algebra.Matrix.EisensteinInt
public import QICLean.Algebra.Matrix.ComplexOfRing
import TNLean.MPS.Tensor

/-!
# The ring of Eisenstein integers

**Source.** None: this is auxiliary material of this development for exact arithmetic in the
`ℤ/3` worked examples, and no paper states it.

**Formalized here.** The tensors of the `ℤ/3` matrix product operator symmetries have entries in
the cyclotomic field `ℚ(ω)`, where `ω = e^{2πi/3}` is a primitive cube root of unity and
satisfies `ω² + ω + 1 = 0`. The entries are in fact all integral: every one of them is a
`ℤ`-linear combination of `1` and `ω`, and so are the gauges and their inverses, which are
unimodular.

This file builds the exact arithmetic of that ring in two layers, following
`GoldenRing.lean`.

The computational layer is `EisensteinInt`, the ring `ℤ[ω]` presented by the two integer
coordinates of an element in the basis `1, ω`, with the multiplication obtained by reducing
`ω² = -1 - ω`. Equality of Eisenstein integers is decidable, so every matrix identity between
explicit matrices over `ℤ[ω]` is decidable, exactly as an identity between integer matrices is.
Mathlib's `Zsqrtd (-3)` is the ring `ℤ[√-3]`, a subring of index two in `ℤ[ω]` that does not
contain `ω` itself, so a dedicated structure is used.

The algebraic layer identifies those coordinates with the actual complex number
`ω = (-1 + i√3)/2`. The ring homomorphism `eisensteinToComplex` is the embedding along which a
matrix over `ℤ[ω]` becomes a complex matrix, and identities proved by decision over `ℤ[ω]`
transport to the complex matrices. The embedding is injective, so a nonzero Eisenstein integer
stays nonzero in `ℂ`; this is what allows a matrix unit scaled by `ω - 1` to be divided back.

## Main definitions

* `EisensteinInt`: the ring `ℤ[ω]` in coordinates.
* `EisensteinInt.omega`: the generator `ω`.
* `eisensteinOmega`: the complex number `(-1 + i√3)/2`.
* `eisensteinToComplex`: the embedding of `ℤ[ω]` into the complex numbers.
* `MPSTensor.complexOfEisenstein`: the entrywise image of a matrix over `ℤ[ω]` in the complex
  matrices.

## Main results

* `EisensteinInt.omega_quadratic`, `eisensteinOmega_quadratic`: the relation `ω² + ω + 1 = 0`
  in the two models.
* `eisensteinMulRule`: the multiplication rule of `ℤ[ω]` in any commutative ring carrying a root
  of `X² + X + 1`.
* `eisensteinToComplex_injective`: the embedding is injective.

Matrix operations are transported by the lemmas on `Matrix.complexOfRing`. Word evaluation and
bond-space products over `ℤ[ω]` are the general `MPSTensor.evalWordR` and `MPSTensor.mulTensorR`,
transported by `MPSTensor.evalWord_complexOfRing` and `MPSTensor.mulTensor_complexOfRing`.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

/-- The entrywise image of a matrix over the Eisenstein integers in the complex matrices. -/
noncomputable abbrev complexOfEisenstein {m n : Type*} (X : Matrix m n EisensteinInt) :
    Matrix m n ℂ :=
  Matrix.complexOfRing eisensteinToComplex X

end MPSTensor
