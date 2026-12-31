/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic
public import QICLean.Circuit.Gate.TwoLevel

/-!
# Small constants of qubit examples

Indices, group elements and `2 × 2` matrices shared by the examples with a two-letter
alphabet or a two-dimensional bond.

## Main definitions

* `Fin.twoProdEquiv`: the labelling `(a, b) ↦ 2 a + b` of a pair of bits.
* `Multiplicative.zmodTwoGen`: the generator of `ℤ₂`, written multiplicatively.
* `Matrix.walshHadamard`: the unnormalized Walsh--Hadamard matrix.
* `Matrix.siteZ`: the Pauli matrix `Z` on one site of a qubit chain.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Fin

/-- The labelling `(a, b) ↦ 2 a + b` of a pair of bits by `Fin 4`. -/
def twoProdEquiv : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- Every element of `Fin 2` is `0` or `1`. -/
theorem two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Adding `1` twice in `Fin 2` does nothing. -/
theorem add_one_add_one (a : Fin 2) : a + 1 + 1 = a := by
  revert a; decide

/-- The sign `(-1)^{x y}` of two bits. -/
def bitSign (x y : Fin 2) : ℂ := (-1 : ℂ) ^ (x.val * y.val)

end Fin

namespace Multiplicative

/-- The labelling of `ℤ₂`, written multiplicatively, by `Fin 2`. -/
def zmodTwoEquivFin : Multiplicative (ZMod 2) ≃ Fin 2 := Multiplicative.toAdd

/-- The generator of `ℤ₂`, written multiplicatively. Naming it keeps rewriting independent of
the instance path through which a numeral of `ZMod 2` is elaborated. -/
abbrev zmodTwoGen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The inclusion of `ℤ₂` onto the first factor of `ℤ₂ × ℤ₂`. -/
def zmodTwoInl : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 2))

/-- The inclusion of `ℤ₂` onto the second factor of `ℤ₂ × ℤ₂`. -/
def zmodTwoInr : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.inr (ZMod 2) (ZMod 2))

end Multiplicative

namespace Matrix

/-- The four entries of `M * N = 1` for `2 × 2` matrices. -/
theorem mul_eq_one_entries_fin_two {M N : Matrix (Fin 2) (Fin 2) ℂ} (h : M * N = 1) :
    M 0 0 * N 0 0 + M 0 1 * N 1 0 = 1 ∧ M 0 0 * N 0 1 + M 0 1 * N 1 1 = 0 ∧
      M 1 0 * N 0 0 + M 1 1 * N 1 0 = 0 ∧ M 1 0 * N 0 1 + M 1 1 * N 1 1 = 1 := by
  have e (i j : Fin 2) : M i 0 * N 0 j + M i 1 * N 1 j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    rw [← h, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨e 0 0, e 0 1, e 1 0, e 1 1⟩

/-- The maximally mixed state `(1/2) · 1` of a qubit is positive definite. -/
theorem posDef_half_one_fin_two : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

/-- The unnormalized Walsh--Hadamard matrix. -/
def walshHadamard : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- `Matrix.walshHadamard` is (twice) its own inverse. -/
theorem walshHadamard_mul_self :
    walshHadamard * walshHadamard = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      walshHadamard, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.empty_val'] <;>
    norm_num

/-- `Matrix.walshHadamard` times its own half is the identity. -/
theorem walshHadamard_mul_half_smul_walshHadamard :
    walshHadamard * ((1 / 2 : ℂ) • walshHadamard) = 1 := by
  rw [Matrix.mul_smul, walshHadamard_mul_self, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- Half of `Matrix.walshHadamard` times `Matrix.walshHadamard` is the identity. -/
theorem half_smul_walshHadamard_mul_walshHadamard :
    ((1 / 2 : ℂ) • walshHadamard) * walshHadamard = 1 := by
  rw [Matrix.smul_mul, walshHadamard_mul_self, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- The Pauli matrix `Z` on site `j` of a chain of `N` qubits, diagonal with entry
`(-1)^{σ_j}`. -/
def siteZ {N : ℕ} (j : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.diagonal fun σ => (-1 : ℂ) ^ (σ j).val

end Matrix

namespace QuantumCircuit

/-- The quarter-turn matrix squares to `-1`. -/
theorem quarterTwo_mul_self : quarterTwo * quarterTwo = -1 := by
  simp [quarterTwo, Matrix.one_fin_two]

end QuantumCircuit
