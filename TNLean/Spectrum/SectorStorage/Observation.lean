/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# An observer who sees only the phase

An encoding has one block of rows for each phase of the storage system. On
every input vector the probability of observing a particular phase has to
be obtainable by randomizing the input phase label. Polarization gives
isometry and the same simulation in the presence of a quantum reference.

Compare the direct sums used for hybrid memories in Kuperberg,
arXiv:quant-ph/0203105v3, Section 3.1. The test here concerns the
probabilities of a sector measurement, with an arbitrary relation on labels.
-/

@[expose] public section

open Matrix

noncomputable section

namespace SectorStorage

/-- The basis of the direct sum of the phase spaces. -/
abbrev Index {κ : Type*} (E : κ → ℕ) := Σ k, Fin (E k)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Pulling a function of the label back to the full input gives a diagonal operator. -/
def label (E : κ → ℕ) (p : κ → ℝ) : Matrix (Index E) (Index E) ℂ :=
  diagonal fun a ↦ (p a.1 : ℂ)

/-- The probability identities are tested on arbitrary, possibly unnormalized,
vectors. A pair of labels may be forbidden, for instance by an energy bound.
No isometry is assumed. -/
structure Encoding (D : ι → ℕ) (E : κ → ℕ) (allowed : κ → ι → Prop) where
  V : ∀ i, Matrix (Fin (D i)) (Index E) ℂ
  p : ι → κ → ℝ
  pos : ∀ i k, 0 ≤ p i k
  total : ∀ k, ∑ i, p i k = 1
  support : ∀ i k, p i k ≠ 0 → allowed k i
  read : ∀ i (x : Index E → ℂ),
    star (V i *ᵥ x) ⬝ᵥ (V i *ᵥ x) = star x ⬝ᵥ (label E (p i) *ᵥ x)

namespace Encoding

variable {D : ι → ℕ} {E : κ → ℕ} {allowed : κ → ι → Prop} (W : Encoding D E allowed)

/-- The effect of one observed label, including its off-diagonal matrix elements. -/
theorem gram (i : ι) : (W.V i)ᴴ * W.V i = label E (W.p i) := by
  apply Matrix.ext_iff_dotProduct_mulVec_of_complex.mpr
  intro x
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  exact W.read i x

/-- A reference can have any finite dimension. For a joint amplitude matrix `X`,
the unnormalized state of the reference at label `i` is given by the same
classical simulation, up to the conventional transpose of its Gram matrix. -/
theorem reference {R : Type*} (X : Matrix (Index E) R ℂ) (i : ι) :
    (W.V i * X)ᴴ * (W.V i * X) = Xᴴ * label E (W.p i) * X := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ, W.gram]

/-- The amplitudes in the various output blocks together give an isometry. -/
theorem isometry : ∑ i, (W.V i)ᴴ * W.V i = 1 := by
  ext x y
  simp only [W.gram, Matrix.sum_apply, label, diagonal_apply, Matrix.one_apply]
  by_cases h : x = y
  · simp [h, ← Complex.ofReal_sum, W.total]
  · simp [h]

end Encoding
end SectorStorage
