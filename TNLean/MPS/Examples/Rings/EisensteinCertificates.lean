/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.AssemblyLemmas
public import TNLean.MPS.Examples.Rings.EisensteinRing
public import TNLean.MPS.FundamentalTheorem.Compression.ExplicitGauge

/-!
# Eisenstein-integral certificates for worked compression examples

A worked example of the multi-block asymmetric compression theorem (P5 note,
`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`, §7.5, Theorem 7.7) whose
tensors, gauges and targets have entries in the Eisenstein integers `ℤ[ω]` is verified by
deciding finitely many identities over `ℤ[ω]` and transporting them along the embedding
`eisensteinToComplex`. This file packages the two transports that such examples need.

* `MPSTensor.isNBlkInjective_of_scaled_single` certifies injectivity at a fixed word length
  from finitely many words whose combinations are the matrix units scaled by a common nonzero
  Eisenstein integer.
* `MPSTensor.right_intertwiner_eq_zero_of_eisenstein` and
  `MPSTensor.left_intertwiner_eq_zero_of_eisenstein` transport the intertwiner certificates of
  `AssemblyLemmas.lean` from `ℤ[ω]` to the complex numbers.

## Main results

* `MPSTensor.isNBlkInjective_of_scaled_single`: the block-injectivity certificate.
* `MPSTensor.right_intertwiner_eq_zero_of_eisenstein`,
  `MPSTensor.left_intertwiner_eq_zero_of_eisenstein`: the intertwiner certificates.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α : Type*}

/-! ### Normality from scaled matrix units -/

/-- **A block-injectivity certificate over the Eisenstein integers.** If for every matrix unit
`E_{ij}` finitely many words of a common length `N` combine, with Eisenstein-integral
coefficients, to `c • E_{ij}` for one nonzero Eisenstein integer `c`, then the words of length
`N` span the full matrix algebra. -/
theorem isNBlkInjective_of_scaled_single {D : ℕ} {A : α → Matrix (Fin D) (Fin D) ℂ}
    (AE : α → Matrix (Fin D) (Fin D) EisensteinInt)
    (hA : ∀ a, A a = complexOfEisenstein (AE a)) {N K : ℕ}
    (word : Fin D → Fin D → Fin K → Fin N → α) (coeff : Fin D → Fin D → Fin K → EisensteinInt)
    {c : EisensteinInt} (hc : c ≠ 0)
    (h : ∀ i j, ∑ k, coeff i j k • evalWordR AE (List.ofFn (word i j k)) =
      c • Matrix.single i j 1) :
    Kraus.IsNBlkInjective A N :=
  isNBlkInjective_of_complexOfRing_smul_single eisensteinToComplex AE hA word coeff
    (eisensteinToComplex_ne_zero hc) h

/-! ### Intertwiner certificates over the Eisenstein integers -/

theorem sitewiseEqMatrix_complexOfEisenstein {m n : ℕ}
    (BE : α → Matrix (Fin m) (Fin m) EisensteinInt)
    (CE : α → Matrix (Fin n) (Fin n) EisensteinInt) :
    complexOfEisenstein (sitewiseEqMatrix BE CE) =
      sitewiseEqMatrix (fun i => complexOfEisenstein (BE i))
        (fun i => complexOfEisenstein (CE i)) :=
  sitewiseEqMatrix_map eisensteinToComplex BE CE

/-- **No nonzero right sitewise intertwiner, from an Eisenstein-integral certificate.** -/
theorem right_intertwiner_eq_zero_of_eisenstein {m n k : ℕ} {B : α → Matrix (Fin m) (Fin m) ℂ}
    (BE : α → Matrix (Fin m) (Fin m) EisensteinInt) (hB : ∀ i, B i = complexOfEisenstein (BE i))
    {C : α → Matrix (Fin n) (Fin n) ℂ} (CE : α → Matrix (Fin n) (Fin n) EisensteinInt)
    (hC : ∀ i, C i = complexOfEisenstein (CE i)) (rows : Fin k → α × Fin m × Fin n)
    (N : Matrix (Fin m × Fin n) (Fin k) EisensteinInt) {c : EisensteinInt} (hc : c ≠ 0)
    (hN : N * (sitewiseEqMatrix BE CE).submatrix rows id = c • 1)
    (X : Matrix (Fin m) (Fin n) ℂ) (hX : ∀ i, B i * X = X * C i) : X = 0 := by
  have hB' : B = fun i => complexOfEisenstein (BE i) := funext hB
  have hC' : C = fun i => complexOfEisenstein (CE i) := funext hC
  have hN' := congrArg complexOfEisenstein hN
  rw [complexOfEisenstein_mul, complexOfEisenstein_submatrix, complexOfEisenstein_smul,
    complexOfEisenstein_one, sitewiseEqMatrix_complexOfEisenstein, ← hB', ← hC'] at hN'
  exact right_intertwiner_eq_zero_of_certificate B C rows (complexOfEisenstein N)
    (eisensteinToComplex_ne_zero hc) hN' X hX

/-- **No nonzero left sitewise intertwiner, from an Eisenstein-integral certificate** for the
transposed letters. -/
theorem left_intertwiner_eq_zero_of_eisenstein {m n k : ℕ} {B : α → Matrix (Fin m) (Fin m) ℂ}
    (BE : α → Matrix (Fin m) (Fin m) EisensteinInt) (hB : ∀ i, B i = complexOfEisenstein (BE i))
    {C : α → Matrix (Fin n) (Fin n) ℂ} (CE : α → Matrix (Fin n) (Fin n) EisensteinInt)
    (hC : ∀ i, C i = complexOfEisenstein (CE i)) (rows : Fin k → α × Fin m × Fin n)
    (N : Matrix (Fin m × Fin n) (Fin k) EisensteinInt) {c : EisensteinInt} (hc : c ≠ 0)
    (hN : N * (sitewiseEqMatrix (fun i => (BE i)ᵀ) (fun i => (CE i)ᵀ)).submatrix rows id =
      c • 1)
    (Y : Matrix (Fin n) (Fin m) ℂ) (hY : ∀ i, Y * B i = C i * Y) : Y = 0 := by
  have hB' : (fun i => (B i)ᵀ) = fun i => complexOfEisenstein (BE i)ᵀ :=
    funext fun i => by rw [hB, complexOfEisenstein_transpose]
  have hC' : (fun i => (C i)ᵀ) = fun i => complexOfEisenstein (CE i)ᵀ :=
    funext fun i => by rw [hC, complexOfEisenstein_transpose]
  have hN' := congrArg complexOfEisenstein hN
  rw [complexOfEisenstein_mul, complexOfEisenstein_submatrix, complexOfEisenstein_smul,
    complexOfEisenstein_one, sitewiseEqMatrix_complexOfEisenstein, ← hB', ← hC'] at hN'
  exact left_intertwiner_eq_zero_of_certificate B C rows (complexOfEisenstein N)
    (eisensteinToComplex_ne_zero hc) hN' Y hY

end MPSTensor
