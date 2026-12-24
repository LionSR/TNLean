/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.Algebra.IsingCrossingCoefficients
public import TNLean.MPS.Examples.Ising.IsingFusionAlgebra

/-!
# The Ising blocks as F-symbol tensors

**Source.** Bultinck, Mariën, Williamson, Sahinoglu, Haegeman and Verstraete 2017
(arXiv:1511.08090), Appendix D.2 ("Ising string-net"), `References/1511.08090/AnyonsPEPS.tex`
lines 1305–1323: the fusion rules and the F-symbols of the Ising category.

**Formalized here.** The three blocks `A_1`, `A_ψ`, `A_σ` as one family, the Ising fusion
multiplicities, the F-symbols, and the identity of the letters of the blocks with F-symbols: a
physical letter is a fusion-tree label `(x', ρ, x)`, and the bond letters of the block `f` are
the pairs `(u, l)` with `N_{ul}^f > 0`.

**Local fix (normalization):** the stored tensor `isingSigma` is `√2` times the tensor `A_σ` of
the source, and the block `σ` is `(√2)⁻¹ • isingSigma`. Documented in
`docs/paper-gaps/bmwshv17_ising_boundary_tensor_normalization.tex`.

## Main definitions

* `IsingTwist.isingDim`, `IsingTwist.isingBlock`: the three blocks indexed by the labels
  `0 = 1`, `1 = ψ`, `2 = σ`.
* `IsingTwist.isingFusion`: the structure constants of the Ising fusion ring.
* `IsingTwist.isingFSymbol`: the complex F-symbols.
* `IsingTwist.isingBondLetter`: the bond letters `(u, l)` of each block.

## Main results

* `IsingTwist.isingBlock_apply_eq_fSymbol`: the letters of the blocks are F-symbols.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace IsingTwist

open MPOTensor Zsqrtd

/-! ### The blocks, the fusion rules and the F-symbols -/

/-- Bond dimensions of the three blocks `1, ψ, σ`. -/
def isingDim : Fin 3 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 4

/-- The three blocks `1, ψ, σ` of the Ising matrix product operator algebra, with the `σ` block
rescaled to the source's normalization (arXiv:1511.08090, lines 1308–1312). -/
def isingBlock : (a : Fin 3) → MPOTensor 10 (isingDim a)
  | 0 => isingOne
  | 1 => isingPsi
  | 2 => (Real.sqrt 2 : ℂ)⁻¹ • isingSigma

/-- The structure constants of the Ising fusion ring (arXiv:1511.08090, lines 1312 and 1323):
`1` is the unit, `ψ × ψ = 1`, `ψ × σ = σ × ψ = σ` and `σ × σ = 1 + ψ`.
Defined from the canonical table `TNLean.Algebra.IsingCrossing.fusionMultiplicity`. -/
def isingFusion (a b c : Fin 3) : ℕ :=
  TNLean.Algebra.IsingCrossing.fusionMultiplicity
    (TNLean.Algebra.IsingCrossing.Label.ofFin a)
    (TNLean.Algebra.IsingCrossing.Label.ofFin b)
    (TNLean.Algebra.IsingCrossing.Label.ofFin c)

/-- The Ising F-symbols scaled by `√2`, over `ℤ[√2]`. Source: arXiv:1511.08090,
`AnyonsPEPS.tex` lines 1245–1250 (the selection rule `δ_{abe} δ_{cde} δ_{adf} δ_{bcf}`, with
`δ_{ijk} = 1` when `N_{ij}^k > 0`) and lines 1314–1321 (the values): `√2 F^{σσσ}_{σef}` is `-1`
at `e = f = ψ` and `1` otherwise, `√2 F^{ψσψ}_{σσσ} = √2 F^{σψσ}_{ψσσ} = -√2`, and every other
admissible entry is `√2`. -/
def isingFSymbolZ (a b c d e f : Fin 3) : ℤ√2 :=
  if 0 < isingFusion a b e ∧ 0 < isingFusion c d e ∧ 0 < isingFusion a d f ∧
      0 < isingFusion b c f then
    if a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 then
      if e = 1 ∧ f = 1 then -1 else 1
    else if (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 2 ∧ e = 2 ∧ f = 2) ∨
        (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 1 ∧ e = 2 ∧ f = 2) then -sqrtd
    else sqrtd
  else 0

/-- Source: arXiv:1511.08090, `AnyonsPEPS.tex` lines 1245–1250 and 1314–1321. The complex
Ising F-symbols `F^{abc}_{def}`, labels in the order `1, ψ, σ`. -/
def isingFSymbol (a b c d e f : Fin 3) : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ * zsqrt2ToComplex (isingFSymbolZ a b c d e f)

/-! ### The formal blocks as F-symbol tensors -/

/-- Source: arXiv:1511.08090, `AnyonsPEPS.tex` line 1266. The bond letters of the block `f`: the
pairs `(u, l)` of plaquettes above and below the operator line with `N_{ul}^f > 0`, in the bond
order of the formal tensors `isingOneZ`, `isingPsiZ`, `isingSigmaZ`. -/
def isingBondLetter : (f : Fin 3) → Fin (isingDim f) → Fin 3 × Fin 3
  | 0 => ![(0, 0), (1, 1), (2, 2)]
  | 1 => ![(1, 0), (0, 1), (2, 2)]
  | 2 => ![(2, 0), (2, 1), (0, 2), (1, 2)]

/-- The letters of the formal blocks over `ℤ[√2]`, the `σ` block stored as `√2 A_σ`. -/
def isingBlockLetterZ :
    (f : Fin 3) → Fin 10 × Fin 10 → Matrix (Fin (isingDim f)) (Fin (isingDim f)) (ℤ√2)
  | 0 => isingOneZ
  | 1 => isingPsiZ
  | 2 => isingSigmaZ

/-- The factor that puts the formal letters of `isingBlockLetterZ` on the scale `√2 F`. -/
def isingBlockScaleZ : Fin 3 → ℤ√2 := ![sqrtd, sqrtd, 1]

/-- The letters of the formal blocks are the F-symbols `√2 F^{f c e}_{a b d}` at the upper label
`(b, e, a)` and the lower label `(c, e, d)`, with bond letters `(b, c)` and `(a, d)`. -/
private theorem isingBlockLetterZ_eq_fSymbol : ∀ (f : Fin 3) (h h' : Fin 10)
    (p q : Fin (isingDim f)),
    isingBlockScaleZ f * isingBlockLetterZ f (h, h') p q =
      if isingRho h = isingRho h' ∧ isingBondLetter f p = (isingLeft h, isingLeft h') ∧
          isingBondLetter f q = (isingRight h, isingRight h') then
        isingFSymbolZ f (isingLeft h') (isingRho h) (isingRight h) (isingLeft h) (isingRight h')
      else 0 := by
  decide +kernel

/-- Bridge: every entry of the block `isingBlock f` is the F-symbol `F^{f c e}_{a b d}` at the
upper label `h = (b, e, a)`, the lower label `h' = (c, e, d)` and the bond letters `p = (b, c)`,
`q = (a, d)`, and zero otherwise. -/
theorem isingBlock_apply_eq_fSymbol (f : Fin 3) (h h' : Fin 10) (p q : Fin (isingDim f)) :
    isingBlock f (h, h') p q =
      if isingRho h = isingRho h' ∧ isingBondLetter f p = (isingLeft h, isingLeft h') ∧
          isingBondLetter f q = (isingRight h, isingRight h') then
        isingFSymbol f (isingLeft h') (isingRho h) (isingRight h) (isingLeft h) (isingRight h')
      else 0 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  have key : isingBlock f (h, h') p q = (Real.sqrt 2 : ℂ)⁻¹ *
      zsqrt2ToComplex (isingBlockScaleZ f * isingBlockLetterZ f (h, h') p q) := by
    match f, p, q with
    | 0, p, q =>
      simp [isingBlock, isingBlockScaleZ, isingBlockLetterZ, isingOne, hs]
      rfl
    | 1, p, q =>
      simp [isingBlock, isingBlockScaleZ, isingBlockLetterZ, isingPsi, hs]
      rfl
    | 2, p, q =>
      simp [isingBlock, isingBlockScaleZ, isingBlockLetterZ, isingSigma]
      rfl
  rw [key, isingBlockLetterZ_eq_fSymbol]
  split_ifs <;> simp [isingFSymbol]

end IsingTwist
