/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Fibonacci.FibonacciGSymbol

/-!
# Fibonacci string-net: fusion rules on both edge labels

**Source.** Bultinck, Mariën, Williamson, Sahinoglu, Haegeman and Verstraete 2017
(arXiv:1511.08090), Appendix D.1.1, `References/1511.08090/AnyonsPEPS.tex` line 1268: the blocks
`B_1`, `B_τ` of the string-net operator tensor `G^{abc}_{def} √(v_a v_b v_c v_d)`
(lines 1257–1267) satisfy the Fibonacci fusion rules.

**Formalized here.** The Fibonacci F-symbols are unitary and satisfy the pentagon equation; both
identities are decided over `ℤ[σ]`. Hence they are the fusion isometries of the string-net
tensors whose physical letters record the plaquettes on both sides of an edge, and the periodic
operators of the F-symbol tensors on the letters (plaquette, edge label) obey the fusion rules.
Through the diagonal bond similarity `mpo_fibStringNetTensor` this gives the source's fusion rules
for its tensor on the full alphabet, stated as an instance of `MPOTensor.IsMPOFusionAlgebra` with
the table `fibNim`.

## Main definitions

* `FibonacciCompression.fibFusionIsometries`: the exact fusion decomposition on the triples (left
  plaquette, edge label, right plaquette).

## Main results

* `FibonacciCompression.isMultiplicityFreeFSymbol_fib`: the F-symbols are unitary, without
  multiplicities, and satisfy the pentagon equation.
* `FibonacciCompression.isMPOFusionAlgebra_fibStringNetTensor`: the source's blocks satisfy the
  Fibonacci fusion rules on both edge labels.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
-/

@[expose] public section

noncomputable section

namespace FibonacciCompression

open GoldenInt MPOTensor

private theorem fibFSymbolGolden_admissible : ∀ a b y x c w : Fin 2,
    fibFSymbolGolden a b y x c w ≠ 0 →
      fibNim a b c ≠ 0 ∧ fibNim c y x ≠ 0 ∧ fibNim a w x ≠ 0 ∧ fibNim b y w ≠ 0 := by
  decide +kernel

private theorem fibFSymbolGolden_orthogonal : ∀ a b y x c c' : Fin 2, fibNim a b c ≠ 0 →
    fibNim c y x ≠ 0 → fibNim a b c' ≠ 0 → fibNim c' y x ≠ 0 →
    ∑ w, fibFSymbolGolden a b y x c w * fibFSymbolGolden a b y x c' w =
      if c = c' then 1 else 0 := by
  decide +kernel

/-- The pentagon equation of the Fibonacci F-symbols over `ℤ[σ]`.

Source: arXiv:1511.08090, section "Associativity and the pentagon equation", lines 237--300. -/
theorem fibFSymbolGolden_pentagon : ∀ a b x u v y w w' r : Fin 2,
    fibFSymbolGolden a w r u x w' * fibFSymbolGolden b y r w' w v =
      ∑ c, fibFSymbolGolden a b y x c w * fibFSymbolGolden c y r u x v *
        fibFSymbolGolden a b v u c w' := by
  decide +kernel

private theorem star_fibFSymbol (a b c d e f : Fin 2) :
    star (fibFSymbol a b c d e f) = fibFSymbol a b c d e f := by
  have hσ : star (goldenToComplex sigma) = goldenToComplex sigma := by simp [goldenSigmaComplex]
  have hτ : ∀ e f, star (goldenToComplex (fibFTauGolden e f)) =
      goldenToComplex (fibFTauGolden e f) := fun e f ↦ by
    fin_cases e <;> fin_cases f <;> simp [fibFTauGolden, hσ, -goldenToComplex_sigma]
  rw [fibFSymbol, fibFSymbolGolden]
  split_ifs
  · exact hτ _ _
  · simp
  · simp

/-- **The Fibonacci F-symbols are unitary solutions of the pentagon equation**, without
multiplicities.

Source: arXiv:1511.08090, Appendix D.1.1, lines 1240--1257. -/
theorem isMultiplicityFreeFSymbol_fib : IsMultiplicityFreeFSymbol fibNim fibFSymbol where
  le_one := by decide
  admissible {a b y x c w} hne := fibFSymbolGolden_admissible a b y x c w
    fun h ↦ hne (by rw [fibFSymbol, h, map_zero])
  orthonormal {a b y x c c'} h₁ h₂ h₃ h₄ := by
    have h := congrArg goldenToComplex (fibFSymbolGolden_orthogonal a b y x c c' h₁ h₂ h₃ h₄)
    simp only [map_sum, map_mul, apply_ite goldenToComplex, map_one, map_zero] at h
    simp only [star_fibFSymbol]
    exact h
  pentagon a b x u v y w w' r := by
    have h := congrArg goldenToComplex (fibFSymbolGolden_pentagon a b x u v y w w' r)
    simp only [map_sum, map_mul] at h
    simp only [star_fibFSymbol]
    exact h

/-- **The Fibonacci string-net tensors on triples have an exact fusion decomposition.** The
physical letters record the plaquettes on both sides of an edge and the edge label, and the
F-symbols are the isometries. -/
def fibFusionIsometries : FusionIsometries (fSymbolTensor fibFSymbol fibBondEquiv id)
    fun a b c ↦ Fin (fibNim a b c) :=
  isMultiplicityFreeFSymbol_fib.fusionIsometries fibBondEquiv id Function.injective_id
    (fun _ _ _ _ ↦ ⟨_, rfl⟩) fun _ ↦ rfl

/-- Source: arXiv:1511.08090, `AnyonsPEPS.tex` line 1268: the blocks `B_1`, `B_τ` of the
string-net operator tensor `G^{abc}_{def} √(v_a v_b v_c v_d)` satisfy the Fibonacci fusion rules,
on the full alphabet of four physical letters (plaquette, edge label) per site. -/
theorem isMPOFusionAlgebra_fibStringNetTensor :
    IsMPOFusionAlgebra fibStringNetTensor fibNim := fun a b L hL ↦ by
  simp only [mpo_fibStringNetTensor]
  exact isMultiplicityFreeFSymbol_fib.mpo_fSymbolPairTensor_mul fibSiteEquiv fibBondEquiv a b hL

end FibonacciCompression
