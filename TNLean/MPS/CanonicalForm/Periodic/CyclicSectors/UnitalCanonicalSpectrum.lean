/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Irreducible.PositiveMapSpectralCharacterization
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Projection.JordanBlocks
import QICLean.Channel.Peripheral.Spectrum.SpectralRadius
import TNLean.MPS.Tensor.Defs
import QICLean.Kraus.Transfer
import QICLean.Kraus.BlockingTransfer

/-!
# Peripheral spectrum of a one-block unital canonical tensor

The three conditions of the TI canonical form imply irreducibility: the
transfer map is unital, has a faithful adjoint fixed point, and its fixed
matrices are scalar multiples of the identity. Its peripheral spectrum is
therefore cyclic. The number of peripheral eigenvalues determines the period;
the peripheral generalized eigenspaces are one-dimensional, so this count
does not discard algebraic multiplicities.

The positive adjoint fixed point need not be diagonal for these conclusions.
The diagonal representative in the source is a specialization.

## References

PGVWC07, arXiv:quant-ph/0608197, Theorems 4 and 5, `Th:TIcanonical` and
`Th:periodic`, source lines 740–766 and 849–880.
-/

open scoped Matrix BigOperators ComplexOrder MatrixOrder TNOperatorSpace

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ} [NeZero D]

open scoped Matrix.Norms.L2Operator in
private theorem unital_spectralSup_eq_one (A : MPTensor α (Fin D))
    (hOne : Kraus.mapLM A 1 = 1) :
    (⨆ μ ∈ spectrum ℂ (Kraus.mapLM A), ‖μ‖ₑ) = 1 := by
  simpa only [spectralRadius_eq_of_unital, AlgEquiv.spectrum_eq] using
    (Kraus.isPositiveMap_mapLM A).spectralRadius_eq_one_of_map_one_eq_one hOne

/-- The printed one-block unital canonical hypotheses imply irreducibility of
the actual transfer map; irreducibility is not an extra source hypothesis.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 4 and the proof of
Theorem 5, source lines 740–766 and 860–868. -/
theorem isIrreducible_transferMap_of_unital_canonical
    (A : MPTensor α (Fin D)) (hU : ∑ i, A i * (A i)ᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (hΛ : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hUnique : ∀ X, Kraus.mapLM A X = X → ∃ c : ℂ, X = c • 1) :
    IsIrreducibleMap (Kraus.mapLM A) := by
  have hOne : Kraus.mapLM A 1 = 1 := by
    simpa only [Kraus.transferMap_apply, Matrix.mul_one] using hU
  exact isIrreducibleMap_of_positive_posDef_eigenvectors_unique
    (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A) zero_lt_one
    Matrix.PosDef.one (by simpa only [Complex.ofReal_one, one_smul] using hOne)
    hΛ (by rw [Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose]; simpa using hΛfix)
    (fun X _ hX => hUnique X (by simpa only [Complex.ofReal_one, one_smul] using hX))

/-- The peripheral eigenvalue count in PGVWC07 Theorem 5 supplies a positive
period and a primitive generator of the actual unital transfer spectrum.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 5, lines 849–868. -/
theorem exists_peripheral_generator_of_unital_canonical
    (A : MPTensor α (Fin D)) (hU : ∑ i, A i * (A i)ᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (hΛ : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hUnique : ∀ X, Kraus.mapLM A X = X → ∃ c : ℂ, X = c • 1)
    (p : ℕ) (hp : (peripheralEigenvalues (Kraus.mapLM A)).ncard = p) :
    0 < p ∧ ∃ γ : ℂ, IsPrimitiveRoot γ p ∧
      peripheralEigenvalues (Kraus.mapLM A) =
        Set.range (fun k : Fin p => γ ^ k.val) := by
  have hIrr := isIrreducible_transferMap_of_unital_canonical A hU Λ hΛ hΛfix hUnique
  obtain ⟨m, hm, -, hper', -⟩ := SchwarzMap.wolf_theorem_6_6
    (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A)
    (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital A hU)
    (Kraus.mapLM_isSchwarzMap A hU) hIrr
  let γ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
  have hγ : IsPrimitiveRoot γ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hinj : Function.Injective (fun k : Fin m => γ ^ k.val) := by
    intro i j hij
    exact Fin.ext (hγ.pow_inj i.isLt j.isLt hij)
  have hmp : m = p := by
    rw [hper', Set.ncard_range_of_injective hinj, Nat.card_fin] at hp
    exact hp
  subst m
  exact ⟨hm, γ, hγ, hper'⟩

/-- Every peripheral eigenvalue of a one-block unital canonical tensor has
algebraic multiplicity one: its maximal generalized eigenspace is a line.

Source: the peripheral spectral structure invoked in PGVWC07,
arXiv:quant-ph/0608197, proof of Theorem 5, lines 860–868. -/
theorem peripheral_genEigenspace_finrank_eq_one_of_unital_canonical
    (A : MPTensor α (Fin D)) (hU : ∑ i, A i * (A i)ᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (hΛ : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hUnique : ∀ X, Kraus.mapLM A X = X → ∃ c : ℂ, X = c • 1)
    {μ : ℂ} (hμ : μ ∈ peripheralEigenvalues (Kraus.mapLM A)) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) μ) = 1 := by
  have hOne : Kraus.mapLM A 1 = 1 := by
    simpa only [Kraus.transferMap_apply, Matrix.mul_one] using hU
  have hSpace : Module.End.maxGenEigenspace (Kraus.mapLM A) μ =
      Module.End.eigenspace (Kraus.mapLM A) μ := by
    apply le_antisymm
    · intro X hX
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hX
      have h := IsPositiveMap.peripheral_Jordan_trivial_of_unital
        (Kraus.isPositiveMap_mapLM A) hOne μ hμ.2 k X hk
      exact Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp (by simpa using h))
    · exact Module.End.eigenspace_le_maxGenEigenspace
  rw [hSpace]
  exact SchwarzMap.peripheral_eigenspace_finrank_eq_one
    (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A) hOne (Kraus.mapLM_isSchwarzMap A hU)
    (isIrreducible_transferMap_of_unital_canonical A hU Λ hΛ hΛfix hUnique) hμ

end MPSTensor
