/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Uncle.UncleWallGramQuadratic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Measure
import QICLean.Algebra.Module.QuadraticFormRadical
import TNLean.MPS.ParentHamiltonian.Uncle.UncleWallGramSlopePositive
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generic positivity of the one-wall norm coefficient

The source wall coefficient is a nonnegative real quadratic form.
Its zero set is its radical, a real linear subspace; the explicit positive
wall witness makes this subspace proper. Consequently its complement is
open and dense and the exceptional set has zero additive Haar measure.

Source: arXiv:1210.6613, proof of Lemma lowenergystates, lines 1250–1265.
These are the one-wall coefficients. The two-wall norm estimate
still needs the separating-transfer factorization error bound.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder TNOperatorSpace Topology
open MeasureTheory Filter

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}

private theorem wallMatrix_secondCountableTopology (a b : ℕ) :
    SecondCountableTopology (Matrix (Fin a) (Fin b) ℂ) := by
  let : SecondCountableTopology (Fin b → ℂ) := inferInstance
  exact inferInstanceAs (SecondCountableTopology (Fin a → Fin b → ℂ))

omit [DecidableEq α] [Fintype α] in
private theorem wallFamily_secondCountableTopology [Finite α] (a b : ℕ) :
    SecondCountableTopology (α → Matrix (Fin a) (Fin b) ℂ) := by
  have : Fintype α := Fintype.ofFinite α
  let : SecondCountableTopology (Matrix (Fin a) (Fin b) ℂ) :=
    wallMatrix_secondCountableTopology a b
  infer_instance

omit [DecidableEq α] [Fintype α] in
private theorem wallFamily_borelSpace [Finite α] (a b : ℕ) :
    BorelSpace (α → Matrix (Fin a) (Fin b) ℂ) := by
  have : Fintype α := Fintype.ofFinite α
  let : SecondCountableTopology (Matrix (Fin a) (Fin b) ℂ) :=
    wallMatrix_secondCountableTopology a b
  let : BorelSpace (Fin b → ℂ) := Pi.borelSpace
  let : BorelSpace (Matrix (Fin a) (Fin b) ℂ) := Pi.borelSpace
  exact Pi.borelSpace

/-- A nonzero nonnegative quadratic form is positive almost everywhere after composition
with a surjective linear map: its zero set is its radical, a proper subspace. -/
private theorem ae_quadratic_comp_pos {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] (hV : BorelSpace V) [AddCommGroup W]
    [Module ℝ W]
    (Q : QuadraticForm ℝ W) (hQ : ∀ x, 0 ≤ Q x) (hQ₀ : Q ≠ 0) (f : V →ₗ[ℝ] W)
    (hf : Function.Surjective f) (μ : Measure V) (hμ : Measure.IsAddHaarMeasure μ) :
    ∀ᵐ v ∂μ, 0 < Q (f v) := by
  have hproper : Q.radical.comap f ≠ ⊤ := fun h ↦
    QuadraticForm.radical_ne_top_of_ne_zero Q hQ₀
      (Submodule.comap_injective_of_surjective hf (h.trans (Submodule.comap_top f).symm))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule μ _ hproper)]
    with v hv
  exact lt_of_le_of_ne (hQ _) fun h ↦
    hv ((QuadraticForm.mem_radical_iff_of_nonneg Q hQ _).mpr h.symm)

omit [DecidableEq α] in
private theorem uncleWallNormSlope_pos_of_quadratic_pos
    {A : MPTensor α (Fin a)} {B : MPTensor α (Fin b)}
    {ρ : Matrix (Fin a) (Fin a) ℂ} (hρ : ρ.PosSemidef)
    (hA : Kraus.adjointMap A ρ = ρ) (hB : Kraus.mapLM B 1 = 1)
    (hSpect : Kraus.mixedMapSpectralRadius A B < 1) {R : α → Matrix (Fin a) (Fin b) ℂ}
    (hR : 0 < uncleWallSlopeQuadratic A B ρ hSpect R) : 0 < uncleWallNormSlope A B R ρ := by
  rw [uncleWallSlopeQuadratic_apply] at hR
  exact Complex.pos_iff.mpr ⟨hR,
    (Complex.nonneg_iff.mp (uncleWallNormSlope_nonneg A B R ρ hρ hA hB hSpect)).2⟩

omit [DecidableEq α] in
/-- The zero set of the source quadratic coefficient is its real
linear radical. This is derived from nonnegative finite Gram
weights, not assumed as a genericity premise; arXiv:1210.6613,
proof of Lemma lowenergystates. -/
theorem uncleWallSlopeQuadratic_mem_radical_iff
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hρ : ρ.PosSemidef)
    (hA : Kraus.adjointMap A ρ = ρ) (hB : Kraus.mapLM B 1 = 1)
    (hSpect : Kraus.mixedMapSpectralRadius A B < 1)
    (R : α → Matrix (Fin a) (Fin b) ℂ) :
    R ∈ (uncleWallSlopeQuadratic A B ρ hSpect).radical ↔
      uncleWallSlopeQuadratic A B ρ hSpect R = 0 := by
  classical
  exact QuadraticForm.mem_radical_iff_of_nonneg _
    (uncleWallSlopeQuadratic_nonneg A B ρ hρ hA hB hSpect) R

omit [DecidableEq α] in
/-- The exceptional subspace of zero wall coefficients is proper in
the source full-perturbation setting; arXiv:1210.6613, proof of Lemma
lowenergystates, nonzero quadratic coefficient. -/
theorem uncleWallSlopeQuadratic_radical_ne_top [NeZero a] [NeZero b]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R₀ : α → Matrix (Fin a) (Fin b) ℂ)
    (L₀ : α → Matrix (Fin b) (Fin a) ℂ)
    (hPert : Kraus.IsInjective (uncleBoundaryLetter A B R₀ L₀))
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hρ : ρ.PosDef)
    (hSpect : Kraus.mixedMapSpectralRadius A B < 1) :
    (uncleWallSlopeQuadratic A B ρ hSpect).radical ≠ ⊤ := by
  classical
  exact QuadraticForm.radical_ne_top_of_ne_zero _
      (uncleWallSlopeQuadratic_ne_zero A B R₀ L₀ hPert ρ hρ hSpect)

omit [DecidableEq α] in
/-- Positive wall slopes form an open dense set under the source
canonical normalizations and full perturbation span. This assertion
concerns the coefficient itself, not the full two-wall trial norm;
arXiv:1210.6613, proof of Lemma lowenergystates. The source's footnote on
"almost surely" (lines 491--495) asks for this besides probability one. -/
theorem uncleWallSlopeQuadratic_positive_open_dense [NeZero a] [NeZero b]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R₀ : α → Matrix (Fin a) (Fin b) ℂ)
    (L₀ : α → Matrix (Fin b) (Fin a) ℂ)
    (hPert : Kraus.IsInjective (uncleBoundaryLetter A B R₀ L₀))
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hρ : ρ.PosDef)
    (hA : Kraus.adjointMap A ρ = ρ) (hB : Kraus.mapLM B 1 = 1)
    (hSpect : Kraus.mixedMapSpectralRadius A B < 1) :
    IsOpen {R | 0 < uncleWallSlopeQuadratic A B ρ hSpect R} ∧
      Dense {R | 0 < uncleWallSlopeQuadratic A B ρ hSpect R} := by
  classical
  let S := (uncleWallSlopeQuadratic A B ρ hSpect).radical
  have hproper : S ≠ ⊤ :=
    uncleWallSlopeQuadratic_radical_ne_top A B R₀ L₀ hPert ρ hρ hSpect
  have hset : {R | 0 < uncleWallSlopeQuadratic A B ρ hSpect R} = (S : Set _)ᶜ := by
    ext R
    exact (uncleWallSlopeQuadratic_nonneg A B ρ hρ.posSemidef hA hB hSpect R).lt_iff_ne'.trans
      (uncleWallSlopeQuadratic_mem_radical_iff A B ρ hρ.posSemidef hA hB hSpect R).not.symm
  rw [hset]
  refine ⟨S.isClosed_of_finiteDimensional.isOpen_compl, ?_⟩
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  exact hproper (S.eq_top_of_nonempty_interior' (Set.ne_empty_iff_nonempty.mp h))

omit [DecidableEq α] in
/-- The zero wall coefficient has zero additive Haar measure;
arXiv:1210.6613, proof of Lemma lowenergystates. The exceptional set is
the derived proper linear radical of its nonnegative quadratic form. -/
theorem uncleWallSlopeQuadratic_zero_measure [NeZero a] [NeZero b]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R₀ : α → Matrix (Fin a) (Fin b) ℂ)
    (L₀ : α → Matrix (Fin b) (Fin a) ℂ)
    (hPert : Kraus.IsInjective (uncleBoundaryLetter A B R₀ L₀))
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hρ : ρ.PosDef)
    (hA : Kraus.adjointMap A ρ = ρ) (hB : Kraus.mapLM B 1 = 1)
    (hSpect : Kraus.mixedMapSpectralRadius A B < 1)
    (μ : Measure (α → Matrix (Fin a) (Fin b) ℂ)) [hμ : Measure.IsAddHaarMeasure μ] :
    μ {R | uncleWallSlopeQuadratic A B ρ hSpect R = 0} = 0 := by
  classical
  have h := ae_quadratic_comp_pos (wallFamily_borelSpace (α := α) a b) _
    (uncleWallSlopeQuadratic_nonneg A B ρ hρ.posSemidef hA hB hSpect)
    (uncleWallSlopeQuadratic_ne_zero A B R₀ L₀ hPert ρ hρ hSpect)
    LinearMap.id Function.surjective_id μ hμ
  exact measure_eq_zero_iff_ae_notMem.mpr (h.mono fun _ hR ↦ hR.ne')

omit [DecidableEq α] in
/-- Almost every wall has strictly positive limiting Gram slope
under the source canonical normalizations and a full perturbation span.
This supplies the one-wall generic positivity step; the two-wall norm
factorization estimate remains separate. Source: arXiv:1210.6613,
proof of Lemma lowenergystates, lines 1250–1265. -/
theorem uncleWallNormSlope_ae_pos [NeZero a] [NeZero b]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R₀ : α → Matrix (Fin a) (Fin b) ℂ)
    (L₀ : α → Matrix (Fin b) (Fin a) ℂ)
    (hPert : Kraus.IsInjective (uncleBoundaryLetter A B R₀ L₀))
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hρ : ρ.PosDef)
    (hA : Kraus.adjointMap A ρ = ρ) (hB : Kraus.mapLM B 1 = 1)
    (hSpect : Kraus.mixedMapSpectralRadius A B < 1)
    (μ : Measure (α → Matrix (Fin a) (Fin b) ℂ)) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ R ∂μ, 0 < uncleWallNormSlope A B R ρ := by
  classical
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (uncleWallSlopeQuadratic_zero_measure A B R₀ L₀ hPert ρ hρ hA hB hSpect μ)] with R hR
  exact uncleWallNormSlope_pos_of_quadratic_pos hρ.posSemidef hA hB hSpect
    (lt_of_le_of_ne (uncleWallSlopeQuadratic_nonneg A B ρ hρ.posSemidef hA hB hSpect R)
      (Ne.symm hR))

omit [DecidableEq α] in
/-- For almost every pair of walls, both one-wall limiting
coefficients are strictly positive. A single additive Haar measure on
the pair space is used; independence of component measures is not a
hypothesis. Source: arXiv:1210.6613, proof of Lemma lowenergystates,
the two quadratic coefficients in the norm factorization. -/
theorem uncleWallNormSlope_pair_ae_pos [NeZero a] [NeZero b]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R₀ : α → Matrix (Fin a) (Fin b) ℂ)
    (L₀ : α → Matrix (Fin b) (Fin a) ℂ)
    (hPert : Kraus.IsInjective (uncleBoundaryLetter A B R₀ L₀))
    (ρA : Matrix (Fin a) (Fin a) ℂ) (hρA : ρA.PosDef)
    (ρB : Matrix (Fin b) (Fin b) ℂ) (hρB : ρB.PosDef)
    (hA : Kraus.adjointMap A ρA = ρA) (hB : Kraus.adjointMap B ρB = ρB)
    (hUA : Kraus.mapLM A 1 = 1) (hUB : Kraus.mapLM B 1 = 1)
    (μ : Measure ((α → Matrix (Fin a) (Fin b) ℂ) ×
      (α → Matrix (Fin b) (Fin a) ℂ))) [hμ : Measure.IsAddHaarMeasure μ] :
    ∀ᵐ P ∂μ, 0 < uncleWallNormSlope A B P.1 ρA ∧
      0 < uncleWallNormSlope B A P.2 ρB := by
  classical
  have hAB := uncleBoundaryLetter_mixedMapSpectralRadius_lt_one A B R₀ L₀ hPert
    hUA hUB ρA hρA ρB hρB hA hB
  have hBA := (mixedMapSpectralRadius_comm B A).trans_lt hAB
  let := wallFamily_secondCountableTopology (α := α) a b
  let := wallFamily_secondCountableTopology (α := α) b a
  let := wallFamily_borelSpace (α := α) a b
  let := wallFamily_borelSpace (α := α) b a
  have hV : BorelSpace ((α → Matrix (Fin a) (Fin b) ℂ) × (α → Matrix (Fin b) (Fin a) ℂ)) :=
    Prod.borelSpace
  have hd := card_gt_bond_sq_of_injective_perturbation A B R₀ L₀ hPert
  filter_upwards [
    ae_quadratic_comp_pos hV _ (uncleWallSlopeQuadratic_nonneg A B ρA hρA.posSemidef hA hUB hAB)
      (uncleWallSlopeQuadratic_ne_zero_of_bond_sq_lt A B ρA hρA hd.2 hAB)
      (LinearMap.fst ℝ _ _) Prod.fst_surjective μ hμ,
    ae_quadratic_comp_pos hV _ (uncleWallSlopeQuadratic_nonneg B A ρB hρB.posSemidef hB hUA hBA)
      (uncleWallSlopeQuadratic_ne_zero_of_bond_sq_lt B A ρB hρB hd.1 hBA)
      (LinearMap.snd ℝ _ _) Prod.snd_surjective μ hμ] with P hP₁ hP₂
  exact ⟨uncleWallNormSlope_pos_of_quadratic_pos hρA.posSemidef hA hUB hAB hP₁,
    uncleWallNormSlope_pos_of_quadratic_pos hρB.posSemidef hB hUA hBA hP₂⟩

end MPSTensor
