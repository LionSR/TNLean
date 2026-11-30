/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.Stationary.StationarySupportCompression
import TNLean.MPS.ParentHamiltonian.Stationary.FaithfulParentFiniteGap
import TNLean.MPS.ParentHamiltonian.Stationary.FaithfulParentInteractionGap
import TNLean.MPS.ParentHamiltonian.LocalExpectation.SuppliedIsometryInsertion
import QICLean.Channel.FixedPoint.MeanErgodic.Cesaro

/-!
# Finite and infinite parent gaps for stationary MPS states

A normalized tensor with a nonzero positive stationary matrix can be compressed
to faithful stationary generators for the identical quasi-local state. Those
generators yield a positive parent interaction whose sufficiently long open
kernels are their boundary spaces. The original generated state belongs to its
zero-energy face. The same interaction has one uniform finite-volume norm
gap at every length and one positive literal commutator gap in every pure
state in that face. No purity of the original generated state is asserted.

**Scope restriction (supplied stationary generators):** The tensor and its
nonzero positive stationary matrix are supplied. Constructing them from an
arbitrary GVBS boundary-limit presentation remains separate; see
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
The finite kernels are the compressed boundary spaces; no equality with the
original tensor's full boundary spaces is asserted.

Source context: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2,
Section 3, lines 1394--1483, Lemma existenceinteraction, lines 2195--2230,
and Section 6, lines 2649--2675.

## Constructed parent interactions for stationary MPS states

A normalized tensor with a nonzero positive stationary matrix can be compressed
to faithful stationary generators for the identical quasi-local state. Those
generators yield a positive parent interaction whose sufficiently long open
kernels are their boundary spaces. The original generated state belongs to its
zero-energy face, and one positive literal commutator gap holds in every pure
state in that face. No purity of the original generated state is asserted.

**Scope restriction (supplied stationary generators):** The tensor and its
nonzero positive stationary matrix are supplied. Constructing them from an
arbitrary GVBS boundary-limit presentation remains separate; see
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
The finite kernels are the compressed boundary spaces; no equality with the
original tensor's full boundary spaces is asserted.

Source context: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2,
Section 3, lines 1394--1483, Lemma existenceinteraction, lines 2195--2230,
and Section 6, lines 2649--2675.

## Constructed stationary states and parent gaps from a supplied isometry

A supplied physical-first isometry gives trace-preserving tensor generators.
Their channel has a stationary density matrix. Compressing its support gives
faithful generators for the same state, and a positive parent interaction
with finite and infinite gaps.

**Scope restriction (supplied physical isometry):** The isometry is supplied.
No construction from an arbitrary GVBS boundary-limit presentation is asserted;
see docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
The finite kernels belong to the faithful compressed generators, and need not
be the full boundary spaces of the original slices.

Source context: Nachtergaele, arXiv:cond-mat/9410110, equations (3.5)--(3.6),
lines 1436--1450, Theorems 1.1--1.2, and Section 6. Stationary-density existence
uses the trace-preserving channel fixed-point theorem, proved by Cesàro means.
-/

open MPTensor

section

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {d D : ℕ}

/-- A stationary MPS state with a nonzero positive virtual matrix has faithful
compressed generators and a constructed positive parent interaction. The
original state lies in the zero-energy face. The same interaction has a
uniform finite-volume gap above the kernel and a positive literal commutator gap in every
pure state in that face. Dimensions, faithfulness, the interaction, and its
finite kernel property are derived internally.
Source context: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2,
Section 3, Lemma existenceinteraction, and Section 6. -/
theorem exists_positive_parent_finite_and_quasiLocal_gap_of_leftCanonical_of_posSemidef_fixedPoint
    (A : MPSTensor d D) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ ≠ 0) (hFix : Kraus.map A ρ = ρ) :
    ∃ (E : ℕ) (hE : 0 < E) (B : MPSTensor d E)
      (σ : Matrix (Fin E) (Fin E) ℂ) (hB : IsLeftCanonical B)
      (hσ : σ.PosDef) (hσFix : Kraus.map B σ = σ),
      let _ : NeZero E := ⟨Nat.ne_of_gt hE⟩
      let _ : NeZero d := ⟨hB.physDim_ne_zero⟩
      quasiLocalExpectation A hA hρ hFix htr =
        quasiLocalExpectation B hB hσ.posSemidef hσFix (ne_of_gt hσ.trace_pos) ∧
    ∃ R : ℕ, 0 < R ∧ ∃ h : Matrix (Cfg d R) (Cfg d R) ℂ,
      h.PosSemidef ∧
      (∀ N, R ≤ N → LinearMap.ker
        (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) = ((groundSpace B N).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) ∧
      quasiLocalExpectation A hA hρ hFix htr ∈
        parentGroundStateFace h ∧
      ∃ δ : ℝ, 0 < δ ∧
      (∀ N, ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ) ∧
      ∃ γ : ℝ, 0 < γ ∧
      ∀ φ : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ,
        φ ∈ parentGroundStateFace h → IsPureQuasiLocalState (Fin d) φ →
        ∀ (a : ℤ) {k : ℕ} (X : Matrix (Cfg d k) (Cfg d k) ℂ),
          0 < k → φ (quasiLocalIntervalObservable (Fin d) a k X) = 0 →
          ∀ {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ},
            Tendsto ℓ f atTop → Tendsto r f atTop →
          ∃ e : ℂ, Tendsto (fun n => φ
            (star (quasiLocalIntervalObservable (Fin d) a k X) *
              (quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                  ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian) *
                quasiLocalIntervalObservable (Fin d) a k X -
                quasiLocalIntervalObservable (Fin d) a k X *
                  quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                    ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian)))) f (𝓝 e) ∧
            (γ : ℂ) * φ (star (quasiLocalIntervalObservable (Fin d) a k X) *
              quasiLocalIntervalObservable (Fin d) a k X) ≤ e := by
  obtain ⟨E, hE, _V, B, σ, hB, hσ, hσFix, _hV, _hVrange,
    _hCorner, _hσEq, _hInt, _hTrace, hStateEq⟩ :=
    exists_faithful_quasiLocalExpectation_supportCompression_of_leftCanonical
      A hA hρ htr hFix
  let _ : NeZero E := ⟨Nat.ne_of_gt hE⟩
  let _ : NeZero d := ⟨hB.physDim_ne_zero⟩
  obtain ⟨R, hR, h, hh, hKernel, hMember, δ, hδ, hFinite, γ, hγ, hGap⟩ :=
    exists_positive_parent_finite_and_quasiLocal_gap_of_leftCanonical_of_posDef_fixedPoint
      B hB hσ hσFix
  refine ⟨E, hE, B, σ, hB, hσ, hσFix, hStateEq,
    R, hR, h, hh, hKernel, ?_, δ, hδ, hFinite, γ, hγ, hGap⟩
  exact hStateEq.symm ▸ hMember

end MPSTensor

end

section

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {d D : ℕ}

/-- A stationary MPS state with a nonzero positive virtual matrix has faithful
compressed generators and a constructed positive parent interaction. The
original state lies in the zero-energy face, and one positive literal
commutator gap holds in every pure state in that face. Dimensions, faithfulness,
the interaction, and its finite kernel property are derived internally.
Source context: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2,
Section 3, Lemma existenceinteraction, and Section 6. -/
theorem exists_positive_parent_interaction_quasiLocal_gap_of_leftCanonical_of_posSemidef_fixedPoint
    (A : MPSTensor d D) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ ≠ 0) (hFix : Kraus.map A ρ = ρ) :
    ∃ (E : ℕ) (hE : 0 < E) (B : MPSTensor d E)
      (σ : Matrix (Fin E) (Fin E) ℂ) (hB : IsLeftCanonical B)
      (hσ : σ.PosDef) (hσFix : Kraus.map B σ = σ),
      let _ : NeZero E := ⟨Nat.ne_of_gt hE⟩
      let _ : NeZero d := ⟨hB.physDim_ne_zero⟩
      quasiLocalExpectation A hA hρ hFix htr =
        quasiLocalExpectation B hB hσ.posSemidef hσFix (ne_of_gt hσ.trace_pos) ∧
    ∃ R : ℕ, 0 < R ∧ ∃ h : Matrix (Cfg d R) (Cfg d R) ℂ,
      h.PosSemidef ∧
      (∀ N, R ≤ N → LinearMap.ker
        (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) = ((groundSpace B N).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) ∧
      quasiLocalExpectation A hA hρ hFix htr ∈
        parentGroundStateFace h ∧
      ∃ γ : ℝ, 0 < γ ∧
      ∀ φ : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ,
        φ ∈ parentGroundStateFace h → IsPureQuasiLocalState (Fin d) φ →
        ∀ (a : ℤ) {k : ℕ} (X : Matrix (Cfg d k) (Cfg d k) ℂ),
          0 < k → φ (quasiLocalIntervalObservable (Fin d) a k X) = 0 →
          ∀ {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ},
            Tendsto ℓ f atTop → Tendsto r f atTop →
          ∃ e : ℂ, Tendsto (fun n => φ
            (star (quasiLocalIntervalObservable (Fin d) a k X) *
              (quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                  ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian) *
                quasiLocalIntervalObservable (Fin d) a k X -
                quasiLocalIntervalObservable (Fin d) a k X *
                  quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                    ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian)))) f (𝓝 e) ∧
            (γ : ℂ) * φ (star (quasiLocalIntervalObservable (Fin d) a k X) *
              quasiLocalIntervalObservable (Fin d) a k X) ≤ e := by
  obtain ⟨E, hE, _V, B, σ, hB, hσ, hσFix, _hV, _hVrange,
    _hCorner, _hσEq, _hInt, _hTrace, hStateEq⟩ :=
    exists_faithful_quasiLocalExpectation_supportCompression_of_leftCanonical
      A hA hρ htr hFix
  let _ : NeZero E := ⟨Nat.ne_of_gt hE⟩
  let _ : NeZero d := ⟨hB.physDim_ne_zero⟩
  obtain ⟨R, hR, h, hh, hKernel, hMember, γ, hγ, hGap⟩ :=
    exists_positive_parent_interaction_quasiLocal_gap_of_leftCanonical_of_posDef_fixedPoint
      B hB hσ hσFix
  refine ⟨E, hE, B, σ, hB, hσ, hσFix, hStateEq,
    R, hR, h, hh, hKernel, ?_, γ, hγ, hGap⟩
  exact hStateEq.symm ▸ hMember

end MPSTensor

end

section

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {d D : ℕ}

/-- A supplied isometry of positive virtual dimension admits a normalized
stationary positive virtual matrix. No faithfulness is assumed.
Source context: Nachtergaele, arXiv:cond-mat/9410110, equation (3.6),
lines 1445--1450, with the trace-preserving channel fixed-point theorem. -/
theorem exists_stationary_density_tensorOfPhysicalIsometry
    [NeZero D] (V : Matrix (Fin d × Fin D) (Fin D) ℂ) (hV : Vᴴ * V = 1) :
    ∃ ρ : Matrix (Fin D) (Fin D) ℂ,
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧ Kraus.map (tensorOfPhysicalIsometry V) ρ = ρ := by
  have hChannel := Kraus.isChannel_mapLM (tensorOfPhysicalIsometry V)
    (isLeftCanonical_tensorOfPhysicalIsometry V hV)
  obtain ⟨ρ, ⟨hρ, htr⟩, _hSupport, hFix⟩ :=
    hChannel.exists_fixed_density_of_preserves_compression
      (E := Kraus.mapLM (tensorOfPhysicalIsometry V)) (P := 1)
      ⟨Matrix.isHermitian_one, one_mul _⟩ one_ne_zero (fun X => by simp)
  exact ⟨ρ, hρ, htr, hFix⟩

/-- A supplied physical-first isometry of positive virtual dimension gives
normalized stationary state data and a constructed positive parent interaction
with finite and infinite gaps. The original generated state is preserved under
faithful support compression; no purity of that state is asserted.
Source context: Nachtergaele, arXiv:cond-mat/9410110, equation (3.6),
Theorems 1.1--1.2, and Section 6, for the supplied-isometry representation. -/
theorem exists_positive_parent_finite_and_quasiLocal_gap_of_physical_isometry
    [NeZero D] (V : Matrix (Fin d × Fin D) (Fin D) ℂ) (hV : Vᴴ * V = 1) :
    let A := tensorOfPhysicalIsometry V
    let hA := isLeftCanonical_tensorOfPhysicalIsometry V hV
    ∃ (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosSemidef)
      (htr : Matrix.trace ρ ≠ 0) (hFix : Kraus.map A ρ = ρ),
      Matrix.trace ρ = 1 ∧
    ∃ (E : ℕ) (hE : 0 < E) (B : MPSTensor d E)
      (σ : Matrix (Fin E) (Fin E) ℂ) (hB : IsLeftCanonical B)
      (hσ : σ.PosDef) (hσFix : Kraus.map B σ = σ),
      let _ : NeZero E := ⟨Nat.ne_of_gt hE⟩
      let _ : NeZero d := ⟨hB.physDim_ne_zero⟩
      quasiLocalExpectation A hA hρ hFix htr =
        quasiLocalExpectation B hB hσ.posSemidef hσFix (ne_of_gt hσ.trace_pos) ∧
    ∃ R : ℕ, 0 < R ∧ ∃ h : Matrix (Cfg d R) (Cfg d R) ℂ,
      h.PosSemidef ∧
      (∀ N, R ≤ N → LinearMap.ker
        (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) = ((groundSpace B N).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) ∧
      quasiLocalExpectation A hA hρ hFix htr ∈
        parentGroundStateFace h ∧
      ∃ δ : ℝ, 0 < δ ∧
      (∀ N, ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ) ∧
      ∃ γ : ℝ, 0 < γ ∧
      ∀ φ : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ,
        φ ∈ parentGroundStateFace h → IsPureQuasiLocalState (Fin d) φ →
        ∀ (a : ℤ) {k : ℕ} (X : Matrix (Cfg d k) (Cfg d k) ℂ),
          0 < k → φ (quasiLocalIntervalObservable (Fin d) a k X) = 0 →
          ∀ {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ},
            Tendsto ℓ f atTop → Tendsto r f atTop →
          ∃ e : ℂ, Tendsto (fun n => φ
            (star (quasiLocalIntervalObservable (Fin d) a k X) *
              (quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                  ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian) *
                quasiLocalIntervalObservable (Fin d) a k X -
                quasiLocalIntervalObservable (Fin d) a k X *
                  quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
                    ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian)))) f (𝓝 e) ∧
            (γ : ℂ) * φ (star (quasiLocalIntervalObservable (Fin d) a k X) *
              quasiLocalIntervalObservable (Fin d) a k X) ≤ e := by
  obtain ⟨ρ, hρ, hTrace, hFix⟩ := exists_stationary_density_tensorOfPhysicalIsometry V hV
  have htr : Matrix.trace ρ ≠ 0 := hTrace.trans_ne one_ne_zero
  refine ⟨ρ, hρ, htr, hFix, hTrace, ?_⟩
  exact exists_positive_parent_finite_and_quasiLocal_gap_of_leftCanonical_of_posSemidef_fixedPoint
    (tensorOfPhysicalIsometry V) (isLeftCanonical_tensorOfPhysicalIsometry V hV) hρ htr hFix

end MPSTensor

end
