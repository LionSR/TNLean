/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
public import QICLean.Algebra.Cohomology.CocycleCohomology
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Spectral.Eigenvalue.AnticommutingEvenDimension
import QICLean.Spectral.Eigenvalue.KramersDegeneracy
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Transfer.Correlation.StringOrderAux
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import TNLean.Tactic.Attr
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap

/-!
# Degeneracy of the entanglement spectrum in a symmetry-protected phase

**Source.** Cirac, Pérez-García, Schuch, Verstraete (arXiv:2011.12127), §III.A,
paragraph "Entanglement spectrum and edge modes",
`Papers/2011.12127/TN-Review-main.tex` line 1171: for an injective MPS in
canonical form with on-site symmetry, the fixed point `ρ` of the transfer map
inherits the symmetry, `X_g ρ X_g† = ρ`, and a projective virtual representation
with no one-dimensional invariant subspaces forces every eigenvalue of `ρ` to be
degenerate.

**Formalized here.** For an injective tensor normalized by `E(1) = 1` with
positive definite fixed point `Λ` of the adjoint transfer map, every virtual
gauge `X` of a unitary on-site symmetry, `∑ⱼ uᵢⱼ Aʲ = ζ X Aⁱ X⁻¹`, is a nonzero
multiple of a unitary `W` with `W Λ W† = Λ`, so `X` commutes with `Λ`.  If the
virtual projective representation of a unitary on-site symmetry group has a
non-trivial cohomology class, no eigenspace of `Λ` is one-dimensional: every
eigenvalue is degenerate.  If two gauges anticommute, every eigenspace of `Λ`
even has even dimension.

The source writes the canonical form with the fixed point of `ρ ↦ ∑ Aⁱ ρ Aⁱ†`;
this development uses the mirror normalization `∑ Aⁱ Aⁱ† = 1` with `Λ` the
fixed point of `ρ ↦ ∑ Aⁱ† ρ Aⁱ`, as in the string-order modules.  Both describe
the half-chain reduced density matrix, whose spectrum is the entanglement
spectrum.  The anticommuting pair is the source's non-abelian projective
representation specialized to its smallest instance; the even dimension of
every eigenspace is the degeneracy the source asserts.

## Main results

* `MPSTensor.exists_unitary_gauge_of_symmetry` : every virtual gauge of a unitary
  on-site symmetry is a nonzero multiple of a unitary fixing `Λ`
* `MPSTensor.commute_boundaryState_of_symmetry` : every such gauge commutes with `Λ`
* `MPSTensor.finrank_eigenspace_ne_one_of_isNontrivialClass` : a virtual projective
  representation with non-trivial class leaves no one-dimensional eigenspace of `Λ`
* `MPSTensor.even_finrank_eigenspace_of_anticommuting_gauges` : two anticommuting
  gauges force every eigenspace of `Λ` to have even dimension
* `MPSTensor.twistedTensor_block_eq_gauge` : a virtual gauge of an on-site
  symmetry is also a virtual gauge of the blocked symmetry of the blocked tensor

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- Cirac, Pérez-García,
  Schuch, Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder ScalarCohomology

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPSTensor

variable {d D : ℕ}

/-- The companion family attached to `uᴴ` is the physical twist by `u`. -/
private lemma twistedMixedCompanion_conjTranspose (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    twistedMixedCompanion A uᴴ i = ∑ j : Fin d, u i j • A j := by
  simp [twistedMixedCompanion, Matrix.conjTranspose_apply]

/-- The numbered-alphabet case of the theorem below. -/
private theorem exists_unitary_gauge_of_symmetry_fin
    {A : MPSTensor d D} (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1)
    {X : GL (Fin D) ℂ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hX : ∀ i, ∑ j : Fin d, u i j • A j =
      ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    ∃ W : Matrix (Fin D) (Fin D) ℂ, W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧ W * Λ * Wᴴ = Λ ∧
      ∃ c : ℂ, c ≠ 0 ∧ (X : Matrix (Fin D) (Fin D) ℂ) = c • W := by
  classical
  rcases eq_or_ne D 0 with hD | hD
  · subst hD
    exact ⟨1, by simp, by simp, Subsingleton.elim _ _, 1, one_ne_zero,
      Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD⟩
  -- Normalize the boundary state to trace one.
  have htr_pos : 0 < Λ.trace := hΛpos.trace_pos
  have htr_ne : Λ.trace ≠ 0 := htr_pos.ne'
  set Λ' : Matrix (Fin D) (Fin D) ℂ := (Λ.trace)⁻¹ • Λ with hΛ'
  have hΛ'pos : Λ'.PosDef := hΛpos.smul (inv_pos.mpr htr_pos)
  have hΛ'tr : Λ'.trace = 1 := by
    rw [hΛ', Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]
  have hΛ'fix : Kraus.mapLM (fun i => (A i)ᴴ) Λ' = Λ' := by
    rw [hΛ', map_smul, hΛfix]
  have hu' : uᴴ * uᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hu
  have hGauge : GaugePhaseEquiv A (twistedMixedCompanion A uᴴ) :=
    ⟨X, ζ, hζ, fun i => by rw [twistedMixedCompanion_conjTranspose, hX i]⟩
  obtain ⟨V, μ, hVV, hVV', hμ, hrel⟩ :=
    virtualUnitary_of_gaugePhaseEquiv_twisted A hA uᴴ hu' hNorm hGauge
  have hinv : Vᴴ * Λ' * V = Λ' :=
    boundaryState_invariant_of_virtualUnitary A hA uᴴ hu' Λ' hΛ'pos hΛ'tr hΛ'fix
      V μ hVV hVV' hμ hrel
  -- Undo the physical twist: `A = μ ζ (V X) A (V X)⁻¹`.
  let Vgl : GL (Fin D) ℂ := ⟨V, Vᴴ, hVV, hVV'⟩
  have hback : ∀ k, A k = (μ * ζ) •
      (((Vgl * X : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * A k *
        (((Vgl * X)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
    intro k
    have hmix := unitary_mix_inverse A uᴴ
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hu) k
    calc A k = ∑ i : Fin d, (starRingEnd ℂ) (uᴴ i k) • (∑ j : Fin d, uᴴ i j • A j) :=
          hmix.symm
      _ = ∑ i : Fin d, u k i • (μ • (V * A i * Vᴴ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrel i, Matrix.conjTranspose_apply]
          simp
      _ = μ • (V * (∑ i : Fin d, u k i • A i) * Vᴴ) := by
          simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Matrix.mul_smul,
            Matrix.smul_mul, smul_comm μ]
      _ = _ := by
          rw [hX k]
          simp only [Vgl, Units.val_mul, mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, Matrix.mul_assoc]
          congr 3
  obtain ⟨-, a, ha⟩ := gauge_phase_unique hA (X := 1) (Y := (Vgl * X)⁻¹) (c := μ * ζ)
    (fun i => by simpa [Matrix.mul_assoc] using hback i)
  -- `1 = a (V X)⁻¹`, so `X = a V⁻¹ = a V†`.
  have hVX : ((Vgl * X : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      (a : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    have := congrArg (· * ((Vgl * X : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) ha
    simp only [Units.val_one, Matrix.one_mul, Matrix.smul_mul, Units.inv_mul] at this
    exact this
  refine ⟨Vᴴ, by simpa using hVV', by simpa using hVV, ?_, a, a.ne_zero, ?_⟩
  · have h := congrArg (fun M => (Λ.trace) • M) hinv
    simp only [hΛ', Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ htr_ne,
      one_smul] at h
    simpa [Matrix.conjTranspose_conjTranspose] using h
  · have := congrArg (fun M => Vᴴ * M) hVX
    simp only [Units.val_mul, ← Matrix.mul_assoc] at this
    simpa [Vgl, hVV', Matrix.mul_smul] using this
/-- **Virtual gauges can be chosen unitary and fix the boundary state.**
Source: arXiv:2011.12127, §III.A (`Papers/2011.12127/TN-Review-main.tex`
lines 1084 and 1171): for an injective tensor in canonical form the gauge of an
on-site symmetry is unitary up to a scalar, and by uniqueness of the fixed point
it leaves `Λ` invariant.

Here `A` is injective with `E(1) = 1`, `Λ` is a positive definite fixed point of
the adjoint transfer map, `u` is a unitary on-site operator, and
`∑ⱼ uᵢⱼ Aʲ = ζ X Aⁱ X⁻¹`.  The conclusion is `X = c W` with `W` unitary and
`W Λ W† = Λ`. -/
theorem exists_unitary_gauge_of_symmetry
    {α : Type*} [Fintype α] [DecidableEq α] {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {u : Matrix α α ℂ} (hu : u * uᴴ = 1)
    {X : GL (Fin D) ℂ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hX : ∀ i, ∑ j : α, u i j • A j =
      ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    ∃ W : Matrix (Fin D) (Fin D) ℂ, W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧ W * Λ * Wᴴ = Λ ∧
      ∃ c : ℂ, c ≠ 0 ∧ (X : Matrix (Fin D) (Fin D) ℂ) = c • W := by
  let e := Fintype.equivFin α
  have hT : ∀ B : MPTensor α (Fin D),
      Kraus.mapLM (fun i => B (e.symm i)) = Kraus.mapLM B := fun B =>
    LinearMap.ext fun Y => by
      simp only [Kraus.transferMap_apply]
      exact e.symm.sum_comp fun j => B j * Y * (B j)ᴴ
  refine exists_unitary_gauge_of_symmetry_fin (A := fun i => A (e.symm i))
    (u := u.submatrix e.symm e.symm) ?_ ((congrArg (· 1) (hT A)).trans hNorm) hΛpos
    ((congrArg (· Λ) (hT fun i => (A i)ᴴ)).trans hΛfix) ?_ hζ ?_
  · unfold Kraus.IsInjective
    rw [show Set.range (fun i => A (e.symm i)) = Set.range A from e.symm.surjective.range_comp _]
    exact hA
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hu, Matrix.submatrix_one_equiv]
  · intro i
    rw [← hX (e.symm i)]
    exact e.symm.sum_comp fun j => u (e.symm i) j • A j

/-- **The virtual gauges commute with the boundary state.**
Source: arXiv:2011.12127, §III.A (`Papers/2011.12127/TN-Review-main.tex`
line 1171): "Because of the uniqueness of the corresponding eigenvalue, `ρ` has
to inherit all symmetries of the MPS and will hence be invariant under the
transformation `X_g ρ X_g† = ρ`." -/
theorem commute_boundaryState_of_symmetry
    {A : MPSTensor d D} (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1)
    {X : GL (Fin D) ℂ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hX : ∀ i, ∑ j : Fin d, u i j • A j =
      ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    Commute Λ (X : Matrix (Fin D) (Fin D) ℂ) := by
  obtain ⟨W, hWW, hWW', hWΛ, c, -, hc⟩ :=
    exists_unitary_gauge_of_symmetry hA hNorm hΛpos hΛfix hu hζ hX
  have hcomm : W * Λ = Λ * W := by
    calc W * Λ = W * Λ * (Wᴴ * W) := by rw [hWW', Matrix.mul_one]
      _ = (W * Λ * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = Λ * W := by rw [hWΛ]
  rw [hc]
  exact (Commute.smul_right hcomm.symm c)

/-- **Degeneracy of the entanglement spectrum.**
Source: arXiv:2011.12127, §III.A, paragraph "Entanglement spectrum and edge
modes" (`Papers/2011.12127/TN-Review-main.tex` line 1171): for an injective MPS in
canonical form with on-site symmetry whose virtual projective representation is
non-trivial, every eigenvalue of the fixed point `ρ` has degenerate multiplicity.

Here `A` is injective with `E(1) = 1`, `Λ` is a positive definite fixed point of the
adjoint transfer map, `U` is a unitary on-site representation, and `ρ` is a virtual
projective representation of the symmetry up to nonzero phases,
`∑ⱼ U(g)ᵢⱼ Aʲ = ζ(g) ρ(g⁻¹) Aⁱ ρ(g⁻¹)⁻¹` (the source's `e^{iφ(g)}`; `ζ = 1` is the
relation produced by `virtual_rep_of_symmetric_injective`).  If the factor system of
`ρ` has a non-trivial class, no eigenspace of `Λ` is one-dimensional. -/
theorem finrank_eigenspace_ne_one_of_isNontrivialClass {G : Type} [Group G]
    {A : MPSTensor d D} (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {U : G →* Matrix (Fin d) (Fin d) ℂ} (hU : ∀ g, U g * (U g)ᴴ = 1)
    {ω : ScalarCocycle G}
    (ρ : ProjectiveRepresentation (D := D) ω)
    {ζ : G → ℂ} (hζ : ∀ g, ζ g ≠ 0)
    (hρ : ∀ g i, twistedTensor A U g i =
      ζ g • ((ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρ.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hω : groupCohomology.IsMulCocycle₂ ω)
    (hnt : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ hω) ≠ 0)
    (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' Λ) μ) ≠ 1 := by
  refine ρ.finrank_eigenspace_ne_one_of_commute hω hnt (fun h => ?_) μ
  refine commute_boundaryState_of_symmetry hA hNorm hΛpos hΛfix (hU h⁻¹) (hζ h⁻¹)
    (fun i => ?_)
  simpa [twistedTensor] using hρ h⁻¹ i

/-- **Even degeneracy of the entanglement spectrum.**
Source: arXiv:2011.12127, §III.A, paragraph "Entanglement spectrum and edge
modes" (`Papers/2011.12127/TN-Review-main.tex` line 1171): a non-abelian
projective virtual representation forces every eigenvalue of the fixed point `ρ`
to be degenerate.

For an injective tensor with `E(1) = 1` and positive definite adjoint fixed point
`Λ`, if two unitary on-site symmetries have virtual gauges `X` and `Y` that
anticommute, `X Y = -Y X`, then every eigenspace of `Λ` has even dimension. -/
theorem even_finrank_eigenspace_of_anticommuting_gauges
    {A : MPSTensor d D} (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {u v : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) (hv : v * vᴴ = 1)
    {X Y : GL (Fin D) ℂ} {ζ η : ℂ} (hζ : ζ ≠ 0) (hη : η ≠ 0)
    (hX : ∀ i, ∑ j : Fin d, u i j • A j =
      ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hY : ∀ i, ∑ j : Fin d, v i j • A j =
      η • ((Y : Matrix (Fin D) (Fin D) ℂ) * A i *
        ((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hXY : (X : Matrix (Fin D) (Fin D) ℂ) * Y = -((Y : Matrix (Fin D) (Fin D) ℂ) * X))
    (μ : ℂ) :
    Even (Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' Λ) μ)) :=
  Matrix.even_finrank_eigenspace_of_anticommute (Units.isUnit X) (Units.isUnit Y)
    (commute_boundaryState_of_symmetry hA hNorm hΛpos hΛfix hu hζ hX)
    (commute_boundaryState_of_symmetry hA hNorm hΛpos hΛfix hv hη hY) hXY μ

/-- A virtual gauge of an on-site symmetry is also a virtual gauge of the
Kronecker-power symmetry of the blocked tensor: if the `g`-twist of `A` is
`R Aⁱ R⁻¹`, then the `g`-twist of `Kraus.block A L` is `R (Kraus.block A L)ᴵ R⁻¹`. -/
theorem twistedTensor_block_eq_gauge {G : Type*} [Monoid G] {α : Type*} [Fintype α]
    [DecidableEq α] {A : MPTensor α (Fin D)}
    {U : G →* Matrix α α ℂ} {g : G} {R : GL (Fin D) ℂ}
    (hR : ∀ i, twistedTensor A U g i =
      (R : Matrix (Fin D) (Fin D) ℂ) * A i * ((R⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (L : ℕ) (I : Fin L → α) :
    twistedTensor (Kraus.block A L) (blockKronAction L U) g I =
      (R : Matrix (Fin D) (Fin D) ℂ) * Kraus.block A L I *
        ((R⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) := by
  rw [twistedTensor_block_comm]
  exact evalWord_gauge R hR _

/-- Unital normalization and injectivity supply the positive definite adjoint
fixed point of the canonical tensor. Source: arXiv:quant-ph/0608197,
Theorem `Th:TIcanonical`, proof lines 827--832. -/
theorem exists_posDef_adjoint_fixedPoint_of_isInjective_unital
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsInjective A) (hNorm : Kraus.mapLM A 1 = 1) :
    ∃ Λ : Matrix (Fin D) (Fin D) ℂ,
      Λ.PosDef ∧ Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ := by
  obtain ⟨Λ, hΛ, hEig⟩ := SchwarzMap.exists_posDef_traceAdjoint_fixedPoint (Kraus.mapLM A)
    (Kraus.isPositiveMap_mapLM A) hNorm (Kraus.injective_implies_irreducibleCP A hA)
  rw [Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose] at hEig
  exact ⟨Λ, hΛ, hEig⟩

/-- A unitary physical rotation of a unital injective tensor, when it is a
virtual gauge change, is implemented by a unitary bond matrix. Source:
arXiv:1010.3732, Section II.C, “Isometric form and symmetries”. -/
theorem exists_unitary_covariance_of_isInjective_unital
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} [NeZero D]
    {A : MPTensor α (Fin D)}
    (hA : Kraus.IsInjective A) (hNorm : Kraus.mapLM A 1 = 1)
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ)
    (hCov : GaugeEquiv A (rotatePhysical U A)) :
    ∃ W : Matrix.unitaryGroup (Fin D) ℂ,
      rotatePhysical U A = fun i => (W : Matrix (Fin D) (Fin D) ℂ) * A i *
        (W : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  obtain ⟨Λ, hΛ, hFix⟩ := exists_posDef_adjoint_fixedPoint_of_isInjective_unital hA hNorm
  obtain ⟨X, hX⟩ := hCov
  obtain ⟨W, hWW, hW'W, _, c, hc, hXW⟩ := exists_unitary_gauge_of_symmetry
    hA hNorm hΛ hFix ((Matrix.mem_unitaryGroup_iff).mp hU)
    (ζ := 1) one_ne_zero (fun i => by simpa only [one_smul, rotatePhysical_apply] using hX i)
  have hInv : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = c⁻¹ • Wᴴ := by
    have hMul : W * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = c⁻¹ • 1 := by
      have h := congrArg (c⁻¹ • ·) (show
        (X : Matrix (Fin D) (Fin D) ℂ) *
          ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = 1 by simp)
      rw [hXW] at h
      simpa (disch := exact hc) only [matrix_reciprocal_smul] using h
    calc
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
          Wᴴ * (W * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
            rw [← Matrix.mul_assoc, hW'W, Matrix.one_mul]
      _ = c⁻¹ • Wᴴ := by rw [hMul, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨⟨W, Matrix.mem_unitaryGroup_iff.mpr hWW⟩, ?_⟩
  funext i
  rw [hX i, hXW, hInv]
  simp (disch := exact hc) only [matrix_reciprocal_smul]

end MPSTensor
