/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
public import QICLean.Algebra.Cohomology.CocycleCohomology
public import QICLean.Channel.Irreducible.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Kraus.Transfer
import QICLean.Spectral.Eigenvalue.AnticommutingEvenDimension
import QICLean.Spectral.Eigenvalue.KramersDegeneracy
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.KrausMap.KrausRepresentation

/-!
# Degeneracy of the entanglement spectrum in a symmetry-protected phase

**Source.** Cirac, Pérez-García, Schuch, Verstraete (arXiv:2011.12127), §III.A,
paragraph "Entanglement spectrum and edge modes",
`Papers/2011.12127/TN-Review-main.tex` line 1171: for an injective MPS in
canonical form with on-site symmetry, the fixed point `ρ` of the transfer map
inherits the symmetry, `X_g ρ X_g† = ρ`, and a projective virtual representation
with no one-dimensional invariant subspaces forces every eigenvalue of `ρ` to be
degenerate.

**Formalized here.** For a tensor with irreducible transfer map, in particular for every
normal tensor, normalized by `E(1) = 1` with positive definite fixed point `Λ` of the
adjoint transfer map, every virtual gauge `X` of a unitary on-site symmetry, `∑ⱼ uᵢⱼ Aʲ
= ζ X Aⁱ X⁻¹`, is a nonzero multiple of a unitary `W` with `W Λ W† = Λ`, so `X` commutes
with `Λ`. If the virtual projective representation of a unitary on-site symmetry group
has a non-trivial cohomology class, no eigenspace of `Λ` is one-dimensional: every
eigenvalue is degenerate. If two gauges anticommute, every eigenspace of `Λ` even has
even dimension.

The source writes the canonical form with the fixed point of `ρ ↦ ∑ Aⁱ ρ Aⁱ†`;
this development uses the mirror normalization `∑ Aⁱ Aⁱ† = 1` with `Λ` the
fixed point of `ρ ↦ ∑ Aⁱ† ρ Aⁱ`, as in the string-order modules.  Both describe
the half-chain reduced density matrix, whose spectrum is the entanglement
spectrum.  The anticommuting pair is the source's non-abelian projective
representation specialized to its smallest instance; the even dimension of
every eigenspace is the degeneracy the source asserts.

## Main results

* `MPSTensor.boundaryState_invariant_of_virtualUnitary` : a unitary virtual gauge `V`
  satisfies `V† Λ V = Λ`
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

variable {D : ℕ}

/-- Mixing the letters of a tensor by a unitary does not change its transfer map. -/
private lemma mapLM_unitary_mix {α : Type*} [Fintype α] [DecidableEq α] (A : MPTensor α (Fin D))
    {u : Matrix α α ℂ} (hu : u * uᴴ = 1) :
    Kraus.mapLM (fun i ↦ ∑ j, u i j • A j) = Kraus.mapLM A := LinearMap.ext fun Y ↦ by
  simpa using kraus_same_map_of_isometry_combination _ A u (mul_eq_one_comm.mp hu)
    (fun _ ↦ rfl) Y

/-- Mixing the letters of a tensor by a unitary does not change its adjoint transfer map. -/
private lemma mapLM_conjTranspose_unitary_mix {α : Type*} [Fintype α] [DecidableEq α]
    (A : MPTensor α (Fin D)) {u : Matrix α α ℂ} (hu : u * uᴴ = 1) :
    Kraus.mapLM (fun i ↦ (∑ j, u i j • A j)ᴴ) = Kraus.mapLM fun i ↦ (A i)ᴴ := by
  rw [← Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose, mapLM_unitary_mix A hu,
    Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose]

/-- If `Bⁱ = μ V Aⁱ V†` with `V` unitary and `|μ| = 1`, conjugation by `V` carries a fixed
point of the adjoint transfer map of `B` to the positive definite fixed point of that of
`A`, provided the traces agree and the transfer map of `A` is irreducible. -/
private lemma conjTranspose_mul_mul_eq_of_adjoint_fixedPoints {α : Type*} [Fintype α]
    {A B : MPTensor α (Fin D)} (hIrr : IsIrreducibleMap (Kraus.mapLM A))
    {Λ Λ' : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hΛ'fix : Kraus.mapLM (fun i => (B i)ᴴ) Λ' = Λ') (htrace : Λ'.trace = Λ.trace)
    {V : Matrix (Fin D) (Fin D) ℂ} {μ : ℂ} (hV : V * Vᴴ = 1) (hμ : ‖μ‖ = 1)
    (hB : ∀ i, B i = μ • (V * A i * Vᴴ)) :
    Vᴴ * Λ' * V = Λ := by
  obtain rfl | hD := eq_or_ne D 0
  · exact Subsingleton.elim _ _
  have : NeZero D := ⟨hD⟩
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  have hR : Kraus.mapLM (fun i ↦ (A i)ᴴ) (Vᴴ * Λ' * V) = Vᴴ * Λ' * V := by
    have h i : (A i)ᴴ * (Vᴴ * Λ' * V) * (A i)ᴴᴴ = Vᴴ * ((B i)ᴴ * Λ' * (B i)ᴴᴴ) * V := by
      have hμ' : star μ * μ = 1 := by simp [Complex.conj_mul', hμ]
      rw [hB i]
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_star]
      rw [mul_comm, hμ', one_smul]
      calc _ = Vᴴ * V * (A i)ᴴ * Vᴴ * Λ' * V * A i * (Vᴴ * V) := by
            simp only [hV', Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [Kraus.transferMap_apply]
    simp only [h, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Kraus.transferMap_apply (fun i ↦ (B i)ᴴ), hΛ'fix]
  obtain ⟨a, ha⟩ := eigenvector_eq_smul_of_irreducible_positive (Kraus.mapLM fun i ↦ (A i)ᴴ)
    (Kraus.isPositiveMap_mapLM _) (Kraus.isIrreducibleMap_mapLM_conjTranspose A hIrr) (r := 1)
    zero_le_one hΛpos (by simpa using hΛfix) (by simpa using hR)
  -- Comparing traces shows that the multiple is one.
  have htr : a * Λ.trace = 1 * Λ.trace := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← ha, Matrix.trace_mul_cycle, hV, Matrix.one_mul,
      one_mul, htrace]
  rw [ha, mul_right_cancel₀ hΛpos.trace_pos.ne' htr, one_smul]

/-- A phased virtual symmetry of a tensor with irreducible transfer map preserves
its stationary boundary state. This is the conclusion `V† Λ V = Λ` of
arXiv:0802.0447, Lemma 1. -/
theorem boundaryState_invariant_of_virtualUnitary
    {α : Type*} [Fintype α] [DecidableEq α] {A : MPTensor α (Fin D)}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A)) {u : Matrix α α ℂ} (hu : u * uᴴ = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {V : Matrix (Fin D) (Fin D) ℂ} {μ : ℂ} (hV : V * Vᴴ = 1) (hμ : ‖μ‖ = 1)
    (hInter : ∀ i, ∑ j : α, u i j • A j = μ • (V * A i * Vᴴ)) :
    Vᴴ * Λ * V = Λ :=
  conjTranspose_mul_mul_eq_of_adjoint_fixedPoints hIrr hΛpos hΛfix
    (by rw [mapLM_conjTranspose_unitary_mix A hu, hΛfix]) rfl hV hμ hInter

/-- **Virtual gauges can be chosen unitary and fix the boundary state.**
Source: arXiv:2011.12127, §III.A (`Papers/2011.12127/TN-Review-main.tex`
lines 1084 and 1171): for an injective tensor in canonical form the gauge of an
on-site symmetry is unitary up to a scalar, and by uniqueness of the fixed point
it leaves `Λ` invariant.

Here `E` is irreducible with `E(1) = 1`, as for a normal tensor in canonical form,
`Λ` is a positive definite fixed point of the adjoint transfer map, `u` is a unitary
on-site operator, and `∑ⱼ uᵢⱼ Aʲ = ζ X Aⁱ X⁻¹`.  The conclusion is `X = c W` with `W` unitary and
`W Λ W† = Λ`. -/
theorem exists_unitary_gauge_of_symmetry
    {α : Type*} [Fintype α] [DecidableEq α] {A : MPTensor α (Fin D)}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A))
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
  obtain rfl | hD := eq_or_ne D 0
  · exact ⟨1, by simp, by simp, Subsingleton.elim _ _, 1, one_ne_zero, Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD⟩
  have hBA := mapLM_unitary_mix A hu
  obtain ⟨U, c, hc, hXU, hζ1, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_unital_irreducible
    (B := fun i ↦ ∑ j, u i j • A j) X ζ hζ hX hNorm (hBA ▸ hNorm) (hBA ▸ hIrr)
  set W : Matrix (Fin D) (Fin D) ℂ := (U : Matrix (Fin D) (Fin D) ℂ)
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  refine ⟨W, hWW, mul_eq_one_comm.mp hWW, ?_, c, hc, hXU⟩
  calc W * Λ * Wᴴ = W * (Wᴴ * Λ * W) * Wᴴ := by
        rw [boundaryState_invariant_of_virtualUnitary hIrr hu hΛpos hΛfix hWW hζ1 hU]
    _ = W * Wᴴ * Λ * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = Λ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]

/-- **The virtual gauges commute with the boundary state.**
Source: arXiv:2011.12127, §III.A (`Papers/2011.12127/TN-Review-main.tex`
line 1171): "Because of the uniqueness of the corresponding eigenvalue, `ρ` has
to inherit all symmetries of the MPS and will hence be invariant under the
transformation `X_g ρ X_g† = ρ`." -/
theorem commute_boundaryState_of_symmetry
    {α : Type*} [Fintype α] [DecidableEq α] {A : MPTensor α (Fin D)}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A))
    (hNorm : Kraus.mapLM A 1 = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {u : Matrix α α ℂ} (hu : u * uᴴ = 1)
    {X : GL (Fin D) ℂ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hX : ∀ i, ∑ j : α, u i j • A j =
      ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    Commute Λ (X : Matrix (Fin D) (Fin D) ℂ) := by
  obtain ⟨W, hWW, hWW', hWΛ, c, -, hc⟩ :=
    exists_unitary_gauge_of_symmetry hIrr hNorm hΛpos hΛfix hu hζ hX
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

Here `E` is irreducible with `E(1) = 1`, `Λ` is a positive definite fixed point of the
adjoint transfer map, `U` is a unitary on-site representation, and `ρ` is a virtual
projective representation of the symmetry up to nonzero phases,
`∑ⱼ U(g)ᵢⱼ Aʲ = ζ(g) ρ(g⁻¹) Aⁱ ρ(g⁻¹)⁻¹` (the source's `e^{iφ(g)}`; `ζ = 1` is the
relation produced by `exists_projectiveRepresentation_of_isOnSiteSymmetric`).  If the
factor system of `ρ` has a non-trivial class, no eigenspace of `Λ` is one-dimensional. -/
theorem finrank_eigenspace_ne_one_of_isNontrivialClass {G : Type} [Group G]
    {α : Type*} [Fintype α] [DecidableEq α] {A : MPTensor α (Fin D)}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A))
    (hNorm : Kraus.mapLM A 1 = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {U : G →* Matrix α α ℂ} (hU : ∀ g, U g * (U g)ᴴ = 1)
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
  refine commute_boundaryState_of_symmetry hIrr hNorm hΛpos hΛfix (hU h⁻¹) (hζ h⁻¹)
    (fun i => ?_)
  simpa [twistedTensor] using hρ h⁻¹ i

/-- **Even degeneracy of the entanglement spectrum.**
Source: arXiv:2011.12127, §III.A, paragraph "Entanglement spectrum and edge
modes" (`Papers/2011.12127/TN-Review-main.tex` line 1171): a non-abelian
projective virtual representation forces every eigenvalue of the fixed point `ρ`
to be degenerate.

For an irreducible transfer map with `E(1) = 1` and positive definite adjoint fixed point
`Λ`, if two unitary on-site symmetries have virtual gauges `X` and `Y` that
anticommute, `X Y = -Y X`, then every eigenspace of `Λ` has even dimension. -/
theorem even_finrank_eigenspace_of_anticommuting_gauges
    {α : Type*} [Fintype α] [DecidableEq α] {A : MPTensor α (Fin D)}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A))
    (hNorm : Kraus.mapLM A 1 = 1)
    {Λ : Matrix (Fin D) (Fin D) ℂ} (hΛpos : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    {u v : Matrix α α ℂ} (hu : u * uᴴ = 1) (hv : v * vᴴ = 1)
    {X Y : GL (Fin D) ℂ} {ζ η : ℂ} (hζ : ζ ≠ 0) (hη : η ≠ 0)
    (hX : ∀ i, ∑ j : α, u i j • A j =
      ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hY : ∀ i, ∑ j : α, v i j • A j =
      η • ((Y : Matrix (Fin D) (Fin D) ℂ) * A i *
        ((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hXY : (X : Matrix (Fin D) (Fin D) ℂ) * Y = -((Y : Matrix (Fin D) (Fin D) ℂ) * X))
    (μ : ℂ) :
    Even (Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' Λ) μ)) :=
  Matrix.even_finrank_eigenspace_of_anticommute (Units.isUnit X) (Units.isUnit Y)
    (commute_boundaryState_of_symmetry hIrr hNorm hΛpos hΛfix hu hζ hX)
    (commute_boundaryState_of_symmetry hIrr hNorm hΛpos hΛfix hv hη hY) hXY μ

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

/-- Unital normalization and irreducibility supply the positive definite adjoint
fixed point of the canonical tensor. Source: arXiv:quant-ph/0608197,
Theorem `Th:TIcanonical`, proof lines 827--832. -/
theorem exists_posDef_adjoint_fixedPoint_of_isIrreducibleMap_unital
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D] {A : MPTensor α (Fin D)}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A)) (hNorm : Kraus.mapLM A 1 = 1) :
    ∃ Λ : Matrix (Fin D) (Fin D) ℂ,
      Λ.PosDef ∧ Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ := by
  obtain ⟨Λ, hΛ, hEig⟩ := SchwarzMap.exists_posDef_traceAdjoint_fixedPoint (Kraus.mapLM A)
    (Kraus.isPositiveMap_mapLM A) hNorm hIrr
  rw [Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose] at hEig
  exact ⟨Λ, hΛ, hEig⟩

/-- A unitary physical rotation of a tensor with irreducible unital transfer map,
when it is a virtual gauge change, is implemented by a unitary bond matrix. Source:
arXiv:1010.3732, Section II.C, “Isometric form and symmetries”. -/
theorem exists_unitary_covariance_of_isIrreducibleMap_unital
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} [NeZero D]
    {A : MPTensor α (Fin D)}
    (hIrr : IsIrreducibleMap (Kraus.mapLM A)) (hNorm : Kraus.mapLM A 1 = 1)
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ)
    (hCov : GaugeEquiv A (rotatePhysical U A)) :
    ∃ W : Matrix.unitaryGroup (Fin D) ℂ,
      rotatePhysical U A = fun i => (W : Matrix (Fin D) (Fin D) ℂ) * A i *
        (W : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  obtain ⟨Λ, hΛ, hFix⟩ := exists_posDef_adjoint_fixedPoint_of_isIrreducibleMap_unital hIrr hNorm
  obtain ⟨X, hX⟩ := hCov
  obtain ⟨W, hWW, hW'W, _, c, hc, hXW⟩ := exists_unitary_gauge_of_symmetry
    hIrr hNorm hΛ hFix ((Matrix.mem_unitaryGroup_iff).mp hU)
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
