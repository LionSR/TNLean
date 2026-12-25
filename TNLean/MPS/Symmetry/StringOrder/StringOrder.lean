/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Correlation.StringOrderDefs
public import QICLean.Algebra.Cohomology.CocycleCohomology
public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TNLean.MPS.Transfer.Correlation.StringOrderAux
import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# String order parameters and local symmetry equivalence

This file proves equivalences between fixed-twist virtual-boundary nondecay,
local symmetry, and peripheral twisted eigenmatrices for injective MPS tensors.
It also proves the SPT phase labels and virtual-boundary universality results.
Physical endpoint string order and projective nontriviality are treated
separately in `PhysicalStringPhase`.

The core definitions — the twisted transfer map, string order parameter, and
conditions C1/C2/C3 with their equivalences — are imported from companion
modules.  This file proves the main spectral, local-symmetry, and
string-order universality theorems that use them.

## Main definitions

* `MPSTensor.IsSameSPTPhase` — two MPS are in the same SPT phase when their
  virtual representation cocycles are cohomologous

## Main results

* `MPSTensor.twistedTransfer_eigenvalue_norm_le_one_of_irreducible` — eigenvalue bound
* `MPSTensor.twistedTransfer_modulus_one_implies_gaugePhase` — modulus-one
  rigidity bridge
* `MPSTensor.stringOrder_iff_localSymmetry` — fixed-twist virtual-boundary
  nondecay ↔ local symmetry (for injective MPS)
* `MPSTensor.localSymmetry_iff_spectralRadius_one` — local symmetry ↔
  ρ(ℰ_u) = 1
* `MPSTensor.hasStringOrder_of_symmetric_injective` — string order holds
  universally for injective symmetric MPS with canonical FCS data
* `MPSTensor.hasStringOrder_iff_of_symmetric_injective` — string order
  existence agrees for any two injective symmetric tensors, so it does not
  separate SPT phases

## References

* Pérez-García, Wolf, Sanz, Verstraete, Cirac, arXiv:0802.0447 (PRL 2008)
* Chen, Gu, Wen, Phys. Rev. B 83, 035107 (2011), arXiv:1008.3745 — SPT
  classification (not formalized here)
* Schuch, Pérez-García, Cirac, Phys. Rev. B 84, 165139 (2011),
  arXiv:1010.3732, Section II.F — SPT classification (not formalized here)
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder Kraus ScalarCohomology TNOperatorSpace

namespace MPSTensor

variable {d D : ℕ}

/-! ### Main equivalence theorems -/

section MainTheorems

/-- Every eigenvalue of an injective normalized tensor's twisted transfer map has
modulus at most one. This is the injective specialization of the irreducible
eigenvalue bound; its conclusion bounds an eigenvalue, not the spectral radius.
Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem twistedTransfer_spectralRadius_le_one
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V) :
    ‖ev‖ ≤ 1 :=
  twistedTransfer_eigenvalue_norm_le_one_of_irreducible
    A (Kraus.injective_implies_irreducibleCP A hA) u hu hNorm ev V hV hEig

/-- For an injective normalized tensor, a modulus-one twisted-transfer eigenvalue
forces gauge-phase equivalence with the twisted companion.
Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem twistedTransfer_modulus_one_implies_gaugePhase
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V)
    (hev : ‖ev‖ = 1) :
    GaugePhaseEquiv A (twistedMixedCompanion A u) :=
  twistedTransfer_modulus_one_implies_gaugePhase_of_irreducible
    A (Kraus.injective_implies_irreducibleCP A hA) u hu hNorm ev V hV hEig hev

/-- If string order exists for `u`, then the twisted companion family is gauge-phase
equivalent to the original tensor.  The proof extracts a modulus-one peripheral
eigenvalue from the non-decaying boundary sequence and applies the mixed-transfer
rigidity theorem. -/
theorem gaugePhaseEquiv_twisted_of_hasStringOrder
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hNorm : Kraus.mapLM A 1 = 1)
    (hSO : HasStringOrder A u Λ) :
    GaugePhaseEquiv A (twistedMixedCompanion A u) := by
  rcases eq_or_ne D 0 with hD | hD
  · subst hD
    exact ⟨1, 1, one_ne_zero, fun i => by ext a; exact Fin.elim0 a⟩
  have : NeZero D := ⟨hD⟩
  let V := Matrix (Fin D) (Fin D) ℂ
  let Φ : (V →ₗ[ℂ] V) ≃ₐ[ℂ] (V →L[ℂ] V) := Module.End.toContinuousLinearMap V
  let F' : Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
      (twistedTransferMap A u)
  obtain ⟨X, Y, hnot0⟩ := not_tendsto_zero_of_hasStringOrder A u Λ hSO
  have hsr_ge : spectralRadius ℂ F' ≥ 1 := by
    have hsr_not_lt : ¬ spectralRadius ℂ F' < 1 := by
      intro hlt
      have hlt' :
          spectralRadius ℂ
            ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
              (A.twistedTransferMap u)) < 1 := by
        change spectralRadius ℂ F' < 1
        exact hlt
      exact hnot0 (stringOrderBoundaryParam_tendsto_zero_of_spectralRadius_lt_one
        A u Λ X Y hlt')
    exact le_of_not_gt hsr_not_lt
  have : Nontrivial V := by
    have : Nonempty (Fin D) := ⟨⟨0, NeZero.pos D⟩⟩
    exact Matrix.nonempty
  have : Nontrivial (V →L[ℂ] V) := ContinuousLinearMap.instNontrivialId
  have : FiniteDimensional ℂ (V →L[ℂ] V) := Φ.toLinearEquiv.finiteDimensional
  have hF'_nonempty : (spectrum ℂ F').Nonempty :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ F'
  have hcompact : IsCompact (spectrum ℂ F') := by
    have : CompleteSpace (V →L[ℂ] V) := FiniteDimensional.completeSpace ℂ (V →L[ℂ] V)
    exact spectrum.isCompact ℂ F'
  obtain ⟨μ, hμ_spec, hμ_max⟩ :=
    hcompact.exists_isMaxOn hF'_nonempty continuous_nnNorm.continuousOn
  have hμ_rad : (‖μ‖₊ : ENNReal) = spectralRadius ℂ F' := by
    rw [spectralRadius_eq_of_unital, ← eNorm_eq_nnNorm]
    exact le_antisymm
      (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ F') ↦ ‖k‖ₑ) μ hμ_spec)
      (iSup₂_le fun k hk ↦ by
        rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
        exact_mod_cast hμ_max hk)
  have hμ_spec_Φ : μ ∈ spectrum ℂ (Φ (twistedTransferMap A u)) := by
    change μ ∈ spectrum ℂ F'
    exact hμ_spec
  have hμ_spec_end : μ ∈ spectrum ℂ (twistedTransferMap A u) := by
    simpa [AlgEquiv.spectrum_eq Φ (twistedTransferMap A u)] using hμ_spec_Φ
  have hμ_ev : Module.End.HasEigenvalue (twistedTransferMap A u) μ :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ_spec_end
  obtain ⟨X, hX_mem, hX_ne⟩ := hμ_ev.exists_hasEigenvector
  have hFX : twistedTransferMap A u X = μ • X :=
    Module.End.mem_eigenspace_iff.mp hX_mem
  have hμ_le : ‖μ‖ ≤ 1 :=
    twistedTransfer_spectralRadius_le_one A hA u hu hNorm μ X hX_ne hFX
  have hμ_ge : (1 : ENNReal) ≤ ‖μ‖₊ := by
    rw [hμ_rad]
    exact hsr_ge
  have hμ_eq : ‖μ‖ = 1 := le_antisymm hμ_le <| by
    rw [ENNReal.one_le_coe_iff] at hμ_ge
    exact_mod_cast hμ_ge
  exact twistedTransfer_modulus_one_implies_gaugePhase
    A hA u hu hNorm μ X hX_ne hFX hμ_eq

/-- Local symmetry provides a non-decaying boundary witness for the twisted
transfer powers. Choosing `X = V†` and `Y = V` turns the boundary sequence into
`μ^L tr(Λ)`. -/
lemma hasStringOrder_of_localSymmetry
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛtr : Matrix.trace Λ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (hLocal : IsLocalSymmetry A u Λ) :
    HasStringOrder A u Λ := by
  rcases hLocal with ⟨V, μ, hV, hV', hμ, -, hC1μ⟩
  have hEig : twistedTransferMap A u V = μ • V :=
    twistedTransfer_eigen_of_virtualUnitary A u V μ hNorm hV hC1μ
  have hpow :
      ∀ L : ℕ, ((twistedTransferMap A u) ^ L) V = μ ^ L • V := by
    intro L
    induction L with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hEig, smul_smul, ← pow_succ]
  refine ⟨Vᴴ, V, (1 / 2 : ℝ), by norm_num, ?_⟩
  intro L
  have hparam :
      stringOrderBoundaryParam A u Λ Vᴴ V L = μ ^ L := by
    calc
      stringOrderBoundaryParam A u Λ Vᴴ V L
          = Matrix.trace (Λ * Vᴴ * (((twistedTransferMap A u) ^ L) V)) := by
              simp [stringOrderBoundaryParam, twistedTransferIter]
      _ = Matrix.trace (Λ * Vᴴ * (μ ^ L • V)) := by rw [hpow L]
      _ = Matrix.trace ((μ ^ L) • (Λ * (Vᴴ * V))) := by simp [Matrix.mul_assoc]
      _ = μ ^ L * Matrix.trace (Λ * (Vᴴ * V)) := by simp [Matrix.trace_smul]
      _ = μ ^ L := by simp [hV', hΛtr]
  have hnorm_pow : ‖μ ^ L‖ = 1 := by
    simp [norm_pow, hμ]
  have hhalf : (1 / 2 : ℝ) ≤ 1 := by norm_num
  calc
    (1 / 2 : ℝ) ≤ 1 := hhalf
    _ = ‖μ ^ L‖ := by rw [hnorm_pow]
    _ = ‖stringOrderBoundaryParam A u Λ Vᴴ V L‖ := by rw [hparam]

/-- Gauge-phase equivalence with the twisted companion yields a local-symmetry
virtual intertwiner, provided the stationary boundary state is a fixed point of
the adjoint transfer channel. -/
private theorem localSymmetry_of_gaugePhaseEquiv_twisted
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hNorm : Kraus.mapLM A 1 = 1)
    (hGauge : GaugePhaseEquiv A (twistedMixedCompanion A u)) :
    IsLocalSymmetry A u Λ := by
  obtain ⟨V, μ, hV, hV', hμ, hC1μ⟩ :=
    virtualUnitary_of_gaugePhaseEquiv_twisted A hA u hu hNorm hGauge
  have hΛinv : Vᴴ * Λ * V = Λ :=
    boundaryState_invariant_of_virtualUnitary A hA u hu Λ hΛpos hΛtr hΛfix
      V μ hV hV' hμ hC1μ
  exact ⟨V, μ, hV, hV', hμ, hΛinv, hC1μ⟩

/-- A modulus-one twisted-transfer eigenpair yields a local-symmetry virtual
intertwiner, provided the stationary boundary state is a fixed point of the
adjoint transfer channel. -/
private theorem localSymmetry_of_twistedTransfer_eigen
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hNorm : Kraus.mapLM A 1 = 1)
    (ev : ℂ) (X : Matrix (Fin D) (Fin D) ℂ)
    (hX : X ≠ 0)
    (hEig : twistedTransferMap A u X = ev • X)
    (hev : ‖ev‖ = 1) :
    IsLocalSymmetry A u Λ :=
  localSymmetry_of_gaugePhaseEquiv_twisted A hA u hu Λ hΛpos hΛtr hΛfix hNorm
    (twistedTransfer_modulus_one_implies_gaugePhase A hA u hu hNorm ev X hX hEig hev)

/-- **Theorem 2** (arXiv:0802.0447): For a pure finitely correlated
state, `u` is a local symmetry if and only if the twisted transfer
map `ℰ_u` has a unitary eigenvector with unit-modulus eigenvalue.

Combined with `twistedTransfer_spectralRadius_le_one` (all eigenvalues
satisfy `|λ| ≤ 1`), the existence of an eigenvalue with `|μ| = 1` is
equivalent to `spectralRadius(ℰ_u) = 1`.

The theorem states the equivalence in the virtual form supplied by
Lemma 1 of the paper, and assumes the canonical fixed-point hypothesis
`Kraus.mapLM A† Λ = Λ` needed to conclude `V† Λ V = Λ`. -/
theorem localSymmetry_iff_spectralRadius_one
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hNorm : Kraus.mapLM A 1 = 1) :
    IsLocalSymmetry A u Λ ↔
      ∃ V : Matrix (Fin D) (Fin D) ℂ,
        V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
        ∃ μ : ℂ, ‖μ‖ = 1 ∧
          twistedTransferMap A u V = μ • V := by
  constructor
  · rintro ⟨V, μ, hV, hV', hμ, -, hC1μ⟩
    refine ⟨V, hV, hV', μ, hμ, ?_⟩
    exact twistedTransfer_eigen_of_virtualUnitary A u V μ hNorm hV hC1μ
  · rintro ⟨V, hV, hV', μ, hμ, hEig⟩
    have hV_ne : V ≠ 0 := by
      rcases eq_or_ne D 0 with hD | hD
      · subst hD
        simp at hΛtr
      · intro hV0
        have hzero : (0 : Matrix (Fin D) (Fin D) ℂ) = 1 := by simpa [hV0] using hV
        have hentry :=
          congrFun (congrFun hzero ⟨0, Nat.pos_of_ne_zero hD⟩) ⟨0, Nat.pos_of_ne_zero hD⟩
        simp at hentry
    exact localSymmetry_of_twistedTransfer_eigen
      A hA u hu Λ hΛpos hΛtr hΛfix hNorm μ V hV_ne hEig hμ

/-- Fixed-twist virtual-boundary nondecay is equivalent to local symmetry for
an injective tensor with faithful canonical density.

The virtual boundary matrices are arbitrary, and the fixed physical twist may
be scalar or the identity. This is a consequence of the peripheral rigidity
argument in arXiv:0802.0447, Lemma 1, rather than the source's physical-endpoint
Theorem 1. The distinction and projective convention are recorded in
`docs/paper-gaps/pgwsvc08_string_order_virtual_boundary.tex`. -/
theorem stringOrder_iff_localSymmetry
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hNorm : Kraus.mapLM A 1 = 1) :
    HasStringOrder A u Λ ↔ IsLocalSymmetry A u Λ := by
  constructor
  · intro hSO
    exact localSymmetry_of_gaugePhaseEquiv_twisted A hA u hu Λ hΛpos hΛtr hΛfix hNorm
      (gaugePhaseEquiv_twisted_of_hasStringOrder A hA u hu Λ hNorm hSO)
  · intro hLocal
    exact hasStringOrder_of_localSymmetry A u Λ hΛtr hNorm hLocal

/-- **Virtual symmetry from string order**: If string order exists
for `u`, then there exists a virtual unitary `V` and a
unit-modulus scalar `μ` satisfying the phased intertwining relation
`∑_j u_{ij} A_j = μ • (V A_i V†)`.

The phase `μ` is necessary: for `u = e^{iθ} · 1` (a global
phase factor on the physical index), string order holds but the
un-phased intertwining relation would force `e^{iθ} = 1`.
The phased form is the same relation that the virtual representation
theorem produces from on-site symmetry data. -/
theorem virtualUnitary_of_stringOrder
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hNorm : Kraus.mapLM A 1 = 1)
    (hSO : HasStringOrder A u Λ) :
    ∃ V : Matrix (Fin D) (Fin D) ℂ, ∃ μ : ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ‖μ‖ = 1 ∧
      ∀ i : Fin d,
        ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ) := by
  have hGauge : GaugePhaseEquiv A (twistedMixedCompanion A u) :=
    gaugePhaseEquiv_twisted_of_hasStringOrder A hA u hu Λ hNorm hSO
  exact virtualUnitary_of_gaugePhaseEquiv_twisted A hA u hu hNorm hGauge

end MainTheorems

/-! ### SPT phase labels and string-order universality

Two injective symmetric MPS tensors are defined to be in the same SPT phase
when their virtual representation cocycles are cohomologous.  The
classification theorem identifying this label with phase equivalence under
symmetric gapped paths (Chen–Gu–Wen, arXiv:1008.3745; Schuch–Pérez-García–
Cirac, arXiv:1010.3732, Section II.F) is not formalized here.

The main result of this section is that string order holds universally for
injective symmetric tensors with canonical FCS data: the virtual
representation gauge matrix is always a fixed point of the twisted transfer
map (eigenvalue 1), so string order holds for every group element.
Existence of string order is therefore a symmetry diagnostic; it does not
separate SPT phases.

### References

* Chen, Gu, Wen, *Classification of gapped symmetric phases in one-dimensional
  spin systems*, Phys. Rev. B 83, 035107 (2011), arXiv:1008.3745
* Schuch, Pérez-García, Cirac, *Classifying quantum phases using matrix
  product states and projected entangled pair states*, Phys. Rev. B 84,
  165139 (2011), arXiv:1010.3732
* Pérez-García et al., arXiv:0802.0447
-/

section SPTLabels

variable {G : Type} [Group G]

/-- Two MPS tensors with the same on-site symmetry are in the **same SPT phase** if
there exist virtual factor systems that intertwine the respective tensors
and whose ratio is a coboundary. No positive bond dimension is assumed, so
this definition does not impose a cocycle condition on the factor systems.

The cocycle-class label is taken here as the *definition* of SPT-phase
equality.  Its identification with phase equivalence under symmetric gapped
paths is the classification theorem of Chen–Gu–Wen (arXiv:1008.3745) and
Schuch–Pérez-García–Cirac (arXiv:1010.3732, Section II.F), which is not
formalized in this development. -/
def IsSameSPTPhase (A B : MPSTensor d D)
    (U : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (ωA ωB : ScalarCocycle G)
    (ρA : ProjectiveRepresentation (D := D) ωA)
    (ρB : ProjectiveRepresentation (D := D) ωB),
    (∀ g i, twistedTensor A U g i =
      (ρA.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρA.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) ∧
    (∀ g i, twistedTensor B U g i =
      (ρB.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * B i *
        (((ρB.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) ∧
    groupCohomology.IsMulCoboundary₂ (ωA / ωB)

/-- For an injective symmetric MPS with canonical FCS data, the twisted transfer
map has the virtual representation gauge matrix as a fixed point (eigenvalue 1).
This is immediate from the virtual representation intertwining relation and the
normalization `Kraus.mapLM A 1 = 1`. -/
private lemma twistedTransfer_virtual_rep_fixed
    (A : MPSTensor d D)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hNorm : Kraus.mapLM A 1 = 1)
    {ω : ScalarCocycle G}
    (ρ : ProjectiveRepresentation (D := D) ω)
    (hρ : ∀ g i, twistedTensor A U g i =
      (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρ.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (g : G) :
    twistedTransferMap A (U g)
      ((ρ.X (g⁻¹) : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      ((ρ.X (g⁻¹) : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) := by
  let V := ((ρ.X (g⁻¹) : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  let Vinv := (((ρ.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hVinvV : Vinv * V = 1 := by
    change
      (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
        ((ρ.X g⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = 1
    simp
  change twistedTransferMap A (U g) V = V
  rw [twistedTransferMap_apply]
  rw [Finset.sum_comm]
  -- Each inner sum simplifies via virtual rep
  have htwist : ∀ n' : Fin d,
      (∑ n : Fin d, U g n' n • A n) = V * A n' * Vinv := hρ g
  have hterm : ∀ n' : Fin d,
      ∑ n : Fin d, U g n' n • (A n * V * (A n')ᴴ) =
        V * A n' * (A n')ᴴ := by
    intro n'
    calc ∑ n : Fin d, U g n' n • (A n * V * (A n')ᴴ)
        = ∑ n : Fin d, (U g n' n • A n) * (V * (A n')ᴴ) := by
          congr 1; funext n; rw [smul_mul_assoc, Matrix.mul_assoc]
      _ = (∑ n : Fin d, U g n' n • A n) * (V * (A n')ᴴ) :=
          (Finset.sum_mul ..).symm
      _ = V * A n' * Vinv * (V * (A n')ᴴ) := by rw [htwist n']
      _ = V * A n' * (Vinv * V) * (A n')ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * A n' * (A n')ᴴ := by rw [hVinvV, Matrix.mul_one]
  simp_rw [hterm]
  -- Now: ∑_{n'} V * A n' * (A n')ᴴ = V
  simp_rw [Matrix.mul_assoc V]
  rw [← Finset.mul_sum]
  have : ∑ n' : Fin d, A n' * (A n')ᴴ = Kraus.mapLM A 1 := by
    rw [Kraus.transferMap_apply]; congr 1; funext n'; rw [Matrix.mul_one]
  rw [this, hNorm, Matrix.mul_one]

/-- For an injective symmetric MPS with canonical FCS data and unitary on-site
representation, `HasStringOrder` holds universally for every group element.

The virtual representation provides an eigenvector of the twisted transfer map
with eigenvalue 1.  From this, the spectral-radius and rigidity theorems yield a
virtual unitary intertwining relation.  Boundary-state invariance and the
local-symmetry-to-string-order implication complete the proof. -/
theorem hasStringOrder_of_symmetric_injective
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U)
    (hUnitary : ∀ g : G, U g * (U g)ᴴ = 1)
    (g : G)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hNorm : Kraus.mapLM A 1 = 1) :
    HasStringOrder A (U g) Λ := by
  -- Step 1: Get virtual representation
  obtain ⟨ω, ρ, hρ⟩ := virtual_rep_of_symmetric_injective A hA U hSymm
  -- Step 2: Virtual rep gauge matrix is eigenvector with eigenvalue 1
  set V : Matrix (Fin D) (Fin D) ℂ :=
    ((ρ.X (g⁻¹) : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hEig : twistedTransferMap A (U g) V = (1 : ℂ) • V := by
    rw [one_smul]
    exact twistedTransfer_virtual_rep_fixed A U hNorm ρ hρ g
  -- Step 3: V is nonzero (it's invertible); handle D = 0 vacuously
  rcases eq_or_ne D 0 with hD | hD
  · subst hD; simp at hΛtr
  have : NeZero D := ⟨hD⟩
  have hV_ne : V ≠ 0 := by
    intro hV0
    have h1 : V * (((ρ.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = 1 := by
      simp [V]
    rw [hV0, zero_mul] at h1
    exact one_ne_zero h1.symm
  -- Step 4: Modulus-one eigenvalue → local symmetry → string order
  exact hasStringOrder_of_localSymmetry A (U g) Λ hΛtr hNorm
    (localSymmetry_of_twistedTransfer_eigen A hA (U g) (hUnitary g) Λ hΛpos hΛtr hΛfix
      hNorm 1 V hV_ne hEig (by simp))

/-- **String order existence agrees for any two injective symmetric tensors.**
If two injective MPS tensors are both on-site symmetric under the same
representation `U` and satisfy the canonical normalisation hypotheses, then
string order for any group element `g` holds for one iff it holds for the
other: both sides hold unconditionally, by the universality of string order
for injective symmetric tensors.

In particular, existence of string order does not separate SPT phases.
Tensors in the same SPT phase (`IsSameSPTPhase`) are on-site symmetric, so
the equivalence applies to them, but it applies equally to symmetric
tensors in different phases; the invariant that separates phases is the
cocycle class, not string order.  The hypotheses are stated as on-site
symmetry directly, matching what the proof uses. -/
theorem hasStringOrder_iff_of_symmetric_injective
    (A B : MPSTensor d D)
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hUnitary : ∀ g : G, U g * (U g)ᴴ = 1)
    (hSymmA : IsOnSiteSymmetric A U)
    (hSymmB : IsOnSiteSymmetric B U)
    (Λ_A Λ_B : Matrix (Fin D) (Fin D) ℂ)
    (hΛApos : Λ_A.PosDef) (hΛBpos : Λ_B.PosDef)
    (hΛAtr : Matrix.trace Λ_A = 1) (hΛBtr : Matrix.trace Λ_B = 1)
    (hΛAfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ_A = Λ_A)
    (hΛBfix : Kraus.mapLM (fun i => (B i)ᴴ) Λ_B = Λ_B)
    (hNormA : Kraus.mapLM A 1 = 1)
    (hNormB : Kraus.mapLM B 1 = 1) :
    ∀ g : G, HasStringOrder A (U g) Λ_A ↔ HasStringOrder B (U g) Λ_B := by
  intro g
  exact iff_of_true
    (hasStringOrder_of_symmetric_injective A hA U hSymmA hUnitary g Λ_A
      hΛApos hΛAtr hΛAfix hNormA)
    (hasStringOrder_of_symmetric_injective B hB U hSymmB hUnitary g Λ_B
      hΛBpos hΛBtr hΛBfix hNormB)

end SPTLabels

end MPSTensor
