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
public import QICLean.Channel.Irreducible.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Analysis.Norm.MatrixOperatorSpace
import TNLean.MPS.Transfer.Correlation.StringOrderAux
import TNLean.MPS.Symmetry.StringOrder.PureTwistedSpectrum

/-!
# String order parameters and local symmetry equivalence

For a unital tensor with irreducible transfer map, this file proves that
fixed-twist virtual-boundary nondecay is equivalent to local symmetry, and
defines the SPT phase label.  Physical endpoint string order and projective
nontriviality are treated separately in `PhysicalStringPhase`, and the fact that
nondecay holds for every on-site symmetry of a normal tensor, so that it does not
separate SPT phases, in `PureCanonicalStringOrder`.

## Main definitions

* `MPSTensor.IsSameSPTPhase` — two MPS are in the same SPT phase when their
  virtual representation cocycles are cohomologous

## Main results

* `MPSTensor.HasStringOrder.twistedTransfer_spectralRadius_eq_one` — nondecay
  forces `ρ(ℰ_u) = 1`
* `MPSTensor.stringOrder_iff_localSymmetry` — fixed-twist virtual-boundary
  nondecay ↔ local symmetry
* `MPSTensor.virtualUnitary_of_stringOrder` — the virtual unitary of a twist
  with nondecay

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

/-- Virtual-boundary nondecay for a physical unitary forces the twisted transfer map
of a unital tensor to have spectral radius one: below one every boundary sequence
decays. Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem HasStringOrder.twistedTransfer_spectralRadius_eq_one
    {A : MPSTensor d D} {u : Matrix (Fin d) (Fin d) ℂ} {Λ : Matrix (Fin D) (Fin D) ℂ}
    (hSO : HasStringOrder A u Λ) (hu : u * uᴴ = 1) (hNorm : Kraus.mapLM A 1 = 1) :
    spectralRadius ℂ (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)
      (twistedTransferMap A u)) = 1 := by
  obtain ⟨X, Y, hnot0⟩ := not_tendsto_zero_of_hasStringOrder A u Λ hSO
  refine (twistedTransfer_spectralRadius_le_one A u hu hNorm).antisymm ?_
  by_contra hlt
  exact hnot0 (stringOrderBoundaryParam_tendsto_zero_of_spectralRadius_lt_one
    A u Λ X Y (lt_of_not_ge hlt))

/-- Fixed-twist virtual-boundary nondecay is equivalent to local symmetry for a
unital tensor with irreducible transfer map and faithful canonical density.

The virtual boundary matrices are arbitrary, and the fixed physical twist may
be scalar or the identity. This is a consequence of the peripheral rigidity
argument in arXiv:0802.0447, Lemma 1, rather than the source's physical-endpoint
Theorem 1. The distinction and projective convention are recorded in
`docs/paper-gaps/pgwsvc08_string_order_virtual_boundary.tex`. -/
theorem stringOrder_iff_localSymmetry
    (A : MPSTensor d D) (hIrr : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ) (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ) (hNorm : Kraus.mapLM A 1 = 1) :
    HasStringOrder A u Λ ↔ IsLocalSymmetry A u Λ := by
  have : NeZero D := ⟨by rintro rfl; simp at hΛtr⟩
  exact ⟨fun hSO => (pureCanonical_spectralRadius_eq_one_iff_localSymmetry
      A hIrr u hu Λ hΛpos hΛfix hNorm).mp (hSO.twistedTransfer_spectralRadius_eq_one hu hNorm),
    hasStringOrder_of_localSymmetry A u Λ hΛtr hNorm⟩

/-- **Virtual symmetry from string order**: if string order exists for `u`, then
there are a virtual unitary `V` and a unit-modulus scalar `μ` satisfying the phased
intertwining relation `∑ⱼ uᵢⱼ Aⱼ = μ V Aᵢ V†`.

The phase `μ` is necessary: for `u = e^{iθ} · 1` string order holds, but the relation
without a phase would force `e^{iθ} = 1`. -/
theorem virtualUnitary_of_stringOrder
    (A : MPSTensor d D) (hIrr : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ) (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (hNorm : Kraus.mapLM A 1 = 1)
    (hSO : HasStringOrder A u Λ) :
    ∃ V : Matrix (Fin D) (Fin D) ℂ, ∃ μ : ℂ,
      V * Vᴴ = 1 ∧ ‖μ‖ = 1 ∧ ∀ i : Fin d, ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ) := by
  obtain rfl | hD := eq_or_ne D 0
  · exact ⟨1, 1, by simp, by simp, fun _ ↦ Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD⟩
  exact (twistedTransfer_spectralRadius_eq_one_iff_intertwiner A hIrr u hu hNorm).mp
    (hSO.twistedTransfer_spectralRadius_eq_one hu hNorm)

end MainTheorems

/-! ### SPT phase labels

Two symmetric MPS tensors are defined to be in the same SPT phase
when their virtual representation cocycles are cohomologous.  The
classification theorem identifying this label with phase equivalence under
symmetric gapped paths (Chen–Gu–Wen, arXiv:1008.3745; Schuch–Pérez-García–
Cirac, arXiv:1010.3732, Section II.F) is not formalized here.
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

end SPTLabels

end MPSTensor
