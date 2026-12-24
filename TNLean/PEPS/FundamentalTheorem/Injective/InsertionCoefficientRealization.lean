/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Injective.InsertionRealization

/-!
# Coefficient realizations for edge virtual insertions

This file records the coefficient-level consequences of endpoint physical
realization. A physical realization of a virtual matrix insertion at either
endpoint reproduces the full edge-inserted PEPS coefficient. These formulas are
the endpoint \(X \mapsto O_1,O_2\) part used in the edge-blocked insertion
algebra comparison.

Source: arXiv:1804.04964, Section 3, Lemma \(\mathrm{inj\_isomorph}\), lines
254--582 of `Papers/1804.04964/paper_normal.tex`.
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- A physical operator that realizes the matrix `M` on an incident edge maps the tensor with label
`k` on that edge to the combination of the tensors with the other labels given by row `k` of
`M`. -/
theorem physicalRealization_component (A : Tensor G d) {v : V} (ie : IncidentEdge G v)
    (M : Matrix (Fin (A.bondDim ie.val)) (Fin (A.bondDim ie.val)) ℂ)
    {O : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)}
    (hO : ∀ c : LocalVirtualConfig A v → ℂ,
      O (localTensorMap A v c) = localTensorMap A v (localIncidentMatrixOp A ie M c))
    (k : Fin (A.bondDim ie.val)) (r : ResidualLocalConfig (G := G) A ie) :
    O (A.component v ((localVirtualConfigSplitAt (G := G) A ie).symm (k, r))) =
      ∑ y, M k y • A.component v ((localVirtualConfigSplitAt (G := G) A ie).symm (y, r)) := by
  rw [← localTensorMap_localIncidentMatrixOp_single, ← hO, localTensorMap_apply_single]

/-- The left-endpoint physical realization of a virtual matrix insertion
reproduces the full inserted-edge coefficient.

This is the coefficient-level part of the local \(X \mapsto O_1,O_2\) step in
Lemma \(\mathrm{inj\_isomorph}\) of arXiv:1804.04964, Section 3, in the
left-endpoint orientation. Since the ordinary edge boundary supplies the right
distinguished-edge index, the left endpoint realizes \(M^{\mathsf T}\), so that
the resulting inserted-edge coefficient has matrix coefficient
\(M_{\mathrm{left},\mathrm{right}}\). -/
theorem edgeInsertedCoeff_eq_sum_left_physicalRealization (A : Tensor G d)
    (e : Edge G) (σ : V → Fin d)
    (M : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
    (O₁ : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (hO₁ : ∀ c : LocalVirtualConfig A e.val.1 → ℂ,
      O₁ (localTensorMap A e.val.1 c) =
        localTensorMap A e.val.1
          (localIncidentMatrixOp A (edgeLeftIncident (G := G) e) M.transpose c)) :
    edgeInsertedCoeff (G := G) A e σ M =
      ∑ β : EdgeBoundaryConfig (G := G) A e,
        O₁ (A.component e.val.1 (edgeLeftLocalConfig (G := G) A e β)) (σ e.val.1) *
          edgeOpenMiddleWeight (G := G) A e σ β.leftResidual β.rightResidual *
          A.component e.val.2 (edgeRightLocalConfig (G := G) A e β) (σ e.val.2) := by
  classical
  have h (β : EdgeBoundaryConfig (G := G) A e) := congrFun (physicalRealization_component A
    (edgeLeftIncident (G := G) e) M.transpose hO₁ β.edgeIndex β.leftResidual) (σ e.val.1)
  rw [edgeInsertedCoeff, ← (edgeBoundaryLeftIndexEquivInsertedBoundaryConfig (G := G) A e).sum_comp,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [edgeLeftLocalConfig, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact congrArg (· * _) (congrArg (· * _) (mul_comm _ _))

/-- The right-endpoint physical realization of a virtual matrix insertion
reproduces the full inserted-edge coefficient.

This is the coefficient-level part of the local \(X \mapsto O_1,O_2\) step in
Lemma \(\mathrm{inj\_isomorph}\) of arXiv:1804.04964, Section 3, in the
right-endpoint orientation. The ordinary edge boundary provides the left
distinguished-edge index, while the right physical action supplies the
independent right distinguished-edge index of the inserted-edge coefficient. -/
theorem edgeInsertedCoeff_eq_sum_right_physicalRealization (A : Tensor G d)
    (e : Edge G) (σ : V → Fin d)
    (M : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
    (O₂ : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (hO₂ : ∀ c : LocalVirtualConfig A e.val.2 → ℂ,
      O₂ (localTensorMap A e.val.2 c) =
        localTensorMap A e.val.2
          (localIncidentMatrixOp A (edgeRightIncident (G := G) e) M c)) :
    edgeInsertedCoeff (G := G) A e σ M =
      ∑ β : EdgeBoundaryConfig (G := G) A e,
        A.component e.val.1 (edgeLeftLocalConfig (G := G) A e β) (σ e.val.1) *
          edgeOpenMiddleWeight (G := G) A e σ β.leftResidual β.rightResidual *
          O₂ (A.component e.val.2 (edgeRightLocalConfig (G := G) A e β)) (σ e.val.2) := by
  classical
  have h (β : EdgeBoundaryConfig (G := G) A e) := congrFun (physicalRealization_component A
    (edgeRightIncident (G := G) e) M hO₂ β.edgeIndex β.rightResidual) (σ e.val.2)
  rw [edgeInsertedCoeff,
    ← (edgeBoundaryRightIndexEquivInsertedBoundaryConfig (G := G) A e).sum_comp,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [edgeRightLocalConfig, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have key (a b c d : ℂ) : a * b * c * d = a * c * (b * d) := by ring
  exact key _ _ _ _

/-- Vertex injectivity realizes an inserted edge matrix by physical operators at
the two endpoint tensors.

For an inserted matrix \(M\), the left endpoint realizes \(M^{\mathsf T}\) and
the right endpoint realizes \(M\). Both physical realizations give the same
inserted-edge coefficient after the edge-centered three-site decomposition. -/
theorem edgeInsertedCoeff_endpointPhysicalRealization (A : Tensor G d)
    (hA : IsVertexInjective A) (e : Edge G) (σ : V → Fin d)
    (M : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    (∃ O₁ : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ),
      (∀ c : LocalVirtualConfig A e.val.1 → ℂ,
        O₁ (localTensorMap A e.val.1 c) =
          localTensorMap A e.val.1
            (localIncidentMatrixOp A (edgeLeftIncident (G := G) e) M.transpose c)) ∧
      edgeInsertedCoeff (G := G) A e σ M =
        ∑ β : EdgeBoundaryConfig (G := G) A e,
          O₁ (A.component e.val.1 (edgeLeftLocalConfig (G := G) A e β)) (σ e.val.1) *
            edgeOpenMiddleWeight (G := G) A e σ β.leftResidual β.rightResidual *
            A.component e.val.2 (edgeRightLocalConfig (G := G) A e β) (σ e.val.2)) ∧
    (∃ O₂ : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ),
      (∀ c : LocalVirtualConfig A e.val.2 → ℂ,
        O₂ (localTensorMap A e.val.2 c) =
          localTensorMap A e.val.2
            (localIncidentMatrixOp A (edgeRightIncident (G := G) e) M c)) ∧
      edgeInsertedCoeff (G := G) A e σ M =
        ∑ β : EdgeBoundaryConfig (G := G) A e,
          A.component e.val.1 (edgeLeftLocalConfig (G := G) A e β) (σ e.val.1) *
            edgeOpenMiddleWeight (G := G) A e σ β.leftResidual β.rightResidual *
            O₂ (A.component e.val.2 (edgeRightLocalConfig (G := G) A e β)) (σ e.val.2)) := by
  constructor
  · obtain ⟨O₁, hO₁⟩ := localIncidentMatrixOp_physicalRealizationAt
      (A := A) (hA e.val.1) (edgeLeftIncident (G := G) e) M.transpose
    exact ⟨O₁, hO₁, edgeInsertedCoeff_eq_sum_left_physicalRealization
      (G := G) A e σ M O₁ hO₁⟩
  · obtain ⟨O₂, hO₂⟩ := localIncidentMatrixOp_physicalRealizationAt
      (A := A) (hA e.val.2) (edgeRightIncident (G := G) e) M
    exact ⟨O₂, hO₂, edgeInsertedCoeff_eq_sum_right_physicalRealization
      (G := G) A e σ M O₂ hO₂⟩

end PEPS
end TNLean
