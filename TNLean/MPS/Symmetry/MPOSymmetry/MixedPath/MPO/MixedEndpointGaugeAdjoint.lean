/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.NormalAdjointBoundary
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.ArbitraryPhysicalMixedPathGap
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedMPO
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedParentCommutation
import TNLean.MPS.Operator.Boundary.BoundaryCut
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryParentHamiltonian
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Gauge-covariant adjoint closure and non-self-dual family commutation

This file extends the endpoint slice-adjoint criterion for the mixed MPO
beyond exact slice equalities and self-dual labels:

1. **Master gauge-covariant dual-pair theorem:** if endpoint tensors `(T₀, T₁)`
   and `(T₀', T₁')` of arbitrary bond dimensions `(χ₀, χ₁)` and `(χ₀', χ₁')`
   and action multiplicities `m` and `m'` satisfy `physicalAdjointTensor T_p =
   G_p T_p' H_p` for invertible bond gauges `(G_p, H_p)`, and their action maps
   satisfy the corresponding gauge-covariant slice-adjoint identities with
   multiplicity matrices `(M_p, N_p)` obeying `M₀ᵀ N₁ = c⁻¹ • 1` and
   `M₁ᵀ N₀ = c • 1` (`c ≠ 0`), then the physical adjoint of the mixed MPO is a
   two-sided bond similarity of the dual mixed MPO. The same similarity holds
   for `arbitraryPhysicalMixedMPO`, transporting arbitrary boundaries at every
   chain length.
2. **Non-self-dual family and group parent commutation:** for any index family
   `ι` with dual map `dual : ι → ι` and dependent bond dimensions `χ₀, χ₁` and
   multiplicities `m`, the gauge-covariant criterion yields union adjoint
   closure of the boundary ranges and hence commutation of the arbitrary-alphabet
   mixed local interaction and periodic ring Hamiltonian on the closed interval
   `[0, 1]`. When the endpoint families are normal positive-dimensional periodic
   adjoint families (`IsPeriodicAdjointFamily`), `exists_boundaryGauge` supplies
   the MPO bond gauges automatically.

The allowed virtual renormalizations preserving `IsBiorthogonalDecomposition`
and this gauge-covariant criterion are proved separately in
`MixedEndpointGaugeRenormalization`.

**Scope restriction (action-map slice adjoints):** the gauge-covariant
slice-adjoint identities on the action maps are explicit hypotheses and are not
derived from endpoint unitarity or periodic adjoint duality alone; see
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex` and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1600–1631 and 1687–1692.
-/

@[expose] public section

open scoped Matrix BigOperators

open ManyBody

open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

namespace MPOTensor

variable {d e D E : ℕ}

/-- A change of physical coordinates commutes with a two-sided virtual-bond
transformation `G * · * H`. -/
theorem changePhysicalBasis_conj_bond
    (V : Matrix (Fin e) (Fin d) ℂ) {M : MPOTensor d D} {N : MPOTensor d E}
    (G : Matrix (Fin D) (Fin E) ℂ) (H : Matrix (Fin E) (Fin D) ℂ)
    (h : ∀ i j, M (i, j) = G * N (i, j) * H) (i j : Fin e) :
    changePhysicalBasis V M (i, j) = G * changePhysicalBasis V N (i, j) * H := by
  ext α β
  simp only [changePhysicalBasis, physicalSlice, Matrix.mul_apply, Matrix.conjTranspose_apply, h,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => ?_
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

end MPOTensor

namespace MPSTensor.MPOSymmetry

open MPOTensor

section MasterGaugeAdjoint

variable {d₀ d₁ D₀ D₁ χ₀ χ₁ χ₀' χ₁' m m' : ℕ}

/-- The block-diagonal virtual bond gauge `G₀ ⊕ (c • G₁)` in standard `Fin (χ₀ + χ₁)`
coordinates. -/
def mixedEndpointBondGauge
    (G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ) (G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ) (c : ℂ) :
    Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀' + χ₁')) ℂ :=
  (Matrix.fromBlocks G₀ 0 0 (c • G₁)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Two block-diagonal mixed bond gauges multiply componentwise. -/
theorem mixedEndpointBondGauge_mul
    (G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ) (G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ)
    (H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ) (H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ)
    {c : ℂ} (hc : c ≠ 0) (h₀ : G₀ * H₀ = 1) (h₁ : G₁ * H₁ = 1) :
    mixedEndpointBondGauge G₀ G₁ c * mixedEndpointBondGauge H₀ H₁ c⁻¹ = 1 := by
  rw [mixedEndpointBondGauge, mixedEndpointBondGauge, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, h₀, h₁]
  ext α β
  simp [Matrix.submatrix_apply, Matrix.one_apply]

/-- **Master gauge-covariant dual-pair adjoint theorem.**
If the physical adjoints of `(T₀, T₁)` equal `(T₀', T₁')` up to invertible
bond similarities `(G_p, H_p)` and the endpoint action maps satisfy the
corresponding gauge-covariant slice-adjoint identities with multiplicity
coupling matrices `(M_p, N_p)` obeying `M₀ᵀ * N₁ = c⁻¹ • 1` and
`M₁ᵀ * N₀ = c • 1`, then the physical adjoint of `mixedEndpointMPO` equals the
dual `mixedEndpointMPO` conjugated by `G₀ ⊕ (c • G₁)` and `H₀ ⊕ (c⁻¹ • H₁)`.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1600–1631. -/
theorem physicalAdjointTensor_mixedEndpointMPO_of_gauge
    {T₀ : MPOTensor (D₀ * D₀) χ₀} {T₀' : MPOTensor (D₀ * D₀) χ₀'}
    {T₁ : MPOTensor (D₁ * D₁) χ₁} {T₁' : MPOTensor (D₁ * D₁) χ₁'}
    {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₀' : Fin m' → Matrix (Fin D₀) (Fin (χ₀' * D₀)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {V₁' : Fin m' → Matrix (Fin D₁) (Fin (χ₁' * D₁)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₀' : Fin m' → Matrix (Fin (χ₀' * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    {W₁' : Fin m' → Matrix (Fin (χ₁' * D₁)) (Fin D₁) ℂ}
    {G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ} {H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ}
    {G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ} {H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ}
    {M₀ N₀ M₁ N₁ : Matrix (Fin m) (Fin m') ℂ} {c : ℂ} (hc : c ≠ 0)
    (hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁)
    (hW₀ : ∀ μ α r k, star (W₀ μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M₀ μ ν * ∑ α', G₀ α α' * W₀' ν (finProdFinEquiv (α', k)) r)
    (hW₁ : ∀ μ α r k, star (W₁ μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M₁ μ ν * ∑ α', G₁ α α' * W₁' ν (finProdFinEquiv (α', k)) r)
    (hV₀ : ∀ μ β l s, star (V₀ μ l (finProdFinEquiv (β, s))) =
      ∑ ν, N₀ μ ν * ∑ β', V₀' ν s (finProdFinEquiv (β', l)) * H₀ β' β)
    (hV₁ : ∀ μ β l s, star (V₁ μ l (finProdFinEquiv (β, s))) =
      ∑ ν, N₁ μ ν * ∑ β', V₁' ν s (finProdFinEquiv (β', l)) * H₁ β' β)
    (hMN₀₁ : M₀ᵀ * N₁ = c⁻¹ • (1 : Matrix (Fin m') (Fin m') ℂ))
    (hMN₁₀ : M₁ᵀ * N₀ = c • (1 : Matrix (Fin m') (Fin m') ℂ))
    (i j : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    physicalAdjointTensor (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) (i, j) =
      mixedEndpointBondGauge G₀ G₁ c *
        mixedEndpointMPO T₀' T₁' V₀' V₁' W₀' W₁' (i, j) *
        mixedEndpointBondGauge H₀ H₁ c⁻¹ := by
  have hcross {n₀ n₁ n₀' n₁' : ℕ}
      (f : Fin m' → Fin n₀' → ℂ) (g : Fin m' → Fin n₁' → ℂ)
      (P : Matrix (Fin n₀) (Fin n₀') ℂ) (Q : Matrix (Fin n₁') (Fin n₁) ℂ)
      (M N : Matrix (Fin m) (Fin m') ℂ) (κ : ℂ)
      (hMN : Mᵀ * N = κ • (1 : Matrix (Fin m') (Fin m') ℂ))
      (α : Fin n₀) (β : Fin n₁) :
      ∑ μ : Fin m,
          (∑ ν : Fin m', M μ ν * ∑ α' : Fin n₀', P α α' * f ν α') *
          (∑ ν' : Fin m', N μ ν' * ∑ β' : Fin n₁', g ν' β' * Q β' β) =
        ∑ β' : Fin n₁', ∑ α' : Fin n₀',
          P α α' * (∑ ν : Fin m', f ν α' * g ν β') * (κ * Q β' β) := by
    calc
      ∑ μ : Fin m,
          (∑ ν : Fin m', M μ ν * ∑ α' : Fin n₀', P α α' * f ν α') *
          (∑ ν' : Fin m', N μ ν' * ∑ β' : Fin n₁', g ν' β' * Q β' β)
        = ∑ μ : Fin m, ∑ ν : Fin m', ∑ ν' : Fin m',
            (M μ ν * N μ ν') *
              ((∑ α' : Fin n₀', P α α' * f ν α') *
                (∑ β' : Fin n₁', g ν' β' * Q β' β)) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν' _ => by ring
      _ = ∑ ν : Fin m', ∑ ν' : Fin m',
            (∑ μ : Fin m, M μ ν * N μ ν') *
              ((∑ α' : Fin n₀', P α α' * f ν α') *
                (∑ β' : Fin n₁', g ν' β' * Q β' β)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν' _ => by rw [← Finset.sum_mul]
      _ = ∑ ν : Fin m', κ *
            ((∑ α' : Fin n₀', P α α' * f ν α') *
              (∑ β' : Fin n₁', g ν β' * Q β' β)) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_eq_single ν]
          · have hdiag := congrFun (congrFun hMN ν) ν
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
              Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
            rw [hdiag]
          · intro ν' _ hν'
            have hoff := congrFun (congrFun hMN ν) ν'
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
              Matrix.one_apply_ne (Ne.symm hν'), smul_eq_mul, mul_zero] at hoff
            rw [hoff, zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      _ = ∑ ν : Fin m', ∑ β' : Fin n₁', ∑ α' : Fin n₀',
            P α α' * (f ν α' * g ν β') * (κ * Q β' β) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => by ring
      _ = ∑ β' : Fin n₁', ∑ α' : Fin n₀',
            P α α' * (∑ ν : Fin m', f ν α' * g ν β') * (κ * Q β' β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
  ext α β
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  rw [mixedEndpointBondGauge, mixedEndpointBondGauge, mixedEndpointMPO_physicalEquiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [physicalAdjointTensor_apply, mixedEndpointMPO_physicalEquiv, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  by_cases h : r.isLeft = k.isLeft ∧ s.isLeft = l.isLeft
  swap
  · rw [mixedEndpointMPOLetter_eq_zero _ _ _ _ _ _ r s k l h,
      mixedEndpointMPOLetter_eq_zero _ _ _ _ _ _ k l r s fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩]
    simp only [Matrix.zero_apply, star_zero, Matrix.mul_zero, Matrix.zero_mul]
  rcases r with r | r <;> rcases s with s | s <;> rcases k with k | k <;>
    rcases l with l | l <;>
    first
    | exact Bool.noConfusion h.1
    | exact Bool.noConfusion h.2
    | simp only [mixedEndpointMPOLetter_inl_inl, mixedEndpointMPOLetter_inl_inr,
        mixedEndpointMPOLetter_inr_inl, mixedEndpointMPOLetter_inr_inr,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  all_goals
    rcases α with α | α <;> rcases β with β | β <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero, Matrix.of_apply, Matrix.mul_apply,
      Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
  · have ht := congrFun (congrFun (hT₀ (finProdFinEquiv (r, s)) (finProdFinEquiv (k, l))) α) β
    simpa only [physicalAdjointTensor_apply, Matrix.mul_apply, Finset.sum_mul] using ht
  · rw [star_sum]
    simp_rw [star_mul', hW₀, hV₁]
    exact hcross (fun ν α' => W₀' ν (finProdFinEquiv (α', k)) r)
      (fun ν β' => V₁' ν s (finProdFinEquiv (β', l))) G₀ H₁ M₀ N₁ c⁻¹ hMN₀₁ α β
  · rw [star_sum]
    simp_rw [star_mul', hW₁, hV₀]
    refine (hcross (fun ν α' => W₁' ν (finProdFinEquiv (α', k)) r)
      (fun ν β' => V₀' ν s (finProdFinEquiv (β', l))) G₁ H₀ M₁ N₀ c hMN₁₀ α β).trans ?_
    refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun α' _ => by ring
  · have ht := congrFun (congrFun (hT₁ (finProdFinEquiv (r, s)) (finProdFinEquiv (k, l))) α) β
    simp only [physicalAdjointTensor_apply, Matrix.mul_apply, Finset.sum_mul] at ht
    rw [ht]
    refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun α' _ => ?_
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    linear_combination (G₁ α α' * T₁' (finProdFinEquiv (r, s), finProdFinEquiv (k, l)) α' β' *
      H₁ β' β) * hcc.symm

/-- Arbitrary-alphabet physical-adjoint gauge similarity: polar compression and
the common physical inclusion both commute with the virtual bond similarity. -/
theorem physicalAdjointTensor_arbitraryPhysicalMixedMPO_of_gauge
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    {T₀ : MPOTensor d₀ χ₀} {T₀' : MPOTensor d₀ χ₀'}
    {T₁ : MPOTensor d₁ χ₁} {T₁' : MPOTensor d₁ χ₁'}
    {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₀' : Fin m' → Matrix (Fin D₀) (Fin (χ₀' * D₀)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {V₁' : Fin m' → Matrix (Fin D₁) (Fin (χ₁' * D₁)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₀' : Fin m' → Matrix (Fin (χ₀' * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    {W₁' : Fin m' → Matrix (Fin (χ₁' * D₁)) (Fin D₁) ℂ}
    {G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ} {H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ}
    {G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ} {H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ}
    {M₀ N₀ M₁ N₁ : Matrix (Fin m) (Fin m') ℂ} {c : ℂ} (hc : c ≠ 0)
    (hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁)
    (hW₀ : ∀ μ α r k, star (W₀ μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M₀ μ ν * ∑ α', G₀ α α' * W₀' ν (finProdFinEquiv (α', k)) r)
    (hW₁ : ∀ μ α r k, star (W₁ μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M₁ μ ν * ∑ α', G₁ α α' * W₁' ν (finProdFinEquiv (α', k)) r)
    (hV₀ : ∀ μ β l s, star (V₀ μ l (finProdFinEquiv (β, s))) =
      ∑ ν, N₀ μ ν * ∑ β', V₀' ν s (finProdFinEquiv (β', l)) * H₀ β' β)
    (hV₁ : ∀ μ β l s, star (V₁ μ l (finProdFinEquiv (β, s))) =
      ∑ ν, N₁ μ ν * ∑ β', V₁' ν s (finProdFinEquiv (β', l)) * H₁ β' β)
    (hMN₀₁ : M₀ᵀ * N₁ = c⁻¹ • (1 : Matrix (Fin m') (Fin m') ℂ))
    (hMN₁₀ : M₁ᵀ * N₀ = c • (1 : Matrix (Fin m') (Fin m') ℂ))
    (i j : Fin ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁)) :
    physicalAdjointTensor (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) (i, j) =
      mixedEndpointBondGauge G₀ G₁ c *
        arbitraryPhysicalMixedMPO A₀ A₁ T₀' T₁' V₀' V₁' W₀' W₁' (i, j) *
        mixedEndpointBondGauge H₀ H₁ c⁻¹ := by
  unfold arbitraryPhysicalMixedMPO
  rw [physicalAdjointTensor_changePhysicalBasis]
  refine changePhysicalBasis_conj_bond _ _ _ (fun a b => ?_) i j
  refine physicalAdjointTensor_mixedEndpointMPO_of_gauge hc ?_ ?_ hW₀ hW₁ hV₀ hV₁ hMN₀₁ hMN₁₀ a b
  · intro u v
    rw [polarSupportMPO, polarSupportMPO, physicalAdjointTensor_changePhysicalBasis]
    exact changePhysicalBasis_conj_bond _ G₀ H₀ hT₀ u v
  · intro u v
    rw [polarSupportMPO, polarSupportMPO, physicalAdjointTensor_changePhysicalBasis]
    exact changePhysicalBasis_conj_bond _ G₁ H₁ hT₁ u v

/-- Boundary transport of the physical adjoint of `arbitraryPhysicalMixedMPO` at
every chain length `N : ℕ` under the gauge-covariant dual-pair criterion. -/
theorem conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_gauge
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    {T₀ : MPOTensor d₀ χ₀} {T₀' : MPOTensor d₀ χ₀'}
    {T₁ : MPOTensor d₁ χ₁} {T₁' : MPOTensor d₁ χ₁'}
    {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₀' : Fin m' → Matrix (Fin D₀) (Fin (χ₀' * D₀)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {V₁' : Fin m' → Matrix (Fin D₁) (Fin (χ₁' * D₁)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₀' : Fin m' → Matrix (Fin (χ₀' * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    {W₁' : Fin m' → Matrix (Fin (χ₁' * D₁)) (Fin D₁) ℂ}
    {G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ} {H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ}
    {G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ} {H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ}
    {M₀ N₀ M₁ N₁ : Matrix (Fin m) (Fin m') ℂ} {c : ℂ} (hc : c ≠ 0)
    (hGH₀ : G₀ * H₀ = 1) (hHG₀ : H₀ * G₀ = 1)
    (hGH₁ : G₁ * H₁ = 1) (hHG₁ : H₁ * G₁ = 1)
    (hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁)
    (hW₀ : ∀ μ α r k, star (W₀ μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M₀ μ ν * ∑ α', G₀ α α' * W₀' ν (finProdFinEquiv (α', k)) r)
    (hW₁ : ∀ μ α r k, star (W₁ μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M₁ μ ν * ∑ α', G₁ α α' * W₁' ν (finProdFinEquiv (α', k)) r)
    (hV₀ : ∀ μ β l s, star (V₀ μ l (finProdFinEquiv (β, s))) =
      ∑ ν, N₀ μ ν * ∑ β', V₀' ν s (finProdFinEquiv (β', l)) * H₀ β' β)
    (hV₁ : ∀ μ β l s, star (V₁ μ l (finProdFinEquiv (β, s))) =
      ∑ ν, N₁ μ ν * ∑ β', V₁' ν s (finProdFinEquiv (β', l)) * H₁ β' β)
    (hMN₀₁ : M₀ᵀ * N₁ = c⁻¹ • (1 : Matrix (Fin m') (Fin m') ℂ))
    (hMN₁₀ : M₁ᵀ * N₀ = c • (1 : Matrix (Fin m') (Fin m') ℂ))
    (X : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ) (N : ℕ) :
    (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) X N)ᴴ =
      mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ T₀' T₁' V₀' V₁' W₀' W₁')
        (mixedEndpointBondGauge H₀ H₁ c⁻¹ * X.map (starRingEnd ℂ) *
          mixedEndpointBondGauge G₀ G₁ c) N := by
  have hGH : mixedEndpointBondGauge G₀ G₁ c * mixedEndpointBondGauge H₀ H₁ c⁻¹ = 1 :=
    mixedEndpointBondGauge_mul G₀ G₁ H₀ H₁ hc hGH₀ hGH₁
  have hHG : mixedEndpointBondGauge H₀ H₁ c⁻¹ * mixedEndpointBondGauge G₀ G₁ c = 1 := by
    simpa only [inv_inv] using
      mixedEndpointBondGauge_mul H₀ H₁ G₀ G₁ (inv_ne_zero hc) hHG₀ hHG₁
  rw [conjTranspose_mpoWithBoundary]
  refine mpoWithBoundary_eq_of_conj hHG hGH (fun i j => ?_) _ N
  rw [physicalAdjointTensor_arbitraryPhysicalMixedMPO_of_gauge A₀ A₁ hc
    hT₀ hT₁ hW₀ hW₁ hV₀ hV₁ hMN₀₁ hMN₁₀ i j]
  simp only [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  rw [Matrix.mul_assoc, hHG, Matrix.mul_one]

end MasterGaugeAdjoint

/-! ### Non-self-dual families, group symmetries, and periodic-adjoint bridge -/

section FamilyCommutation

/-- Gauge-covariant slice-adjoint data witnessing that the physical adjoint of
the mixed MPO for `(T₀, T₁, V₀, V₁, W₀, W₁)` is bond-similar to that of a dual
pair `(T₀', T₁', V₀', V₁', W₀', W₁')` of possibly different bond dimensions and
action multiplicities. Source: GLM23, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1600–1631. -/
structure DualEndpointGaugeData
    {d₀ d₁ D₀ D₁ χ₀ χ₀' χ₁ χ₁' m m' : ℕ}
    (T₀ : MPOTensor d₀ χ₀) (T₀' : MPOTensor d₀ χ₀')
    (T₁ : MPOTensor d₁ χ₁) (T₁' : MPOTensor d₁ χ₁')
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₀' : Fin m' → Matrix (Fin D₀) (Fin (χ₀' * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (V₁' : Fin m' → Matrix (Fin D₁) (Fin (χ₁' * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₀' : Fin m' → Matrix (Fin (χ₀' * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (W₁' : Fin m' → Matrix (Fin (χ₁' * D₁)) (Fin D₁) ℂ) where
  G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ
  H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ
  G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ
  H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ
  M₀ : Matrix (Fin m) (Fin m') ℂ
  N₀ : Matrix (Fin m) (Fin m') ℂ
  M₁ : Matrix (Fin m) (Fin m') ℂ
  N₁ : Matrix (Fin m) (Fin m') ℂ
  c : ℂ
  hc : c ≠ 0
  hGH₀ : G₀ * H₀ = 1
  hHG₀ : H₀ * G₀ = 1
  hGH₁ : G₁ * H₁ = 1
  hHG₁ : H₁ * G₁ = 1
  hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀
  hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁
  hW₀ : ∀ μ α r k, star (W₀ μ (finProdFinEquiv (α, r)) k) =
    ∑ ν, M₀ μ ν * ∑ α', G₀ α α' * W₀' ν (finProdFinEquiv (α', k)) r
  hW₁ : ∀ μ α r k, star (W₁ μ (finProdFinEquiv (α, r)) k) =
    ∑ ν, M₁ μ ν * ∑ α', G₁ α α' * W₁' ν (finProdFinEquiv (α', k)) r
  hV₀ : ∀ μ β l s, star (V₀ μ l (finProdFinEquiv (β, s))) =
    ∑ ν, N₀ μ ν * ∑ β', V₀' ν s (finProdFinEquiv (β', l)) * H₀ β' β
  hV₁ : ∀ μ β l s, star (V₁ μ l (finProdFinEquiv (β, s))) =
    ∑ ν, N₁ μ ν * ∑ β', V₁' ν s (finProdFinEquiv (β', l)) * H₁ β' β
  hMN₀₁ : M₀ᵀ * N₁ = c⁻¹ • (1 : Matrix (Fin m') (Fin m') ℂ)
  hMN₁₀ : M₁ᵀ * N₀ = c • (1 : Matrix (Fin m') (Fin m') ℂ)

variable {ι : Type*} {d₀ d₁ D₀ D₁ N : ℕ} {χ₀ χ₁ m : ι → ℕ}
  (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
  (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
  (V₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (V₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (W₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (W₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)

/-- **Union adjoint closure for non-self-dual families with dependent bond
dimensions.** Under the gauge-covariant criterion between each label `a` and
its dual `dual a`, the adjoint of every boundary operator of label `a` is a
boundary operator of label `dual a`, at every chain length. -/
theorem exists_conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_dual_gauge
    {dual : ι → ι}
    (hGauge : ∀ a, DualEndpointGaugeData (T₀ a) (T₀ (dual a)) (T₁ a) (T₁ (dual a))
      (V₀ a) (V₀ (dual a)) (V₁ a) (V₁ (dual a))
      (W₀ a) (W₀ (dual a)) (W₁ a) (W₁ (dual a)))
    (a : ι) (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ) (L : ℕ) :
    ∃ Y : Matrix (Fin (χ₀ (dual a) + χ₁ (dual a))) (Fin (χ₀ (dual a) + χ₁ (dual a))) ℂ,
      (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
          (W₀ a) (W₁ a)) X L)ᴴ =
        mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ (dual a)) (T₁ (dual a))
          (V₀ (dual a)) (V₁ (dual a)) (W₀ (dual a)) (W₁ (dual a))) Y L := by
  let d := hGauge a
  exact ⟨mixedEndpointBondGauge d.H₀ d.H₁ d.c⁻¹ * X.map (starRingEnd ℂ) *
      mixedEndpointBondGauge d.G₀ d.G₁ d.c,
    conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_gauge A₀ A₁
      d.hc d.hGH₀ d.hHG₀ d.hGH₁ d.hHG₁ d.hT₀ d.hT₁ d.hW₀ d.hW₁ d.hV₀ d.hV₁
      d.hMN₀₁ d.hMN₁₀ X L⟩

/-- **Local parent commutation on `[0, 1]` for non-self-dual families.**
On the closed interval `[0, 1]`, the enlarged mixed interaction commutes with
every two-site boundary operator of every label in a dependent-bond family
satisfying the gauge-covariant dual-pair criterion. Source: GLM23,
arXiv:2203.12563v3, Section 5, `REsubmission.tex`, lines 1687–1692. -/
theorem arbitraryPhysicalMixedInteraction_commute_mpoWithBoundary_of_dual_gauge
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    {dual : ι → ι}
    (hGauge : ∀ a, DualEndpointGaugeData (T₀ a) (T₀ (dual a)) (T₁ a) (T₁ (dual a))
      (V₀ a) (V₀ (dual a)) (V₁ a) (V₁ (dual a))
      (W₀ a) (W₀ (dual a)) (W₁ a) (W₁ (dual a)))
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (a : ι)
    (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ) :
    Commute (arbitraryPhysicalMixedInteraction A₀ A₁ γ)
      (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
        (W₀ a) (W₁ a)) X 2) := by
  refine arbitraryPhysicalMixedInteraction_commute_of_forall_mem_Ioo A₀ A₁ hInj₀ hInj₁
    (fun t ht => ?_) hγ
  rw [arbitraryPhysicalMixedInteraction_eq_parent_of_mem_Ioo A₀ A₁ ht]
  exact parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
    (χ := fun b => χ₀ b + χ₁ b)
    (T := fun b => arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b) (W₀ b) (W₁ b))
    (fun b => isBoundaryCompatible_arbitraryPhysicalMixedInterpolation A₀ A₁ (T₀ b) (T₁ b)
      (V₀ b) (V₁ b) (W₀ b) (W₁ b) (h₀ b) (h₁ b) t)
    (by norm_num)
    (fun b Y => ⟨dual b,
      exists_conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_dual_gauge
        A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hGauge b Y 2⟩)
    a X

/-- **Periodic ring Hamiltonian commutation with commuting boundaries for
non-self-dual families.** Source: GLM23, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1582 and 1687–1692. -/
theorem hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpoWithBoundary_of_dual_gauge
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    {dual : ι → ι}
    (hGauge : ∀ a, DualEndpointGaugeData (T₀ a) (T₀ (dual a)) (T₁ a) (T₁ (dual a))
      (V₀ a) (V₀ (dual a)) (V₁ a) (V₁ (dual a))
      (W₀ a) (W₀ (dual a)) (W₁ a) (W₁ (dual a)))
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hN : 2 ≤ N) (a : ι)
    {X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ}
    (hX : X ∈ commutingBoundaryAlgebra
      (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a))) :
    haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian
      (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
        (W₀ a) (W₁ a)) X N) :=
  haveI : NeZero N := ⟨by omega⟩; Commute.sum_left _ _ _ fun i _ => by
    rw [ManyBody.Interaction.translationInvariant_term_of_le _ hN i]
    exact placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _
      (arbitraryPhysicalMixedInteraction_commute_mpoWithBoundary_of_dual_gauge
        A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hGauge hγ a) hX

/-- **Periodic ring Hamiltonian commutation for non-self-dual families (`X = 1`).**
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1582 and 1687–1692. -/
theorem hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_dual_gauge
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    {dual : ι → ι}
    (hGauge : ∀ a, DualEndpointGaugeData (T₀ a) (T₀ (dual a)) (T₁ a) (T₁ (dual a))
      (V₀ a) (V₀ (dual a)) (V₁ a) (V₁ (dual a))
      (W₀ a) (W₀ (dual a)) (W₁ a) (W₁ (dual a)))
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hN : 2 ≤ N) (a : ι) :
    haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [← mpoWithBoundary_one]
  exact hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpoWithBoundary_of_dual_gauge
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hGauge hγ hN a (Subalgebra.one_mem _)

/-- **Group specialization with arbitrary bond dimensions and multiplicities.**
For any group `G` acting with dual map `g ↦ g⁻¹` and arbitrary bond dimensions
`χ₀ g, χ₁ g` and multiplicities `m g`, the gauge-covariant criterion between
`g` and `g⁻¹` gives periodic parent commutation on `[0, 1]`. -/
theorem hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_group_gauge
    {G : Type*} [Group G] {χ₀ χ₁ m : G → ℕ}
    (T₀ : ∀ g, MPOTensor d₀ (χ₀ g)) (T₁ : ∀ g, MPOTensor d₁ (χ₁ g))
    (V₀ : ∀ g, Fin (m g) → Matrix (Fin D₀) (Fin (χ₀ g * D₀)) ℂ)
    (V₁ : ∀ g, Fin (m g) → Matrix (Fin D₁) (Fin (χ₁ g * D₁)) ℂ)
    (W₀ : ∀ g, Fin (m g) → Matrix (Fin (χ₀ g * D₀)) (Fin D₀) ℂ)
    (W₁ : ∀ g, Fin (m g) → Matrix (Fin (χ₁ g * D₁)) (Fin D₁) ℂ)
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ g, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₀ g) A₀)
      (fun _ : Fin (m g) => A₀) (V₀ g) (W₀ g))
    (h₁ : ∀ g, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₁ g) A₁)
      (fun _ : Fin (m g) => A₁) (V₁ g) (W₁ g))
    (hGauge : ∀ g, DualEndpointGaugeData (T₀ g) (T₀ g⁻¹) (T₁ g) (T₁ g⁻¹)
      (V₀ g) (V₀ g⁻¹) (V₁ g) (V₁ g⁻¹) (W₀ g) (W₀ g⁻¹) (W₁ g) (W₁ g⁻¹))
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hN : 2 ≤ N) (g : G) :
    haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ g) (T₁ g) (V₀ g) (V₁ g) (W₀ g) (W₁ g)) N) :=
  hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_dual_gauge
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ (dual := fun g => g⁻¹) hGauge hγ hN g

/-- **Normal periodic-adjoint bridge.**
When both endpoint families are normal positive-dimensional periodic adjoint
families (`IsPeriodicAdjointFamily`) for an involutive label dual `dual`,
`IsPeriodicAdjointFamily.exists_boundaryGauge` supplies the invertible MPO bond
similarities `(G₀, H₀)` and `(G₁, H₁)` automatically. Combined with the
corresponding action-map slice-adjoint identities, the periodic mixed-path
parent Hamiltonian commutes with every periodic common MPO on `[0, 1]`. -/
theorem hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_periodicAdjoint_gauge
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    {dual : ι → ι} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily T₀ dual) (hAdj₁ : IsPeriodicAdjointFamily T₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (T₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (T₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hAction : ∀ a
      (G₀ : Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
      (H₀ : Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
      (G₁ : Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
      (H₁ : Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ),
      G₀ * H₀ = 1 → H₀ * G₀ = 1 →
      (∀ i j, physicalAdjointTensor (T₀ a) (i, j) = G₀ * T₀ (dual a) (i, j) * H₀) →
      G₁ * H₁ = 1 → H₁ * G₁ = 1 →
      (∀ i j, physicalAdjointTensor (T₁ a) (i, j) = G₁ * T₁ (dual a) (i, j) * H₁) →
      ∃ (M₀ N₀ M₁ N₁ : Matrix (Fin (m a)) (Fin (m (dual a))) ℂ) (c : ℂ),
        c ≠ 0 ∧
        (∀ μ α r k, star (W₀ a μ (finProdFinEquiv (α, r)) k) =
          ∑ ν, M₀ μ ν * ∑ α', G₀ α α' * W₀ (dual a) ν (finProdFinEquiv (α', k)) r) ∧
        (∀ μ α r k, star (W₁ a μ (finProdFinEquiv (α, r)) k) =
          ∑ ν, M₁ μ ν * ∑ α', G₁ α α' * W₁ (dual a) ν (finProdFinEquiv (α', k)) r) ∧
        (∀ μ β l s, star (V₀ a μ l (finProdFinEquiv (β, s))) =
          ∑ ν, N₀ μ ν * ∑ β', V₀ (dual a) ν s (finProdFinEquiv (β', l)) * H₀ β' β) ∧
        (∀ μ β l s, star (V₁ a μ l (finProdFinEquiv (β, s))) =
          ∑ ν, N₁ μ ν * ∑ β', V₁ (dual a) ν s (finProdFinEquiv (β', l)) * H₁ β' β) ∧
        M₀ᵀ * N₁ = c⁻¹ • (1 : Matrix (Fin (m (dual a))) (Fin (m (dual a))) ℂ) ∧
        M₁ᵀ * N₀ = c • (1 : Matrix (Fin (m (dual a))) (Fin (m (dual a))) ℂ))
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hN : 2 ≤ N) (a : ι) :
    haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [← mpoWithBoundary_one]
  refine Commute.sum_left _ _ _ fun i _ => ?_
  rw [ManyBody.Interaction.translationInvariant_term_of_le _ hN i]
  refine placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _ (fun X => ?_) (Subalgebra.one_mem _)
  refine arbitraryPhysicalMixedInteraction_commute_of_forall_mem_Ioo A₀ A₁ hInj₀ hInj₁
    (fun t ht => ?_) hγ
  rw [arbitraryPhysicalMixedInteraction_eq_parent_of_mem_Ioo A₀ A₁ ht]
  refine parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
    (χ := fun b => χ₀ b + χ₁ b)
    (T := fun b => arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b) (W₀ b) (W₁ b))
    (fun b => isBoundaryCompatible_arbitraryPhysicalMixedInterpolation A₀ A₁ (T₀ b) (T₁ b)
      (V₀ b) (V₁ b) (W₀ b) (W₁ b) (h₀ b) (h₁ b) t)
    (by norm_num) (fun b Y => ?_) a X
  obtain ⟨H₀, G₀, hHG₀, hGH₀, hT₀, -⟩ := hAdj₀.exists_boundaryGauge hdual hNorm₀ hDim₀ b
  obtain ⟨H₁, G₁, hHG₁, hGH₁, hT₁, -⟩ := hAdj₁.exists_boundaryGauge hdual hNorm₁ hDim₁ b
  obtain ⟨M₀, N₀, M₁, N₁, c, hc, hW₀, hW₁, hV₀, hV₁, hMN₀₁, hMN₁₀⟩ :=
    hAction b G₀ H₀ G₁ H₁ hGH₀ hHG₀ hT₀ hGH₁ hHG₁ hT₁
  exact ⟨dual b, _, conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_gauge A₀ A₁
    hc hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hW₀ hW₁ hV₀ hV₁ hMN₀₁ hMN₁₀ Y 2⟩

end FamilyCommutation

end MPSTensor.MPOSymmetry
