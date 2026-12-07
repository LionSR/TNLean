/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointEndpointUnitaryGaugeTransport

/-!
# Sharp non-unitarity and adjoint-closure obstructions and the bond-dimension-1 dichotomy

Establishes sharp counterexamples proving that the physical unitarity (up to virtual-bond gauge)
and multiplicative-closure hypotheses in `JointNonisometricWeakHopfRealization` and
`JointEndpointUnitaryGaugeTransport` are mathematically unavoidable, together with the positive
bond-dimension-1 closure theorem without `IsFusionRing`:

* **Hermitian projector obstruction** (`projectorMPO`, `projectorState`, `projectorFusionBase`,
  `projectorWeightedData`, `projectorMPO_not_virtualGauge_colUnitary`,
  `not_isBNSWeakHopfData_of_projector_mpo`): `O(0) = I₂`, `O(1) = diag(1, 0)` on `d = 2`,
  `χ = (1, 1)`, `D = (1)` satisfies normality, pairwise distinctness, `IsPeriodicAdjointFamily`,
  `IsBlockScalarPhysicalGram`, complete isometric fusion and action intertwiners, and
  `WeightedDualBlockEndpointGaugeData` for every positive block weight `w : Fin 1 → ℝ`, yet admits
  NO `IsBNSWeakHopfData` for ANY positive `w`, ANY antipode candidate `T`, and ANY integral `Ω`.
* **Physically non-unitary `ℤ₂` fusion-ring obstruction** (`nonunitaryZ2FamilyMPO`,
  `nonunitaryZ2FamilyMPO_fusion_and_action`,
  `not_isPeriodicAdjointFamily_of_nonunitaryZ2FamilyMPO`):
  `O(0) = I₂`, `O(1) = [[1, 1], [0, -1]]` satisfies `IsFusionRing` (`ℤ₂`),
  `IsBlockScalarPhysicalGram`, normality, distinctness, and complete isometric fusion and action,
  yet fails both virtual-gauge unitarity and `IsPeriodicAdjointFamily` for every `dual`.
* **Non-fusion-closed unitary obstruction** (`nonAdjointClosedUnitaryMPO`,
  `not_isPeriodicAdjointFamily_of_nonAdjointClosed_unitary_mpo`): `O(0) = I₂`, `O(1) = diag(1, i)`
  is column- and row-unitary, normal, and distinct, yet has no `dual` realizing
  `IsPeriodicAdjointFamily`.
* **Bond-dimension-1 closure without `IsFusionRing`**
  (`exists_isPeriodicAdjointFamily_of_unitary_bondDim_one`): any family of `χ ≡ 1` column-unitary
  pairwise distinct MPOs admitting raw (non-isometric) exact biorthogonal fusion forms a finite
  sub-semigroup of `U(d)`, hence a subgroup, yielding an involutive `dual` with
  `MPOTensor.IsPeriodicAdjointFamily O dual`.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix BigOperators Kronecker TensorProduct ComplexOrder
open MPTensor
open MPSTensor (BlocksNotGaugePhaseEquiv)
open MPOTensor (actTensor mulTensor physicalAdjointTensor actionLMatrix
  PreBialgebraBoundaryStar PreBialgebraDual CompleteZipperFusionFamily)
open MPOTensor.CompleteZipperFusionFamily.WordBoundaryPreBialgebra (letter
  toBoundarySpaceAlgEquiv toBoundarySpaceAlgEquiv_letter comul_letter counit_apply)
open MPOTensor.PreBialgebraDual (targetCounitMap dualMapOfEnd)

noncomputable section

namespace MPSTensor.MPOSymmetry

section BondOneProperties

private theorem fin1_eq_zero (x : Fin 1) : x = 0 := Fin.ext (by omega)

private theorem isNormal_bondOne_of_eq_one {α : Type*} {A : MPTensor α (Fin 1)}
    (i₀ : α) (hi₀ : A i₀ 0 0 = 1) : Kraus.IsNormal A := by
  refine Kraus.IsInjective.isNormal (Submodule.eq_top_of_forall_single_mem _ fun p q ↦ ?_)
  refine Submodule.subset_span ⟨i₀, ?_⟩
  ext u v
  rw [fin1_eq_zero u, fin1_eq_zero v, fin1_eq_zero p, fin1_eq_zero q, hi₀,
    Matrix.single_apply_same]

private theorem not_virtualGauge_colUnitary_bondOne {d : ℕ} (O : MPOTensor d 1)
    (i₀ : Fin d) (hne : ∑ k : Fin d, star (O (k, i₀) 0 0) * O (k, i₀) 0 0 ≠ 1) :
    ¬ ∃ X : GL (Fin 1) ℂ, ∀ i j : Fin d,
      ∑ k, (virtualBondGaugeMPO X O (k, i))ᴴ * virtualBondGaugeMPO X O (k, j) =
        if i = j then 1 else 0 := by
  rintro ⟨X, hX⟩
  have hXeq (ij : Fin d × Fin d) : virtualBondGaugeMPO X O ij = O ij := by
    ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
    have hmul : X⁻¹.val 0 0 * X.val 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun X.inv_mul 0) 0
    simp only [virtualBondGaugeMPO, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    calc X⁻¹.val 0 0 * O ij 0 0 * X.val 0 0 = (X⁻¹.val 0 0 * X.val 0 0) * O ij 0 0 := by ring
      _ = O ij 0 0 := by rw [hmul, one_mul]
  have h0 := congrFun (congrFun (hX i₀ i₀) 0) 0
  simp only [hXeq, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
    Matrix.one_apply_eq] at h0
  exact hne h0

end BondOneProperties

section ProjectorObstruction

/-- Rank-1 Hermitian projector MPO family on `d = 2`, `χ = (1, 1)`:
`O(0) = I₂`, `O(1) = diag(1, 0)`. -/
def projectorMPO (a : Fin 2) : MPOTensor 2 1 := fun ⟨i, j⟩ _ _ ↦
  if a = 0 then (if i = j then 1 else 0) else (if i = 0 ∧ j = 0 then 1 else 0)

/-- Single-block MPS `A(0) = |0⟩` on `d = 2`, `D = (1)` with `IsBlockScalarPhysicalGram`. -/
def projectorState (_ : Fin 1) : MPSTensor 2 1 := fun i _ _ ↦ if i = 0 then 1 else 0

/-- Fusion multiplicities of `{I₂, P}` with `P² = P`. -/
def projectorFusionN (a b c : Fin 2) : ℕ :=
  if c = (if a = 0 ∧ b = 0 then 0 else 1) then 1 else 0

/-- `projectorState` satisfies `IsBlockScalarPhysicalGram` with constant `γ ≡ 1`. -/
theorem projectorState_isBlockScalarPhysicalGram :
    IsBlockScalarPhysicalGram projectorState (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ one_pos, fun x y a b u v ↦ ?_⟩
  rw [fin1_eq_zero x, fin1_eq_zero y, fin1_eq_zero a, fin1_eq_zero b, fin1_eq_zero u,
    fin1_eq_zero v]
  simp [projectorState]

/-- `projectorMPO` obeys `IsPeriodicAdjointFamily projectorMPO id`. -/
theorem projectorMPO_isPeriodicAdjointFamily :
    MPOTensor.IsPeriodicAdjointFamily projectorMPO id := by
  intro a L _
  have hphys (i j : Fin 2) :
      physicalAdjointTensor (projectorMPO a) (i, j) = projectorMPO a (i, j) := by
    ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [physicalAdjointTensor, projectorMPO]
  have hm := MPOTensor.mpo_eq_of_conj (M := projectorMPO a)
    (N := physicalAdjointTensor (projectorMPO a))
    (G := (1 : Matrix (Fin 1) (Fin 1) ℂ)) (H := 1)
    (Matrix.one_mul 1) (Matrix.one_mul 1)
    (fun i j ↦ by rw [Matrix.one_mul, Matrix.mul_one, hphys i j]) L
  calc MPOTensor.mpo (projectorMPO (id a)) L
      = MPOTensor.mpo (physicalAdjointTensor (projectorMPO a)) L := hm
    _ = (MPOTensor.mpo (projectorMPO a) L)ᴴ := by
        ext σ τ; rw [MPOTensor.mpo_physicalAdjointTensor]; rfl

/-- `projectorMPO 1` is not virtually gauge-equivalent to any column-unitary MPO. -/
theorem projectorMPO_not_virtualGauge_colUnitary :
    ¬ ∃ X : GL (Fin 1) ℂ, ∀ i j : Fin 2,
      ∑ k, (virtualBondGaugeMPO X (projectorMPO 1) (k, i))ᴴ *
        virtualBondGaugeMPO X (projectorMPO 1) (k, j) = if i = j then 1 else 0 :=
  not_virtualGauge_colUnitary_bondOne (projectorMPO 1) 1 (by simp [projectorMPO])

private theorem projectorMPO_fusion (a b : Fin 2) :
    IsBiorthogonalDecomposition (mulTensor (projectorMPO a) (projectorMPO b))
      (fun q : (c : Fin 2) × Fin (projectorFusionN a b c) ↦ projectorMPO q.1)
      (fun _ ↦ 1) (fun _ ↦ 1) where
  retract _ := Matrix.one_mul 1
  orthogonal q₁ q₂ hq := by
    rcases q₁ with ⟨c₁, μ₁⟩; rcases q₂ with ⟨c₂, μ₂⟩
    have hc₁ : c₁ = (if a = 0 ∧ b = 0 then 0 else 1) := by
      by_contra h; have h0 := μ₁.isLt; simp [projectorFusionN, h] at h0
    have hc₂ : c₂ = (if a = 0 ∧ b = 0 then 0 else 1) := by
      by_contra h; have h0 := μ₂.isLt; simp [projectorFusionN, h] at h0
    have hμ : μ₁.val = μ₂.val := by
      have h1 := μ₁.isLt; have h2 := μ₂.isLt
      simp only [projectorFusionN, hc₁, hc₂, ↓reduceIte] at h1 h2; omega
    exact absurd (Sigma.ext (hc₁.trans hc₂.symm)
      (by subst hc₁; subst hc₂; exact heq_of_eq (Fin.ext hμ))) hq
  letter p := by
    rcases p with ⟨i, j⟩
    let c₀ : Fin 2 := if a = 0 ∧ b = 0 then 0 else 1
    have hN0 : projectorFusionN a b c₀ = 1 := by simp [projectorFusionN, c₀]
    rw [Fintype.sum_sigma, Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (projectorFusionN a b c₀))]
      · ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
        simp only [MPOTensor.mulTensor_apply, Matrix.submatrix_apply, Matrix.one_mul,
          Matrix.mul_one, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
          simp [projectorMPO, c₀]
      · intro μ _ hμ; exact (hμ (Fin.ext (by have := μ.isLt; omega))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c _ hc; have h0 : projectorFusionN a b c = 0 := by simp [projectorFusionN, c₀, hc]
      exact Finset.sum_eq_zero fun μ _ ↦ (Nat.not_lt_zero μ.val (by have := μ.isLt; omega)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem projectorMPO_action (a : Fin 2) (x : Fin 1) :
    IsBiorthogonalDecomposition (actTensor (projectorMPO a) (projectorState x))
      (fun q : (_ : Fin 1) × Fin 1 ↦ projectorState q.1) (fun _ ↦ 1) (fun _ ↦ 1) where
  retract _ := Matrix.one_mul 1
  orthogonal q₁ q₂ hq := by
    rcases q₁ with ⟨y₁, μ₁⟩; rcases q₂ with ⟨y₂, μ₂⟩
    exact absurd (by rw [fin1_eq_zero y₁, fin1_eq_zero y₂, fin1_eq_zero μ₁, fin1_eq_zero μ₂]) hq
  letter i := by
    ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
    simp only [Fintype.sum_sigma, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      MPOTensor.actTensor_apply, Matrix.submatrix_apply, Matrix.one_mul, Matrix.mul_one,
      Fin.sum_univ_two]
    fin_cases a <;> fin_cases i <;> simp [projectorMPO, projectorState]

/-- Multi-block `JointMixedFusionBase` built from the Hermitian projector MPO `{I₂, diag(1, 0)}`
on both endpoints, with complete isometric fusion and action intertwiners. -/
def projectorFusionBase : JointMixedFusionBase 2 1 2 2 (fun _ ↦ 1) (fun _ ↦ 1) where
  A₀ := projectorState; A₁ := projectorState
  hSpan₀ := projectorState_isBlockScalarPhysicalGram.wordTupleSpanTop_one
  hSpan₁ := projectorState_isBlockScalarPhysicalGram.wordTupleSpanTop_one
  hD₀ := fun _ ↦ Nat.one_pos; hD₁ := fun _ ↦ Nat.one_pos
  χ₀ := fun _ ↦ 1; χ₁ := fun _ ↦ 1; hDim₀ := fun _ ↦ Nat.one_pos
  O₀ := projectorMPO; O₁ := projectorMPO
  hNorm₀ := fun a ↦ isNormal_bondOne_of_eq_one (0, 0) (by fin_cases a <;> simp [projectorMPO])
  hNorm₁ := fun a ↦ isNormal_bondOne_of_eq_one (0, 0) (by fin_cases a <;> simp [projectorMPO])
  N := projectorFusionN; M := fun _ _ _ ↦ 1
  hM_pos := fun _ ↦ ⟨0, 0, Nat.one_pos⟩
  VF₀ := fun _ _ _ _ ↦ 1; WF₀ := fun _ _ _ _ ↦ 1
  VF₁ := fun _ _ _ _ ↦ 1; WF₁ := fun _ _ _ _ ↦ 1
  VA₀ := fun _ _ _ _ ↦ 1; WA₀ := fun _ _ _ _ ↦ 1
  VA₁ := fun _ _ _ _ ↦ 1; WA₁ := fun _ _ _ _ ↦ 1
  hF₀ := projectorMPO_fusion; hF₁ := projectorMPO_fusion
  hA₀ := projectorMPO_action; hA₁ := projectorMPO_action
  hL := fun _ _ _ _ ↦ rfl
  dual := id; unit := 0; hχ₀_unit := rfl; hχ₁_unit := rfl
  hO₀_unit := fun i j ↦ by
    ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]; fin_cases i <;> fin_cases j <;>
      simp [projectorMPO]
  hO₁_unit := fun i j ↦ by
    ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]; fin_cases i <;> fin_cases j <;>
      simp [projectorMPO]
  hM_unit := fun x y ↦ by rw [fin1_eq_zero x, fin1_eq_zero y]; simp
  hVA₀_unit := fun _ _ r' k α ↦ by
    rw [fin1_eq_zero r', fin1_eq_zero k, fin1_eq_zero α]; rfl
  hWA₀_unit := fun _ _ α k r' ↦ by
    rw [fin1_eq_zero r', fin1_eq_zero k, fin1_eq_zero α]; rfl
  hVA₁_unit := fun _ _ r' k α ↦ by
    rw [fin1_eq_zero r', fin1_eq_zero k, fin1_eq_zero α]; rfl
  hWA₁_unit := fun _ _ α k r' ↦ by
    rw [fin1_eq_zero r', fin1_eq_zero k, fin1_eq_zero α]; rfl
  hDistinct₀ := fun a b hab _ hGP ↦ by
    obtain ⟨X, ζ, _, hζ⟩ := hGP
    have hXeq (ij : Fin 2 × Fin 2) (c : Fin 2) :
        (X.val * projectorMPO c ij * X⁻¹.val) 0 0 = projectorMPO c ij 0 0 := by
      have hmul : X.val 0 0 * X⁻¹.val 0 0 = 1 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun X.mul_inv 0) 0
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      calc X.val 0 0 * projectorMPO c ij 0 0 * X⁻¹.val 0 0
          = (X.val 0 0 * X⁻¹.val 0 0) * projectorMPO c ij 0 0 := by ring
        _ = projectorMPO c ij 0 0 := by rw [hmul, one_mul]
    have h00 := congrFun (congrFun (hζ (0, 0)) 0) 0
    have h11 := congrFun (congrFun (hζ (1, 1)) 0) 0
    simp only [cast_eq, Matrix.smul_apply, smul_eq_mul, hXeq] at h00 h11
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · have h0 : (1 : ℂ) = ζ := by simpa [projectorMPO] using h00
      have h1 : (0 : ℂ) = ζ := by simpa [projectorMPO] using h11
      exact zero_ne_one (h1.trans h0.symm)
    · simp [projectorMPO] at h11
    · exact hab rfl

private def projectorDualGauge (w : Fin 1 → ℝ) (hw : ∀ x, 0 < w x) (a : Fin 2) :
    WeightedDualBlockEndpointGaugeData (d₀ := 2) (d₁ := 2) (s := 1)
      (χ₀ := 1) (χ₀' := 1) (χ₁ := 1) (χ₁' := 1) (D₀ := fun _ ↦ 1) (D₁ := fun _ ↦ 1)
      (M := fun _ _ ↦ 1) (M' := fun _ _ ↦ 1) w
      (projectorMPO a) (projectorMPO a) (projectorMPO a) (projectorMPO a)
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) where
  G₀ := 1; H₀ := 1; G₁ := 1; H₁ := 1
  M₀ := fun _ _ ↦ 1; N₀ := fun _ _ ↦ 1; M₁ := fun _ _ ↦ 1; N₁ := fun _ _ ↦ 1
  c := 1; hc := one_ne_zero
  hGH₀ := Matrix.one_mul 1; hHG₀ := Matrix.one_mul 1
  hGH₁ := Matrix.one_mul 1; hHG₁ := Matrix.one_mul 1
  hT₀ := fun i j ↦ by
    rw [Matrix.one_mul, Matrix.mul_one]
    ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [physicalAdjointTensor, projectorMPO]
  hT₁ := fun i j ↦ by
    rw [Matrix.one_mul, Matrix.mul_one]
    ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [physicalAdjointTensor, projectorMPO]
  hW₀ := fun _ _ μ α r' k ↦ by
    rw [fin1_eq_zero α, fin1_eq_zero r', fin1_eq_zero k, fin1_eq_zero μ]; simp [Matrix.one_apply]
  hW₁ := fun _ _ μ α r' k ↦ by
    rw [fin1_eq_zero α, fin1_eq_zero r', fin1_eq_zero k, fin1_eq_zero μ]; simp [Matrix.one_apply]
  hV₀ := fun _ _ μ β l s' ↦ by
    rw [fin1_eq_zero β, fin1_eq_zero l, fin1_eq_zero s', fin1_eq_zero μ]; simp [Matrix.one_apply]
  hV₁ := fun _ _ μ β l s' ↦ by
    rw [fin1_eq_zero β, fin1_eq_zero l, fin1_eq_zero s', fin1_eq_zero μ]; simp [Matrix.one_apply]
  hMN₀₁ := fun y x ↦ by
    rw [fin1_eq_zero x, fin1_eq_zero y, div_self (hw 0).ne']
    simp [Matrix.transpose_one]
  hMN₁₀ := fun y x ↦ by
    rw [fin1_eq_zero x, fin1_eq_zero y, div_self (hw 0).ne']
    simp [Matrix.transpose_one]

/-- `WeightedJointMixedFusionData` on `projectorFusionBase` for any positive weight
`w : Fin 1 → ℝ`. -/
def projectorWeightedData (w : Fin 1 → ℝ) (hw : ∀ x, 0 < w x) :
    WeightedJointMixedFusionData 2 1 2 2 (fun _ ↦ 1) (fun _ ↦ 1) where
  toJointMixedFusionBase := projectorFusionBase
  w := w
  hw := hw
  dualGauge := projectorDualGauge w hw

private theorem exists_dualMapOfEnd_eq {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B]
    [FiniteDimensional ℂ B] (σ : PreBialgebraBoundaryStar B)
    (T : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ) :
    ∃ S : B →ₗ[ℂ] B, dualMapOfEnd σ S = T := by
  let eDual : PreBialgebraDual σ ≃ₗ[ℂ] Module.Dual ℂ B :=
    { toFun := fun f ↦ f.toConv.ofConv
      invFun := fun u ↦ ⟨WithConv.toConv u⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let S : B →ₗ[ℂ] B := (Module.evalEquiv ℂ B).symm.toLinearMap ∘ₗ
    (eDual.toLinearMap ∘ₗ T ∘ₗ eDual.symm.toLinearMap).dualMap ∘ₗ
    (Module.evalEquiv ℂ B).toLinearMap
  refine ⟨S, LinearMap.ext fun f ↦ PreBialgebraDual.ext fun x ↦ ?_⟩
  change f.toConv.ofConv (S x) = (T f).toConv.ofConv x
  have h := LinearMap.congr_fun ((Module.evalEquiv ℂ B).apply_symm_apply
    ((eDual.toLinearMap ∘ₗ T ∘ₗ eDual.symm.toLinearMap).dualMap (Module.evalEquiv ℂ B x)))
    f.toConv.ofConv
  rw [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.dualMap_apply,
    Module.evalEquiv_apply, Module.Dual.eval_apply] at h
  exact h

private theorem targetCounitMap_letter_eq_false {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (W : WeightedJointMixedFusionData r s d₀ d₁ D₀ D₁)
    (hCompF₀ : ∀ a b, ∑ c, ∑ μ, W.WF₀ a b c μ * W.VF₀ a b c μ = 1)
    (hCompF₁ : ∀ a b, ∑ c, ∑ μ, W.WF₁ a b c μ * W.VF₁ a b c μ = 1)
    (u : Fin W.spanLength → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
    (hu : IsJointChainCompatible d₀ d₁ D₀ D₁ u)
    (hl : jointPhysLeftSide ((Fintype.equivFin _).symm (u ⟨0, W.spanLength_pos⟩)) = false)
    (hr : jointPhysRightSide ((Fintype.equivFin _).symm
      (u ⟨W.spanLength - 1, Nat.sub_lt W.spanLength_pos Nat.one_pos⟩)) = false) :
    let eB := toBoundarySpaceAlgEquiv (Fus := W.blockedFusionFamily)
      (ε := W.blockedFusionFamily.tracePairing W.counitWitness)
      (hε_l := W.counitWitness_word_left) (hε_r := W.counitWitness_word_right)
    targetCounitMap _ (letter (Fus := W.blockedFusionFamily)
      (ε := W.blockedFusionFamily.tracePairing W.counitWitness)
      (hε_l := W.counitWitness_word_left) (hε_r := W.counitWitness_word_right) u u) =
      eB.symm (mixedSectorProj W.χ₀ W.χ₁ false) := by
  let eB := toBoundarySpaceAlgEquiv (Fus := W.blockedFusionFamily)
    (ε := W.blockedFusionFamily.tracePairing W.counitWitness)
    (hε_l := W.counitWitness_word_left) (hε_r := W.counitWitness_word_right)
  let P := mixedSectorProj W.χ₀ W.χ₁
  have hCop (b : Bool) (a b' : Fin r) :
      W.blockedFusionFamily.coproduct (P b) a b' = P b a ⊗ₖ P b b' :=
    biorthogonal_coproduct_sectorProj hCompF₀ hCompF₁ b a b'
  have hComulP (b : Bool) : Coalgebra.comul (R := ℂ) (eB.symm (P b)) =
      eB.symm (P b) ⊗ₜ[ℂ] eB.symm (P b) :=
    W.blockedFusionFamily.tensorPairEquiv.injective <| funext fun a ↦ funext fun b' ↦ by
      change W.blockedFusionFamily.tensorPairEquiv (W.blockedFusionFamily.comul (P b)) a b' =
        W.blockedFusionFamily.tensorPairEquiv (P b ⊗ₜ[ℂ] P b) a b'
      rw [CompleteZipperFusionFamily.tensorPairEquiv_comul,
        CompleteZipperFusionFamily.tensorPairEquiv_tmul, hCop b a b']
  have hPadd : P false + P true = 1 := funext fun a ↦ by
    ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
    rw [Pi.add_apply, Matrix.add_apply, Pi.one_apply, Matrix.one_apply]
    simp only [finSumFinEquiv.apply_eq_iff_eq]
    cases x <;> cases y <;> simp [P, mixedSectorProj, Matrix.one_apply]
  have hComul1 : Coalgebra.comul (R := ℂ) (1 : W.blockedFusionFamily.WordBoundaryPreBialgebra
        (W.blockedFusionFamily.tracePairing W.counitWitness)
        W.counitWitness_word_left W.counitWitness_word_right) =
      eB.symm (P false) ⊗ₜ[ℂ] eB.symm (P false) + eB.symm (P true) ⊗ₜ[ℂ] eB.symm (P true) := by
    have h1eq : (1 : W.blockedFusionFamily.WordBoundaryPreBialgebra
          (W.blockedFusionFamily.tracePairing W.counitWitness)
          W.counitWitness_word_left W.counitWitness_word_right) =
        eB.symm (P false) + eB.symm (P true) := by
      rw [← map_add, hPadd, map_one]
    rw [h1eq, map_add, hComulP false, hComulP true]
  have hεP (b : Bool) : Coalgebra.counit (R := ℂ) (eB.symm (P b) * letter u u) =
      if b = false then 1 else 0 := by
    rw [counit_apply, CompleteZipperFusionFamily.tracePairing_apply,
      Finset.sum_eq_single W.unit (fun c _ hc ↦ by simp [WeightedJointMixedFusionData.counitWitness,
        hc]) (by simp)]
    simp only [WeightedJointMixedFusionData.counitWitness, ↓reduceIte, map_mul, Pi.mul_apply,
      toBoundarySpaceAlgEquiv_letter, CompleteZipperFusionFamily.letter,
      W.weightedMPO_unit_blockOp W.spanLength_pos, hu, and_self, ↓reduceIte, hl, hr]
    have hPB : eB (eB.symm (P b)) W.unit = P b W.unit :=
      congrFun (AlgEquiv.apply_symm_apply eB (P b)) W.unit
    rw [hPB]
    let j0 : Fin (W.χ₀ W.unit + W.χ₁ W.unit) := jointUnitSideBond W.hχ₀_unit W.hχ₁_unit false
    have hj0 : j0 = finSumFinEquiv (.inl ⟨0, W.hχ₀_unit ▸ Nat.zero_lt_one⟩) := rfl
    have hPmul : P b W.unit * Matrix.single j0 j0 (1 : ℂ) =
        if b = false then Matrix.single j0 j0 1 else 0 := by
      ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
      obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
      rw [Matrix.mul_apply,
        Finset.sum_eq_single j0 (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp), hj0]
      have h0' (m : ℕ) (hm : m = 1) (i : Fin m) : i = ⟨0, hm ▸ Nat.zero_lt_one⟩ :=
        Fin.ext (by omega)
      cases b <;>
      · simp only [P, mixedSectorProj, ↓reduceIte, Bool.true_eq_false, Matrix.zero_apply,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.single_apply,
          finSumFinEquiv.apply_eq_iff_eq]
        cases x <;> cases y <;> simp [h0' _ W.hχ₀_unit]
    rw [hPmul]
    cases b
    · simp only [↓reduceIte, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, one_mul,
        Matrix.single_apply]
      rw [Finset.sum_eq_single j0 (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Ne.symm hne]) (by simp),
        Finset.sum_eq_single j0 (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
      simp
    · simp
  change TensorProduct.lid ℂ _ ((Coalgebra.counit (R := ℂ)).rTensor _
    (Coalgebra.comul (1 : W.blockedFusionFamily.WordBoundaryPreBialgebra
      (W.blockedFusionFamily.tracePairing W.counitWitness)
      W.counitWitness_word_left W.counitWitness_word_right) * (letter u u ⊗ₜ[ℂ] 1))) = _
  rw [hComul1, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, mul_one, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add,
    TensorProduct.lid_tmul, TensorProduct.lid_tmul, hεP false, hεP true]
  simp [eB, P]

/-- **Sharp physical non-unitarity obstruction (rules out ALL weights `w`, ALL antipodes `T`, and
ALL integrals `Ω`):** although `projectorWeightedData w hw` satisfies normality, distinctness,
`IsBlockScalarPhysicalGram`, `IsPeriodicAdjointFamily`, complete isometric fusion and action
intertwiners, and `WeightedDualBlockEndpointGaugeData` for every positive weight `w : Fin 1 → ℝ`,
it admits NO `IsBNSWeakHopfData` for ANY `w`, ANY `T`, and ANY `Ω`.
Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Section 5. -/
theorem not_isBNSWeakHopfData_of_projector_mpo (w : Fin 1 → ℝ) (hw : ∀ x, 0 < w x)
    (T : PreBialgebraDual (projectorWeightedData w hw).boundaryStar →ₗ[ℂ]
      PreBialgebraDual (projectorWeightedData w hw).boundaryStar)
    (Ω : PreBialgebraDual (projectorWeightedData w hw).boundaryStar) :
    ¬ IsBNSWeakHopfData (projectorWeightedData w hw).boundaryStar T Ω := by
  intro hBNS
  let W := projectorWeightedData w hw
  obtain ⟨S, hST⟩ := exists_dualMapOfEnd_eq W.boundaryStar T
  have hAnt₁ : ∀ x, LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id S (Coalgebra.comul x)) =
      targetCounitMap _ x :=
    (MPOTensor.PreBialgebraDual.mul'_map_right_eq_targetCounit_iff W.boundaryStar S).mp
      (hST ▸ hBNS.2.2.2.2.2.2.2.2.2.2.1)
  let ePhys := Fintype.equivFin (JointMixedPhysical 2 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1))
  let p₁ : Fin (jointMixedPhysicalDim 2 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) :=
    ePhys (.inl 1)
  let u : Fin W.spanLength →
      Fin (jointMixedPhysicalDim 2 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) := fun _ ↦ p₁
  let eB := toBoundarySpaceAlgEquiv (Fus := W.blockedFusionFamily)
    (ε := W.blockedFusionFamily.tracePairing W.counitWitness)
    (hε_l := W.counitWitness_word_left) (hε_r := W.counitWitness_word_right)
  have hCompF (a b : Fin 2) :
      ∑ c, ∑ μ : Fin (W.N a b c), W.WF₀ a b c μ * W.VF₀ a b c μ = 1 := by
    let c₀ : Fin 2 := if a = 0 ∧ b = 0 then 0 else 1
    have hN0 : W.N a b c₀ = 1 := by simp [W, projectorWeightedData, projectorFusionBase,
      projectorFusionN, c₀]
    rw [Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (W.N a b c₀))]
      · exact Matrix.one_mul 1
      · intro μ _ hμ; exact (hμ (Fin.ext (by have := μ.isLt; omega))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c _ hc
      have h0 : W.N a b c = 0 := by
        simp [W, projectorWeightedData, projectorFusionBase, projectorFusionN, c₀, hc]
      exact Finset.sum_eq_zero fun μ _ ↦ (Nat.not_lt_zero μ.val (by have := μ.isLt; omega)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hTarget : targetCounitMap _ (letter (Fus := W.blockedFusionFamily)
      (ε := W.blockedFusionFamily.tracePairing W.counitWitness)
      (hε_l := W.counitWitness_word_left) (hε_r := W.counitWitness_word_right) u u) =
      eB.symm (mixedSectorProj W.χ₀ W.χ₁ false) :=
    targetCounitMap_letter_eq_false W hCompF hCompF u
      (fun _ ↦ by simp [u, p₁, ePhys, jointPhysRightSide, jointPhysLeftSide])
      (by simp [u, p₁, ePhys, jointPhysLeftSide])
      (by simp [u, p₁, ePhys, jointPhysRightSide])
  have hZero1 (v : Fin W.spanLength →
      Fin (jointMixedPhysicalDim 2 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1))) :
      (W.weightedMPO 1).blockOp W.spanLength (u, v) = 0 := by
    have hstep0 (q : Fin (jointMixedPhysicalDim 2 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1))) :
        W.weightedMPO 1 (p₁, q) = 0 := by
      obtain ⟨q', rfl⟩ := ePhys.surjective q
      ext α β; obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
      obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
      simp only [WeightedJointMixedFusionData.weightedMPO, weightedJointMixedMPO, p₁, ePhys,
        jointMixedMPO_equivFin, Matrix.smul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.zero_apply]
      rcases q' with j | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
        cases α <;> cases β <;>
        simp [jointMixedMPOLetter, W, projectorWeightedData, projectorFusionBase, projectorMPO]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero W.spanLength_pos.ne'
    have heq : ∀ (L : ℕ) (hL : L = n + 1)
        (u' v' : Fin L → Fin (jointMixedPhysicalDim 2 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1))),
        (W.weightedMPO 1).blockOp L (u', v') =
          W.weightedMPO 1 (u' ⟨0, by omega⟩, v' ⟨0, by omega⟩) *
            (W.weightedMPO 1).blockOp n (fun k ↦ u' ⟨k.1 + 1, by omega⟩,
              fun k ↦ v' ⟨k.1 + 1, by omega⟩) := by
      intro L hL u' v'; subst hL
      exact blockOp_succ_apply (W.weightedMPO 1) n u' v'
    rw [heq W.spanLength hn u v, hstep0, Matrix.zero_mul]
  have hLHS : eB (LinearMap.mul' ℂ _
      (TensorProduct.map LinearMap.id S (Coalgebra.comul (letter u u)))) 1 = 0 := by
    rw [comul_letter, map_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, map_mul,
      Pi.mul_apply]
    change (W.weightedMPO 1).blockOp W.spanLength (u, v) * eB (S (letter v u)) 1 = 0
    rw [hZero1 v, Matrix.zero_mul]
  have hEq := congrFun (congrFun (congrArg (fun X ↦ eB X 1) (hAnt₁ (letter u u)))
    (finSumFinEquiv (.inl ⟨0, W.hDim₀ 1⟩))) (finSumFinEquiv (.inl ⟨0, W.hDim₀ 1⟩))
  rw [hLHS, hTarget, AlgEquiv.apply_symm_apply] at hEq
  simp only [mixedSectorProj, Matrix.zero_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply] at hEq
  exact zero_ne_one hEq

end ProjectorObstruction

section NonunitaryZ2AndNonFusionRingObstructions

/-- Physically non-unitary `ℤ₂` fusion-ring MPO family on `d = 2`, `χ = (1, 1)`:
`O(0) = I₂`, `O(1) = [[1, 1], [0, -1]]` (involutive `O(1)² = I₂`, non-normal physical matrix). -/
def nonunitaryZ2FamilyMPO (a : Fin 2) : MPOTensor 2 1 := fun ⟨i, j⟩ _ _ ↦
  if a = 0 then (if i = j then 1 else 0)
  else if i = 0 then 1 else if j = 1 then -1 else 0

/-- `ℤ₂` fusion ring multiplicities (`a + b = c` in `Fin 2`). -/
def z2FusionN (a b c : Fin 2) : ℕ := if a + b = c then 1 else 0

/-- `nonunitaryZ2FamilyMPO` satisfies `IsFusionRing z2FusionN 0 id`, normality, distinctness, and
complete isometric fusion and action on `projectorState` (with `IsBlockScalarPhysicalGram`). -/
theorem nonunitaryZ2FamilyMPO_fusion_and_action :
    MPOTensor.IsFusionRing z2FusionN 0 id ∧
    (∀ a, Kraus.IsNormal (nonunitaryZ2FamilyMPO a)) ∧
    BlocksNotGaugePhaseEquiv nonunitaryZ2FamilyMPO ∧
    (∀ a b, IsBiorthogonalDecomposition
      (mulTensor (nonunitaryZ2FamilyMPO a) (nonunitaryZ2FamilyMPO b))
      (fun q : (c : Fin 2) × Fin (z2FusionN a b c) ↦ nonunitaryZ2FamilyMPO q.1)
      (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    (∀ a x, IsBiorthogonalDecomposition
      (actTensor (nonunitaryZ2FamilyMPO a) (projectorState x))
      (fun q : (_ : Fin 1) × Fin 1 ↦ projectorState q.1) (fun _ ↦ 1) (fun _ ↦ 1)) := by
  refine ⟨⟨?_, ?_, fun _ ↦ rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c f; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases f <;> decide
  · intro a b; fin_cases a <;> fin_cases b <;> decide
  · intro a b; fin_cases a <;> fin_cases b <;> decide
  · intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · intro a
    exact isNormal_bondOne_of_eq_one (0, 0) (by fin_cases a <;> simp [nonunitaryZ2FamilyMPO])
  · intro a b hab _ ⟨X, ζ, _, hζ⟩
    have hXeq (ij : Fin 2 × Fin 2) (c : Fin 2) :
        (X.val * nonunitaryZ2FamilyMPO c ij * X⁻¹.val) 0 0 = nonunitaryZ2FamilyMPO c ij 0 0 := by
      have hmul : X.val 0 0 * X⁻¹.val 0 0 = 1 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun X.mul_inv 0) 0
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      calc X.val 0 0 * nonunitaryZ2FamilyMPO c ij 0 0 * X⁻¹.val 0 0
          = (X.val 0 0 * X⁻¹.val 0 0) * nonunitaryZ2FamilyMPO c ij 0 0 := by ring
        _ = nonunitaryZ2FamilyMPO c ij 0 0 := by rw [hmul, one_mul]
    have h00 := congrFun (congrFun (hζ (0, 0)) 0) 0
    have h11 := congrFun (congrFun (hζ (1, 1)) 0) 0
    simp only [cast_eq, Matrix.smul_apply, smul_eq_mul, hXeq] at h00 h11
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · have h0 : (1 : ℂ) = ζ := by simpa [nonunitaryZ2FamilyMPO] using h00
      have h1 : (-1 : ℂ) = ζ := by simpa [nonunitaryZ2FamilyMPO] using h11
      have h2 : (-1 : ℂ) = 1 := h1.trans h0.symm
      norm_num at h2
    · have h0 : (1 : ℂ) = ζ := by simpa [nonunitaryZ2FamilyMPO] using h00
      have h1 : (1 : ℂ) = -ζ := by simpa [nonunitaryZ2FamilyMPO] using h11
      rw [← h0] at h1; norm_num at h1
    · exact hab rfl
  · intro a b
    refine ⟨fun _ ↦ Matrix.one_mul 1, fun q₁ q₂ hq ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩
    · rcases q₁ with ⟨c₁, μ₁⟩; rcases q₂ with ⟨c₂, μ₂⟩
      have hc₁ : c₁ = a + b := by
        by_contra h; have h0 := μ₁.isLt; simp [z2FusionN, Ne.symm h] at h0
      have hc₂ : c₂ = a + b := by
        by_contra h; have h0 := μ₂.isLt; simp [z2FusionN, Ne.symm h] at h0
      have hμ : μ₁.val = μ₂.val := by
        have h1 := μ₁.isLt; have h2 := μ₂.isLt
        simp only [z2FusionN, hc₁, hc₂, ↓reduceIte] at h1 h2; omega
      exact absurd (Sigma.ext (hc₁.trans hc₂.symm)
        (by subst hc₁; subst hc₂; exact heq_of_eq (Fin.ext hμ))) hq
    · have hN0 : z2FusionN a b (a + b) = 1 := by simp [z2FusionN]
      rw [Fintype.sum_sigma, Finset.sum_eq_single (a + b)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (z2FusionN a b (a + b)))]
        · ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
          simp only [MPOTensor.mulTensor_apply, Matrix.submatrix_apply, Matrix.one_mul,
            Matrix.mul_one, Fin.sum_univ_two]
          fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
            simp [nonunitaryZ2FamilyMPO]
        · intro μ _ hμ; exact (hμ (Fin.ext (by have := μ.isLt; omega))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hc
        have h0 : z2FusionN a b c = 0 := by simp [z2FusionN, Ne.symm hc]
        exact Finset.sum_eq_zero fun μ _ ↦ (Nat.not_lt_zero μ.val (by have := μ.isLt; omega)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a x
    refine ⟨fun _ ↦ Matrix.one_mul 1, fun ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hq ↦
      absurd (by rw [fin1_eq_zero y₁, fin1_eq_zero y₂, fin1_eq_zero μ₁, fin1_eq_zero μ₂]) hq,
      fun i ↦ ?_⟩
    ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
    simp only [Fintype.sum_sigma, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      MPOTensor.actTensor_apply, Matrix.submatrix_apply, Matrix.one_mul, Matrix.mul_one,
      Fin.sum_univ_two]
    fin_cases a <;> fin_cases i <;> simp [nonunitaryZ2FamilyMPO, projectorState]

/-- `nonunitaryZ2FamilyMPO` fails both virtual-gauge unitarity and `IsPeriodicAdjointFamily` for
every possible label duality `dual : Fin 2 → Fin 2`. -/
theorem not_isPeriodicAdjointFamily_of_nonunitaryZ2FamilyMPO :
    (¬ ∃ X : GL (Fin 1) ℂ, ∀ i j : Fin 2,
      ∑ k, (virtualBondGaugeMPO X (nonunitaryZ2FamilyMPO 1) (k, i))ᴴ *
        virtualBondGaugeMPO X (nonunitaryZ2FamilyMPO 1) (k, j) = if i = j then 1 else 0) ∧
    ¬ ∃ dual : Fin 2 → Fin 2,
      MPOTensor.IsPeriodicAdjointFamily nonunitaryZ2FamilyMPO dual := by
  refine ⟨not_virtualGauge_colUnitary_bondOne (nonunitaryZ2FamilyMPO 1) 1 (by
    simp [nonunitaryZ2FamilyMPO, Fin.sum_univ_two]), ?_⟩
  rintro ⟨dual, hPer⟩
  have h1 := congrFun (congrFun (hPer 1 1 Nat.one_pos) (fun _ ↦ 1)) (fun _ ↦ 0)
  simp only [MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry, Matrix.conjTranspose_apply,
    List.ofFn_succ, List.ofFn_zero, MPOTensor.evalWord_cons, MPOTensor.evalWord_nil,
    Matrix.mul_one, Matrix.trace, Matrix.diag, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at h1
  generalize dual 1 = b at h1
  fin_cases b <;> simp [nonunitaryZ2FamilyMPO] at h1

/-- Column- and row-unitary normal pairwise distinct MPO family `O(0) = I₂`, `O(1) = diag(1, i)`
that is not closed under multiplication or physical adjoints. -/
def nonAdjointClosedUnitaryMPO (a : Fin 2) : MPOTensor 2 1 := fun ⟨i, j⟩ _ _ ↦
  if a = 0 then (if i = j then 1 else 0)
  else if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0

/-- `nonAdjointClosedUnitaryMPO` is column- and row-unitary, normal, and pairwise distinct, yet
admits NO `dual : Fin 2 → Fin 2` satisfying `IsPeriodicAdjointFamily`. -/
theorem not_isPeriodicAdjointFamily_of_nonAdjointClosed_unitary_mpo :
    (∀ a i j, ∑ k, (nonAdjointClosedUnitaryMPO a (k, i))ᴴ *
        nonAdjointClosedUnitaryMPO a (k, j) = if i = j then 1 else 0) ∧
    (∀ a, Kraus.IsNormal (nonAdjointClosedUnitaryMPO a)) ∧
    BlocksNotGaugePhaseEquiv nonAdjointClosedUnitaryMPO ∧
    ¬ ∃ dual : Fin 2 → Fin 2,
      MPOTensor.IsPeriodicAdjointFamily nonAdjointClosedUnitaryMPO dual := by
  refine ⟨fun a i j ↦ ?_, fun a ↦ isNormal_bondOne_of_eq_one (0, 0)
    (by fin_cases a <;> simp [nonAdjointClosedUnitaryMPO]), ?_, ?_⟩
  · ext u v; rw [fin1_eq_zero u, fin1_eq_zero v]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two]
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [nonAdjointClosedUnitaryMPO]
  · intro a b hab _ ⟨X, ζ, _, hζ⟩
    have hXeq (ij : Fin 2 × Fin 2) (c : Fin 2) :
        (X.val * nonAdjointClosedUnitaryMPO c ij * X⁻¹.val) 0 0 =
          nonAdjointClosedUnitaryMPO c ij 0 0 := by
      have hmul : X.val 0 0 * X⁻¹.val 0 0 = 1 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun X.mul_inv 0) 0
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      calc X.val 0 0 * nonAdjointClosedUnitaryMPO c ij 0 0 * X⁻¹.val 0 0
          = (X.val 0 0 * X⁻¹.val 0 0) * nonAdjointClosedUnitaryMPO c ij 0 0 := by ring
        _ = nonAdjointClosedUnitaryMPO c ij 0 0 := by rw [hmul, one_mul]
    have h00 := congrFun (congrFun (hζ (0, 0)) 0) 0
    have h11 := congrFun (congrFun (hζ (1, 1)) 0) 0
    simp only [cast_eq, Matrix.smul_apply, smul_eq_mul, hXeq] at h00 h11
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · have h0 : (1 : ℂ) = ζ := by simpa [nonAdjointClosedUnitaryMPO] using h00
      have h1 : Complex.I = ζ := by simpa [nonAdjointClosedUnitaryMPO] using h11
      have him := congrArg Complex.im (h1.trans h0.symm); simp at him
    · have h0 : (1 : ℂ) = ζ := by simpa [nonAdjointClosedUnitaryMPO] using h00
      have h1 : (1 : ℂ) = ζ * Complex.I := by simpa [nonAdjointClosedUnitaryMPO] using h11
      have him := congrArg Complex.im (by simpa [← h0] using h1 : (1 : ℂ) = Complex.I)
      simp at him
    · exact hab rfl
  · rintro ⟨dual, hPer⟩
    have h1 := congrFun (congrFun (hPer 1 1 Nat.one_pos) (fun _ ↦ 1)) (fun _ ↦ 1)
    simp only [MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry, Matrix.conjTranspose_apply,
      List.ofFn_succ, List.ofFn_zero, MPOTensor.evalWord_cons, MPOTensor.evalWord_nil,
      Matrix.mul_one, Matrix.trace, Matrix.diag, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at h1
    generalize dual 1 = b at h1
    fin_cases b
    · have h1' : (1 : ℂ) = -Complex.I := by simpa [nonAdjointClosedUnitaryMPO] using h1
      have him := congrArg Complex.im h1'; simp at him
    · have h1' : Complex.I = -Complex.I := by simpa [nonAdjointClosedUnitaryMPO] using h1
      have him := congrArg Complex.im h1'; norm_num at him

end NonunitaryZ2AndNonFusionRingObstructions

section BondDimOneAutomaticAdjointClosure

/-- **Automatic periodic physical adjoint closure for `χ ≡ 1` column-unitary MPOs without
`IsFusionRing`:** any family of bond-dimension-1 column-unitary pairwise distinct MPOs admitting a
raw (non-isometric) exact biorthogonal fusion decomposition forms a finite sub-semigroup of `U(d)`,
hence a finite subgroup, yielding an involutive `dual : Fin r → Fin r` with
`MPOTensor.IsPeriodicAdjointFamily O dual`. Source: GLM23, Section 5. -/
theorem exists_isPeriodicAdjointFamily_of_unitary_bondDim_one {d r : ℕ} {χ : Fin r → ℕ}
    {N : Fin r → Fin r → Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hd : 0 < d) (hχ : ∀ a, χ a = 1) (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    ∃ dual : Fin r → Fin r,
      Function.Involutive dual ∧ MPOTensor.IsPeriodicAdjointFamily O dual := by
  let z (a : Fin r) : Fin (χ a) := ⟨0, by rw [hχ a]; decide⟩
  have hz (a : Fin r) (u : Fin (χ a)) : u = z a := Fin.ext (by have := hχ a; omega)
  let U (a : Fin r) : Matrix (Fin d) (Fin d) ℂ := fun i j ↦ O a (i, j) (z a) (z a)
  have hUhU (a : Fin r) : (U a)ᴴ * U a = 1 := by
    ext i j
    have h0 := congrFun (congrFun (hO_col a i j) (z a)) (z a)
    rw [Matrix.sum_apply] at h0
    have hterm (k : Fin d) : ((O a (k, i))ᴴ * O a (k, j)) (z a) (z a) =
        star (O a (k, i) (z a) (z a)) * O a (k, j) (z a) (z a) := by
      rw [Matrix.mul_apply,
        Finset.sum_eq_single (z a) (fun u _ hne ↦ absurd (hz a u) hne) (by simp),
        Matrix.conjTranspose_apply]
    simp_rw [hterm] at h0
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    by_cases hij : i = j <;> simpa [U, hij] using h0
  have hU_inj : Function.Injective U := by
    intro a b hab
    by_contra hne
    have hdim : χ a = χ b := (hχ a).trans (hχ b).symm
    refine hDistinct a b hne hdim ⟨1, 1, one_ne_zero, fun ⟨i, j⟩ ↦ ?_⟩
    have hcast : ∀ (m n : ℕ) (h : m = n) (T : MPOTensor d m) (hm : m = 1) (hn : n = 1)
        (u v : Fin n),
        (cast (congr_arg (fun k ↦ MPTensor (Fin d × Fin d) (Fin k)) h) T) (i, j) u v =
          T (i, j) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      intro m n h T hm hn u v; subst h
      have hu : u = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hv : v = ⟨0, by omega⟩ := Fin.ext (by omega)
      simp [hu, hv]
    ext u v
    simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one, one_smul]
    rw [hcast (χ a) (χ b) hdim (O a) (hχ a) (hχ b) u v, hz b u, hz b v]
    exact (congrFun (congrFun hab i) j).symm
  have hComp (a b : Fin r) : ∑ c, ∑ μ : Fin (N a b c), WF a b c μ * VF a b c μ = 1 :=
    fusion_complete_of_colUnitary hd hO_col hF a b
  have hSumN (a b : Fin r) : ∑ c : Fin r, N a b c = 1 := by
    have htr := congrArg Matrix.trace (hComp a b)
    simp only [Matrix.trace_one, Fintype.card_fin, hχ, mul_one, Nat.cast_one,
      Matrix.trace_sum] at htr
    have hterm (c : Fin r) : ∑ μ : Fin (N a b c), Matrix.trace (WF a b c μ * VF a b c μ) =
        (N a b c : ℂ) := by
      have hμ (μ : Fin (N a b c)) : Matrix.trace (WF a b c μ * VF a b c μ) = 1 := by
        rw [Matrix.trace_mul_comm, (hF a b).retract ⟨c, μ⟩, Matrix.trace_one, Fintype.card_fin,
          hχ c, Nat.cast_one]
      simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp_rw [hterm] at htr
    rw [← Nat.cast_sum] at htr
    exact Nat.cast_injective (R := ℂ) (by simpa using htr)
  have hMulEx (a b : Fin r) : ∃ c : Fin r, U a * U b = U c := by
    have hsum := hSumN a b
    have hex : ∃ c : Fin r, 0 < N a b c := by
      by_contra hall; push Not at hall
      have h0 : ∑ c : Fin r, N a b c = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Nat.eq_zero_of_le_zero (hall c)
      omega
    obtain ⟨c, hc⟩ := hex
    have hN1 : N a b c = 1 := by
      have hle : N a b c ≤ ∑ c' : Fin r, N a b c' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
      omega
    have hN0 : ∀ c' : Fin r, c' ≠ c → N a b c' = 0 := fun c' hc' ↦ by
      have hle : N a b c + N a b c' ≤ ∑ x : Fin r, N a b x := by
        have hsub : ({c, c'} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ N a b x) hsub
          (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hc'.symm] at this
      omega
    let μ₀ : Fin (N a b c) := ⟨0, hc⟩
    let p₀ : Fin (χ a * χ b) := ⟨0, by rw [hχ a, hχ b]; decide⟩
    have hp₀ (p : Fin (χ a * χ b)) : p = p₀ := Fin.ext (by
      have : χ a * χ b = 1 := by rw [hχ a, hχ b]
      omega)
    have hWFVF : WF a b c μ₀ p₀ (z c) * VF a b c μ₀ (z c) p₀ = 1 := by
      have h1 := congrFun (congrFun ((hF a b).retract ⟨c, μ₀⟩) (z c)) (z c)
      rw [Matrix.mul_apply, Matrix.one_apply_eq,
        Finset.sum_eq_single p₀ (fun p _ hne ↦ absurd (hp₀ p) hne) (by simp)] at h1
      simpa [mul_comm] using h1
    refine ⟨c, Matrix.ext fun i j ↦ ?_⟩
    have hlet := congrFun (congrFun ((hF a b).letter (i, j)) p₀) p₀
    rw [Fintype.sum_sigma, Matrix.sum_apply, Finset.sum_eq_single c
      (fun c' _ hc' ↦ by
        rw [Matrix.sum_apply]
        have h0 := hN0 c' hc'
        exact Finset.sum_eq_zero fun μ _ ↦ (Nat.not_lt_zero μ.val (by have := μ.isLt; omega)).elim)
      (by simp), Matrix.sum_apply, Finset.sum_eq_single μ₀
      (fun μ _ hμ ↦ absurd (Fin.ext (by have := μ.isLt; omega)) hμ) (by simp)] at hlet
    have hLHS : mulTensor (O a) (O b) (i, j) p₀ p₀ = (U a * U b) i j := by
      rw [MPOTensor.mulTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_apply]
      have hp : finProdFinEquiv.symm p₀ = (z a, z b) := Prod.ext (hz a _) (hz b _)
      rw [hp]; simp [U, Matrix.kroneckerMap_apply]
    have hRHS : (WF a b c μ₀ * O c (i, j) * VF a b c μ₀) p₀ p₀ = U c i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (z c) (fun u _ hne ↦ absurd (hz c u) hne)
        (by simp), Matrix.mul_apply,
        Finset.sum_eq_single (z c) (fun u _ hne ↦ absurd (hz c u) hne) (by simp)]
      calc WF a b c μ₀ p₀ (z c) * O c (i, j) (z c) (z c) * VF a b c μ₀ (z c) p₀
          = (WF a b c μ₀ p₀ (z c) * VF a b c μ₀ (z c) p₀) * U c i j := by dsimp only [U]; ring
        _ = U c i j := by rw [hWFVF, one_mul]
    rw [← hLHS, hlet, hRHS]
  let mul : Fin r → Fin r → Fin r := fun a b ↦ (hMulEx a b).choose
  have hmul (a b : Fin r) : U a * U b = U (mul a b) := (hMulEx a b).choose_spec
  have hmul_surj (a : Fin r) : Function.Surjective (mul a) := by
    refine Finite.surjective_of_injective fun b₁ b₂ hb ↦ hU_inj ?_
    have h1 : U a * U b₁ = U a * U b₂ := by rw [hmul, hmul, hb]
    have h2 := congrArg ((U a)ᴴ * ·) h1
    simpa only [← Matrix.mul_assoc, hUhU a, Matrix.one_mul] using h2
  have hInvEx (a : Fin r) : ∃ b : Fin r, U b = (U a)ᴴ := by
    obtain ⟨e, he⟩ := hmul_surj a a
    have hUe : U e = 1 := by
      have h1 : U a * U e = U a := (hmul a e).trans (congrArg U he)
      have h2 := congrArg ((U a)ᴴ * ·) h1
      simpa only [← Matrix.mul_assoc, hUhU a, Matrix.one_mul] using h2
    obtain ⟨b, hb⟩ := hmul_surj a e
    refine ⟨b, ?_⟩
    have h1 : U a * U b = 1 := (hmul a b).trans ((congrArg U hb).trans hUe)
    have h2 := congrArg ((U a)ᴴ * ·) h1
    simpa only [← Matrix.mul_assoc, hUhU a, Matrix.one_mul, Matrix.mul_one] using h2
  let dual : Fin r → Fin r := fun a ↦ (hInvEx a).choose
  have hU_dual (a : Fin r) : U (dual a) = (U a)ᴴ := (hInvEx a).choose_spec
  refine ⟨dual, fun a ↦ hU_inj (by rw [hU_dual, hU_dual, Matrix.conjTranspose_conjTranspose]),
    fun a L _ ↦ ?_⟩
  let G : Matrix (Fin (χ a)) (Fin (χ (dual a))) ℂ := fun _ _ ↦ 1
  let H : Matrix (Fin (χ (dual a))) (Fin (χ a)) ℂ := fun _ _ ↦ 1
  have hGH : G * H = 1 := by
    ext u v; rw [hz a u, hz a v, Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single (z (dual a)) (fun w _ hne ↦ absurd (hz (dual a) w) hne) (by simp)]
    simp [G, H]
  have hHG : H * G = 1 := by
    ext u v; rw [hz (dual a) u, hz (dual a) v, Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single (z a) (fun w _ hne ↦ absurd (hz a w) hne) (by simp)]
    simp [G, H]
  have hconj (i j : Fin d) : G * O (dual a) (i, j) * H = physicalAdjointTensor (O a) (i, j) := by
    ext u v; rw [hz a u, hz a v, Matrix.mul_apply,
      Finset.sum_eq_single (z (dual a)) (fun w _ hne ↦ absurd (hz (dual a) w) hne) (by simp),
      Matrix.mul_apply,
      Finset.sum_eq_single (z (dual a)) (fun w _ hne ↦ absurd (hz (dual a) w) hne) (by simp)]
    have h := congrFun (congrFun (hU_dual a) i) j
    rw [Matrix.conjTranspose_apply] at h
    simpa [G, H, U, physicalAdjointTensor, Complex.star_def] using h
  rw [MPOTensor.mpo_eq_of_conj hGH hHG hconj L]
  ext σ τ; rw [MPOTensor.mpo_physicalAdjointTensor]; rfl

end BondDimOneAutomaticAdjointClosure

end MPSTensor.MPOSymmetry
