/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedParentCommutation
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.ActionLMatrixGaugeEquiv
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointBlockSliceAdjoint
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGap
import Mathlib.LinearAlgebra.FreeModule.PID
import QICLean.ManyBody.Hamiltonian.KernelGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointReducingSectors
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGroundSpace
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointFusionAdjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Phase classification of block-injective MPO-symmetric MPS

The degenerate-ground-space (block-injective) phase classification of
Garre-Rubio, Lootens, and Molnár (`arXiv:2203.12563v3`, Section 5, lines 1387–1551 and
1690–1777) without any physical sector-separation assumption:

1. **Degenerate MPO-symmetric gapped paths:** `BlockMPOSymmetricGappedPath` packages a continuous,
   norm-bounded, positive-semidefinite two-site interaction on `[0, 1]` with constant `s`-fold
   periodic ground-space degeneracy, continuous periodic ground-space projection, uniform spectral
   gap across `[0, 1]` and all ring lengths `N ≥ 2`, and periodic MPO commutation;
   `BlockMPOSymmetricGappedPath.exists_isGapped` upgrades the spectral bound to `ManyBody.IsGapped`
   whenever `0 < s`.
2. **Sufficiency from `DualBlockEndpointGaugeData`:**
   `blockInjective_mpo_phase_sufficiency_of_dualGauge` packages the joint-polar-compressed mixed
   path `jointMixedEndpointParentInteraction` into a `BlockMPOSymmetricGappedPath`, together with
   exact block action, exact `IsMPOFusionAlgebra`, exact periodic ground space, and uniform gap
   plus periodic commutation of the literal canonical parent Hamiltonian `parentRingInteraction`.
3. **Sufficiency from `UnitaryActionLMatrixGaugeEquiv` and joint scalar Gram:**
   `blockInjective_mpo_phase_sufficiency_of_unitaryGaugeEquiv` automatically derives
   `DualBlockEndpointGaugeData` on unitarily regauged action maps `(VA₁', WA₁')` from unitary
   L-matrix gauge equivalence, joint scalar physical Gram, dimension-preserving non-empty
   transitions, proportional-to-adjoint action maps, and unit-channel fusion-cap compatibility.
4. **Combined classification:** `blockInjective_mpo_phase_classification_of_unitaryGaugeEquiv`
   combines unitary-gauge-equivalence sufficiency with multi-block fixed-bond differentiable
   necessity (`MPOTensor.exists_actionLMatrixGaugeEquiv_of_hasDerivAt`).

**Scope restriction (joint scalar Gram, dimension-preserving transitions, unit-channel fusion cap,
and fixed-bond differentiable necessity):** as documented in
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex` and
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`, commutation of the canonical parent
Hamiltonians with `jointMixedMPO` requires adjoint closure (supplied either directly via
`DualBlockEndpointGaugeData` or derived from joint scalar physical Gram, dimension-preserving
non-empty transitions, proportional-to-adjoint action maps, and unit-channel fusion caps), and
necessity covers connected open differentiable fixed-bond paths with span-valued analysis
derivatives rather than arbitrary continuous or varying-bond Hamiltonian paths.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `REsubmission.tex`, Section 5,
lines 1240–1331, 1387–1551, and 1690–1777.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction
open scoped Matrix MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section BlockGappedPath

/-- A common-space MPO-symmetric gapped path between block-injective (degenerate-ground-space)
two-site interactions on `[0, 1]`, with constant `s`-fold periodic ground-space degeneracy,
continuous periodic ground projection, uniform spectral gap across `[0, 1]` and all ring lengths
`N ≥ 2`, and periodic MPO commutation.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1240–1259 and 1690–1777. -/
structure BlockMPOSymmetricGappedPath {ι : Type*} {d : ℕ} (s : ℕ) {χ : ι → ℕ}
    (O : ∀ a : ι, MPOTensor d (χ a)) where
  /-- The two-site local interaction along the path. -/
  interaction : ℝ → MPOTensor.ChainOperator d 2
  /-- Every interaction on `[0, 1]` is Hermitian. -/
  hermitian : ∀ γ ∈ Set.Icc (0 : ℝ) 1, (interaction γ).IsHermitian
  /-- Every interaction on `[0, 1]` is positive semidefinite. -/
  posSemidef : ∀ γ ∈ Set.Icc (0 : ℝ) 1, (interaction γ).PosSemidef
  /-- Operator-norm bound `‖h(γ)‖ ≤ 1` on `[0, 1]`. -/
  norm_le_one : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ‖interaction γ‖ ≤ 1
  /-- Continuity on `[0, 1]`. -/
  continuous : ContinuousOn interaction (Set.Icc (0 : ℝ) 1)
  /-- Uniform positive spectral lower bound on nonzero periodic eigenvalues. -/
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N),
    haveI : NeZero N := ⟨by omega⟩;
    ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (translationInvariant N (interaction γ)).hamiltonian) μ →
      μ = 0 ∨ (δ : ℂ) ≤ μ
  /-- Constant `s`-fold periodic ground-space degeneracy across `[0, 1]` and all `N ≥ 2`. -/
  groundSpace_finrank : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N),
    haveI : NeZero N := ⟨by omega⟩;
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (translationInvariant N (interaction γ)).hamiltonian)) = s
  /-- Continuous periodic ground-space orthogonal projection across `[0, 1]`. -/
  groundSpace_continuous : ∀ (N : ℕ) (hN : 2 ≤ N),
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval =>
      (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N (interaction γ)).hamiltonian)).starProjection
  /-- Every periodic Hamiltonian commutes with every periodic MPO in the symmetry family. -/
  symmetric : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ a : ι, ∀ (N : ℕ) (hN : 2 ≤ N),
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N (interaction γ)).hamiltonian (MPOTensor.mpo (O a) N)

/-- Whenever `0 < s`, a `BlockMPOSymmetricGappedPath` satisfies `ManyBody.IsGapped H 0 δ` uniformly
across `[0, 1]` and all ring lengths `N ≥ 2`. -/
theorem BlockMPOSymmetricGappedPath.exists_isGapped {ι : Type*} {d s : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} (P : BlockMPOSymmetricGappedPath s O) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N (P.interaction γ)).hamiltonian 0 δ := by
  obtain ⟨δ, hδ, hgap⟩ := P.gap
  refine ⟨δ, hδ, fun γ hγ N hN => ?_⟩
  have : NeZero N := ⟨by omega⟩
  refine ⟨?_, fun μ hμ => ?_⟩
  · rw [ManyBody.groundSpace_zero]
    intro hbot
    have hfin := P.groundSpace_finrank γ hγ N hN
    rw [hbot, finrank_bot] at hfin
    omega
  · simpa only [Complex.ofReal_zero, zero_add] using hgap γ hγ N hN μ hμ

/-- The continuous extended joint mixed interaction has operator norm at most one at every real
parameter `γ : ℝ`. Source: GLM23, Section 5, lines 1690–1777. -/
theorem jointMixedEndpointParentInteraction_norm_le_one {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)) (γ : ℝ) :
    ‖jointMixedEndpointParentInteraction A₀ A₁ γ‖ ≤ 1 := by
  have hle : jointMixedEndpointParentInteraction A₀ A₁ γ ≤ 1 := by
    rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff]
    have hone : Matrix.toEuclideanLin
        (1 : MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) = 1 := by
      ext v σ; simp
    rw [hone, toEuclideanLin_jointMixedEndpointParentInteraction]
    change (1 - (1 - (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
      (fun x => bondInterpolationMatrix (D₀ x) (D₁ x) γ)
      2).range.starProjection.toLinearMap)).IsPositive
    rw [sub_sub_cancel]
    exact (Submodule.isSymmetricProjection_starProjection _).isPositive
  have h1 : ‖(1 : MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)‖ ≤ 1 := by
    by_cases hne : Nonempty (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
    · have : Nontrivial (MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) :=
        ⟨1, 0, fun h => by simpa using congrFun (congrFun h hne.some) hne.some⟩
      simp
    · have : Subsingleton (MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) :=
        ⟨fun _ _ => Matrix.ext fun i _ => (hne ⟨i⟩).elim⟩
      rw [Subsingleton.elim (1 : _) 0, norm_zero]; exact zero_le_one
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
    (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ γ).nonneg).trans h1

/-- Constant `s`-fold periodic ground-space degeneracy of `jointMixedEndpointParentInteraction`
across `[0, 1]` and all ring lengths `N ≥ 2`. Source: GLM23, lines 1695–1777. -/
theorem jointMixedEndpointParentInteraction_groundSpace_finrank {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian)) = s := by
  have : NeZero N := ⟨by omega⟩
  rw [ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction A₀ A₁ h₀ h₁ hD₀ hD₁
    γ hN]
  have hinj := blockPeriodicMpvMapES_jointMixedEndpointInterpolation_injective A₀ A₁ h₀ h₁ hD₀ hD₁
    γ (N := N) (by omega)
  change Module.finrank ℂ (LinearMap.range
    (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N).toLinearMap) = s
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

end BlockGappedPath

section BlockPhaseClassification

open MPOTensor

theorem block_unit_mult_eq_one_and_offdiag_zero {d s χ : ℕ} {D : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} {O : MPOTensor d χ} {A : ∀ x : Fin s, MPSTensor d (D x)}
    {V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ}
    {W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ}
    (hD : ∀ x, 0 < D x) (hχ : χ = 1) (m_e : ∀ x, Fin (M x x))
    (h : ∀ x, IsBiorthogonalDecomposition (actTensor O (A x))
      (fun q : (y : Fin s) × Fin (M x y) => A q.1)
      (fun q => V x q.1 q.2) (fun q => W x q.1 q.2))
    (x : Fin s) :
    M x x = 1 ∧ ∀ y : Fin s, y ≠ x → M x y = 0 := by
  let f : (Fin (χ * D x) → ℂ) →ₗ[ℂ]
      ((q : (y : Fin s) × Fin (M x y)) → Fin (D q.1) → ℂ) :=
    { toFun := fun v q r => (V x q.1 q.2 *ᵥ v) r
      map_add' := fun _ _ => by ext q r; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ => by ext q r; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective f := fun w =>
    ⟨∑ q : (y : Fin s) × Fin (M x y), W x q.1 q.2 *ᵥ w q, by
      ext ⟨y, μ⟩ r
      change (V x y μ *ᵥ ∑ q, W x q.1 q.2 *ᵥ w q) r = w ⟨y, μ⟩ r
      rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single ⟨y, μ⟩]
      · rw [Matrix.mulVec_mulVec, (h x).retract ⟨y, μ⟩, Matrix.one_mulVec]
      · intro q _ hq
        rw [Matrix.mulVec_mulVec, (h x).orthogonal ⟨y, μ⟩ q hq.symm, Matrix.zero_mulVec]; rfl
      · intro hm; exact (hm (Finset.mem_univ _)).elim⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_pi, Module.finrank_pi_fintype, Fintype.card_fin,
    Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [hχ, one_mul] at hle
  have hsplit : ∑ y : Fin s, M x y * D y =
      M x x * D x + ∑ y ∈ Finset.univ.erase x, M x y * D y :=
    (Finset.add_sum_erase Finset.univ (fun y => M x y * D y) (Finset.mem_univ x)).symm
  rw [hsplit] at hle
  have hpos : 1 ≤ M x x := Nat.zero_lt_of_lt (m_e x).isLt
  have hDpos : 0 < D x := hD x
  have hMxx_le : M x x ≤ 1 :=
    Nat.le_of_mul_le_mul_right (by simpa [one_mul] using le_trans (Nat.le_add_right _ _) hle) hDpos
  have hMxx : M x x = 1 := le_antisymm hMxx_le hpos
  refine ⟨hMxx, fun y hyx => ?_⟩
  rw [hMxx, one_mul] at hle
  have hsum0 : ∑ z ∈ Finset.univ.erase x, M x z * D z = 0 := by omega
  have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
  have hterm0 : M x y * D y = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum0) y hy_mem
  exact (Nat.mul_eq_zero.mp hterm0).resolve_right (hD y).ne'

/-- Sufficiency of equal associators: two families of block-injective tensors with equivalent fusion
data are joined by a gapped symmetric path. -/
abbrev BlockJointMixedSufficiencyProp
    {r d₀ d₁ s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) : Prop :=
  let B₀ := jointPolarPosTensor A₀
  let B₁ := jointPolarPosTensor A₁
  let P₀ := fun a => jointPolarSupportMPO A₀ (O₀ a)
  let P₁ := fun a => jointPolarSupportMPO A₁ (O₁ a)
  let J := fun a => jointMixedMPO (P₀ a) (P₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
  (∀ a x (γ : ℝ), IsBiorthogonalDecomposition
    (actTensor (J a) (jointMixedEndpointInterpolation B₀ B₁ γ x))
    (fun q : (y : Fin s) × Fin (M a x y) => jointMixedEndpointInterpolation B₀ B₁ γ q.1)
    (fun q => blockMixedMPOAnalysis (VA₀ a x q.1 q.2) (VA₁ a x q.1 q.2))
    (fun q => blockMixedMPOSynthesis (WA₀ a x q.1 q.2) (WA₁ a x q.1 q.2))) ∧
  IsMPOFusionAlgebra J Nf ∧
  (∃ P : BlockMPOSymmetricGappedPath s J,
    P.interaction = jointMixedEndpointParentInteraction B₀ B₁) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ (γ : unitInterval) (K : ℕ) (hK : 2 ≤ K), haveI : NeZero K := ⟨by omega⟩;
    ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ => 1) (jointMixedEndpointInterpolation B₀ B₁ γ))
          2 K).hamiltonian) μ →
      μ = 0 ∨ (δ : ℂ) ≤ μ) ∧
  (∀ (γ : ℝ) (a : Fin r) (K : ℕ) (hK : 2 ≤ K), haveI : NeZero K := ⟨by omega⟩;
    Commute (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ => 1) (jointMixedEndpointInterpolation B₀ B₁ γ))
        2 K).hamiltonian (mpo (J a) K))

section BlockSufficiency

variable {r d₀ d₁ s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
  (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
  (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
  (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) => O₀ q.1)
    (fun q => VF₀ a b q.1 q.2) (fun q => WF₀ a b q.1 q.2))
  (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
    (fun q : (y : Fin s) × Fin (M a x y) => A₀ q.1)
    (fun q => VA₀ a x q.1 q.2) (fun q => WA₀ a x q.1 q.2))
  (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) => O₁ q.1)
    (fun q => VF₁ a b q.1 q.2) (fun q => WF₁ a b q.1 q.2))
  (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
    (fun q : (y : Fin s) × Fin (M a x y) => A₁ q.1)
    (fun q => VA₁ a x q.1 q.2) (fun q => WA₁ a x q.1 q.2))
  (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
  (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)

include hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ in
/-- **Scoped block-injective phase-classification sufficiency from `DualBlockEndpointGaugeData`.**
Given two simultaneously one-site spanning endpoint block families `A₀, A₁` with exact fusing MPO
actions having equal raw `actionLMatrix` and multi-block `DualBlockEndpointGaugeData`, the
joint-polar-compressed mixed family `J` has exact block action, exact `IsMPOFusionAlgebra J Nf`,
a `BlockMPOSymmetricGappedPath s J` (for `jointMixedEndpointParentInteraction B₀ B₁`),
and uniform `[0, 1]` gap and periodic commutation for the literal canonical parent Hamiltonian
`parentRingInteraction`, with no physical sector-separation assumption.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1240–1331 and 1690–1777. -/
theorem blockInjective_mpo_phase_sufficiency_of_dualGauge (dual : Fin r → Fin r)
    (hL : ∀ a b x y, actionLMatrix WF₀ VA₀ WA₀ a b x y = actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (hg : ∀ a : Fin r, DualBlockEndpointGaugeData (fun _ ↦ 1)
      (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    BlockJointMixedSufficiencyProp (Nf := Nf) O₀ O₁ A₀ A₁ VA₀ WA₀ VA₁ WA₁ := by
  have hMain := jointPolar_mixedPath_action_fusion_groundSpace_and_uniform_gap
    O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
    hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ hL
  have hComm := jointPolar_mixedPath_commute_mpo_of_dual_gauge
    dual O₀ O₁ A₀ A₁ VA₀ VA₁ WA₀ WA₁ hA₀ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ hg
  have hSpanB₀ := wordTupleSpanTop_jointPolarPosTensor A₀ hSpan₀
  have hSpanB₁ := wordTupleSpanTop_jointPolarPosTensor A₁ hSpan₁
  obtain ⟨δ, hδ, hGaps⟩ := hMain.2.2.2.2
  let P : BlockMPOSymmetricGappedPath s
      (fun a => jointMixedMPO (jointPolarSupportMPO A₀ (O₀ a)) (jointPolarSupportMPO A₁ (O₁ a))
        (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) :=
    { interaction := jointMixedEndpointParentInteraction (jointPolarPosTensor A₀)
        (jointPolarPosTensor A₁)
      hermitian := fun γ _ =>
        (posSemidef_jointMixedEndpointParentInteraction _ _ γ).isHermitian
      posSemidef := fun γ _ => posSemidef_jointMixedEndpointParentInteraction _ _ γ
      norm_le_one := fun γ _ => jointMixedEndpointParentInteraction_norm_le_one _ _ γ
      continuous :=
        (continuous_jointMixedEndpointParentInteraction _ _ hSpanB₀ hSpanB₁ hD₀ hD₁).continuousOn
      gap := ⟨δ, hδ, fun γ hγ N hN => (hGaps ⟨γ, hγ⟩ N hN).1⟩
      groundSpace_finrank := fun γ hγ N hN =>
        jointMixedEndpointParentInteraction_groundSpace_finrank _ _ hSpanB₀ hSpanB₁ hD₀ hD₁
          ⟨γ, hγ⟩ hN
      groundSpace_continuous := fun N hN => hMain.2.2.2.1 N hN
      symmetric := fun γ hγ a N hN => hComm.1 γ hγ a N hN }
  exact ⟨hMain.1, hMain.2.1, ⟨P, rfl⟩,
    ⟨δ, hδ, fun γ K hK => (hGaps γ K hK).2⟩, hComm.2⟩

variable
  {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
  (hGram₀ : (jointPhysicalMatrix A₀)ᴴ * jointPhysicalMatrix A₀ = lam₀ • 1)
  (hGram₁ : (jointPhysicalMatrix A₁)ᴴ * jointPhysicalMatrix A₁ = lam₁ • 1)
  {dual : Fin r → Fin r} (e : Fin r) (hde : dual e = e) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
  (m_e : ∀ x, Fin (M e x x)) (k_e : ∀ a, Fin (Nf a (dual a) e))
  (G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
  (H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
  (G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
  (H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ)
  (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
  (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
  (hT₀ : ∀ a i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ a * O₀ (dual a) (i, j) * H₀ a)
  (hT₁ : ∀ a i j, physicalAdjointTensor (O₁ a) (i, j) = G₁ a * O₁ (dual a) (i, j) * H₁ a)
  (hDimEq₀ : ∀ a y x, 0 < M (dual a) x y → D₀ y = D₀ x)
  (hDimEq₁ : ∀ a y x, 0 < M (dual a) x y → D₁ y = D₁ x)
  {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ}
  (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0) (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
  (hIso₀ : ∀ a y x μ r' β l,
    VA₀ a y x μ r' (finProdFinEquiv (β, l)) =
      ρ₀ a * star (WA₀ a y x μ (finProdFinEquiv (β, l)) r'))
  (hIso₁ : ∀ a y x μ r' β l,
    VA₁ a y x μ r' (finProdFinEquiv (β, l)) =
      ρ₁ a * star (WA₁ a y x μ (finProdFinEquiv (β, l)) r'))
  (hUnit₀ : ∀ x (u : Fin (χ₀ e)) (k r' : Fin (D₀ x)),
    WA₀ e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
  (hUnit₁ : ∀ x (u : Fin (χ₁ e)) (k r' : Fin (D₁ x)),
    WA₁ e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
  (hCap₀ : ∀ a (β : Fin (χ₀ a)) (β' : Fin (χ₀ (dual a))) (u : Fin (χ₀ e)),
    WF₀ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₀ a * H₀ a β' β)
  (hCap₁ : ∀ a (β : Fin (χ₁ a)) (β' : Fin (χ₁ (dual a))) (u : Fin (χ₁ e)),
    WF₁ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₁ a * H₁ a β' β)
  (hEq : UnitaryActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁)

/-- At a self-dual channel `e` with one-dimensional bond, the multiplicity coupling matrix at
the unit multiplicity equals the isometry scalar times the bond intertwiner entry. -/
private theorem blockSliceAdjointM_unit_eq {r s : ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {dual : Fin r → Fin r} {e : Fin r} (hde : dual e = e) (m_e : ∀ x, Fin (M e x x))
    (x : Fin s) {χ' : Fin r → ℕ} {D' : Fin s → ℕ}
    (hD' : 0 < D' x) (he' : χ' e = 1) (u' : Fin (χ' e))
    (H' : Matrix (Fin (χ' (dual e))) (Fin (χ' e)) ℂ)
    (VA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D' y)) (Fin (χ' a * D' x)) ℂ)
    (WA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ' a * D' x)) (Fin (D' y)) ℂ)
    (ρ' : ℂ)
    (hIsoE : ∀ r' β l, VA' e x x (m_e x) r' (finProdFinEquiv (β, l)) =
      ρ' * star (WA' e x x (m_e x) (finProdFinEquiv (β, l)) r'))
    (hUnitE : ∀ (u : Fin (χ' e)) (k r' : Fin (D' x)),
      WA' e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0) :
    blockSliceAdjointM H' (WA' e) (VA' (dual e)) x x (m_e x) (hde.symm ▸ m_e x) =
      ρ' * H' (hde.symm ▸ u') u' := by
  have hD'ne : (D' x : ℂ) ≠ 0 := by exact_mod_cast hD'.ne'
  have hu'_uniq : ∀ v : Fin (χ' e), v = u' := fun v => Fin.ext (by omega)
  have hv'_uniq : ∀ v : Fin (χ' (dual e)), v = hde.symm ▸ u' := by
    intro v; apply Fin.ext
    have hch : χ' (dual e) = 1 := by rw [hde]; exact he'
    have h1 := v.isLt; have h2 := (hde.symm ▸ u').isLt; omega
  rw [blockSliceAdjointM, Finset.sum_eq_single u']
  · rw [Finset.sum_eq_single (hde.symm ▸ u')]
    · have hinner : ∑ l : Fin (D' x), ∑ v : Fin (D' x),
          VA' (dual e) x x (hde.symm ▸ m_e x) l (finProdFinEquiv (hde.symm ▸ u', v)) *
            H' (hde.symm ▸ u') u' *
            star (WA' e x x (m_e x) (finProdFinEquiv (u', l)) v) =
          (D' x : ℂ) * (ρ' * H' (hde.symm ▸ u') u') := by
        have hVA_eq : ∀ l v, VA' (dual e) x x (hde.symm ▸ m_e x) l
            (finProdFinEquiv (hde.symm ▸ u', v)) = if v = l then ρ' else 0 := by
          intro l v
          have hcast : VA' (dual e) x x (hde.symm ▸ m_e x) l
              (finProdFinEquiv (hde.symm ▸ u', v)) =
              VA' e x x (m_e x) l (finProdFinEquiv (u', v)) := by
            have aux : ∀ {c : Fin r} (hc : c = e),
                VA' c x x (hc.symm ▸ m_e x) l (finProdFinEquiv (hc.symm ▸ u', v)) =
                  VA' e x x (m_e x) l (finProdFinEquiv (u', v)) := by
              rintro _ rfl; rfl
            exact aux hde
          rw [hcast, hIsoE l u' v, hUnitE u' v l]
          split_ifs <;> simp
        simp_rw [hVA_eq, hUnitE u']
        have hsum_l : ∀ l : Fin (D' x),
            ∑ v : Fin (D' x), (if v = l then ρ' else 0) * H' (hde.symm ▸ u') u' *
              star (if l = v then (1 : ℂ) else 0) = ρ' * H' (hde.symm ▸ u') u' := fun l => by
          rw [Finset.sum_eq_single l]
          · simp
          · intro v _ hvl; simp [hvl]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [hsum_l]
        simp
      rw [hinner, ← mul_assoc, inv_mul_cancel₀ hD'ne, one_mul]
    · intro v _ hv; exact (hv (hv'_uniq v)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro v _ hv; exact (hv (hu'_uniq v)).elim
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- An entry of a right inverse with one row is nonzero. -/
private theorem entry_ne_zero_of_mul_eq_one_of_eq_one {m n : ℕ} (hn : n = 1)
    (G : Matrix (Fin m) (Fin n) ℂ) (H : Matrix (Fin n) (Fin m) ℂ) (hGH : G * H = 1)
    (v : Fin n) (u : Fin m) : H v u ≠ 0 := by
  subst hn
  intro hz
  have h1 := congrFun (congrFun hGH u) u
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single v] at h1
  · rw [hz, mul_zero] at h1; exact zero_ne_one h1
  · intro w _ hw; exact (hw (Fin.ext (by have := w.isLt; have := v.isLt; omega))).elim
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Rescaling the unit-channel action maps by `c` and by its conjugate rescales the unit
fusion-action entry of the action-multiplicity matrix by `c`, when `c` is a phase. -/
private theorem actionLMatrix_unit_smul {r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA VA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA WA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    {dual : Fin r → Fin r} {e : Fin r} (hde : dual e = e) (m_e : ∀ x, Fin (M e x x))
    (k_e : Fin (Nf e (dual e) e)) (x : Fin s) (c : ℂ) (hc : c * star c = 1)
    (hV : VA' e x x (m_e x) = c • VA e x x (m_e x))
    (hW : WA' e x x (m_e x) = star c • WA e x x (m_e x)) :
    actionLMatrix WF VA' WA' e (dual e) x x ⟨x, m_e x, hde.symm ▸ m_e x⟩ ⟨e, m_e x, k_e⟩ =
      c * actionLMatrix WF VA WA e (dual e) x x ⟨x, m_e x, hde.symm ▸ m_e x⟩ ⟨e, m_e x, k_e⟩ := by
  have hVA_de : VA' (dual e) x x (hde.symm ▸ m_e x) =
      c • VA (dual e) x x (hde.symm ▸ m_e x) := by
    have aux : ∀ {b : Fin r} (hb : b = e),
        VA' b x x (hb.symm ▸ m_e x) = c • VA b x x (hb.symm ▸ m_e x) := by
      rintro _ rfl; exact hV
    exact aux hde
  have hid_smul : ∀ (z : ℂ) (B : Matrix (Fin (D x)) (Fin (χ (dual e) * D x)) ℂ),
      idKron (χ e) (z • B) = z • idKron (χ e) B := fun z B => by
    ext p q
    simp only [idKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  let Assoc : Matrix (Fin (χ e * (χ (dual e) * D x)))
      (Fin (χ e * χ (dual e) * D x)) ℂ :=
    mulTensorAssocInvMatrix (χ e) (χ (dual e)) (D x)
  let K : Matrix (Fin (χ e * χ (dual e) * D x)) (Fin (χ e * D x)) ℂ :=
    kronId (WF e (dual e) e k_e) (D x)
  change (D x : ℂ)⁻¹ * Matrix.trace
    (((VA' e x x (m_e x) *
        idKron (χ e) (VA' (dual e) x x (hde.symm ▸ m_e x))) * Assoc) *
      (K * WA' e x x (m_e x))) =
    c * ((D x : ℂ)⁻¹ * Matrix.trace
      (((VA e x x (m_e x) *
          idKron (χ e) (VA (dual e) x x (hde.symm ▸ m_e x))) * Assoc) *
        (K * WA e x x (m_e x))))
  rw [hV, hVA_de, hid_smul, hW, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc
    _ = (c * (c * star c)) * ((D x : ℂ)⁻¹ *
          Matrix.trace (((VA e x x (m_e x) *
            idKron (χ e) (VA (dual e) x x (hde.symm ▸ m_e x))) * Assoc) *
            (K * WA e x x (m_e x)))) := by ring
    _ = _ := by rw [hc, mul_one]

include hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ hlam₀ hlam₁ hGram₀ hGram₁
  hde he₀ he₁ m_e k_e hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hDimEq₀ hDimEq₁
  hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁ hCap₀ hCap₁ hEq in
/-- **Scoped block-injective phase-classification sufficiency from
`UnitaryActionLMatrixGaugeEquiv` and joint scalar physical Gram.**
Under unitary action-multiplicity gauge equivalence (`UnitaryActionLMatrixGaugeEquiv`), joint
scalar physical Gram matrices with dimension-preserving non-empty transitions, proportional-to-
adjoint action maps, and unit-channel fusion-cap compatibility (`dual e = e`, `χ e = 1`),
there exist unitarily regauged exact action maps `(VA₁', WA₁')` for `A₁` such that the
joint-polar-compressed mixed family `J` has exact block action, exact `IsMPOFusionAlgebra J Nf`,
a `BlockMPOSymmetricGappedPath s J`, and uniform `[0, 1]` gap and periodic commutation for the
literal canonical parent Hamiltonian `parentRingInteraction`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 517–605, 1240–1331, and 1690–1777. -/
theorem blockInjective_mpo_phase_sufficiency_of_unitaryGaugeEquiv :
    ∃ (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
      (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
        (fun q : (y : Fin s) × Fin (M a x y) => A₁ q.1)
        (fun q => VA₁' a x q.1 q.2) (fun q => WA₁' a x q.1 q.2)) ∧
      BlockJointMixedSufficiencyProp (Nf := Nf) O₀ O₁ A₀ A₁ VA₀ WA₀ VA₁' WA₁' := by
  classical
  obtain ⟨U, hU⟩ := hEq
  let Gg : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y => unitaryToGL (U a x y)
  let VA₁' := blockMultGaugeAnalysis Gg VA₁
  let WA₁' := blockMultGaugeSynthesis Gg WA₁
  have hA₁' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) => A₁ q.1)
      (fun q => VA₁' a x q.1 q.2) (fun q => WA₁' a x q.1 q.2) :=
    fun a x => IsBiorthogonalDecomposition.blockMultGauge hA₁ Gg a x
  have hIso₁' : ∀ a y x μ r' β l,
      VA₁' a y x μ r' (finProdFinEquiv (β, l)) =
        ρ₁ a * star (WA₁' a y x μ (finProdFinEquiv (β, l)) r') := by
    intro a y x μ r' β l
    simp only [VA₁', WA₁', blockMultGaugeAnalysis, blockMultGaugeSynthesis, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hIso₁ a y x ν r' β l, unitaryToGL_val, unitaryToGL_inv_val,
      Matrix.conjTranspose_apply, star_star]
    ring
  have hL' : ∀ a b x y,
      actionLMatrix WF₀ VA₀ WA₀ a b x y = actionLMatrix WF₁ VA₁' WA₁' a b x y := by
    intro a b x y
    ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    refine (hU a b c x y z i j k μ).trans ?_
    refine Eq.trans ?_
      (actionLMatrix_actionRegauge WF₁ VA₁ WA₁ Gg a b c x y z i j k μ).symm
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun k' _ => ?_
    rw [unitaryToGL_val, unitaryToGL_val, unitaryToGL_inv_val, Matrix.conjTranspose_apply]
  refine ⟨VA₁', WA₁', hA₁', blockInjective_mpo_phase_sufficiency_of_dualGauge
    O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁'
    hF₀ hA₀ hF₁ hA₁' hSpan₀ hSpan₁ hD₀ hD₁ dual hL' fun a => ?_⟩
  by_cases hs : s = 0
  · subst hs
    exact dualBlockEndpointGaugeData_of_jointScalarGram_of_smul hD₀ hD₁ hlam₀ hlam₁
      hGram₀ hGram₁ (hA₀ a) (hA₀ (dual a)) (hA₁' a) (hA₁' (dual a))
      (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a)
      (hDimEq₀ a) (hDimEq₁ a) one_ne_zero (fun y => Fin.elim0 y)
  · have hme : ∀ x, M e x x = 1 ∧ ∀ y, y ≠ x → M e x y = 0 :=
      fun x => block_unit_mult_eq_one_and_offdiag_zero hD₁ he₁ m_e (hA₁ e) x
    have huniq_e : ∀ x (ν : Fin (M e x x)), ν = m_e x :=
      fun x ν => Fin.ext (by have := (hme x).1; omega)
    let ue_fn : Fin s → ℂ :=
      fun x => (U e x x : Matrix (Fin (M e x x)) (Fin (M e x x)) ℂ) (m_e x) (m_e x)
    have hue_mul : ∀ x, ue_fn x * star (ue_fn x) = 1 := fun x => by
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (U e x x).property) (m_e x))
        (m_e x)
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (m_e x)] at h1
      · simpa [ue_fn, Matrix.conjTranspose_apply] using h1
      · intro ν _ hν; exact (hν (huniq_e x ν)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hVA₁'_e : ∀ x, VA₁' e x x (m_e x) = ue_fn x • VA₁ e x x (m_e x) := fun x => by
      ext r' p
      simp only [VA₁', blockMultGaugeAnalysis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (m_e x)]
      · rw [unitaryToGL_val]
      · intro ν _ hν; exact (hν (huniq_e x ν)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hWA₁'_e : ∀ x, WA₁' e x x (m_e x) = star (ue_fn x) • WA₁ e x x (m_e x) := fun x => by
      ext p r'
      simp only [WA₁', blockMultGaugeSynthesis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (m_e x)]
      · rw [unitaryToGL_inv_val, Matrix.conjTranspose_apply]
      · intro ν _ hν; exact (hν (huniq_e x ν)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    let x₀ : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
    let ue : ℂ := ue_fn x₀
    have hue_const : ∀ x : Fin s, ue_fn x = ue := by
      let u₀ : Fin (χ₀ e) := ⟨0, by omega⟩
      let u₁ : Fin (χ₁ e) := ⟨0, by omega⟩
      have hHe1_ne : H₁ e (hde.symm ▸ u₁) u₁ ≠ 0 :=
        entry_ne_zero_of_mul_eq_one_of_eq_one (by rw [hde]; exact he₁) _ _ (hGH₁ e) _ _
      have hval : ∀ x : Fin s,
          ue_fn x * ((ρ₁ e * κ₁ e) * (ρ₁ e * H₁ e (hde.symm ▸ u₁) u₁)) =
            (ρ₀ e * κ₀ e) * (ρ₀ e * H₀ e (hde.symm ▸ u₀) u₀) := by
        intro x
        have hEqx := (congrFun (congrFun (hL' e (dual e) x x) ⟨x, m_e x, hde.symm ▸ m_e x⟩)
          ⟨e, m_e x, k_e e⟩).symm
        have h0x := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₀ VA₀ WA₀ e (dual e) e he₀
          x x (m_e x) (k_e e) (hIso₀ e x x) (hUnit₀ x) (hCap₀ e) (m_e x) (hde.symm ▸ m_e x)
        rw [blockSliceAdjointM_unit_eq hde m_e x
            (hD₀ x) he₀ u₀ (H₀ e) VA₀ WA₀ (ρ₀ e) (hIso₀ e x x (m_e x)) (hUnit₀ x)] at h0x
        have h1x := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₁ VA₁ WA₁ e (dual e) e he₁
          x x (m_e x) (k_e e) (hIso₁ e x x) (hUnit₁ x) (hCap₁ e) (m_e x) (hde.symm ▸ m_e x)
        rw [blockSliceAdjointM_unit_eq hde m_e x
            (hD₁ x) he₁ u₁ (H₁ e) VA₁ WA₁ (ρ₁ e) (hIso₁ e x x (m_e x)) (hUnit₁ x)] at h1x
        have hscale1 := actionLMatrix_unit_smul WF₁ VA₁ VA₁' WA₁ WA₁' hde m_e (k_e e) x
          (ue_fn x) (hue_mul x) (hVA₁'_e x) (hWA₁'_e x)
        rw [hscale1, h1x, h0x] at hEqx
        exact hEqx
      have hden_ne : (ρ₁ e * κ₁ e) * (ρ₁ e * H₁ e (hde.symm ▸ u₁) u₁) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hρ₁ e) (hκ₁ e)) (mul_ne_zero (hρ₁ e) hHe1_ne)
      intro x
      exact mul_right_cancel₀ hden_ne ((hval x).trans (hval x₀).symm)
    have hue_mul0 : ue * star ue = 1 := hue_mul x₀
    have hue_ne : ue ≠ 0 := left_ne_zero_of_mul_eq_one hue_mul0
    have hcoeff_ne : star ue * (ρ₁ a * κ₁ a) ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr hue_ne) (mul_ne_zero (hρ₁ a) (hκ₁ a))
    have hc_ne : (star ue * (ρ₁ a * κ₁ a))⁻¹ * (ρ₀ a * κ₀ a) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hcoeff_ne) (mul_ne_zero (hρ₀ a) (hκ₀ a))
    refine dualBlockEndpointGaugeData_of_jointScalarGram_of_smul hD₀ hD₁ hlam₀ hlam₁
      hGram₀ hGram₁ (hA₀ a) (hA₀ (dual a)) (hA₁' a) (hA₁' (dual a))
      (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a)
      (hDimEq₀ a) (hDimEq₁ a) hc_ne fun y x => ?_
    ext μ ν
    have hL0 := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₀ VA₀ WA₀ a (dual a) e he₀ x y
      (m_e x) (k_e a) (hIso₀ a y x) (hUnit₀ x) (hCap₀ a) μ ν
    let WA₁t : ∀ c x' y', Fin (M c x' y') → Matrix (Fin (χ₁ c * D₁ x')) (Fin (D₁ y')) ℂ :=
      fun c => if h : c = e then h ▸ WA₁ e else WA₁' c
    have hL1_scale : actionLMatrix WF₁ VA₁' WA₁' a (dual a) x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e a⟩ =
        star ue * actionLMatrix WF₁ VA₁' WA₁t a (dual a) x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e a⟩ := by
      have hWt : WA₁t e x x (m_e x) = WA₁ e x x (m_e x) := by simp [WA₁t]
      let S : Matrix (Fin (D₁ x)) (Fin (χ₁ a * χ₁ (dual a) * D₁ x)) ℂ :=
        sequentialActionAnalysis VA₁' a (dual a) x ⟨⟨y, ν⟩, x, μ⟩
      let K : Matrix (Fin (χ₁ a * χ₁ (dual a) * D₁ x)) (Fin (χ₁ e * D₁ x)) ℂ :=
        kronId (WF₁ a (dual a) e (k_e a)) (D₁ x)
      change (D₁ x : ℂ)⁻¹ * Matrix.trace (S * (K * WA₁' e x x (m_e x))) =
        star ue * ((D₁ x : ℂ)⁻¹ * Matrix.trace (S * (K * WA₁t e x x (m_e x))))
      rw [hWA₁'_e x, hue_const x, hWt, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      ring
    have hL1_eval : actionLMatrix WF₁ VA₁' WA₁' a (dual a) x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e a⟩ =
        (star ue * (ρ₁ a * κ₁ a)) * blockSliceAdjointM (H₁ a) (WA₁' a) (VA₁' (dual a)) y x μ ν := by
      rw [hL1_scale]
      by_cases hae : a = e
      · subst hae
        by_cases hyx : y = x
        · subst hyx
          have hVA_e : ∀ μ' r' β l,
              VA₁' a y y μ' r' (finProdFinEquiv (β, l)) =
                (ue * ρ₁ a) * star (WA₁t a y y μ' (finProdFinEquiv (β, l)) r') := by
            intro μ' r' β l
            rw [huniq_e y μ', hIso₁' a y y (m_e y) r' β l, hWA₁'_e y, hue_const y]
            simp only [WA₁t, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
            ring
          have h1 := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₁ VA₁' WA₁t a (dual a) a he₁
            y y (m_e y) (k_e a) hVA_e (by simpa [WA₁t] using hUnit₁ y) (hCap₁ a) μ ν
          have hM_e : blockSliceAdjointM (H₁ a) (WA₁' a) (VA₁' (dual a)) y y μ ν =
              ue * blockSliceAdjointM (H₁ a) (WA₁t a) (VA₁' (dual a)) y y μ ν := by
            rw [huniq_e y μ]
            simp only [blockSliceAdjointM, WA₁t, ↓reduceDIte, hWA₁'_e y, hue_const y,
              Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
            rw [mul_left_comm]; congr 1; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [h1, hM_e]; ring
        · have hlt : (μ : ℕ) < M a y x := μ.isLt
          have h0 : M a y x = 0 := (hme y).2 x (Ne.symm hyx)
          omega
      · have h1 := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₁ VA₁' WA₁t a (dual a) e he₁
          x y (m_e x) (k_e a) (by simpa [WA₁t, hae] using hIso₁' a y x)
          (by simpa [WA₁t] using hUnit₁ x) (hCap₁ a) μ ν
        rw [h1]
        have hWA_eq : WA₁t a = WA₁' a := by simp [WA₁t, hae]
        rw [hWA_eq]; ring
    have hEq := (congrFun (congrFun (hL' a (dual a) x x) ⟨y, μ, ν⟩) ⟨e, m_e x, k_e a⟩).symm
    rw [hL1_eval, hL0] at hEq
    have hmul := congrArg (fun z => (star ue * (ρ₁ a * κ₁ a))⁻¹ * z) hEq
    rw [← mul_assoc, inv_mul_cancel₀ hcoeff_ne, one_mul] at hmul
    rw [hmul, Matrix.smul_apply, smul_eq_mul]; ring

include hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ hlam₀ hlam₁ hGram₀ hGram₁
  hde he₀ he₁ m_e k_e hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hDimEq₀ hDimEq₁
  hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁ hCap₀ hCap₁ hEq in
/-- **Phase classification of block-injective (degenerate-ground-space) MPO-symmetric MPS.**
The two directions, each in the scope stated:
1. **Sufficiency (unitary L-matrix gauge equivalence + joint scalar physical Gram):** given
   `UnitaryActionLMatrixGaugeEquiv` between two simultaneously one-site spanning block families
   `A₀, A₁` with joint scalar physical Gram, dimension-preserving non-empty transitions,
   proportional-to-adjoint action maps, and unit-channel fusion-cap compatibility, there exist
   unitarily regauged exact action maps `(VA₁', WA₁')` for `A₁` such that the joint-polar-compressed
   common MPO family `J` has exact block action, satisfies `IsMPOFusionAlgebra J Nf`, admits a
   `BlockMPOSymmetricGappedPath s J` (with constant `s`-fold periodic ground degeneracy, continuous
   ground projection, uniform `[0, 1]` gap, and periodic MPO commutation), and gives uniform
   `[0, 1]` gap and periodic commutation for the literal canonical parent Hamiltonian
   `parentRingInteraction`, with no physical sector-separation assumption.
2. **Necessity (multi-block fixed-bond differentiable paths):** along any connected open
   differentiable path of fixed-bond individually injective, pairwise non-gauge-phase-equivalent
   block families with span-valued analysis derivatives, the action L-matrices at any two points
   satisfy `MPOTensor.ActionLMatrixGaugeEquiv`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, Section 5, lines 1240–1331,
1387–1551, and 1690–1777; see `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex` and
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`. -/
theorem blockInjective_mpo_phase_classification_of_unitaryGaugeEquiv :
    (∃ (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
        (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
        (fun q : (y : Fin s) × Fin (M a x y) => A₁ q.1)
        (fun q => VA₁' a x q.1 q.2) (fun q => WA₁' a x q.1 q.2)) ∧
      BlockJointMixedSufficiencyProp (Nf := Nf) O₀ O₁ A₀ A₁ VA₀ WA₀ VA₁' WA₁') ∧
    (∀ {d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ} {O : ∀ a, MPOTensor d (χ a)}
      {VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
      {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
      (_ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (Nf a b c) => O q.1)
        (fun q => VF a b q.1 q.2) (fun q => WF a b q.1 q.2))
      {U : Set ℝ} (_ : IsOpen U) (_ : IsPreconnected U)
      {A : ℝ → ∀ x : Fin s, MPSTensor d (D x)}
      {VA : ℝ → ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
      {WA : ℝ → ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
      (_ : ∀ γ ∈ U, ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A γ x))
        (fun q : (y : Fin s) × Fin (M a x y) => A γ q.1)
        (fun q => VA γ a x q.1 q.2) (fun q => WA γ a x q.1 q.2))
      (_ : ∀ γ ∈ U, ∀ x, Kraus.IsInjective (A γ x))
      (_ : ∀ γ ∈ U, BlocksNotGaugePhaseEquiv (A γ)) (_ : ∀ x, 0 < D x)
      (X : ℝ → ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ)
      (_ : ∀ γ ∈ U, ∀ a x y i u v, HasDerivAt (fun γ' => VA γ' a x y i u v)
        ((∑ i', X γ a x y i i' • VA γ a x y i') u v) γ)
      {γ₀ γ : ℝ} (_ : γ₀ ∈ U) (_ : γ ∈ U),
      ActionLMatrixGaugeEquiv WF (VA γ) (WA γ) WF (VA γ₀) (WA γ₀)) := by
  refine ⟨?_, ?_⟩
  · exact blockInjective_mpo_phase_sufficiency_of_unitaryGaugeEquiv
      O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁
      hlam₀ hlam₁ hGram₀ hGram₁ e hde he₀ he₁ m_e k_e G₀ H₀ G₁ H₁ hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁
      hDimEq₀ hDimEq₁ hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁ hCap₀ hCap₁ hEq
  · intro d χ D O VF WF hF U hUo hUc A VA WA hA hInj hne hD X hdV γ₀ γ hγ₀ hγ
    exact exists_actionLMatrixGaugeEquiv_of_hasDerivAt VF WF hF hUo hUc hA hInj hne hD X hdV
      hγ₀ hγ

end BlockSufficiency

end BlockPhaseClassification

end MPSTensor.MPOSymmetry
