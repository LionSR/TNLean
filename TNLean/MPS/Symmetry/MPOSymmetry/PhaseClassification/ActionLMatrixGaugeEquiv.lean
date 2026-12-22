/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Calculus.MatrixFrameDeriv
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionLMatrix
import TNLean.MPS.FundamentalTheorem.Zipper.CompleteZipperFusionBlocked
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointFusionAdjoint

/-!
# Action L-matrix gauge equivalence and alignment for mixed MPO paths

The action L-matrices `MPOTensor.actionLMatrix` depend on the choice of basis of the action
multiplicity spaces `Fin (M a x y)`. Changing each action analysis map by an invertible matrix
`G a x y ∈ GL (Fin (M a x y)) ℂ` and each action synthesis map by `(G a x y)⁻¹` (transposed in
the multiplicity index) preserves every exact biorthogonal action decomposition and transforms the
action L-matrices by the GLM23 gauge law (arXiv:2203.12563v3, lines 593--605).

Main results:
* `MPOTensor.ActionLMatrixGaugeEquiv` and `MPOTensor.UnitaryActionLMatrixGaugeEquiv`:
  action-multiplicity gauge equivalence of two families of action L-matrices, together with
  reflexivity, symmetry, and transitivity.
* `MPSTensor.MPOSymmetry.blockMultGaugeAnalysis`, `blockMultGaugeSynthesis`, and
  `IsBiorthogonalDecomposition.blockMultGauge`: block-indexed invertible multiplicity regauging
  preserving exact action decompositions.
* `MPOTensor.actionLMatrix_actionRegauge` and `exists_regauged_actionLMatrix_eq_of_gaugeEquiv`:
  any gauge-equivalent pair can be aligned to literal L-matrix equality by regauging the second
  endpoint's action maps while preserving `IsBiorthogonalDecomposition` (and preserving isometric
  action intertwiners `VA = ρ • WAᴴ` when the gauge is unitary).
* `jointPolar_mixedPath_of_actionLMatrixGaugeEquiv`: upgrades the multi-block arbitrary-alphabet
  mixed-path theorem (`jointPolar_mixedPath_action_fusion_groundSpace_and_uniform_gap`) from literal
  L-matrix equality to `ActionLMatrixGaugeEquiv`.
* `MPOTensor.exists_actionLMatrixGaugeEquiv_of_hasDerivAt`: multi-block fixed-bond differentiable
  necessity yielding `ActionLMatrixGaugeEquiv` along an open preconnected differentiable path.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `REsubmission.tex`, lines 593--605 and
  Section 5, lines 1580--1777.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open scoped Matrix BigOperators ComplexOrder
open MPTensor ManyBody ManyBody.Interaction

namespace MPOTensor

variable {r s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Action-multiplicity gauge equivalence between two action L-matrix families: there exist
invertible matrices `G a x y ∈ GL (Fin (M a x y)) ℂ` aligning the second family to the first via
the GLM23 gauge transformation (arXiv:2203.12563v3, lines 593--605). -/
def ActionLMatrixGaugeEquiv
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) : Prop :=
  ∃ G : ∀ a x y, GL (Fin (M a x y)) ℂ,
    ∀ a b c x y z (i : Fin (M a z y)) (j : Fin (M b x z))
      (k : Fin (M c x y)) (μ : Fin (N a b c)),
      actionLMatrix WF₀ VA₀ WA₀ a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ =
        ∑ i' : Fin (M a z y), ∑ j' : Fin (M b x z), ∑ k' : Fin (M c x y),
          ((G a z y : Matrix _ _ ℂ) i i') * ((G b x z : Matrix _ _ ℂ) j j') *
            (((G c x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k *
            actionLMatrix WF₁ VA₁ WA₁ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩

/-- Unitary action-multiplicity gauge equivalence between two action L-matrix families, using
unitary gauge matrices `G a x y ∈ Matrix.unitaryGroup (Fin (M a x y)) ℂ`. -/
def UnitaryActionLMatrixGaugeEquiv
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) : Prop :=
  ∃ G : ∀ a x y, Matrix.unitaryGroup (Fin (M a x y)) ℂ,
    ∀ a b c x y z (i : Fin (M a z y)) (j : Fin (M b x z))
      (k : Fin (M c x y)) (μ : Fin (N a b c)),
      actionLMatrix WF₀ VA₀ WA₀ a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ =
        ∑ i' : Fin (M a z y), ∑ j' : Fin (M b x z), ∑ k' : Fin (M c x y),
          ((G a z y : Matrix _ _ ℂ) i i') * ((G b x z : Matrix _ _ ℂ) j j') *
            star ((G c x y : Matrix _ _ ℂ) k k') *
            actionLMatrix WF₁ VA₁ WA₁ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩

/-- Embed a unitary matrix into `GL (Fin n) ℂ` with inverse `Uᴴ`. -/
def unitaryToGL {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : GL (Fin n) ℂ :=
  Units.mk U.val U.valᴴ (Matrix.mem_unitaryGroup_iff.mp U.property)
    (Matrix.mem_unitaryGroup_iff'.mp U.property)

/-- Underlying matrix of `unitaryToGL U`. -/
theorem unitaryToGL_val {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ((unitaryToGL U : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = U.val := rfl

/-- Underlying matrix of `(unitaryToGL U)⁻¹`. -/
theorem unitaryToGL_inv_val {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (((unitaryToGL U)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = U.valᴴ := rfl

private theorem gl_inv_mul_apply {n : ℕ} (U : GL (Fin n) ℂ) (p q : Fin n) :
    (∑ t : Fin n, (((U⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p t * (U : Matrix _ _ ℂ) t q)) =
      if p = q then 1 else 0 := by
  have h1 : (U⁻¹.val * U.val : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simp
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 p) q

/-- Unitary action L-matrix gauge equivalence implies general invertible gauge equivalence. -/
theorem UnitaryActionLMatrixGaugeEquiv.toActionLMatrixGaugeEquiv
    {WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (h : UnitaryActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨fun a x y ↦ unitaryToGL (U a x y), ?_⟩
  intro a b c x y z i j k μ
  rw [hU a b c x y z i j k μ]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [unitaryToGL_val, unitaryToGL_val, unitaryToGL_inv_val, Matrix.conjTranspose_apply]

/-- Reflexivity of `ActionLMatrixGaugeEquiv`. -/
theorem ActionLMatrixGaugeEquiv.refl
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ) :
    ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₀ VA₀ WA₀ := by
  refine ⟨fun _ _ _ ↦ 1, fun a b c x y z i j k μ ↦ ?_⟩
  simp [Matrix.one_apply]

/-- Reflexivity of `UnitaryActionLMatrixGaugeEquiv`. -/
theorem UnitaryActionLMatrixGaugeEquiv.refl
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ) :
    UnitaryActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₀ VA₀ WA₀ := by
  refine ⟨fun _ _ _ ↦ 1, fun a b c x y z i j k μ ↦ ?_⟩
  simp [Matrix.one_apply]

private theorem sum_six_reorder {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → α → β → γ → ℂ) :
    (∑ i'', ∑ j'', ∑ k'', ∑ k', ∑ j', ∑ i', f i'' j'' k'' i' j' k') =
      ∑ i', ∑ j', ∑ k', ∑ i'', ∑ j'', ∑ k'', f i'' j'' k'' i' j' k' := by
  calc (∑ i'', ∑ j'', ∑ k'', ∑ k', ∑ j', ∑ i', f i'' j'' k'' i' j' k')
      = ∑ p : α × β × γ, ∑ q : γ × β × α, f p.1 p.2.1 p.2.2 q.2.2 q.2.1 q.1 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : γ × β × α, ∑ p : α × β × γ, f p.1 p.2.1 p.2.2 q.2.2 q.2.1 q.1 := Finset.sum_comm
    _ = ∑ q : α × β × γ, ∑ p : α × β × γ, f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
        let e : (γ × β × α) ≃ (α × β × γ) :=
          { toFun := fun ⟨k', j', i'⟩ ↦ (i', j', k')
            invFun := fun ⟨i', j', k'⟩ ↦ (k', j', i')
            left_inv := fun ⟨_, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- Symmetry of `ActionLMatrixGaugeEquiv`. -/
theorem ActionLMatrixGaugeEquiv.symm
    {WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (h : ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ActionLMatrixGaugeEquiv WF₁ VA₁ WA₁ WF₀ VA₀ WA₀ := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun a x y ↦ (G a x y)⁻¹, fun a b c x y z i j k μ ↦ ?_⟩
  let Ga : Matrix (Fin (M a z y)) (Fin (M a z y)) ℂ := G a z y
  let GaI : Matrix (Fin (M a z y)) (Fin (M a z y)) ℂ := ((G a z y)⁻¹ : GL _ ℂ)
  let Gb : Matrix (Fin (M b x z)) (Fin (M b x z)) ℂ := G b x z
  let GbI : Matrix (Fin (M b x z)) (Fin (M b x z)) ℂ := ((G b x z)⁻¹ : GL _ ℂ)
  let Gc : Matrix (Fin (M c x y)) (Fin (M c x y)) ℂ := G c x y
  let GcI : Matrix (Fin (M c x y)) (Fin (M c x y)) ℂ := ((G c x y)⁻¹ : GL _ ℂ)
  let L1 : Fin (M a z y) → Fin (M b x z) → Fin (M c x y) → ℂ :=
    fun i'' j'' k'' ↦ actionLMatrix WF₁ VA₁ WA₁ a b x y ⟨z, i'', j''⟩ ⟨c, k'', μ⟩
  have hG' : ∀ i' j' k', actionLMatrix WF₀ VA₀ WA₀ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ =
      ∑ i'', ∑ j'', ∑ k'', Ga i' i'' * Gb j' j'' * GcI k'' k' * L1 i'' j'' k'' :=
    fun i' j' k' ↦ hG a b c x y z i' j' k' μ
  simp_rw [inv_inv, hG']
  change L1 i j k = ∑ i', ∑ j', ∑ k', GaI i i' * GbI j j' * Gc k' k *
    ∑ i'', ∑ j'', ∑ k'', Ga i' i'' * Gb j' j'' * GcI k'' k' * L1 i'' j'' k''
  calc L1 i j k
      = ∑ i'', ∑ j'', ∑ k'',
          (if i = i'' then (1 : ℂ) else 0) * (if j = j'' then 1 else 0) *
            (if k'' = k then 1 else 0) * L1 i'' j'' k'' := by
        simp [eq_comm]
    _ = ∑ i'', ∑ j'', ∑ k'',
          (∑ i', GaI i i' * Ga i' i'') * (∑ j', GbI j j' * Gb j' j'') *
            (∑ k', GcI k'' k' * Gc k' k) * L1 i'' j'' k'' := by
        refine Finset.sum_congr rfl fun i'' _ ↦ Finset.sum_congr rfl fun j'' _ ↦
          Finset.sum_congr rfl fun k'' _ ↦ by
            rw [gl_inv_mul_apply (G a z y), gl_inv_mul_apply (G b x z),
              gl_inv_mul_apply (G c x y)]
    _ = ∑ i', ∑ j', ∑ k', GaI i i' * GbI j j' * Gc k' k *
          ∑ i'', ∑ j'', ∑ k'', Ga i' i'' * Gb j' j'' * GcI k'' k' * L1 i'' j'' k'' := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum_six_reorder (fun i'' j'' k'' i' j' k' ↦
          (GaI i i' * Ga i' i'') * (GbI j j' * Gb j' j'') * (GcI k'' k' * Gc k' k) *
            L1 i'' j'' k'')]
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
          Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun i'' _ ↦
          Finset.sum_congr rfl fun j'' _ ↦ Finset.sum_congr rfl fun k'' _ ↦ by ring

/-- Transitivity of `ActionLMatrixGaugeEquiv`. -/
theorem ActionLMatrixGaugeEquiv.trans
    {χ₂ : Fin r → ℕ} {D₂ : Fin s → ℕ}
    {WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    {WF₂ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₂ a * χ₂ b)) (Fin (χ₂ c)) ℂ}
    {VA₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₂ y)) (Fin (χ₂ a * D₂ x)) ℂ}
    {WA₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₂ a * D₂ x)) (Fin (D₂ y)) ℂ}
    (h₀₁ : ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁)
    (h₁₂ : ActionLMatrixGaugeEquiv WF₁ VA₁ WA₁ WF₂ VA₂ WA₂) :
    ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₂ VA₂ WA₂ := by
  obtain ⟨G, hG⟩ := h₀₁
  obtain ⟨H, hH⟩ := h₁₂
  refine ⟨fun a x y ↦ G a x y * H a x y, fun a b c x y z i j k μ ↦ ?_⟩
  let Ga : Matrix (Fin (M a z y)) (Fin (M a z y)) ℂ := G a z y
  let Gb : Matrix (Fin (M b x z)) (Fin (M b x z)) ℂ := G b x z
  let GcI : Matrix (Fin (M c x y)) (Fin (M c x y)) ℂ := ((G c x y)⁻¹ : GL _ ℂ)
  let Ha : Matrix (Fin (M a z y)) (Fin (M a z y)) ℂ := H a z y
  let Hb : Matrix (Fin (M b x z)) (Fin (M b x z)) ℂ := H b x z
  let HcI : Matrix (Fin (M c x y)) (Fin (M c x y)) ℂ := ((H c x y)⁻¹ : GL _ ℂ)
  let L2 : Fin (M a z y) → Fin (M b x z) → Fin (M c x y) → ℂ :=
    fun i'' j'' k'' ↦ actionLMatrix WF₂ VA₂ WA₂ a b x y ⟨z, i'', j''⟩ ⟨c, k'', μ⟩
  have hH' : ∀ i' j' k', actionLMatrix WF₁ VA₁ WA₁ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ =
      ∑ i'', ∑ j'', ∑ k'', Ha i' i'' * Hb j' j'' * HcI k'' k' * L2 i'' j'' k'' :=
    fun i' j' k' ↦ hH a b c x y z i' j' k' μ
  rw [hG]
  simp_rw [hH', mul_inv_rev, Units.val_mul, Matrix.mul_apply]
  change (∑ i', ∑ j', ∑ k', Ga i i' * Gb j j' * GcI k' k *
      ∑ i'', ∑ j'', ∑ k'', Ha i' i'' * Hb j' j'' * HcI k'' k' * L2 i'' j'' k'') =
    ∑ i'', ∑ j'', ∑ k'',
      (∑ i', Ga i i' * Ha i' i'') * (∑ j', Gb j j' * Hb j' j'') *
        (∑ k', HcI k'' k' * GcI k' k) * L2 i'' j'' k''
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [← sum_six_reorder (fun i'' j'' k'' i' j' k' ↦
    Ga i i' * Gb j j' * GcI k' k * (Ha i' i'' * Hb j' j'' * HcI k'' k' * L2 i'' j'' k''))]
  refine Finset.sum_congr rfl fun i'' _ ↦ Finset.sum_congr rfl fun j'' _ ↦
    Finset.sum_congr rfl fun k'' _ ↦ Finset.sum_congr rfl fun k' _ ↦
    Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring

/-! ### Self-contained action-multiplicity regauging of `actionLMatrix` -/

private theorem idKron_sum_smul' {ι : Type*} [Fintype ι] {m n : ℕ} (D : ℕ) (c : ι → ℂ)
    (V : ι → Matrix (Fin m) (Fin n) ℂ) :
    idKron D (∑ i, c i • V i) = ∑ i, c i • idKron D (V i) := by
  ext p q
  simp [idKron, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

/-- Self-contained action-multiplicity gauge law for `actionLMatrix` (with fixed fusion tensors
`WF`), requiring no `MPS/MPDO` import. Source: GLM23, arXiv:2203.12563v3, lines 593--605. -/
theorem actionLMatrix_actionRegauge
    {χ : Fin r → ℕ} {D : Fin s → ℕ}
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (a b c : Fin r) (x y z : Fin s)
    (i : Fin (M a z y)) (j : Fin (M b x z)) (k : Fin (M c x y)) (μ : Fin (N a b c)) :
    actionLMatrix WF
      (fun a x y p ↦ ∑ p', (G a x y : Matrix _ _ ℂ) p p' • VA a x y p')
      (fun a x y p ↦ ∑ p', (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p' p • WA a x y p')
      a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ =
      ∑ i' : Fin (M a z y), ∑ j' : Fin (M b x z), ∑ k' : Fin (M c x y),
        ((G a z y : Matrix _ _ ℂ) i i') * ((G b x z : Matrix _ _ ℂ) j j') *
          (((G c x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k *
          actionLMatrix WF VA WA a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ := by
  have hseq : sequentialActionAnalysis
      (fun a x y p ↦ ∑ p', (G a x y : Matrix _ _ ℂ) p p' • VA a x y p') a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ =
      ∑ i' : Fin (M a z y), ∑ j' : Fin (M b x z),
        ((G a z y : Matrix _ _ ℂ) i i' * (G b x z : Matrix _ _ ℂ) j j') •
        sequentialActionAnalysis VA a b x ⟨⟨z, j'⟩, ⟨y, i'⟩⟩ := by
    simp only [sequentialActionAnalysis, idKron_sum_smul', Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    congr 1; exact mul_comm _ _
  have hfus : fusionThenActionSynthesis WF
      (fun a x y p ↦ ∑ p', (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p' p • WA a x y p')
      a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩ =
      ∑ k', (((G c x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k •
        fusionThenActionSynthesis WF WA a b x ⟨⟨c, μ⟩, ⟨y, k'⟩⟩ := by
    simp only [fusionThenActionSynthesis, Matrix.mul_sum, Matrix.mul_smul]
  change (D y : ℂ)⁻¹ * Matrix.trace
    (sequentialActionAnalysis
        (fun a x y p ↦ ∑ p', (G a x y : Matrix _ _ ℂ) p p' • VA a x y p') a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
      fusionThenActionSynthesis WF
        (fun a x y p ↦ ∑ p', (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p' p • WA a x y p')
        a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩) = _
  rw [hseq, hfus]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  change (D y : ℂ)⁻¹ * _ =
    ((G a z y : Matrix _ _ ℂ) i i') * ((G b x z : Matrix _ _ ℂ) j j') *
      (((G c x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k *
      ((D y : ℂ)⁻¹ * Matrix.trace
        (sequentialActionAnalysis VA a b x ⟨⟨z, j'⟩, ⟨y, i'⟩⟩ *
          fusionThenActionSynthesis WF WA a b x ⟨⟨c, μ⟩, ⟨y, k'⟩⟩))
  ring

/-- **Multi-block fixed-bond differentiable necessity for `ActionLMatrixGaugeEquiv`.**
Along any connected open parameter set `U ⊆ ℝ` of fixed-bond, individually injective,
pairwise gauge-phase-inequivalent block families `A γ : ∀ x : Fin s, MPSTensor d (D x)`
with exact action decompositions `(VA γ, WA γ)` whose analysis maps are differentiable with
span-valued derivatives `dV^i = ∑_{i'} X(γ)[i, i'] V^{i'}(γ)`, the action L-matrices at any
two parameters `γ₀, γ ∈ U` satisfy `ActionLMatrixGaugeEquiv` (with no `MPS/MPDO` import).
Source: GLM23, `arXiv:2203.12563v3`, Section 5.2, lines 1387--1551. -/
theorem exists_actionLMatrixGaugeEquiv_of_hasDerivAt
    {d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {O : ∀ a, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {A : ℝ → ∀ x : Fin s, MPSTensor d (D x)}
    {VA : ℝ → ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ℝ → ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ γ ∈ U, ∀ a x,
      MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A γ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A γ q.1)
        (fun q ↦ VA γ a x q.1 q.2) (fun q ↦ WA γ a x q.1 q.2))
    (hInj : ∀ γ ∈ U, ∀ x, Kraus.IsInjective (A γ x))
    (hne : ∀ γ ∈ U, MPSTensor.BlocksNotGaugePhaseEquiv (A γ))
    (hD : ∀ x, 0 < D x)
    (X : ℝ → ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ)
    (hdV : ∀ γ ∈ U, ∀ a x y i u v, HasDerivAt (fun γ' ↦ VA γ' a x y i u v)
      ((∑ i', X γ a x y i i' • VA γ a x y i') u v) γ)
    {γ₀ γ : ℝ} (hγ₀ : γ₀ ∈ U) (hγ : γ ∈ U) :
    ActionLMatrixGaugeEquiv WF (VA γ) (WA γ) WF (VA γ₀) (WA γ₀) := by
  have hDy : ∀ y, (D y : ℂ) ≠ 0 := fun y ↦ by exact_mod_cast (hD y).ne'
  choose G hG using fun a x y ↦ Matrix.exists_eq_sum_smul_of_hasDerivAt hUo hUc
    (V := fun t ↦ VA t a x y) (X := fun t ↦ X t a x y) (fun t ht ↦ hdV t ht a x y)
    (fun t ht ↦ ⟨WA t a x y, (D y : ℂ)⁻¹, fun i k ↦ by
      by_cases hik : i = k
      · subst hik; rw [(hA t ht a x).retract ⟨y, i⟩, Matrix.trace_one, Fintype.card_fin]
        simp [hDy y]
      · simp [(hA t ht a x).orthogonal ⟨y, i⟩ ⟨y, k⟩ (fun h ↦ hik (by simpa using h)), hik]⟩)
    hγ₀ hγ
  refine ⟨G, fun a b c x y z i j k μ ↦ ?_⟩
  let WA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ :=
    fun a x y k ↦ ∑ k', (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k • WA γ₀ a x y k'
  have hprod (c₁ : Fin r) (k₁ k₂ : Fin (M c₁ x y)) :
      VA γ c₁ x y k₁ * WA' c₁ x y k₂ = if k₁ = k₂ then 1 else 0 := by
    have hGG : ∑ p : Fin (M c₁ x y),
        (G c₁ x y : Matrix _ _ ℂ) k₁ p * (((G c₁ x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k₂ =
        if k₁ = k₂ then 1 else 0 := by
      have h1 : (((G c₁ x y * (G c₁ x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) k₁ k₂ =
          if k₁ = k₂ then 1 else 0 := by
        simp [Matrix.one_apply]
      rwa [Units.val_mul, Matrix.mul_apply] at h1
    have hmul (p q : Fin (M c₁ x y)) : VA γ₀ c₁ x y p * WA γ₀ c₁ x y q =
        if p = q then 1 else 0 := by
      split_ifs with hpq
      · subst hpq; exact (hA γ₀ hγ₀ c₁ x).retract ⟨y, p⟩
      · exact (hA γ₀ hγ₀ c₁ x).orthogonal ⟨y, p⟩ ⟨y, q⟩ fun h ↦ hpq (by simpa using h)
    simp only [hG c₁ x y k₁, WA', Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      hmul, smul_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_smul]
    have hsum : ∑ p : Fin (M c₁ x y),
        (((G c₁ x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k₂ * (G c₁ x y : Matrix _ _ ℂ) k₁ p =
        if k₁ = k₂ then 1 else 0 := by
      rw [← hGG]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum]; split_ifs <;> simp
  obtain ⟨L, hLpos, hSpan⟩ :=
    MPSTensor.exists_positive_wordTupleSpanTop_of_isInjective (hInj γ hγ) hD (hne γ hγ)
  have hAnal := actionLMatrix_analysis VF WF (VA γ) (WA γ)
    hF (hA γ hγ) (fun w ↦ (hInj γ hγ w).isNormal) hD a b x hLpos hSpan
  let coeff : FusionActionMultiplicity N M a b x y → ℂ :=
    fun q ↦ actionLMatrix WF (VA γ) (WA γ) a b x y ⟨z, i, j⟩ q
  have hSeqEq :
      sequentialActionAnalysis (VA γ) a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ =
        ∑ q : FusionActionMultiplicity N M a b x y,
          coeff q •
            fusionThenActionAnalysis VF (VA γ) a b x ⟨⟨q.1, q.2.2⟩, ⟨y, q.2.1⟩⟩ := by
    ext u w
    have hu := congrFun (congrFun hAnal ⟨y, ⟨z, i, j⟩, u⟩) w
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single y] at hu
    · simp only [Matrix.blockDiagonal'_apply_eq, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at hu
      simpa [coeff, Matrix.sum_apply, MPSTensor.decompositionAnalysis,
        fusionActionCoordinateEquiv, sequentialActionCoordinateEquiv,
        fusionActionPathEquiv, sequentialActionPathEquiv] using hu.symm
    · intro y' hy'
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hy'), zero_mul]
  have hFusPair (q : FusionActionMultiplicity N M a b x y) :
      fusionThenActionAnalysis VF (VA γ) a b x ⟨⟨q.1, q.2.2⟩, ⟨y, q.2.1⟩⟩ *
        fusionThenActionSynthesis WF WA' a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩ =
      if q = ⟨c, k, μ⟩ then 1 else 0 := by
    simp only [fusionThenActionAnalysis, fusionThenActionSynthesis]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kronId _ _), kronId_mul]
    by_cases hcμ : (⟨q.1, q.2.2⟩ : (c : Fin r) × Fin (N a b c)) = ⟨c, μ⟩
    · obtain ⟨c₁, k₁, μ₁⟩ := q
      simp only [Sigma.mk.inj_iff] at hcμ
      obtain ⟨rfl, hμ⟩ := hcμ
      obtain rfl := eq_of_heq hμ
      have hret := (hF a b).retract ⟨c₁, μ₁⟩
      simp only at hret
      rw [hret, kronId_one, Matrix.one_mul, hprod]
      split_ifs with h₁ h₂ h₂
      · rfl
      · dsimp only at h₁; subst h₁; exact absurd rfl h₂
      · exact absurd (by simpa using h₂) h₁
      · rfl
    · have horth := (hF a b).orthogonal ⟨q.1, q.2.2⟩ ⟨c, μ⟩ hcμ
      simp only at horth
      rw [horth, ite_eq_right fun h ↦ hcμ (by
        obtain ⟨c₁, k₁, μ₁⟩ := q
        simp only [Sigma.mk.inj_iff] at h ⊢
        obtain ⟨rfl, h⟩ := h
        simpa using (Prod.ext_iff.1 (eq_of_heq h)).2)]
      simp [kronId]
  have hL_eq : actionLMatrix WF (VA γ) (WA γ) a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ =
      actionLMatrix WF (VA γ) WA' a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ := by
    symm
    change (D y : ℂ)⁻¹ * Matrix.trace
      (sequentialActionAnalysis (VA γ) a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
        fusionThenActionSynthesis WF WA' a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩) = coeff ⟨c, k, μ⟩
    let F : FusionActionMultiplicity N M a b x y →
        Matrix (Fin (D y)) (Fin (χ a * χ b * D x)) ℂ :=
      fun q ↦ fusionThenActionAnalysis VF (VA γ) a b x ⟨⟨q.1, q.2.2⟩, ⟨y, q.2.1⟩⟩
    let B : Matrix (Fin (χ a * χ b * D x)) (Fin (D y)) ℂ :=
      fusionThenActionSynthesis WF WA' a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩
    have hmul_sum : (∑ q, coeff q • F q) * B = ∑ q, coeff q • (F q * B) := by
      rw [Matrix.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ Matrix.smul_mul (coeff q) (F q) B
    rw [hSeqEq]
    change (D y : ℂ)⁻¹ * Matrix.trace ((∑ q, coeff q • F q) * B) = coeff ⟨c, k, μ⟩
    rw [hmul_sum, Matrix.trace_sum, Finset.mul_sum, Finset.sum_eq_single ⟨c, k, μ⟩]
    · have hp : F ⟨c, k, μ⟩ * B = 1 := by simpa [F, B] using hFusPair ⟨c, k, μ⟩
      rw [hp]
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp [hDy y]
    · intro q _ hq
      have hp : F q * B = 0 := by simpa [F, B, hq] using hFusPair q
      rw [hp, smul_zero, Matrix.trace_zero, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hL_eq]
  have hVAeq : VA γ = fun a x y p ↦ ∑ p', (G a x y : Matrix _ _ ℂ) p p' • VA γ₀ a x y p' := by
    funext a' x' y' p'; exact hG a' x' y' p'
  rw [hVAeq]
  exact actionLMatrix_actionRegauge WF (VA γ₀) (WA γ₀) G a b c x y z i j k μ

end MPOTensor

namespace MPSTensor.MPOSymmetry

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Block-indexed invertible change of basis on action analysis maps. -/
def blockMultGaugeAnalysis (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ) :
    ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ :=
  fun a x y i ↦ ∑ i', (G a x y : Matrix _ _ ℂ) i i' • VA a x y i'

/-- Block-indexed dual change of basis on action synthesis maps. -/
def blockMultGaugeSynthesis (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ) :
    ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ :=
  fun a x y k ↦ ∑ k', (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k • WA a x y k'

/-- Block-indexed action-multiplicity regauging preserves exact biorthogonal action
decompositions. -/
theorem IsBiorthogonalDecomposition.blockMultGauge
    {O : ∀ a, MPOTensor d (χ a)} {A : ∀ x, MPSTensor d (D x)}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (a : Fin r) (x : Fin s) :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ blockMultGaugeAnalysis G VA a x q.1 q.2)
      (fun q ↦ blockMultGaugeSynthesis G WA a x q.1 q.2) where
  retract q := by
    rcases q with ⟨y, i⟩
    simp only [blockMultGaugeAnalysis, blockMultGaugeSynthesis, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc ∑ i', ∑ k', ((((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' i *
            (G a x y : Matrix _ _ ℂ) i i') • (VA a x y i' * WA a x y k')
        = ∑ i', ((G a x y : Matrix _ _ ℂ) i i' *
            (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) i' i) •
            (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ) := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.sum_eq_single i']
          · rw [(hA a x).retract ⟨y, i'⟩, mul_comm]
          · intro k' _ hk'
            rw [(hA a x).orthogonal ⟨y, i'⟩ ⟨y, k'⟩ (fun h ↦ hk' (by simpa using h.symm)),
              smul_zero]
          · intro h; exact absurd (Finset.mem_univ i') h
      _ = (∑ i', (G a x y : Matrix _ _ ℂ) i i' *
            (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) i' i) • 1 := by
          rw [← Finset.sum_smul]
      _ = 1 := by
          have h1 : (((G a x y * (G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) i i = 1 := by simp
          rw [Units.val_mul, Matrix.mul_apply] at h1
          rw [h1, one_smul]
  orthogonal q₁ q₂ hq := by
    rcases q₁ with ⟨y₁, i₁⟩
    rcases q₂ with ⟨y₂, i₂⟩
    simp only [blockMultGaugeAnalysis, blockMultGaugeSynthesis, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    by_cases hy : y₁ = y₂
    · subst hy
      have hi : i₁ ≠ i₂ := fun h ↦ hq (by rw [h])
      rw [Finset.sum_comm]
      calc ∑ i', ∑ k', ((((G a x y₁)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' i₂ *
              (G a x y₁ : Matrix _ _ ℂ) i₁ i') • (VA a x y₁ i' * WA a x y₁ k')
          = ∑ i', ((G a x y₁ : Matrix _ _ ℂ) i₁ i' *
              (((G a x y₁)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) i' i₂) •
              (1 : Matrix (Fin (D y₁)) (Fin (D y₁)) ℂ) := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [Finset.sum_eq_single i']
            · rw [(hA a x).retract ⟨y₁, i'⟩, mul_comm]
            · intro k' _ hk'
              rw [(hA a x).orthogonal ⟨y₁, i'⟩ ⟨y₁, k'⟩ (fun h ↦ hk' (by simpa using h.symm)),
                smul_zero]
            · intro h; exact absurd (Finset.mem_univ i') h
        _ = (∑ i', (G a x y₁ : Matrix _ _ ℂ) i₁ i' *
              (((G a x y₁)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) i' i₂) • 1 := by
            rw [← Finset.sum_smul]
        _ = 0 := by
            have h1 : (((G a x y₁ * (G a x y₁)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) i₁ i₂ = 0 := by
              simp [hi]
            rw [Units.val_mul, Matrix.mul_apply] at h1
            rw [h1, zero_smul]
    · refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
      rw [(hA a x).orthogonal ⟨y₁, i'⟩ ⟨y₂, k'⟩ (fun h ↦ hy (congrArg Sigma.fst h)), smul_zero]
  letter p := by
    rw [(hA a x).letter p, Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [blockMultGaugeAnalysis, blockMultGaugeSynthesis, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    let B : Fin (M a x y) → Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (χ a * D x)) ℂ :=
      fun k' i' ↦ WA a x y k' * A y p * VA a x y i'
    change ∑ k' : Fin (M a x y), B k' k' =
      ∑ μ : Fin (M a x y), ∑ i' : Fin (M a x y), ∑ k' : Fin (M a x y),
        ((G a x y : Matrix _ _ ℂ) μ i' *
          (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' μ) • B k' i'
    calc ∑ k' : Fin (M a x y), B k' k'
        = ∑ k' : Fin (M a x y), ∑ i' : Fin (M a x y),
            (if k' = i' then (1 : ℂ) else 0) • B k' i' := by
          simp
      _ = ∑ k' : Fin (M a x y), ∑ i' : Fin (M a x y),
            (∑ μ : Fin (M a x y), (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' μ *
              (G a x y : Matrix _ _ ℂ) μ i') • B k' i' := by
          refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [MPOTensor.gl_inv_mul_apply (G a x y) k' i']
      _ = ∑ μ : Fin (M a x y), ∑ i' : Fin (M a x y), ∑ k' : Fin (M a x y),
            ((G a x y : Matrix _ _ ℂ) μ i' *
              (((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' μ) • B k' i' := by
          simp_rw [Finset.sum_smul]
          have hswap : ∀ (F : Fin (M a x y) → Fin (M a x y) → Fin (M a x y) →
              Matrix (Fin (χ a * D x)) (Fin (χ a * D x)) ℂ),
              (∑ k', ∑ i', ∑ μ, F k' i' μ) = ∑ μ, ∑ i', ∑ k', F k' i' μ := fun F ↦ by
            calc (∑ k', ∑ i', ∑ μ, F k' i' μ)
                = ∑ k', ∑ μ, ∑ i', F k' i' μ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ μ, ∑ k', ∑ i', F k' i' μ := Finset.sum_comm
              _ = ∑ μ, ∑ i', ∑ k', F k' i' μ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [hswap (fun k' i' μ ↦ ((((G a x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' μ *
            (G a x y : Matrix _ _ ℂ) μ i') • B k' i')]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i' _ ↦
            Finset.sum_congr rfl fun k' _ ↦ by congr 1; exact mul_comm _ _

/-- **Gauge-class alignment:** given `ActionLMatrixGaugeEquiv`, regauging the second endpoint's
action maps yields literal `actionLMatrix` equality while preserving every action decomposition. -/
theorem exists_regauged_actionLMatrix_eq_of_gaugeEquiv
    {d₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    {O₁ : ∀ a, MPOTensor d₁ (χ₁ a)} {A₁ : ∀ x, MPSTensor d₁ (D₁ x)}
    {WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hEq : MPOTensor.ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ∃ (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
      (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
        (fun q ↦ VA₁' a x q.1 q.2) (fun q ↦ WA₁' a x q.1 q.2)) ∧
      (∀ a b x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
        MPOTensor.actionLMatrix WF₁ VA₁' WA₁' a b x y) := by
  obtain ⟨G, hG⟩ := hEq
  refine ⟨blockMultGaugeAnalysis G VA₁, blockMultGaugeSynthesis G WA₁,
    fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge hA₁ G a x, fun a b x y ↦ ?_⟩
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  exact (hG a b c x y z i j k μ).trans
    (MPOTensor.actionLMatrix_actionRegauge WF₁ VA₁ WA₁ G a b c x y z i j k μ).symm

/-- **Unitary gauge-class alignment:** unitary action-multiplicity regauging aligns the action
L-matrices literally while preserving both `IsBiorthogonalDecomposition` and isometric action
intertwiners `VA = ρ • WAᴴ`. -/
theorem exists_unitary_regauged_actionLMatrix_eq_of_unitaryGaugeEquiv
    {d₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    {O₁ : ∀ a, MPOTensor d₁ (χ₁ a)} {A₁ : ∀ x, MPSTensor d₁ (D₁ x)}
    {WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    {ρ₁ : Fin r → ℂ}
    (hIso₁ : ∀ a x y μ r' β l,
      VA₁ a x y μ r' (finProdFinEquiv (β, l)) =
        ρ₁ a * star (WA₁ a x y μ (finProdFinEquiv (β, l)) r'))
    (hEq : MPOTensor.UnitaryActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ∃ (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
      (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
        (fun q ↦ VA₁' a x q.1 q.2) (fun q ↦ WA₁' a x q.1 q.2)) ∧
      (∀ a x y μ r' β l,
        VA₁' a x y μ r' (finProdFinEquiv (β, l)) =
          ρ₁ a * star (WA₁' a x y μ (finProdFinEquiv (β, l)) r')) ∧
      (∀ a b x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
        MPOTensor.actionLMatrix WF₁ VA₁' WA₁' a b x y) := by
  obtain ⟨U, hU⟩ := hEq
  let G : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y ↦ MPOTensor.unitaryToGL (U a x y)
  refine ⟨blockMultGaugeAnalysis G VA₁, blockMultGaugeSynthesis G WA₁,
    fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge hA₁ G a x, ?_, fun a b x y ↦ ?_⟩
  · intro a x y μ r' β l
    simp only [blockMultGaugeAnalysis, blockMultGaugeSynthesis, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hIso₁ a x y ν r' β l, MPOTensor.unitaryToGL_val, MPOTensor.unitaryToGL_inv_val,
      Matrix.conjTranspose_apply, star_star]
    ring
  · ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    refine (hU a b c x y z i j k μ).trans ?_
    refine Eq.trans ?_
      (MPOTensor.actionLMatrix_actionRegauge WF₁ VA₁ WA₁ G a b c x y z i j k μ).symm
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
      Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [MPOTensor.unitaryToGL_val, MPOTensor.unitaryToGL_val, MPOTensor.unitaryToGL_inv_val,
      Matrix.conjTranspose_apply]

/-- **Multi-block arbitrary-alphabet mixed path from gauge-equivalent action L-matrices:**
upgrades `jointPolar_mixedPath_action_fusion_groundSpace_and_uniform_gap` from literal L-matrix
equality to `ActionLMatrixGaugeEquiv`.
Source: Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5, lines 1584--1777. -/
theorem jointPolar_mixedPath_of_actionLMatrixGaugeEquiv
    {d₀ d₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hEq : MPOTensor.ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ∃ (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
      (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ),
      let B₀ := jointPolarPosTensor A₀
      let B₁ := jointPolarPosTensor A₁
      let P₀ := fun a ↦ jointPolarSupportMPO A₀ (O₀ a)
      let P₁ := fun a ↦ jointPolarSupportMPO A₁ (O₁ a)
      let J := fun a ↦ jointMixedMPO (P₀ a) (P₁ a) (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a)
      (∀ a x (γ : ℝ),
        IsBiorthogonalDecomposition
          (MPOTensor.actTensor (J a) (jointMixedEndpointInterpolation B₀ B₁ γ x))
          (fun q : (y : Fin s) × Fin (M a x y) ↦ jointMixedEndpointInterpolation B₀ B₁ γ q.1)
          (fun q ↦ blockMixedMPOAnalysis (VA₀ a x q.1 q.2) (VA₁' a x q.1 q.2))
          (fun q ↦ blockMixedMPOSynthesis (WA₀ a x q.1 q.2) (WA₁' a x q.1 q.2))) ∧
      MPOTensor.IsMPOFusionAlgebra J N ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ (γ : unitInterval) (K : ℕ) (hK : 2 ≤ K), haveI : NeZero K := ⟨by omega⟩;
        (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
            (translationInvariant K (jointMixedEndpointParentInteraction B₀ B₁ γ)).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ) ∧
        (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
            (parentRingInteraction
              (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ γ))
              2 K).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ)) := by
  obtain ⟨VA₁', WA₁', hA₁', hL⟩ := exists_regauged_actionLMatrix_eq_of_gaugeEquiv hA₁ hEq
  have hMain := jointPolar_mixedPath_action_fusion_groundSpace_and_uniform_gap
    O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁' hF₀ hA₀ hF₁ hA₁' hSpan₀ hSpan₁ hD₀ hD₁ hL
  exact ⟨VA₁', WA₁', hMain.1, hMain.2.1, hMain.2.2.2.2⟩

/-- Entries of a product with \(\iota^\dagger \otimes 1\) for a coordinate inclusion \(\iota\). -/
lemma mul_kronId_coordIncl_adj {χ₀ χ D n : ℕ} (e : Fin χ₀ ↪ Fin χ)
    (M : Matrix (Fin n) (Fin (χ₀ * D)) ℂ) (k : Fin n) (β : Fin χ) (j : Fin D) :
    (M * MPOTensor.kronId (Matrix.coordinateInclusion e)ᴴ D) k (finProdFinEquiv (β, j)) =
      ∑ β', if β = e β' then M k (finProdFinEquiv (β', j)) else 0 := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [MPOTensor.kronId, Matrix.coordinateInclusion, Matrix.one_apply]

/-- Entries of a product of three matrices as nested sums. -/
lemma mul3_apply {l m n p : Type*} [Fintype m] [Fintype n] (A : Matrix l m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n p ℂ) (x : l) (y : p) :
    (A * B * C) x y = ∑ j, (∑ k, A x k * B k j) * C j y := by simp only [Matrix.mul_apply]

end MPSTensor.MPOSymmetry
