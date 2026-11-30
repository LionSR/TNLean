/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointPolarSupport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointRightPeriodicGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.BlockMixedMPOFusion

/-!
# Common MPO action and fusion on the arbitrary-alphabet joint mixed block path

`JointPolarSupport` shows that isometric restriction to the span of several simultaneously spanning
blocks `A : ∀ x : Fin s, MPSTensor d (D x)` does not force the blocks into disjoint physical
sectors unless their physical supports are pairwise orthogonal. This module eliminates the
sector-separation scope restriction for the block-injective mixed path by constructing the common
MPO `jointMixedMPO` directly on the four-summand physical space
`JointMixedPhysical d₀ d₁ D₀ D₁ = Fin d₀ ⊕ (Σ x, D₀ x × D₁ x) ⊕ (Σ x, D₁ x × D₀ x) ⊕ Fin d₁`
without any physical orthogonality or sector-separation hypothesis:

* **Exact block action (`isBiorthogonalDecomposition_jointMixedMPO_action`):** `jointMixedMPO`
  acts on every interpolating block `jointMixedEndpointInterpolation A₀ A₁ γ x` for every real
  parameter `γ : ℝ` with the exact direct-sum analysis/synthesis maps `blockMixedMPOAnalysis` and
  `blockMixedMPOSynthesis`, requiring neither injectivity nor sector separation.
* **Exact fusion (`isBiorthogonalDecomposition_jointMixedMPO_fusion`,
  `isMPOFusionAlgebra_jointMixedMPO`):** under simultaneous one-site spanning
  `WordTupleSpanTop A₀ 1` and `WordTupleSpanTop A₁ 1`, positive endpoint block dimensions, and
  equal raw action L matrices, the common MPOs satisfy the original fusion algebra rules with the
  original multiplicities — reusing `blockCrossEndpoint_fusion_entry` directly on arbitrary shared
  alphabets `Fin d₀, Fin d₁`.
* **Polar-compressed variant:** combining `JointPolarSupport` with `jointMixedMPO` and
  `JointMixedEndpointRightPeriodicGap` realizes the full arbitrary-alphabet block-injective mixed
  path (support compression, action, fusion, endpoint kernels, and uniform periodic endpoint gaps)
  with no sector-separation restriction.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, `REsubmission.tex`, lines 1584–1586 and
1695–1777; see `docs/paper-gaps/glm23_block_injective_mixed_path.tex`.
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor.MPOSymmetry

section JointMixedMPODef

variable {d₀ d₁ s χ₀ χ₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {M : Fin s → Fin s → ℕ}

/-- The common MPO on `JointMixedPhysical d₀ d₁ D₀ D₁` in direct-sum bond coordinates: the `00`
and `11` phase blocks keep the shared-alphabet endpoint MPOs `T₀` and `T₁`, while the `01` and
`10` cross blocks contract the endpoint action synthesis and analysis maps over the shared
multiplicity index. Source: GLM23, lines 1708–1724, without sector separation. -/
noncomputable def jointMixedMPOLetter
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (p q : JointMixedPhysical d₀ d₁ D₀ D₁) :
    Matrix (Fin χ₀ ⊕ Fin χ₁) (Fin χ₀ ⊕ Fin χ₁) ℂ :=
  fun α β => match p, q, α, β with
  | .inl i, .inl j, .inl α, .inl β => T₀ (i, j) α β
  | .inr (.inl ⟨y, r, s⟩), .inr (.inl ⟨x, k, l⟩), .inl α, .inr β =>
      ∑ μ : Fin (M x y),
        W₀ x y μ (finProdFinEquiv (α, k)) r * V₁ x y μ s (finProdFinEquiv (β, l))
  | .inr (.inr (.inl ⟨y, r, s⟩)), .inr (.inr (.inl ⟨x, k, l⟩)), .inr α, .inl β =>
      ∑ μ : Fin (M x y),
        W₁ x y μ (finProdFinEquiv (α, k)) r * V₀ x y μ s (finProdFinEquiv (β, l))
  | .inr (.inr (.inr i)), .inr (.inr (.inr j)), .inr α, .inr β => T₁ (i, j) α β
  | _, _, _, _ => 0

/-- The common MPO on `Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)` in standard finite coordinates.
Source: GLM23, lines 1708–1724. -/
noncomputable def jointMixedMPO
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ) :
    MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (χ₀ + χ₁) :=
  fun (p, q) =>
    (jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁
      ((Fintype.equivFin _).symm p) ((Fintype.equivFin _).symm q)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm

@[simp]
theorem jointMixedMPO_equivFin
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (p q : JointMixedPhysical d₀ d₁ D₀ D₁) :
    jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁ (Fintype.equivFin _ p, Fintype.equivFin _ q) =
      (jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ p q).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp [jointMixedMPO]

private theorem jointMixedMPOLetter_action_00
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (x : Fin s)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ (A₀ x))
      (fun q : (y : Fin s) × Fin (M x y) => A₀ q.1)
      (fun q => V₀ x q.1 q.2) (fun q => W₀ x q.1 q.2))
    (p₀ : Fin d₀) (α β : Fin χ₀ ⊕ Fin χ₁) (i j : Fin (D₀ x) ⊕ Fin (D₁ x)) :
    (∑ q : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inl p₀) q α β *
        jointMixedEndpointLetter A₀ A₁ q x i j) =
      ∑ q : (y : Fin s) × Fin (M x y),
        (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
          jointMixedEndpointLetter A₀ A₁ (.inl p₀) q.1 *
          blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) := by
  classical
  have hact₀ (α₀ β₀ : Fin χ₀) (i₀ j₀ : Fin (D₀ x)) :
      (∑ q₀ : Fin d₀, T₀ (p₀, q₀) α₀ β₀ * A₀ x q₀ i₀ j₀) =
        ∑ q : (y : Fin s) × Fin (M x y),
          (W₀ x q.1 q.2 * A₀ q.1 p₀ * V₀ x q.1 q.2)
            (finProdFinEquiv (α₀, i₀)) (finProdFinEquiv (β₀, j₀)) := by
    have h := congrFun (congrFun (h₀.letter p₀) (finProdFinEquiv (α₀, i₀)))
      (finProdFinEquiv (β₀, j₀))
    simpa [MPOTensor.actTensor_apply_finProdFinEquiv, Matrix.sum_apply] using h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases α with α | α <;> rcases β with β | β <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [jointMixedMPOLetter, jointMixedEndpointLetter, blockMixedSynthesis, blockMixedAnalysis,
      Fintype.sum_sum_type, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sigma]
  · simpa [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_sigma] using hact₀ α β i j

private theorem jointMixedMPOLetter_action_01
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (x y : Fin s) (r : Fin (D₀ y)) (s' : Fin (D₁ y))
    (α β : Fin χ₀ ⊕ Fin χ₁) (i j : Fin (D₀ x) ⊕ Fin (D₁ x)) :
    (∑ q : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inl ⟨y, r, s'⟩)) q α β *
        jointMixedEndpointLetter A₀ A₁ q x i j) =
      ∑ q : (z : Fin s) × Fin (M x z),
        (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
          jointMixedEndpointLetter A₀ A₁ (.inr (.inl ⟨y, r, s'⟩)) q.1 *
          blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [jointMixedMPOLetter, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hRHS_zero_of_ne (h : ∀ μ : Fin (M x y),
      (blockMixedSynthesis (W₀ x y μ) (W₁ x y μ) *
        (Matrix.single (Sum.inl r : Fin (D₀ y) ⊕ Fin (D₁ y))
          (Sum.inr s' : Fin (D₀ y) ⊕ Fin (D₁ y)) (1 : ℂ)) *
        blockMixedAnalysis (V₀ x y μ) (V₁ x y μ)) (α, i) (β, j) = 0) :
      ∑ q : (z : Fin s) × Fin (M x z),
        (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
          jointMixedEndpointLetter A₀ A₁ (.inr (.inl ⟨y, r, s'⟩)) q.1 *
          blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) = 0 := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single y]
    · refine Finset.sum_eq_zero fun μ _ => ?_
      simpa [jointMixedEndpointLetter] using h μ
    · intro z _ hzy
      refine Finset.sum_eq_zero fun μ _ => ?_
      simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hzy]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rcases α with α | α <;> rcases β with β | β
  · simp only [zero_mul, Finset.sum_const_zero]
    rw [hRHS_zero_of_ne]; intro μ
    simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases i with i | i <;> rcases j with j | j
    · rw [hRHS_zero_of_ne]
      · refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkx : k.1 = x
        · subst hkx; simp [jointMixedEndpointLetter]
        · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne (Ne.symm hkx)]
      · intro μ
        simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply, Fintype.sum_sum_type]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp only [jointMixedEndpointLetter, Pi.single_eq_same, Matrix.single_apply,
              and_self, ↓reduceIte, mul_one]
            rw [Fintype.sum_sigma, Finset.sum_eq_single y]
            · refine Finset.sum_congr rfl fun μ _ => ?_
              simp only [Pi.single_eq_same, Matrix.mul_apply, Fintype.sum_sum_type,
                blockMixedSynthesis, blockMixedAnalysis, Matrix.single_apply,
                Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inl.injEq, Sum.inr.injEq,
                and_false, false_and, ↓reduceIte, mul_zero,
                Finset.sum_const_zero, add_zero, zero_add]
              rw [Finset.sum_eq_single s']
              · rw [Finset.sum_eq_single r]
                · simp
                · intro a _ har; simp [har.symm]
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
              · intro b _ hbs
                refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
                simp [hbs.symm]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · intro z _ hzy
              refine Finset.sum_eq_zero fun μ _ => ?_
              simp [Pi.single_eq_of_ne hzy]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · intro b _ hbj
            simp [jointMixedEndpointLetter, hbj]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro a _ hai
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [jointMixedEndpointLetter, hai]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · intro z _ hzx
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [jointMixedEndpointLetter, Pi.single_eq_of_ne (Ne.symm hzx)]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [hRHS_zero_of_ne]
      · refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkx : k.1 = x
        · subst hkx; simp [jointMixedEndpointLetter]
        · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne (Ne.symm hkx)]
      · intro μ
        simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply]
    · rw [hRHS_zero_of_ne]
      · refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkx : k.1 = x
        · subst hkx; simp [jointMixedEndpointLetter]
        · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne (Ne.symm hkx)]
      · intro μ
        simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply]
  · simp only [zero_mul, Finset.sum_const_zero]
    rw [hRHS_zero_of_ne]; intro μ
    simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply]
  · simp only [zero_mul, Finset.sum_const_zero]
    rw [hRHS_zero_of_ne]; intro μ
    simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply]

private theorem jointMixedMPOLetter_action_10
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (x y : Fin s) (r : Fin (D₁ y)) (s' : Fin (D₀ y))
    (α β : Fin χ₀ ⊕ Fin χ₁) (i j : Fin (D₀ x) ⊕ Fin (D₁ x)) :
    (∑ q : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inl ⟨y, r, s'⟩))) q α β *
        jointMixedEndpointLetter A₀ A₁ q x i j) =
      ∑ q : (z : Fin s) × Fin (M x z),
        (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
          jointMixedEndpointLetter A₀ A₁ (.inr (.inr (.inl ⟨y, r, s'⟩))) q.1 *
          blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [jointMixedMPOLetter, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hRHS_zero_of_ne (h : ∀ μ : Fin (M x y),
      (blockMixedSynthesis (W₀ x y μ) (W₁ x y μ) *
        (Matrix.single (Sum.inr r : Fin (D₀ y) ⊕ Fin (D₁ y))
          (Sum.inl s' : Fin (D₀ y) ⊕ Fin (D₁ y)) (1 : ℂ)) *
        blockMixedAnalysis (V₀ x y μ) (V₁ x y μ)) (α, i) (β, j) = 0) :
      ∑ q : (z : Fin s) × Fin (M x z),
        (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
          jointMixedEndpointLetter A₀ A₁ (.inr (.inr (.inl ⟨y, r, s'⟩))) q.1 *
          blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) = 0 := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single y]
    · refine Finset.sum_eq_zero fun μ _ => ?_
      simpa [jointMixedEndpointLetter] using h μ
    · intro z _ hzy
      refine Finset.sum_eq_zero fun μ _ => ?_
      simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hzy]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rcases α with α | α <;> rcases β with β | β
  · simp only [zero_mul, Finset.sum_const_zero]
    rw [hRHS_zero_of_ne]; intro μ
    simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply]
  · simp only [zero_mul, Finset.sum_const_zero]
    rw [hRHS_zero_of_ne]; intro μ
    simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply]
  · rcases i with i | i <;> rcases j with j | j
    · rw [hRHS_zero_of_ne]
      · refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkx : k.1 = x
        · subst hkx; simp [jointMixedEndpointLetter]
        · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne (Ne.symm hkx)]
      · intro μ
        simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply]
    · rw [hRHS_zero_of_ne]
      · refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkx : k.1 = x
        · subst hkx; simp [jointMixedEndpointLetter]
        · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne (Ne.symm hkx)]
      · intro μ
        simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp only [jointMixedEndpointLetter, Pi.single_eq_same, Matrix.single_apply,
              and_self, ↓reduceIte, mul_one]
            rw [Fintype.sum_sigma, Finset.sum_eq_single y]
            · refine Finset.sum_congr rfl fun μ _ => ?_
              simp only [Pi.single_eq_same, Matrix.mul_apply, Fintype.sum_sum_type,
                blockMixedSynthesis, blockMixedAnalysis, Matrix.single_apply,
                Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inl.injEq, Sum.inr.injEq,
                and_false, false_and, ↓reduceIte, mul_zero,
                Finset.sum_const_zero, add_zero, zero_add]
              rw [Finset.sum_eq_single s']
              · rw [Finset.sum_eq_single r]
                · simp
                · intro a _ har; simp [har.symm]
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
              · intro b _ hbs
                refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
                simp [hbs.symm]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · intro z _ hzy
              refine Finset.sum_eq_zero fun μ _ => ?_
              simp [Pi.single_eq_of_ne hzy]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · intro b _ hbj
            simp [jointMixedEndpointLetter, hbj]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro a _ hai
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [jointMixedEndpointLetter, hai]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · intro z _ hzx
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [jointMixedEndpointLetter, Pi.single_eq_of_ne (Ne.symm hzx)]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [hRHS_zero_of_ne]
      · refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkx : k.1 = x
        · subst hkx; simp [jointMixedEndpointLetter]
        · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne (Ne.symm hkx)]
      · intro μ
        simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp only [zero_mul, Finset.sum_const_zero]
    rw [hRHS_zero_of_ne]; intro μ
    simp [blockMixedSynthesis, blockMixedAnalysis, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply]

private theorem jointMixedMPOLetter_action_11
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (x : Fin s)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ (A₁ x))
      (fun q : (y : Fin s) × Fin (M x y) => A₁ q.1)
      (fun q => V₁ x q.1 q.2) (fun q => W₁ x q.1 q.2))
    (p₁ : Fin d₁) (α β : Fin χ₀ ⊕ Fin χ₁) (i j : Fin (D₀ x) ⊕ Fin (D₁ x)) :
    (∑ q : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inr p₁))) q α β *
        jointMixedEndpointLetter A₀ A₁ q x i j) =
      ∑ q : (y : Fin s) × Fin (M x y),
        (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
          jointMixedEndpointLetter A₀ A₁ (.inr (.inr (.inr p₁))) q.1 *
          blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) := by
  classical
  have hact₁ (α₁ β₁ : Fin χ₁) (i₁ j₁ : Fin (D₁ x)) :
      (∑ q₁ : Fin d₁, T₁ (p₁, q₁) α₁ β₁ * A₁ x q₁ i₁ j₁) =
        ∑ q : (y : Fin s) × Fin (M x y),
          (W₁ x q.1 q.2 * A₁ q.1 p₁ * V₁ x q.1 q.2)
            (finProdFinEquiv (α₁, i₁)) (finProdFinEquiv (β₁, j₁)) := by
    have h := congrFun (congrFun (h₁.letter p₁) (finProdFinEquiv (α₁, i₁)))
      (finProdFinEquiv (β₁, j₁))
    simpa [MPOTensor.actTensor_apply_finProdFinEquiv, Matrix.sum_apply] using h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases α with α | α <;> rcases β with β | β <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [jointMixedMPOLetter, jointMixedEndpointLetter, blockMixedSynthesis, blockMixedAnalysis,
      Fintype.sum_sum_type, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sigma]
  · simpa [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_sigma] using hact₁ α β i j

/-- Entrywise unweighted block action of `jointMixedMPOLetter` on `jointMixedEndpointLetter`,
holding with no injectivity or sector-separation hypothesis. Source: GLM23, lines 1729–1771. -/
theorem jointMixedMPOLetter_action
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (x : Fin s)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ (A₀ x))
      (fun q : (y : Fin s) × Fin (M x y) => A₀ q.1)
      (fun q => V₀ x q.1 q.2) (fun q => W₀ x q.1 q.2))
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ (A₁ x))
      (fun q : (y : Fin s) × Fin (M x y) => A₁ q.1)
      (fun q => V₁ x q.1 q.2) (fun q => W₁ x q.1 q.2))
    (p : JointMixedPhysical d₀ d₁ D₀ D₁)
    (α β : Fin χ₀ ⊕ Fin χ₁) (i j : Fin (D₀ x) ⊕ Fin (D₁ x)) :
    (∑ q : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ p q α β *
        jointMixedEndpointLetter A₀ A₁ q x i j) =
      ∑ q : (y : Fin s) × Fin (M x y),
        (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
          jointMixedEndpointLetter A₀ A₁ p q.1 *
          blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) := by
  rcases p with p₀ | ⟨y, r, s'⟩ | ⟨y, r, s'⟩ | p₁
  · exact jointMixedMPOLetter_action_00 T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁ x h₀ p₀ α β i j
  · exact jointMixedMPOLetter_action_01 T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁ x y r s' α β i j
  · exact jointMixedMPOLetter_action_10 T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁ x y r s' α β i j
  · exact jointMixedMPOLetter_action_11 T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁ x h₁ p₁ α β i j

/-- **Exact block action of `jointMixedMPO` at every real parameter `γ : ℝ`.**
No injectivity, fusion, equal L-symbols, or physical sector separation is needed.
Source: GLM23, `REsubmission.tex`, lines 1729–1771. -/
theorem isBiorthogonalDecomposition_jointMixedMPO_action
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (x : Fin s)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ (A₀ x))
      (fun q : (y : Fin s) × Fin (M x y) => A₀ q.1)
      (fun q => V₀ x q.1 q.2) (fun q => W₀ x q.1 q.2))
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ (A₁ x))
      (fun q : (y : Fin s) × Fin (M x y) => A₁ q.1)
      (fun q => V₁ x q.1 q.2) (fun q => W₁ x q.1 q.2))
    (γ : ℝ) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁)
        (jointMixedEndpointInterpolation A₀ A₁ γ x))
      (fun q : (y : Fin s) × Fin (M x y) => jointMixedEndpointInterpolation A₀ A₁ γ q.1)
      (fun q => blockMixedMPOAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2))
      (fun q => blockMixedMPOSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2)) where
  retract q := by
    rw [blockMixedMPOAnalysis_mul_synthesis, h₀.retract q, h₁.retract q, Matrix.fromBlocks_one,
      Matrix.submatrix_one_equiv]
  orthogonal q t hqt := by
    rw [blockMixedMPOAnalysis_mul_synthesis, h₀.orthogonal q t hqt, h₁.orthogonal q t hqt,
      Matrix.fromBlocks_zero]
    rfl
  letter p := by
    -- Unweighted action first, then multiply on the right by the lifted bond weight `1 ⊗ W_x(γ)`.
    have hunw : MPOTensor.actTensor (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁)
        (jointMixedEndpointBase A₀ A₁ x) p =
        ∑ q : (y : Fin s) × Fin (M x y),
          blockMixedMPOSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
            jointMixedEndpointBase A₀ A₁ q.1 p *
            blockMixedMPOAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2) := by
      obtain ⟨p₀, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
      ext a b
      obtain ⟨⟨α, i⟩, rfl⟩ := (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x)).surjective a
      obtain ⟨⟨β, j⟩, rfl⟩ := (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x)).surjective b
      simp only [MPOTensor.actTensor, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply]
      have hLHS : ∑ q : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁),
          jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁ (Fintype.equivFin _ p₀, q)
            (finProdFinEquiv.symm (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x) (α, i))).1
            (finProdFinEquiv.symm (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x) (β, j))).1 *
          jointMixedEndpointBase A₀ A₁ x q
            (finProdFinEquiv.symm (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x) (α, i))).2
            (finProdFinEquiv.symm (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x) (β, j))).2 =
          ∑ q : JointMixedPhysical d₀ d₁ D₀ D₁,
            jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ p₀ q α β *
              jointMixedEndpointLetter A₀ A₁ q x i j := by
        rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [jointMixedMPO, jointMixedEndpointBase, mixedEndpointActedEquiv,
          Matrix.reindex_apply, Matrix.submatrix_apply]
      have hRHS : (∑ q : (y : Fin s) × Fin (M x y),
          (blockMixedMPOSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
            jointMixedEndpointBase A₀ A₁ q.1 (Fintype.equivFin _ p₀) *
            blockMixedMPOAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2))
            (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x) (α, i))
            (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x) (β, j))) =
          ∑ q : (y : Fin s) × Fin (M x y),
            (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
              jointMixedEndpointLetter A₀ A₁ p₀ q.1 *
              blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hmul : blockMixedMPOSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
            jointMixedEndpointBase A₀ A₁ q.1 (Fintype.equivFin _ p₀) *
            blockMixedMPOAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2) =
            (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) *
              jointMixedEndpointLetter A₀ A₁ p₀ q.1 *
              blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)).submatrix
              (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x)).symm
              (mixedEndpointActedEquiv χ₀ χ₁ (D₀ x) (D₁ x)).symm := by
          simp only [blockMixedMPOSynthesis, blockMixedMPOAnalysis, jointMixedEndpointBase,
            Equiv.symm_apply_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
        rw [hmul]
        simp
      rw [hLHS, hRHS]
      exact jointMixedMPOLetter_action T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁ x h₀ h₁ p₀ α β i j
    have hact_mul : MPOTensor.actTensor (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁)
        (jointMixedEndpointInterpolation A₀ A₁ γ x) p =
        MPOTensor.actTensor (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁)
          (jointMixedEndpointBase A₀ A₁ x) p *
        MPOTensor.productBoundary (1 : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ)
          (bondInterpolationMatrix (D₀ x) (D₁ x) γ) := by
      simp only [jointMixedEndpointInterpolation, MPOTensor.actTensor, MPOTensor.productBoundary]
      rw [Matrix.submatrix_mul_equiv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hact_mul, hunw, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.mul_assoc, blockMixedMPOAnalysis_mul_weight, jointMixedEndpointInterpolation]

end JointMixedMPODef

section JointMixedMPOFusion

variable {d₀ d₁ r s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
  (A₀ : ∀ x, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x, MPSTensor d₁ (D₁ x))
  (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
  (hF₀ : ∀ a b,
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
  (hA₀ : ∀ a x,
    IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
  (hF₁ : ∀ a b,
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
  (hA₁ : ∀ a x,
    IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
  (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
  (hD₀ : ∀ y, 0 < D₀ y) (hD₁ : ∀ y, 0 < D₁ y)

private theorem isInjective_of_wordTupleSpanTop_one {d : ℕ} {D : Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hSpan : WordTupleSpanTop A 1) (x : Fin s) :
    Kraus.IsInjective (A x) := by
  classical
  have htop := (wordTupleSpanTop_one_iff A).mp hSpan
  apply top_unique
  intro M _
  have hM : Pi.single x M ∈ Submodule.span ℂ (Set.range fun i => fun y => A y i) := by
    rw [htop]; exact Submodule.mem_top
  have hmap := Submodule.apply_mem_span_image_of_mem_span (LinearMap.proj x) hM
  rw [LinearMap.proj_apply, Pi.single_eq_same, ← Set.range_comp] at hmap
  exact hmap

private theorem jointMixedMPO_fusion_00 (a b : Fin r)
    (hF₀ : ∀ a b,
      IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
        (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (p₀ q₀ : Fin d₀)
    (α : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (β : Fin (χ₀ b) ⊕ Fin (χ₁ b))
    (γ : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (δ : Fin (χ₀ b) ⊕ Fin (χ₁ b)) :
    (∑ k : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) (.inl p₀) k α γ *
        jointMixedMPOLetter (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b) k (.inl q₀) β δ) =
      ∑ c : Fin r, ∑ μ : Fin (N a b c),
        (mixedEndpointFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ) *
          jointMixedMPOLetter (O₀ c) (O₁ c) (VA₀ c) (VA₁ c) (WA₀ c) (WA₁ c) (.inl p₀) (.inl q₀) *
          mixedEndpointFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ)) (α, β) (γ, δ) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [jointMixedMPOLetter, mul_zero, Finset.sum_const_zero, add_zero]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ
  · have h := congrFun (congrFun ((hF₀ a b).letter (p₀, q₀))
      (finProdFinEquiv (α, β))) (finProdFinEquiv (γ, δ))
    simp only [MPOTensor.mulTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_sigma, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
    simpa only [jointMixedMPOLetter, Fintype.sum_sum_type, Matrix.mul_apply,
      mixedEndpointFusionSynthesis, mixedEndpointFusionAnalysis, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add] using h
  all_goals
    simp only [jointMixedMPOLetter, Fintype.sum_sum_type, Matrix.mul_apply,
      mixedEndpointFusionSynthesis, mixedEndpointFusionAnalysis, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]

private theorem jointMixedMPO_fusion_11 (a b : Fin r)
    (hF₁ : ∀ a b,
      IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
        (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (p₀ q₀ : Fin d₁)
    (α : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (β : Fin (χ₀ b) ⊕ Fin (χ₁ b))
    (γ : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (δ : Fin (χ₀ b) ⊕ Fin (χ₁ b)) :
    (∑ k : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
        (.inr (.inr (.inr p₀))) k α γ *
      jointMixedMPOLetter (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)
        k (.inr (.inr (.inr q₀))) β δ) =
      ∑ c : Fin r, ∑ μ : Fin (N a b c),
        (mixedEndpointFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ) *
          jointMixedMPOLetter (O₀ c) (O₁ c) (VA₀ c) (VA₁ c) (WA₀ c) (WA₁ c)
            (.inr (.inr (.inr p₀))) (.inr (.inr (.inr q₀))) *
          mixedEndpointFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ)) (α, β) (γ, δ) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [jointMixedMPOLetter, zero_mul, Finset.sum_const_zero, zero_add]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ
  all_goals
    try
      simp only [jointMixedMPOLetter, Fintype.sum_sum_type, Matrix.mul_apply,
        mixedEndpointFusionSynthesis, mixedEndpointFusionAnalysis, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
  · have h := congrFun (congrFun ((hF₁ a b).letter (p₀, q₀))
      (finProdFinEquiv (α, β))) (finProdFinEquiv (γ, δ))
    simp only [MPOTensor.mulTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_sigma, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
    exact h

include hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ in
private theorem jointMixedMPO_fusion_01 (a b : Fin r) (x y : Fin s)
    (hL : MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (p₁ : Fin (D₀ y)) (p₂ : Fin (D₁ y)) (q₁ : Fin (D₀ x)) (q₂ : Fin (D₁ x))
    (α : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (β : Fin (χ₀ b) ⊕ Fin (χ₁ b))
    (γ : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (δ : Fin (χ₀ b) ⊕ Fin (χ₁ b)) :
    (∑ k : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
        (.inr (.inl ⟨y, p₁, p₂⟩)) k α γ *
      jointMixedMPOLetter (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)
        k (.inr (.inl ⟨x, q₁, q₂⟩)) β δ) =
      ∑ c : Fin r, ∑ μ : Fin (N a b c),
        (mixedEndpointFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ) *
          jointMixedMPOLetter (O₀ c) (O₁ c) (VA₀ c) (VA₁ c) (WA₀ c) (WA₁ c)
            (.inr (.inl ⟨y, p₁, p₂⟩)) (.inr (.inl ⟨x, q₁, q₂⟩)) *
          mixedEndpointFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ)) (α, β) (γ, δ) := by
  classical
  have hInj₀ : ∀ z, Kraus.IsInjective (A₀ z) := isInjective_of_wordTupleSpanTop_one hSpan₀
  have hInj₁ : ∀ z, Kraus.IsInjective (A₁ z) := isInjective_of_wordTupleSpanTop_one hSpan₁
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [jointMixedMPOLetter, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ
  all_goals
    try
      simp only [jointMixedMPOLetter, Fintype.sum_sum_type, Matrix.mul_apply,
        mixedEndpointFusionSynthesis, mixedEndpointFusionAnalysis, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
  · have hcross := blockCrossEndpoint_fusion_entry VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
      hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ hD₀ hD₁ one_pos one_pos hSpan₀ hSpan₁ a b x y hL
      p₁ q₁ p₂ q₂ α β γ δ
    simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_sigma,
      Fintype.sum_prod_type] at hcross ⊢
    exact hcross.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_comm)

include hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ in
private theorem jointMixedMPO_fusion_10 (a b : Fin r) (x y : Fin s)
    (hL : MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (p₁ : Fin (D₁ y)) (p₂ : Fin (D₀ y)) (q₁ : Fin (D₁ x)) (q₂ : Fin (D₀ x))
    (α : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (β : Fin (χ₀ b) ⊕ Fin (χ₁ b))
    (γ : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (δ : Fin (χ₀ b) ⊕ Fin (χ₁ b)) :
    (∑ k : JointMixedPhysical d₀ d₁ D₀ D₁,
      jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
        (.inr (.inr (.inl ⟨y, p₁, p₂⟩))) k α γ *
      jointMixedMPOLetter (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)
        k (.inr (.inr (.inl ⟨x, q₁, q₂⟩))) β δ) =
      ∑ c : Fin r, ∑ μ : Fin (N a b c),
        (mixedEndpointFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ) *
          jointMixedMPOLetter (O₀ c) (O₁ c) (VA₀ c) (VA₁ c) (WA₀ c) (WA₁ c)
            (.inr (.inr (.inl ⟨y, p₁, p₂⟩))) (.inr (.inr (.inl ⟨x, q₁, q₂⟩))) *
          mixedEndpointFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ)) (α, β) (γ, δ) := by
  classical
  have hInj₀ : ∀ z, Kraus.IsInjective (A₀ z) := isInjective_of_wordTupleSpanTop_one hSpan₀
  have hInj₁ : ∀ z, Kraus.IsInjective (A₁ z) := isInjective_of_wordTupleSpanTop_one hSpan₁
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [jointMixedMPOLetter, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ
  all_goals
    try
      simp only [jointMixedMPOLetter, Fintype.sum_sum_type, Matrix.mul_apply,
        mixedEndpointFusionSynthesis, mixedEndpointFusionAnalysis, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
  · have hcross := blockCrossEndpoint_fusion_entry VF₁ WF₁ VA₁ WA₁ VF₀ WF₀ VA₀ WA₀
      hF₁ hA₁ hF₀ hA₀ hInj₁ hInj₀ hD₁ hD₀ one_pos one_pos hSpan₁ hSpan₀ a b x y hL.symm
      p₁ q₁ p₂ q₂ α β γ δ
    simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_sigma,
      Fintype.sum_prod_type] at hcross ⊢
    exact hcross.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_comm)

include hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ in
/-- **Exact fusion of `jointMixedMPO` without sector separation.**
Under simultaneous one-site spanning of both arbitrary-alphabet endpoint families, positive block
dimensions, and equal raw action L matrices, `jointMixedMPO` satisfies the exact fusion
decompositions of the original fusion algebra.
Source: GLM23, `REsubmission.tex`, lines 1724–1726. -/
theorem isBiorthogonalDecomposition_jointMixedMPO_fusion (a b : Fin r)
    (hL : ∀ x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y) :
    IsBiorthogonalDecomposition
      (MPOTensor.mulTensor
        (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
        (jointMixedMPO (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)))
      (fun q : (c : Fin r) × Fin (N a b c) ↦
        jointMixedMPO (O₀ q.1) (O₁ q.1) (VA₀ q.1) (VA₁ q.1) (WA₀ q.1) (WA₁ q.1))
      (fun q ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b q.1 q.2) (VF₁ a b q.1 q.2))
      (fun q ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b q.1 q.2) (WF₁ a b q.1 q.2)) where
  retract q := by
    rw [mixedEndpointMPOFusionAnalysis_mul_synthesis, (hF₀ a b).retract q,
      (hF₁ a b).retract q, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  orthogonal q t hqt := by
    rw [mixedEndpointMPOFusionAnalysis_mul_synthesis,
      (hF₀ a b).orthogonal q t hqt, (hF₁ a b).orthogonal q t hqt,
      Matrix.fromBlocks_zero]
    rfl
  letter pq := by
    classical
    obtain ⟨p, q⟩ := pq
    obtain ⟨p₀, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
    obtain ⟨q₀, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective q
    ext e f
    obtain ⟨⟨α, β⟩, rfl⟩ :=
      (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b)).surjective e
    obtain ⟨⟨γ, δ⟩, rfl⟩ :=
      (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b)).surjective f
    simp only [MPOTensor.mulTensor, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply]
    rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
    simp only [jointMixedMPO_equivFin, mixedEndpointMPOFusion_sandwich, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Fintype.sum_sigma]
    have hLHS_simp : ∀ k : JointMixedPhysical d₀ d₁ D₀ D₁,
        jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) p₀ k
          (finSumFinEquiv.symm
            (finProdFinEquiv.symm (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b) (α, β))).1)
          (finSumFinEquiv.symm
            (finProdFinEquiv.symm (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b) (γ, δ))).1) *
        jointMixedMPOLetter (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b) k q₀
          (finSumFinEquiv.symm
            (finProdFinEquiv.symm (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b) (α, β))).2)
          (finSumFinEquiv.symm
            (finProdFinEquiv.symm (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b) (γ, δ))).2) =
        jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) p₀ k α γ *
          jointMixedMPOLetter (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b) k q₀ β δ := fun k => by
      simp [mixedEndpointActedEquiv]
    simp_rw [hLHS_simp]
    have hzero_case {p₁ q₁ : JointMixedPhysical d₀ d₁ D₀ D₁}
        (hL0 : ∀ k, jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) p₁ k α γ *
          jointMixedMPOLetter (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b) k q₁ β δ = 0)
        (hR0 : ∀ c, jointMixedMPOLetter (O₀ c) (O₁ c) (VA₀ c) (VA₁ c) (WA₀ c) (WA₁ c) p₁ q₁ = 0) :
        (∑ k : JointMixedPhysical d₀ d₁ D₀ D₁,
          jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) p₁ k α γ *
            jointMixedMPOLetter (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b) k q₁ β δ) =
        ∑ c : Fin r, ∑ μ : Fin (N a b c),
          (mixedEndpointFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ) *
            jointMixedMPOLetter (O₀ c) (O₁ c) (VA₀ c) (VA₁ c) (WA₀ c) (WA₁ c) p₁ q₁ *
            mixedEndpointFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ)) (α, β) (γ, δ) := by
      simp only [hL0, hR0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply,
        Finset.sum_const_zero]
    rcases p₀ with p₀ | ⟨y, p₁, p₂⟩ | ⟨y, p₁, p₂⟩ | p₀
    · rcases q₀ with q₀ | ⟨x, q₁, q₂⟩ | ⟨x, q₁, q₂⟩ | q₀
      · exact jointMixedMPO_fusion_00 O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ a b hF₀ p₀ q₀ α β γ δ
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
    · rcases q₀ with q₀ | ⟨x, q₁, q₂⟩ | ⟨x, q₁, q₂⟩ | q₀
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact jointMixedMPO_fusion_01 O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
          hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ a b x y (hL x y) p₁ p₂ q₁ q₂ α β γ δ
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
    · rcases q₀ with q₀ | ⟨x, q₁, q₂⟩ | ⟨x, q₁, q₂⟩ | q₀
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact jointMixedMPO_fusion_10 O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
          hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ a b x y (hL x y) p₁ p₂ q₁ q₂ α β γ δ
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
    · rcases q₀ with q₀ | ⟨x, q₁, q₂⟩ | ⟨x, q₁, q₂⟩ | q₀
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact hzero_case (fun k => by rcases k with k | k | k | k <;> simp [jointMixedMPOLetter])
          (fun c => by ext u v; rcases u <;> rcases v <;> rfl)
      · exact jointMixedMPO_fusion_11 O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ a b hF₁ p₀ q₀ α β γ δ

include hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ in
/-- **MPO fusion algebra on the arbitrary-alphabet joint mixed path.**
With equal chosen raw L matrices, the family `jointMixedMPO` realizes `IsMPOFusionAlgebra` with
the original multiplicities `N`, requiring no physical sector separation.
Source: GLM23, `REsubmission.tex`, lines 1724–1726. -/
theorem isMPOFusionAlgebra_jointMixedMPO
    (hL : ∀ a b x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y) :
    MPOTensor.IsMPOFusionAlgebra
      (fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N :=
  MPOTensor.isMPOFusionAlgebra_of_biorthogonalDecompositions
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ))
    (fun a b ↦ isBiorthogonalDecomposition_jointMixedMPO_fusion O₀ O₁ A₀ A₁
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ a b (hL a b))

include hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ in
/-- **Arbitrary-alphabet block-injective mixed path after joint polar compression.**
Compressing arbitrary-alphabet endpoint families `A₀, A₁` and MPO algebras `O₀, O₁` via
`jointPolarPosTensor` and `jointPolarSupportMPO` (eliminating redundant ambient physical directions
without requiring orthogonal block sectors) yields a common MPO family on
`JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁` with exact action at every
`γ : ℝ`, exact MPO fusion algebra with multiplicities `N`, exact periodic endpoint ground spaces,
and a uniform positive periodic spectral gap at both endpoints `γ = 0, 1`.
Source: GLM23, `REsubmission.tex`, lines 1584–1586 and 1695–1777. -/
theorem jointPolar_mixedPath_action_fusion_and_endpoint_gap
    (hL : ∀ a b x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y) :
    let B₀ := jointPolarPosTensor A₀
    let B₁ := jointPolarPosTensor A₁
    let P₀ := fun a => jointPolarSupportMPO A₀ (O₀ a)
    let P₁ := fun a => jointPolarSupportMPO A₁ (O₁ a)
    let J := fun a => jointMixedMPO (P₀ a) (P₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
    (∀ a x (γ : ℝ),
      IsBiorthogonalDecomposition
        (MPOTensor.actTensor (J a) (jointMixedEndpointInterpolation B₀ B₁ γ x))
        (fun q : (y : Fin s) × Fin (M a x y) => jointMixedEndpointInterpolation B₀ B₁ γ q.1)
        (fun q => blockMixedMPOAnalysis (VA₀ a x q.1 q.2) (VA₁ a x q.1 q.2))
        (fun q => blockMixedMPOSynthesis (WA₀ a x q.1 q.2) (WA₁ a x q.1 q.2))) ∧
    MPOTensor.IsMPOFusionAlgebra J N ∧
    (∀ (γ : ℝ), γ = 0 ∨ γ = 1 → ∀ (K : ℕ) (hK : 2 ≤ K), haveI : NeZero K := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant K
          (jointMixedEndpointParentInteraction B₀ B₁ γ)).hamiltonian) =
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation B₀ B₁ γ) K).range) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ (γ : ℝ), γ = 0 ∨ γ = 1 → ∀ (K : ℕ) (hK : 2 ≤ K),
      haveI : NeZero K := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant K
          (jointMixedEndpointParentInteraction B₀ B₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ) := by
  dsimp only
  have hSpanB₀ := wordTupleSpanTop_jointPolarPosTensor A₀ hSpan₀
  have hSpanB₁ := wordTupleSpanTop_jointPolarPosTensor A₁ hSpan₁
  have hAB₀ : ∀ a x, IsBiorthogonalDecomposition
      (MPOTensor.actTensor (jointPolarSupportMPO A₀ (O₀ a)) (jointPolarPosTensor A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) => jointPolarPosTensor A₀ q.1)
      (fun q => VA₀ a x q.1 q.2) (fun q => WA₀ a x q.1 q.2) := fun a x =>
    isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO hSpan₀ (hA₀ a) x
  have hAB₁ : ∀ a x, IsBiorthogonalDecomposition
      (MPOTensor.actTensor (jointPolarSupportMPO A₁ (O₁ a)) (jointPolarPosTensor A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) => jointPolarPosTensor A₁ q.1)
      (fun q => VA₁ a x q.1 q.2) (fun q => WA₁ a x q.1 q.2) := fun a x =>
    isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO hSpan₁ (hA₁ a) x
  have hFB₀ : ∀ a b, IsBiorthogonalDecomposition
      (MPOTensor.mulTensor (jointPolarSupportMPO A₀ (O₀ a)) (jointPolarSupportMPO A₀ (O₀ b)))
      (fun q : (c : Fin r) × Fin (N a b c) => jointPolarSupportMPO A₀ (O₀ q.1))
      (fun q => VF₀ a b q.1 q.2) (fun q => WF₀ a b q.1 q.2) := fun a b =>
    IsBiorthogonalDecomposition.mulTensor_jointPolarSupportMPO hSpan₀ (hF₀ a b) (hA₀ b)
  have hFB₁ : ∀ a b, IsBiorthogonalDecomposition
      (MPOTensor.mulTensor (jointPolarSupportMPO A₁ (O₁ a)) (jointPolarSupportMPO A₁ (O₁ b)))
      (fun q : (c : Fin r) × Fin (N a b c) => jointPolarSupportMPO A₁ (O₁ q.1))
      (fun q => VF₁ a b q.1 q.2) (fun q => WF₁ a b q.1 q.2) := fun a b =>
    IsBiorthogonalDecomposition.mulTensor_jointPolarSupportMPO hSpan₁ (hF₁ a b) (hA₁ b)
  refine ⟨fun a x γ =>
      isBiorthogonalDecomposition_jointMixedMPO_action _ _ _ _ _ _ _ _ x (hAB₀ a x) (hAB₁ a x) γ,
    isMPOFusionAlgebra_jointMixedMPO _ _ _ _ _ _ _ _ _ _ _ _
      hFB₀ hAB₀ hFB₁ hAB₁ hSpanB₀ hSpanB₁ hD₀ hD₁ hL,
    fun γ hγ K hK =>
      jointMixedEndpoint_periodic_groundSpace_endpoints_eq_actual _ _
        hSpanB₀ hSpanB₁ hD₀ hD₁ γ hγ hK,
    exists_uniform_jointMixedEndpoint_periodic_endpoints_gap _ _ hSpanB₀ hSpanB₁ hD₀ hD₁⟩

end JointMixedMPOFusion

end MPSTensor.MPOSymmetry
