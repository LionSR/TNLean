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

/-- The four physical phase sectors of the mixed alphabet. -/
inductive JointSector | s00 | s01 | s10 | s11 deriving DecidableEq

/-- The phase sector containing a mixed physical index. -/
def jointSector : JointMixedPhysical d₀ d₁ D₀ D₁ → JointSector
  | .inl _ => .s00 | .inr (.inl _) => .s01 | .inr (.inr (.inl _)) => .s10 | _ => .s11

/-! ### The letters sector by sector

Unfolding `jointMixedMPOLetter` on a goal with several letters is slow; these lemmas give each
letter once as a block matrix. -/

section LetterSectors

variable (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
  (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
  (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
  (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
  (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)

theorem jointMixedMPOLetter_left (i j : Fin d₀) :
    jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inl i) (.inl j) =
      Matrix.fromBlocks (T₀ (i, j)) 0 0 0 := by
  ext (α | α) (β | β) <;> rfl

theorem jointMixedMPOLetter_right (i j : Fin d₁) :
    jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inr i))) (.inr (.inr (.inr j))) =
      Matrix.fromBlocks 0 0 0 (T₁ (i, j)) := by
  ext (α | α) (β | β) <;> rfl

theorem jointMixedMPOLetter_cross01 (p q : (x : Fin s) × (Fin (D₀ x) × Fin (D₁ x))) :
    jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inl p)) (.inr (.inl q)) =
      Matrix.fromBlocks 0 (Matrix.of fun α β ↦ ∑ μ : Fin (M q.1 p.1),
        W₀ q.1 p.1 μ (finProdFinEquiv (α, q.2.1)) p.2.1 *
          V₁ q.1 p.1 μ p.2.2 (finProdFinEquiv (β, q.2.2))) 0 0 := by
  ext (α | α) (β | β) <;> rfl

theorem jointMixedMPOLetter_cross10 (p q : (x : Fin s) × (Fin (D₁ x) × Fin (D₀ x))) :
    jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inl p))) (.inr (.inr (.inl q))) =
      Matrix.fromBlocks 0 0 (Matrix.of fun α β ↦ ∑ μ : Fin (M q.1 p.1),
        W₁ q.1 p.1 μ (finProdFinEquiv (α, q.2.1)) p.2.1 *
          V₀ q.1 p.1 μ p.2.2 (finProdFinEquiv (β, q.2.2))) 0 := by
  ext (α | α) (β | β) <;> rfl

/-- A letter vanishes unless its two physical legs lie in the same sector. -/
theorem jointMixedMPOLetter_eq_zero_of_sector_ne {p q : JointMixedPhysical d₀ d₁ D₀ D₁}
    (h : jointSector p ≠ jointSector q) : jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ p q = 0 := by
  ext (α | α) (β | β) <;> rcases p with p | p | p | p <;> rcases q with q | q | q | q <;>
    first | rfl | exact (h rfl).elim

/-- A product of two letters with a common leg vanishes unless the outer legs lie in the same
sector. -/
theorem jointMixedMPOLetter_mul_eq_zero_of_sector_ne {χ₀' χ₁' : ℕ} {M' : Fin s → Fin s → ℕ}
    (T₀' : MPOTensor d₀ χ₀') (T₁' : MPOTensor d₁ χ₁')
    (V₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₀ y)) (Fin (χ₀' * D₀ x)) ℂ)
    (V₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₁ y)) (Fin (χ₁' * D₁ x)) ℂ)
    (W₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₀' * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₁' * D₁ x)) (Fin (D₁ y)) ℂ)
    {p q : JointMixedPhysical d₀ d₁ D₀ D₁} (h : jointSector p ≠ jointSector q)
    (k : JointMixedPhysical d₀ d₁ D₀ D₁) (α γ : Fin χ₀ ⊕ Fin χ₁) (β δ : Fin χ₀' ⊕ Fin χ₁') :
    jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ p k α γ *
      jointMixedMPOLetter T₀' T₁' V₀' V₁' W₀' W₁' k q β δ = 0 := by
  by_cases hk : jointSector p = jointSector k
  · rw [jointMixedMPOLetter_eq_zero_of_sector_ne T₀' T₁' V₀' V₁' W₀' W₁' (hk ▸ h),
      Matrix.zero_apply, mul_zero]
  · rw [jointMixedMPOLetter_eq_zero_of_sector_ne T₀ T₁ V₀ V₁ W₀ W₁ hk, Matrix.zero_apply,
      zero_mul]

/-- Only the left endpoint sector contributes to a sum over a leg paired with a left letter. -/
theorem sum_jointMixedMPOLetter_left_mul (i : Fin d₀) (α β : Fin χ₀ ⊕ Fin χ₁)
    (g : JointMixedPhysical d₀ d₁ D₀ D₁ → ℂ) :
    ∑ k, jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inl i) k α β * g k =
      ∑ k, Matrix.fromBlocks (T₀ (i, k)) 0 0 (0 : Matrix (Fin χ₁) (Fin χ₁) ℂ) α β *
        g (.inl k) := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun (k : _ ⊕ (_ ⊕ Fin d₁)) _ ↦ by
    rw [jointMixedMPOLetter_eq_zero_of_sector_ne _ _ _ _ _ _
        (by rcases k with k | k | k <;> exact nofun),
      Matrix.zero_apply, zero_mul], add_zero]
  simp only [jointMixedMPOLetter_left]

/-- Only the right endpoint sector contributes to a sum over a leg paired with a right letter. -/
theorem sum_jointMixedMPOLetter_right_mul (i : Fin d₁) (α β : Fin χ₀ ⊕ Fin χ₁)
    (g : JointMixedPhysical d₀ d₁ D₀ D₁ → ℂ) :
    ∑ k, jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inr i))) k α β * g k =
      ∑ k, Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ) 0 0 (T₁ (i, k)) α β *
        g (.inr (.inr (.inr k))) := by
  have h0 (k) (hk : jointSector (.inr (.inr (.inr i)) : JointMixedPhysical d₀ d₁ D₀ D₁) ≠
      jointSector k) :
      jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inr i))) k α β * g k = 0 := by
    rw [jointMixedMPOLetter_eq_zero_of_sector_ne _ _ _ _ _ _ hk, Matrix.zero_apply, zero_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inl k) nofun,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inr (.inl k)) nofun,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inr (.inr (.inl k))) nofun, zero_add, zero_add, zero_add]
  simp only [jointMixedMPOLetter_right]

/-- Only the `01` cross sector contributes to a sum over a leg paired with a `01` letter. -/
theorem sum_jointMixedMPOLetter_cross01_mul (p : (x : Fin s) × (Fin (D₀ x) × Fin (D₁ x)))
    (α β : Fin χ₀ ⊕ Fin χ₁) (g : JointMixedPhysical d₀ d₁ D₀ D₁ → ℂ) :
    ∑ k, jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inl p)) k α β * g k =
      ∑ k, jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inl p)) (.inr (.inl k)) α β *
        g (.inr (.inl k)) := by
  have h0 (k) (hk : jointSector (.inr (.inl p) : JointMixedPhysical d₀ d₁ D₀ D₁) ≠ jointSector k) :
      jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inl p)) k α β * g k = 0 := by
    rw [jointMixedMPOLetter_eq_zero_of_sector_ne _ _ _ _ _ _ hk, Matrix.zero_apply, zero_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inl k) nofun,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inr (.inr (.inl k))) nofun,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inr (.inr (.inr k))) nofun, zero_add, add_zero, add_zero]

/-- Only the `10` cross sector contributes to a sum over a leg paired with a `10` letter. -/
theorem sum_jointMixedMPOLetter_cross10_mul (p : (x : Fin s) × (Fin (D₁ x) × Fin (D₀ x)))
    (α β : Fin χ₀ ⊕ Fin χ₁) (g : JointMixedPhysical d₀ d₁ D₀ D₁ → ℂ) :
    ∑ k, jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inl p))) k α β * g k =
      ∑ k, jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inl p)))
        (.inr (.inr (.inl k))) α β * g (.inr (.inr (.inl k))) := by
  have h0 (k) (hk : jointSector (.inr (.inr (.inl p)) : JointMixedPhysical d₀ d₁ D₀ D₁) ≠
      jointSector k) :
      jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ (.inr (.inr (.inl p))) k α β * g k = 0 := by
    rw [jointMixedMPOLetter_eq_zero_of_sector_ne _ _ _ _ _ _ hk, Matrix.zero_apply, zero_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inl k) nofun,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inr (.inl k)) nofun,
    Finset.sum_eq_zero fun k _ ↦ h0 (.inr (.inr (.inr k))) nofun, zero_add, zero_add, add_zero]

end LetterSectors

/-- Entries of a block synthesis--analysis sandwich: only matching virtual sectors contribute. -/
private theorem blockMixedSynthesis_mul_fromBlocks_mul_analysis_apply {E₀ E₁ F₀ F₁ : ℕ}
    (W₀ : Matrix (Fin (χ₀ * F₀)) (Fin E₀) ℂ) (W₁ : Matrix (Fin (χ₁ * F₁)) (Fin E₁) ℂ)
    (A : Matrix (Fin E₀) (Fin E₀) ℂ) (B : Matrix (Fin E₀) (Fin E₁) ℂ)
    (C : Matrix (Fin E₁) (Fin E₀) ℂ) (D : Matrix (Fin E₁) (Fin E₁) ℂ)
    (V₀ : Matrix (Fin E₀) (Fin (χ₀ * F₀)) ℂ) (V₁ : Matrix (Fin E₁) (Fin (χ₁ * F₁)) ℂ)
    (α β : Fin χ₀ ⊕ Fin χ₁) (i j : Fin F₀ ⊕ Fin F₁) :
    (blockMixedSynthesis W₀ W₁ * Matrix.fromBlocks A B C D * blockMixedAnalysis V₀ V₁)
        (α, i) (β, j) =
      match α, i, β, j with
      | .inl α, .inl i, .inl β, .inl j =>
          (W₀ * A * V₀) (finProdFinEquiv (α, i)) (finProdFinEquiv (β, j))
      | .inl α, .inl i, .inr β, .inr j =>
          (W₀ * B * V₁) (finProdFinEquiv (α, i)) (finProdFinEquiv (β, j))
      | .inr α, .inr i, .inl β, .inl j =>
          (W₁ * C * V₀) (finProdFinEquiv (α, i)) (finProdFinEquiv (β, j))
      | .inr α, .inr i, .inr β, .inr j =>
          (W₁ * D * V₁) (finProdFinEquiv (α, i)) (finProdFinEquiv (β, j))
      | _, _, _, _ => 0 := by
  have hW : blockMixedSynthesis W₀ W₁ = mixedEndpointFusionSynthesis W₀ W₁ := by
    ext ⟨α | α, i | i⟩ (r | r) <;> rfl
  have hV : blockMixedAnalysis V₀ V₁ = mixedEndpointFusionAnalysis V₀ V₁ := by
    ext (r | r) ⟨α | α, i | i⟩ <;> rfl
  rw [hW, hV, mixedEndpointFusion_sandwich_apply]
  rcases α with α | α <;> rcases i with i | i <;> rcases β with β | β <;> rcases j with j | j <;>
    rfl

private theorem mul_single_one_mul_apply {l m n o : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W : Matrix l m ℂ) (V : Matrix n o ℂ)
    (r : m) (s : n) (a : l) (b : o) :
    (W * Matrix.single r s (1 : ℂ) * V) a b = W a r * V s b := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro k _ hk
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private theorem single_inl_inr {l m n o : Type*} [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [DecidableEq o] (i : l) (j : o) :
    Matrix.single (.inl i : l ⊕ m) (.inr j : n ⊕ o) (1 : ℂ) =
      Matrix.fromBlocks 0 (Matrix.single i j 1) 0 0 := by
  ext (a | a) (b | b) <;> simp [Matrix.single_apply]

private theorem single_inr_inl {l m n o : Type*} [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [DecidableEq o] (i : m) (j : n) :
    Matrix.single (.inr i : l ⊕ m) (.inl j : n ⊕ o) (1 : ℂ) =
      Matrix.fromBlocks 0 0 (Matrix.single i j 1) 0 := by
  ext (a | a) (b | b) <;> simp [Matrix.single_apply]

section CrossLetters

variable (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))

private theorem sum_mul_jointMixedEndpointLetter_01 (x : Fin s)
    (g : ((x : Fin s) × (Fin (D₀ x) × Fin (D₁ x))) → ℂ) (i j : Fin (D₀ x) ⊕ Fin (D₁ x)) :
    ∑ q, g q * jointMixedEndpointLetter A₀ A₁ (.inr (.inl q)) x i j =
      match i, j with
      | .inl i, .inr j => g ⟨x, i, j⟩
      | _, _ => 0 := by
  classical
  have hne (q : (x : Fin s) × (Fin (D₀ x) × Fin (D₁ x))) (h : x ≠ q.1) :
      jointMixedEndpointLetter A₀ A₁ (.inr (.inl q)) x i j = 0 := by
    change (Pi.single q.1 (Matrix.single (.inl q.2.1) (.inr q.2.2) 1) :
      (x : Fin s) → Matrix (Fin (D₀ x) ⊕ Fin (D₁ x)) (Fin (D₀ x) ⊕ Fin (D₁ x)) ℂ) x i j = 0
    rw [Pi.single_eq_of_ne h, Matrix.zero_apply]
  have heq (p : Fin (D₀ x) × Fin (D₁ x)) :
      jointMixedEndpointLetter A₀ A₁ (.inr (.inl ⟨x, p⟩)) x i j =
        Matrix.single (.inl p.1) (.inr p.2) (1 : ℂ) i j := by
    change (Pi.single x (Matrix.single (.inl p.1) (.inr p.2) 1) :
      (x : Fin s) → Matrix (Fin (D₀ x) ⊕ Fin (D₁ x)) (Fin (D₀ x) ⊕ Fin (D₁ x)) ℂ) x i j = _
    rw [Pi.single_eq_same]
  rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun z _ hz ↦
    Finset.sum_eq_zero fun p _ ↦ by rw [hne ⟨z, p⟩ hz.symm, mul_zero]]
  simp only [heq]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.single_apply, reduceCtorEq, and_false, false_and, ite_false, mul_zero,
      Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq]
  rw [Finset.sum_eq_single_of_mem (i, j) (Finset.mem_univ _) fun p _ hp ↦ by
    rw [ite_eq_right fun h ↦ hp (Prod.ext h.1 h.2), mul_zero]]
  rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]

private theorem sum_mul_jointMixedEndpointLetter_10 (x : Fin s)
    (g : ((x : Fin s) × (Fin (D₁ x) × Fin (D₀ x))) → ℂ) (i j : Fin (D₀ x) ⊕ Fin (D₁ x)) :
    ∑ q, g q * jointMixedEndpointLetter A₀ A₁ (.inr (.inr (.inl q))) x i j =
      match i, j with
      | .inr i, .inl j => g ⟨x, i, j⟩
      | _, _ => 0 := by
  classical
  have hne (q : (x : Fin s) × (Fin (D₁ x) × Fin (D₀ x))) (h : x ≠ q.1) :
      jointMixedEndpointLetter A₀ A₁ (.inr (.inr (.inl q))) x i j = 0 := by
    change (Pi.single q.1 (Matrix.single (.inr q.2.1) (.inl q.2.2) 1) :
      (x : Fin s) → Matrix (Fin (D₀ x) ⊕ Fin (D₁ x)) (Fin (D₀ x) ⊕ Fin (D₁ x)) ℂ) x i j = 0
    rw [Pi.single_eq_of_ne h, Matrix.zero_apply]
  have heq (p : Fin (D₁ x) × Fin (D₀ x)) :
      jointMixedEndpointLetter A₀ A₁ (.inr (.inr (.inl ⟨x, p⟩))) x i j =
        Matrix.single (.inr p.1) (.inl p.2) (1 : ℂ) i j := by
    change (Pi.single x (Matrix.single (.inr p.1) (.inl p.2) 1) :
      (x : Fin s) → Matrix (Fin (D₀ x) ⊕ Fin (D₁ x)) (Fin (D₀ x) ⊕ Fin (D₁ x)) ℂ) x i j = _
    rw [Pi.single_eq_same]
  rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun z _ hz ↦
    Finset.sum_eq_zero fun p _ ↦ by rw [hne ⟨z, p⟩ hz.symm, mul_zero]]
  simp only [heq]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.single_apply, reduceCtorEq, and_false, false_and, ite_false, mul_zero,
      Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq]
  rw [Finset.sum_eq_single_of_mem (i, j) (Finset.mem_univ _) fun p _ hp ↦ by
    rw [ite_eq_right fun h ↦ hp (Prod.ext h.1 h.2), mul_zero]]
  rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]

end CrossLetters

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
  classical
  have hact₀ (p₀ : Fin d₀) (α₀ β₀ : Fin χ₀) (i₀ j₀ : Fin (D₀ x)) :
      ∑ q₀ : Fin d₀, T₀ (p₀, q₀) α₀ β₀ * A₀ x q₀ i₀ j₀ =
        ∑ q : (y : Fin s) × Fin (M x y), (W₀ x q.1 q.2 * A₀ q.1 p₀ * V₀ x q.1 q.2)
          (finProdFinEquiv (α₀, i₀)) (finProdFinEquiv (β₀, j₀)) := by
    simpa only [MPOTensor.actTensor_apply_finProdFinEquiv, Matrix.sum_apply] using
      congrFun (congrFun (h₀.letter p₀) (finProdFinEquiv (α₀, i₀))) (finProdFinEquiv (β₀, j₀))
  have hact₁ (p₁ : Fin d₁) (α₁ β₁ : Fin χ₁) (i₁ j₁ : Fin (D₁ x)) :
      ∑ q₁ : Fin d₁, T₁ (p₁, q₁) α₁ β₁ * A₁ x q₁ i₁ j₁ =
        ∑ q : (y : Fin s) × Fin (M x y), (W₁ x q.1 q.2 * A₁ q.1 p₁ * V₁ x q.1 q.2)
          (finProdFinEquiv (α₁, i₁)) (finProdFinEquiv (β₁, j₁)) := by
    simpa only [MPOTensor.actTensor_apply_finProdFinEquiv, Matrix.sum_apply] using
      congrFun (congrFun (h₁.letter p₁) (finProdFinEquiv (α₁, i₁))) (finProdFinEquiv (β₁, j₁))
  -- A cross letter is supported in its own output block.
  have hblock (y : Fin s) (B : ∀ z, Matrix (Fin (D₀ z) ⊕ Fin (D₁ z)) (Fin (D₀ z) ⊕ Fin (D₁ z)) ℂ)
      (hB : ∀ z, z ≠ y → B z = 0) :
      ∑ q : (z : Fin s) × Fin (M x z),
        (blockMixedSynthesis (W₀ x q.1 q.2) (W₁ x q.1 q.2) * B q.1 *
          blockMixedAnalysis (V₀ x q.1 q.2) (V₁ x q.1 q.2)) (α, i) (β, j) =
        ∑ μ : Fin (M x y), (blockMixedSynthesis (W₀ x y μ) (W₁ x y μ) * B y *
          blockMixedAnalysis (V₀ x y μ) (V₁ x y μ)) (α, i) (β, j) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem y (Finset.mem_univ _) fun z _ hz ↦
      Finset.sum_eq_zero fun μ _ ↦ by
        rw [hB z hz, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]]
  rcases p with p₀ | ⟨y, r, s'⟩ | ⟨y, r, s'⟩ | p₁
  · simp only [sum_jointMixedMPOLetter_left_mul, jointMixedEndpointLetter,
      blockMixedSynthesis_mul_fromBlocks_mul_analysis_apply]
    rcases α with α | α <;> rcases i with i | i <;> rcases β with β | β <;>
      rcases j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_mul,
        mul_zero, Finset.sum_const_zero, hact₀]
  · rw [hblock y (jointMixedEndpointLetter A₀ A₁ (.inr (.inl ⟨y, r, s'⟩))) fun z hz ↦
      Pi.single_eq_of_ne hz _, sum_jointMixedMPOLetter_cross01_mul,
      sum_mul_jointMixedEndpointLetter_01,
      show jointMixedEndpointLetter A₀ A₁ (.inr (.inl ⟨y, r, s'⟩)) y =
        Matrix.fromBlocks 0 (Matrix.single r s' 1) 0 0 by
      rw [← single_inl_inr]; exact Pi.single_eq_same _ _]
    simp only [blockMixedSynthesis_mul_fromBlocks_mul_analysis_apply, jointMixedMPOLetter_cross01,
      mul_single_one_mul_apply]
    rcases α with α | α <;> rcases i with i | i <;> rcases β with β | β <;>
      rcases j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul,
        Finset.sum_const_zero, Matrix.of_apply]
  · rw [hblock y (jointMixedEndpointLetter A₀ A₁ (.inr (.inr (.inl ⟨y, r, s'⟩)))) fun z hz ↦
      Pi.single_eq_of_ne hz _, sum_jointMixedMPOLetter_cross10_mul,
      sum_mul_jointMixedEndpointLetter_10,
      show jointMixedEndpointLetter A₀ A₁ (.inr (.inr (.inl ⟨y, r, s'⟩))) y =
        Matrix.fromBlocks 0 0 (Matrix.single r s' 1) 0 by
      rw [← single_inr_inl]; exact Pi.single_eq_same _ _]
    simp only [blockMixedSynthesis_mul_fromBlocks_mul_analysis_apply, jointMixedMPOLetter_cross10,
      mul_single_one_mul_apply]
    rcases α with α | α <;> rcases i with i | i <;> rcases β with β | β <;>
      rcases j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul,
        Finset.sum_const_zero, Matrix.of_apply]
  · simp only [sum_jointMixedMPOLetter_right_mul, jointMixedEndpointLetter,
      blockMixedSynthesis_mul_fromBlocks_mul_analysis_apply]
    rcases α with α | α <;> rcases i with i | i <;> rcases β with β | β <;>
      rcases j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_mul,
        mul_zero, Finset.sum_const_zero, hact₁]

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

private theorem mixedEndpointFusion_fromBlocks_sandwich_apply {a₀ a₁ b₀ b₁ c₀ c₁ : ℕ}
    (W₀ : Matrix (Fin (a₀ * b₀)) (Fin c₀) ℂ) (W₁ : Matrix (Fin (a₁ * b₁)) (Fin c₁) ℂ)
    (A : Matrix (Fin c₀) (Fin c₀) ℂ) (B : Matrix (Fin c₀) (Fin c₁) ℂ)
    (C : Matrix (Fin c₁) (Fin c₀) ℂ) (D : Matrix (Fin c₁) (Fin c₁) ℂ)
    (V₀ : Matrix (Fin c₀) (Fin (a₀ * b₀)) ℂ) (V₁ : Matrix (Fin c₁) (Fin (a₁ * b₁)) ℂ)
    (α γ : Fin a₀ ⊕ Fin a₁) (β δ : Fin b₀ ⊕ Fin b₁) :
    (mixedEndpointFusionSynthesis W₀ W₁ * Matrix.fromBlocks A B C D *
        mixedEndpointFusionAnalysis V₀ V₁) (α, β) (γ, δ) =
      match α, β, γ, δ with
      | .inl α, .inl β, .inl γ, .inl δ =>
          (W₀ * A * V₀) (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ))
      | .inl α, .inl β, .inr γ, .inr δ =>
          (W₀ * B * V₁) (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ))
      | .inr α, .inr β, .inl γ, .inl δ =>
          (W₁ * C * V₀) (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ))
      | .inr α, .inr β, .inr γ, .inr δ =>
          (W₁ * D * V₁) (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ))
      | _, _, _, _ => 0 := by
  rw [mixedEndpointFusion_sandwich_apply]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ <;>
    rfl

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
  simp only [sum_jointMixedMPOLetter_left_mul, jointMixedMPOLetter_left,
    mixedEndpointFusion_fromBlocks_sandwich_apply]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_mul,
      mul_zero, Finset.sum_const_zero]
  have h := congrFun (congrFun ((hF₀ a b).letter (p₀, q₀))
    (finProdFinEquiv (α, β))) (finProdFinEquiv (γ, δ))
  simpa only [MPOTensor.mulTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_sigma, Matrix.submatrix_apply, Equiv.symm_apply_apply] using h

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
  simp only [sum_jointMixedMPOLetter_right_mul, jointMixedMPOLetter_right,
    mixedEndpointFusion_fromBlocks_sandwich_apply]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_mul,
      mul_zero, Finset.sum_const_zero]
  have h := congrFun (congrFun ((hF₁ a b).letter (p₀, q₀))
    (finProdFinEquiv (α, β))) (finProdFinEquiv (γ, δ))
  simpa only [MPOTensor.mulTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_sigma, Matrix.submatrix_apply, Equiv.symm_apply_apply] using h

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
  simp only [sum_jointMixedMPOLetter_cross01_mul, jointMixedMPOLetter_cross01,
    mixedEndpointFusion_fromBlocks_sandwich_apply]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_mul,
      mul_zero, Finset.sum_const_zero, Matrix.of_apply]
  have hcross := blockCrossEndpoint_fusion_entry VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
    hF₀ hA₀ hF₁ hA₁ (isInjective_of_wordTupleSpanTop_one hSpan₀)
    (isInjective_of_wordTupleSpanTop_one hSpan₁) hD₀ hD₁ one_pos one_pos hSpan₀ hSpan₁
    a b x y hL p₁ q₁ p₂ q₂ α β γ δ
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Fintype.sum_sigma,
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
  simp only [sum_jointMixedMPOLetter_cross10_mul, jointMixedMPOLetter_cross10,
    mixedEndpointFusion_fromBlocks_sandwich_apply]
  rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;> rcases δ with δ | δ <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_mul,
      mul_zero, Finset.sum_const_zero, Matrix.of_apply]
  have hcross := blockCrossEndpoint_fusion_entry VF₁ WF₁ VA₁ WA₁ VF₀ WF₀ VA₀ WA₀
    hF₁ hA₁ hF₀ hA₀ (isInjective_of_wordTupleSpanTop_one hSpan₁)
    (isInjective_of_wordTupleSpanTop_one hSpan₀) hD₁ hD₀ one_pos one_pos hSpan₁ hSpan₀
    a b x y hL.symm p₁ q₁ p₂ q₂ α β γ δ
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Fintype.sum_sigma,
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
    by_cases hsec : jointSector p₀ = jointSector q₀
    · rcases p₀ with p₀ | ⟨y, p₁, p₂⟩ | ⟨y, p₁, p₂⟩ | p₀ <;>
        rcases q₀ with q₀ | ⟨x, q₁, q₂⟩ | ⟨x, q₁, q₂⟩ | q₀ <;>
        try (cases hsec; done)
      · exact jointMixedMPO_fusion_00 O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ a b hF₀ p₀ q₀ α β γ δ
      · exact jointMixedMPO_fusion_01 O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
          hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ a b x y (hL x y) p₁ p₂ q₁ q₂ α β γ δ
      · exact jointMixedMPO_fusion_10 O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
          hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ a b x y (hL x y) p₁ p₂ q₁ q₂ α β γ δ
      · exact jointMixedMPO_fusion_11 O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ a b hF₁ p₀ q₀ α β γ δ
    · simp only [jointMixedMPOLetter_mul_eq_zero_of_sector_ne _ _ _ _ _ _ _ _ _ _ _ _ hsec,
        jointMixedMPOLetter_eq_zero_of_sector_ne _ _ _ _ _ _ hsec, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_apply, Finset.sum_const_zero]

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
