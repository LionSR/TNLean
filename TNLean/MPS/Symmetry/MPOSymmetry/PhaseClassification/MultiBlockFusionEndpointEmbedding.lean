/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedMPO
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointSwap
public import TNLean.MPS.Operator.Boundary.BoundaryBlockFusion
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionFSymbols
public import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalBasisAction
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.ActionLMatrixGaugeEquiv
public import QICLean.Algebra.Combinatorics.FinSum
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedParentCommutation
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Multi-block fusion endpoint embeddings, mixed-MPO embeddings, and block reindexing

Supplies the isometric physical endpoint embeddings and block-reindexing transport lemmas needed by
varying-bond multi-block fixed-`F` phase classification (`MultiBlockMixedCanonicalParentPath` and
`MultiBlockUnconditionalPhaseClassification`):

1. **General multi-block fusion endpoint embeddings:** `MultiBlockFusionEndpointEmbedding`
   formalizes an isometric physical embedding `E : Matrix (Fin d) (Fin d₀) ℂ` of a multi-block
   endpoint `(A₀, O₀, WF₀)` into a common ambient fusing MPO family `(O, WF)`, compatible with exact
   action restriction across all blocks `x : Fin s` and fusion synthesis restriction.
   `MultiBlockFusionEndpointEmbedding.exists_exact_action_lMatrix_eq` transports exact biorthogonal
   multi-block action decompositions and preserves `actionLMatrix` verbatim.
2. **Direct embeddings into `jointMixedMPO`:** `jointMixedPhysicalEmbeddingLeft` and
   `jointMixedPhysicalEmbeddingRight` realize the shared-alphabet isometric inclusions into
   `JointMixedPhysical d₀ d₁ D₀ D₁` with `rotatePhysical E₀ (A₀ x) = jointMixedEndpointLeftTensor`
   and right swap identification, giving direct left/right `MultiBlockFusionEndpointEmbedding`s into
   `jointMixedMPO` without polar compression or sector separation, together with
   `satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis`.
3. **Block-reindexing transport:** `wordTupleSpanTop_reindexBlocks`,
   `isBiorthogonalDecomposition_reindexBlocks`,
   `parentInteraction_toTensorFromBlocks_reindexBlocks`, `jointScalarGram_reindexBlocks`, and
   `multiBlockFusionEndpointEmbedding_reindexBlocks` transport all endpoint hypotheses across any
   block permutation `σ : Equiv.Perm (Fin s)`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1255–1264,
1582–1777).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-! ### Multi-block fusion-compatible isometric endpoint embeddings -/

/-- A fusion-compatible isometric physical embedding `E : Matrix (Fin d) (Fin d₀) ℂ` of a
multi-block fusion-symmetric endpoint `(A₀, O₀, WF₀)` into a common ambient fusing MPO
representation `(O, WF)`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1255–1264 and 1582–1726). -/
structure MultiBlockFusionEndpointEmbedding {r s d₀ d : ℕ} {D₀ : Fin s → ℕ}
    {χ₀ χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x))
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (O : ∀ a : Fin r, MPOTensor d (χ a))
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (E : Matrix (Fin d) (Fin d₀) ℂ) where
  isometry : Eᴴ * E = 1
  proj : ∀ a : Fin r, Matrix (Fin (χ₀ a)) (Fin (χ a)) ℂ
  incl : ∀ a : Fin r, Matrix (Fin (χ a)) (Fin (χ₀ a)) ℂ
  retract : ∀ a : Fin r, proj a * incl a = 1
  act_restrict : ∀ (a : Fin r) (x : Fin s) (i : Fin d),
    actTensor (O a) (rotatePhysical E (A₀ x)) i =
      kronId (incl a) (D₀ x) * rotatePhysical E (actTensor (O₀ a) (A₀ x)) i *
        kronId (proj a) (D₀ x)
  fusion_restrict : ∀ a b c μ,
    stackedBondMap (proj a) (proj b) * WF a b c μ * incl c = WF₀ a b c μ

/-- Identity `MultiBlockFusionEndpointEmbedding` on a common physical space. -/
def MultiBlockFusionEndpointEmbedding.refl {r s d : ℕ} {D : Fin s → ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (A : ∀ x : Fin s, MPSTensor d (D x))
    (O : ∀ a : Fin r, MPOTensor d (χ a))
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ) :
    MultiBlockFusionEndpointEmbedding A O WF O WF 1 where
  isometry := by simp
  proj _ := 1
  incl _ := 1
  retract _ := by simp
  act_restrict _ _ _ := by
    rw [rotatePhysical_one, rotatePhysical_one, kronId_one, Matrix.one_mul, Matrix.mul_one]
  fusion_restrict a b c μ := by
    have h1 : stackedBondMap (1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ)
        (1 : Matrix (Fin (χ b)) (Fin (χ b)) ℂ) = 1 := by
      ext x y; obtain ⟨⟨x₁, x₂⟩, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨y₁, y₂⟩, rfl⟩ := finProdFinEquiv.surjective y
      by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;>
        simp [stackedBondMap, Matrix.one_apply, h1, h2]
    rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- **Transport of exact multi-block action decompositions and `actionLMatrix` along a
`MultiBlockFusionEndpointEmbedding`:** any exact biorthogonal multi-block action decomposition of
`O₀` on `A₀` induces one of `O` on `fun x ↦ rotatePhysical E (A₀ x)` with the exact same
`actionLMatrix` verbatim.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase` and lines 1632–1726). -/
theorem MultiBlockFusionEndpointEmbedding.exists_exact_action_lMatrix_eq
    {r s d₀ d : ℕ} {D₀ : Fin s → ℕ} {χ₀ χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {E : Matrix (Fin d) (Fin d₀) ℂ}
    (emb : MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ O WF E)
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    (hAct₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2)) :
    ∃ (VA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ a * D₀ x)) ℂ)
      (WA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D₀ x)) (Fin (D₀ y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (rotatePhysical E (A₀ x)))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ rotatePhysical E (A₀ q.1))
        (fun q ↦ VA' a x q.1 q.2) (fun q ↦ WA' a x q.1 q.2)) ∧
      actionLMatrix WF VA' WA' = actionLMatrix WF₀ VA₀ WA₀ := by
  let VA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ a * D₀ x)) ℂ :=
    fun a x y μ ↦ VA₀ a x y μ * kronId (emb.proj a) (D₀ x)
  let WA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D₀ x)) (Fin (D₀ y)) ℂ :=
    fun a x y μ ↦ kronId (emb.incl a) (D₀ x) * WA₀ a x y μ
  have hPI : ∀ a x, kronId (emb.proj a) (D₀ x) * kronId (emb.incl a) (D₀ x) = 1 := fun a x ↦ by
    rw [kronId_mul, emb.retract a, kronId_one]
  refine ⟨VA', WA', fun a x ↦ ⟨fun ⟨y, μ⟩ ↦ ?_, fun ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hne ↦ ?_, fun p ↦ ?_⟩, ?_⟩
  · simp only [VA', WA', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronId (emb.proj a) (D₀ x)), hPI a x, Matrix.one_mul,
      (hAct₀ a x).retract ⟨y, μ⟩]
  · simp only [VA', WA', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronId (emb.proj a) (D₀ x)), hPI a x, Matrix.one_mul,
      (hAct₀ a x).orthogonal ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hne]
  · rw [emb.act_restrict a x p]
    simp only [rotatePhysical_apply, (hAct₀ a x).letter, Finset.smul_sum, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, VA', WA', Matrix.mul_assoc]
    rw [Finset.sum_comm]
  · funext a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩
    change (D₀ y : ℂ)⁻¹ * Matrix.trace
        (VA' a z y i * idKron (χ a) (VA' b x z j) * mulTensorAssocInvMatrix (χ a) (χ b) (D₀ x) *
          (kronId (WF a b c μ) (D₀ x) * WA' c x y k)) =
      (D₀ y : ℂ)⁻¹ * Matrix.trace
        (VA₀ a z y i * idKron (χ₀ a) (VA₀ b x z j) *
          mulTensorAssocInvMatrix (χ₀ a) (χ₀ b) (D₀ x) *
          (kronId (WF₀ a b c μ) (D₀ x) * WA₀ c x y k))
    have hstack : idKron (χ₀ a) (emb.proj b) * kronId (emb.proj a) (χ b) =
        stackedBondMap (emb.proj a) (emb.proj b) := by
      ext u v; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective v
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp [stackedBondMap, kronId, idKron, Matrix.one_apply, mul_comm]
    have hassoc : mulTensorAssocInvMatrix (χ₀ a) (χ₀ b) (D₀ x) *
          kronId (stackedBondMap (emb.proj a) (emb.proj b)) (D₀ x) =
        idKron (χ₀ a) (kronId (emb.proj b) (D₀ x)) * kronId (emb.proj a) (χ b * D₀ x) *
          mulTensorAssocInvMatrix (χ a) (χ b) (D₀ x) := by
      rw [← hstack, ← kronId_mul, ← Matrix.mul_assoc, assocInv_mul_kronId_idKron,
        Matrix.mul_assoc, assocInv_mul_kronId_kronId, Matrix.mul_assoc]
    have hseq : VA' a z y i * idKron (χ a) (VA' b x z j) *
          mulTensorAssocInvMatrix (χ a) (χ b) (D₀ x) =
        VA₀ a z y i * idKron (χ₀ a) (VA₀ b x z j) *
          mulTensorAssocInvMatrix (χ₀ a) (χ₀ b) (D₀ x) *
          kronId (stackedBondMap (emb.proj a) (emb.proj b)) (D₀ x) := by
      calc VA' a z y i * idKron (χ a) (VA' b x z j) *
              mulTensorAssocInvMatrix (χ a) (χ b) (D₀ x)
          = VA₀ a z y i * (kronId (emb.proj a) (D₀ z) * idKron (χ a) (VA₀ b x z j)) *
              idKron (χ a) (kronId (emb.proj b) (D₀ x)) *
              mulTensorAssocInvMatrix (χ a) (χ b) (D₀ x) := by
            simp only [VA', ← idKron_mul, Matrix.mul_assoc]
        _ = VA₀ a z y i * idKron (χ₀ a) (VA₀ b x z j) *
              (kronId (emb.proj a) (χ₀ b * D₀ x) * idKron (χ a) (kronId (emb.proj b) (D₀ x))) *
              mulTensorAssocInvMatrix (χ a) (χ b) (D₀ x) := by
            rw [kronId_mul_idKron]; simp only [Matrix.mul_assoc]
        _ = VA₀ a z y i * idKron (χ₀ a) (VA₀ b x z j) *
              (idKron (χ₀ a) (kronId (emb.proj b) (D₀ x)) * kronId (emb.proj a) (χ b * D₀ x) *
                mulTensorAssocInvMatrix (χ a) (χ b) (D₀ x)) := by
            rw [kronId_mul_idKron]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hassoc]; simp only [Matrix.mul_assoc]
    rw [hseq]
    have hW : kronId (stackedBondMap (emb.proj a) (emb.proj b)) (D₀ x) *
          (kronId (WF a b c μ) (D₀ x) * WA' c x y k) =
        kronId (WF₀ a b c μ) (D₀ x) * WA₀ c x y k := by
      simp only [WA', ← Matrix.mul_assoc, kronId_mul, emb.fusion_restrict a b c μ]
    rw [Matrix.mul_assoc _ (kronId (stackedBondMap _ _) (D₀ x)), hW]

/-! ### Direct left and right embeddings into `jointMixedMPO` -/

section JointMixedEmbeddings

/-- The physical labels of the left endpoint among the joint physical labels. -/
def jointMixedLeftPhysicalEmb {s : ℕ} (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) :
    Fin d₀ ↪ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁) :=
  (Function.Embedding.inl).trans (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).toEmbedding

/-- The physical labels of the right endpoint among the joint physical labels. -/
def jointMixedRightPhysicalEmb {s : ℕ} (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) :
    Fin d₁ ↪ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁) :=
  ((Function.Embedding.inr).trans ((Function.Embedding.inr).trans Function.Embedding.inr)).trans
    (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).toEmbedding

/-- Canonical left isometric embedding of `Fin d₀` into
`Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)`. -/
def jointMixedPhysicalEmbeddingLeft {s : ℕ} (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) :
    Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (Fin d₀) ℂ :=
  Matrix.coordinateInclusion (jointMixedLeftPhysicalEmb d₀ d₁ D₀ D₁)

/-- Canonical right isometric embedding of `Fin d₁` into
`Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)`. -/
def jointMixedPhysicalEmbeddingRight {s : ℕ} (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) :
    Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (Fin d₁) ℂ :=
  Matrix.coordinateInclusion (jointMixedRightPhysicalEmb d₀ d₁ D₀ D₁)

/-- Rotating `A₀ x` by `jointMixedPhysicalEmbeddingLeft` gives `jointMixedEndpointLeftTensor`
verbatim. -/
theorem rotatePhysical_jointMixedPhysicalEmbeddingLeft_eq {s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (x : Fin s) :
    rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x) =
      jointMixedEndpointLeftTensor A₀ d₁ D₁ x := by
  funext p
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  rw [rotatePhysical_apply]
  unfold jointMixedEndpointLeftTensor
  rw [Equiv.symm_apply_apply]
  rcases q with i | q | q | i
  · rw [Finset.sum_eq_single i]
    · simp [jointMixedPhysicalEmbeddingLeft, jointMixedLeftPhysicalEmb, Matrix.coordinateInclusion]
    · intro j _ hji
      simp [jointMixedPhysicalEmbeddingLeft, jointMixedLeftPhysicalEmb,
        Matrix.coordinateInclusion, hji.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  all_goals
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [jointMixedPhysicalEmbeddingLeft, jointMixedLeftPhysicalEmb, Matrix.coordinateInclusion]

/-- Rotating `A₁ x` by `jointMixedPhysicalEmbeddingRight` agrees with
`jointMixedEndpointLeftTensor A₁ d₀ D₀ x` pulled back along `jointMixedEndpointPhysicalSwap`. -/
theorem rotatePhysical_jointMixedPhysicalEmbeddingRight_eq_swap {s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)) (x : Fin s)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x) p =
      jointMixedEndpointLeftTensor A₁ d₀ D₀ x (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁ p) := by
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  rw [rotatePhysical_apply]
  unfold jointMixedEndpointLeftTensor
  simp only [jointMixedEndpointPhysicalSwap, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases q with i | q | q | i
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [jointMixedPhysicalEmbeddingRight, jointMixedRightPhysicalEmb, Matrix.coordinateInclusion]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [jointMixedPhysicalEmbeddingRight, jointMixedRightPhysicalEmb, Matrix.coordinateInclusion]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [jointMixedPhysicalEmbeddingRight, jointMixedRightPhysicalEmb, Matrix.coordinateInclusion]
  · rw [Finset.sum_eq_single i]
    · simp [jointMixedPhysicalEmbeddingRight, jointMixedRightPhysicalEmb,
        Matrix.coordinateInclusion, jointMixedPhysicalSwap]
    · intro j _ hji
      simp [jointMixedPhysicalEmbeddingRight, jointMixedRightPhysicalEmb,
        Matrix.coordinateInclusion, hji.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem mb_mixedFusionSynthesis_restrict_left {χ₀a χ₀b χ₀c χ₁a χ₁b χ₁c : ℕ}
    (W₀ : Matrix (Fin (χ₀a * χ₀b)) (Fin χ₀c) ℂ) (W₁ : Matrix (Fin (χ₁a * χ₁b)) (Fin χ₁c) ℂ) :
    stackedBondMap (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀a) χ₁a))ᴴ
        (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀b) χ₁b))ᴴ *
      mixedEndpointMPOFusionSynthesis W₀ W₁ *
      Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀c) χ₁c) = W₀ := by
  ext x r; obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [mul3_apply]
  rw [Fintype.sum_eq_single (Fin.castAdd χ₁c r)
    (fun _ hj ↦ by simp [Matrix.coordinateInclusion, hj])]
  simp only [Matrix.coordinateInclusion, Fin.castAddEmb_apply, ↓reduceIte, mul_one,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, stackedBondMap]
  rw [Fintype.sum_eq_single (Fin.castAdd χ₁a a)
    (fun _ h ↦ by simp [Matrix.coordinateInclusion, h])]
  rw [Fintype.sum_eq_single (Fin.castAdd χ₁b b)
    (fun _ h ↦ by simp [Matrix.coordinateInclusion, h])]
  simp [Matrix.coordinateInclusion, mixedEndpointMPOFusionSynthesis,
    mixedEndpointFusionSynthesis, mixedEndpointActedEquiv, ← finSumFinEquiv_apply_left]

theorem mb_mixedFusionSynthesis_restrict_right {χ₀a χ₀b χ₀c χ₁a χ₁b χ₁c : ℕ}
    (W₀ : Matrix (Fin (χ₀a * χ₀b)) (Fin χ₀c) ℂ) (W₁ : Matrix (Fin (χ₁a * χ₁b)) (Fin χ₁c) ℂ) :
    stackedBondMap (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁a) χ₀a))ᴴ
        (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁b) χ₀b))ᴴ *
      mixedEndpointMPOFusionSynthesis W₀ W₁ *
      Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁c) χ₀c) = W₁ := by
  ext x r; obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [mul3_apply]
  rw [Fintype.sum_eq_single (Fin.natAdd χ₀c r)
    (fun _ hj ↦ by simp [Matrix.coordinateInclusion, hj])]
  simp only [Matrix.coordinateInclusion, Fin.natAddEmb_apply, ↓reduceIte, mul_one,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, stackedBondMap]
  rw [Fintype.sum_eq_single (Fin.natAdd χ₀a a)
    (fun _ h ↦ by simp [Matrix.coordinateInclusion, h])]
  rw [Fintype.sum_eq_single (Fin.natAdd χ₀b b)
    (fun _ h ↦ by simp [Matrix.coordinateInclusion, h])]
  simp [Matrix.coordinateInclusion, mixedEndpointMPOFusionSynthesis,
    mixedEndpointFusionSynthesis, mixedEndpointActedEquiv, ← finSumFinEquiv_apply_right]

/-- Left `MultiBlockFusionEndpointEmbedding` of `(A₀, O₀, WF₀)` directly into `jointMixedMPO`
(no polar compression or injectivity needed).
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1708–1726. -/
def multiBlockFusionEndpointEmbedding_jointMixedMPO_left {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x))
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) :
    MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀
      (fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ))
      (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) where
  isometry := Matrix.coordinateInclusion_isometry _
  proj a := (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀ a) (χ₁ a)))ᴴ
  incl a := Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀ a) (χ₁ a))
  retract _ := Matrix.coordinateInclusion_isometry _
  act_restrict a x p := by
    obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
    ext u v
    obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective v
    obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
    obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
    rw [actTensor_apply_finProdFinEquiv,
      ← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
    simp only [rotatePhysical_jointMixedPhysicalEmbeddingLeft_eq, jointMixedMPO_equivFin,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, mul_kronId_coordIncl_adj,
      MPOTensor.kronId_coordIncl_mul, Fin.castAddEmb_apply]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [jointMixedEndpointLeftTensor, Equiv.symm_apply_apply, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    rcases q with q | q | q | q <;> rcases α with α | α <;> rcases β with β | β
    · simp only [jointMixedMPOLetter, finSumFinEquiv_apply_left, Fin.castAdd_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, rotatePhysical_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, actTensor_apply_finProdFinEquiv]
      symm; rw [Finset.sum_eq_single q]
      · simp [jointMixedPhysicalEmbeddingLeft, jointMixedLeftPhysicalEmb,
          Matrix.coordinateInclusion]
      · intro k _ hkq
        simp [jointMixedPhysicalEmbeddingLeft, jointMixedLeftPhysicalEmb,
          Matrix.coordinateInclusion, hkq.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    all_goals
      simp [jointMixedMPOLetter, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        (Fin.castAdd_ne_natAdd _ _).symm, rotatePhysical_apply, jointMixedPhysicalEmbeddingLeft,
        jointMixedLeftPhysicalEmb, Matrix.coordinateInclusion]
  fusion_restrict _ _ _ _ := mb_mixedFusionSynthesis_restrict_left _ _

/-- Right `MultiBlockFusionEndpointEmbedding` of `(A₁, O₁, WF₁)` directly into `jointMixedMPO`
(no polar compression or injectivity needed).
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1708–1726. -/
def multiBlockFusionEndpointEmbedding_jointMixedMPO_right {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ) :
    MultiBlockFusionEndpointEmbedding A₁ O₁ WF₁
      (fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ))
      (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) where
  isometry := Matrix.coordinateInclusion_isometry _
  proj a := (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁ a) (χ₀ a)))ᴴ
  incl a := Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁ a) (χ₀ a))
  retract _ := Matrix.coordinateInclusion_isometry _
  act_restrict a x p := by
    obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
    ext u v
    obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective v
    obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
    obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
    rw [actTensor_apply_finProdFinEquiv,
      ← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
    simp only [rotatePhysical_jointMixedPhysicalEmbeddingRight_eq_swap, jointMixedMPO_equivFin,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, mul_kronId_coordIncl_adj,
      MPOTensor.kronId_coordIncl_mul, Fin.natAddEmb_apply]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [jointMixedEndpointLeftTensor, jointMixedEndpointPhysicalSwap,
      jointMixedPhysicalSwap, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases q with q | q | q | q <;> rcases α with α | α <;> rcases β with β | β
    case inr.inr.inr.inr.inr =>
      simp only [jointMixedMPOLetter, finSumFinEquiv_apply_right, Fin.natAdd_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, rotatePhysical_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, actTensor_apply_finProdFinEquiv]
      symm; rw [Finset.sum_eq_single q]
      · simp [jointMixedPhysicalEmbeddingRight, jointMixedRightPhysicalEmb,
          Matrix.coordinateInclusion]
      · intro k _ hkq
        simp [jointMixedPhysicalEmbeddingRight, jointMixedRightPhysicalEmb,
          Matrix.coordinateInclusion, hkq.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    all_goals
      simp [jointMixedMPOLetter, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.castAdd_ne_natAdd, rotatePhysical_apply, jointMixedPhysicalEmbeddingRight,
        jointMixedRightPhysicalEmb, Matrix.coordinateInclusion]
  fusion_restrict _ _ _ _ := mb_mixedFusionSynthesis_restrict_right _ _

section FusionContractions

variable {χa₀ χa₁ χb₀ χb₁ χc₀ χc₁ χv₀ χv₁ χe₀ χe₁ : ℕ}

private theorem mixedFusionSynthesis_apply (W₀ : Matrix (Fin (χa₀ * χb₀)) (Fin χc₀) ℂ)
    (W₁ : Matrix (Fin (χa₁ * χb₁)) (Fin χc₁) ℂ) (u : Fin χa₀ ⊕ Fin χa₁) (v : Fin χb₀ ⊕ Fin χb₁)
    (w : Fin χc₀ ⊕ Fin χc₁) :
    mixedEndpointMPOFusionSynthesis W₀ W₁
        (finProdFinEquiv (finSumFinEquiv u, finSumFinEquiv v)) (finSumFinEquiv w) =
      match u, v, w with
      | .inl u, .inl v, .inl w => W₀ (finProdFinEquiv (u, v)) w
      | .inr u, .inr v, .inr w => W₁ (finProdFinEquiv (u, v)) w
      | _, _, _ => 0 := by
  rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w <;>
    simp [mixedEndpointMPOFusionSynthesis, mixedEndpointFusionSynthesis, mixedEndpointActedEquiv]

/-- The mixed fusion maps composed on the left factor are the direct sum of the compositions. -/
private theorem sum_mixedFusionSynthesis_left (W₀ : Matrix (Fin (χa₀ * χb₀)) (Fin χv₀) ℂ)
    (W₁ : Matrix (Fin (χa₁ * χb₁)) (Fin χv₁) ℂ) (W₀' : Matrix (Fin (χv₀ * χc₀)) (Fin χe₀) ℂ)
    (W₁' : Matrix (Fin (χv₁ * χc₁)) (Fin χe₁) ℂ) (xa : Fin χa₀ ⊕ Fin χa₁)
    (xb : Fin χb₀ ⊕ Fin χb₁) (xc : Fin χc₀ ⊕ Fin χc₁) (z : Fin χe₀ ⊕ Fin χe₁) :
    ∑ y, mixedEndpointMPOFusionSynthesis W₀ W₁
          (finProdFinEquiv (finSumFinEquiv xa, finSumFinEquiv xb)) y *
        mixedEndpointMPOFusionSynthesis W₀' W₁'
          (finProdFinEquiv (y, finSumFinEquiv xc)) (finSumFinEquiv z) =
      match xa, xb, xc, z with
      | .inl xa, .inl xb, .inl xc, .inl z =>
        ∑ y, W₀ (finProdFinEquiv (xa, xb)) y * W₀' (finProdFinEquiv (y, xc)) z
      | .inr xa, .inr xb, .inr xc, .inr z =>
        ∑ y, W₁ (finProdFinEquiv (xa, xb)) y * W₁' (finProdFinEquiv (y, xc)) z
      | _, _, _, _ => 0 := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [mixedFusionSynthesis_apply]
  rcases xa with xa | xa <;> rcases xb with xb | xb <;> rcases xc with xc | xc <;>
    rcases z with z | z <;>
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- The mixed fusion maps composed on the right factor are the direct sum of the compositions. -/
private theorem sum_mixedFusionSynthesis_right (W₀ : Matrix (Fin (χb₀ * χc₀)) (Fin χv₀) ℂ)
    (W₁ : Matrix (Fin (χb₁ * χc₁)) (Fin χv₁) ℂ) (W₀' : Matrix (Fin (χa₀ * χv₀)) (Fin χe₀) ℂ)
    (W₁' : Matrix (Fin (χa₁ * χv₁)) (Fin χe₁) ℂ) (xa : Fin χa₀ ⊕ Fin χa₁)
    (xb : Fin χb₀ ⊕ Fin χb₁) (xc : Fin χc₀ ⊕ Fin χc₁) (z : Fin χe₀ ⊕ Fin χe₁) :
    ∑ y, mixedEndpointMPOFusionSynthesis W₀ W₁
          (finProdFinEquiv (finSumFinEquiv xb, finSumFinEquiv xc)) y *
        mixedEndpointMPOFusionSynthesis W₀' W₁'
          (finProdFinEquiv (finSumFinEquiv xa, y)) (finSumFinEquiv z) =
      match xa, xb, xc, z with
      | .inl xa, .inl xb, .inl xc, .inl z =>
        ∑ y, W₀ (finProdFinEquiv (xb, xc)) y * W₀' (finProdFinEquiv (xa, y)) z
      | .inr xa, .inr xb, .inr xc, .inr z =>
        ∑ y, W₁ (finProdFinEquiv (xb, xc)) y * W₁' (finProdFinEquiv (xa, y)) z
      | _, _, _, _ => 0 := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [mixedFusionSynthesis_apply]
  rcases xa with xa | xa <;> rcases xb with xb | xb <;> rcases xc with xc | xc <;>
    rcases z with z | z <;>
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

end FusionContractions

/-- Direct-sum mixed fusion synthesis preserves `SatisfiesFusionSynthesisFMove` for fixed `F`. -/
theorem satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis {r : ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    (hF₀ : SatisfiesFusionSynthesisFMove WF₀ F) (hF₁ : SatisfiesFusionSynthesisFMove WF₁ F) :
    SatisfiesFusionSynthesisFMove
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ)) F := by
  intro a b c e f μ ν xa xb xc z
  obtain ⟨xa, rfl⟩ := finSumFinEquiv.surjective xa
  obtain ⟨xb, rfl⟩ := finSumFinEquiv.surjective xb
  obtain ⟨xc, rfl⟩ := finSumFinEquiv.surjective xc
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective z
  simp only [sum_mixedFusionSynthesis_left, sum_mixedFusionSynthesis_right]
  rcases xa with xa | xa <;> rcases xb with xb | xb <;> rcases xc with xc | xc <;>
    rcases z with z | z
  · exact hF₀ a b c e f μ ν xa xb xc z
  case inr.inr.inr.inr => exact hF₁ a b c e f μ ν xa xb xc z
  all_goals simp only [zero_mul, Finset.sum_const_zero]

end JointMixedEmbeddings

/-! ### Block-reindexing transport across `Equiv.Perm (Fin s)` -/

section BlockReindexing

/-- Simultaneous word spanning `WordTupleSpanTop A L` is invariant under block permutation `σ`. -/
theorem wordTupleSpanTop_reindexBlocks {s d L : ℕ} {D : Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (σ : Equiv.Perm (Fin s))
    (hSpan : WordTupleSpanTop A L) : WordTupleSpanTop (fun x ↦ A (σ x)) L := by
  let Φ : (∀ y : Fin s, Matrix (Fin (D y)) (Fin (D y)) ℂ) →ₗ[ℂ]
      (∀ x : Fin s, Matrix (Fin (D (σ x))) (Fin (D (σ x))) ℂ) :=
    { toFun := fun Z x ↦ Z (σ x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [WordTupleSpanTop, eq_top_iff]; intro M _
  let M' : ∀ y : Fin s, Matrix (Fin (D y)) (Fin (D y)) ℂ :=
    fun y ↦ cast (by rw [σ.apply_symm_apply]) (M (σ.symm y))
  have hM' : M' ∈ Submodule.span ℂ (Set.range (wordTuple A L)) := hSpan ▸ Submodule.mem_top
  have hΦM' : Φ M' = M := funext fun x ↦ by
    change cast _ (M (σ.symm (σ x))) = M x
    have aux : ∀ {x' : Fin s} (hx : σ x' = σ x) (h : D (σ x') = D (σ x)),
        cast (congrArg (fun n ↦ Matrix (Fin n) (Fin n) ℂ) h) (M x') = M x := by
      intro x' hx h; obtain rfl : x' = x := σ.injective hx; rfl
    exact aux (σ.apply_symm_apply (σ x)) (congrArg D (σ.apply_symm_apply (σ x)))
  rw [← hΦM']
  refine Submodule.span_le.mpr ?_ (Submodule.apply_mem_span_image_of_mem_span Φ hM')
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨w, rfl⟩

/-- Exact biorthogonal multi-block action decompositions transport along any block
permutation `σ`. -/
theorem isBiorthogonalDecomposition_reindexBlocks {d s χ : ℕ} {D : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} {T : MPOTensor d χ} {A : ∀ x : Fin s, MPSTensor d (D x)}
    {V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ}
    {W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ}
    (σ : Equiv.Perm (Fin s))
    (hAct : ∀ x, IsBiorthogonalDecomposition (actTensor T (A x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ A q.1) (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2))
    (x : Fin s) :
    IsBiorthogonalDecomposition (actTensor T (A (σ x)))
      (fun q : (y : Fin s) × Fin (M (σ x) (σ y)) ↦ A (σ q.1))
      (fun q ↦ V (σ x) (σ q.1) q.2) (fun q ↦ W (σ x) (σ q.1) q.2) where
  retract q := (hAct (σ x)).retract ⟨σ q.1, q.2⟩
  orthogonal q₁ q₂ hne := (hAct (σ x)).orthogonal ⟨σ q₁.1, q₁.2⟩ ⟨σ q₂.1, q₂.2⟩ fun h0 ↦ hne <|
    by have h1 : q₁.1 = q₂.1 := σ.injective (Sigma.mk.inj_iff.mp h0).1
       rcases q₁ with ⟨y₁, μ₁⟩; rcases q₂ with ⟨y₂, μ₂⟩; dsimp only at h1; subst h1
       exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h0).2
  letter p := by
    rw [(hAct (σ x)).letter p, Fintype.sum_sigma, Fintype.sum_sigma, ← Equiv.sum_comp σ]

/-- The unweighted canonical `R`-site parent interaction
`parentInteraction (toTensorFromBlocks 1 A) R` is invariant under block reindexing `σ`. -/
theorem parentInteraction_toTensorFromBlocks_reindexBlocks {s d R : ℕ} {D : Fin s → ℕ}
    (A : ∀ x : Fin s, MPSTensor d (D x)) (σ : Equiv.Perm (Fin s)) :
    parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) (fun x ↦ A (σ x))) R =
      parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A) R := by
  let e := (WithLp.linearEquiv 2 ℂ (Cfg d R → ℂ)).symm.toLinearMap
  have hGS : groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1) (fun x ↦ A (σ x))) R =
      groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1) A) R := by
    have hmap : (groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1) (fun x ↦ A (σ x))) R).map e =
        (groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1) A) R).map e := by
      rw [map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
        map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero)]
      exact Equiv.iSup_comp (g := fun y ↦ (groundSpace (A y) R).map e) σ
    exact Submodule.map_injective_of_injective
      (WithLp.linearEquiv 2 ℂ (Cfg d R → ℂ)).symm.injective hmap
  simp only [parentInteraction, hGS]

/-- Joint scalar physical Gram is invariant under block reindexing `σ : Equiv.Perm (Fin s)`. -/
theorem jointScalarGram_reindexBlocks {s d : ℕ} {D : Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (σ : Equiv.Perm (Fin s))
    (hGram : (jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A = lam • 1) :
    (jointPhysicalMatrix (fun x ↦ A (σ x)))ᴴ * jointPhysicalMatrix (fun x ↦ A (σ x)) = lam • 1 := by
  ext p q
  obtain ⟨⟨x, ab⟩, rfl⟩ := finSigmaFinEquiv.surjective p
  obtain ⟨⟨y, uv⟩, rfl⟩ := finSigmaFinEquiv.surjective q
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective ab
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective uv
  have h := congrFun (congrFun hGram
    (finSigmaFinEquiv ⟨σ x, finProdFinEquiv (a, b)⟩))
    (finSigmaFinEquiv ⟨σ y, finProdFinEquiv (u, v)⟩)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, jointPhysicalMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  rw [h]
  have hiff : (⟨σ x, finProdFinEquiv (a, b)⟩ : (z : Fin s) × Fin (D z * D z)) =
        ⟨σ y, finProdFinEquiv (u, v)⟩ ↔
      (⟨x, finProdFinEquiv (a, b)⟩ : (z : Fin s) × Fin (D (σ z) * D (σ z))) =
        ⟨y, finProdFinEquiv (u, v)⟩ := by
    constructor
    · intro h0
      have hxy : x = y := σ.injective (Sigma.mk.inj_iff.mp h0).1; subst hxy
      exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h0).2
    · intro h0
      have hxy : x = y := (Sigma.mk.inj_iff.mp h0).1; subst hxy
      exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h0).2
  simp only [EmbeddingLike.apply_eq_iff_eq, hiff]

/-- Pulling back a `MultiBlockFusionEndpointEmbedding` of reindexed blocks `fun x ↦ A (σ x)`
recovers a `MultiBlockFusionEndpointEmbedding` of the original blocks `A` with the same `E`. -/
def multiBlockFusionEndpointEmbedding_reindexBlocks {r s d₀ d : ℕ} {D₀ : Fin s → ℕ}
    {χ₀ χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (σ : Equiv.Perm (Fin s))
    (emb : MultiBlockFusionEndpointEmbedding (fun x ↦ A₀ (σ x)) O₀ WF₀ O WF E) :
    MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ O WF E where
  isometry := emb.isometry
  proj := emb.proj
  incl := emb.incl
  retract := emb.retract
  act_restrict a x i := by
    have h := emb.act_restrict a (σ.symm x) i
    have aux : ∀ {y : Fin s} (hy : y = x),
        actTensor (O a) (rotatePhysical E (A₀ y)) i =
          kronId (emb.incl a) (D₀ y) * rotatePhysical E (actTensor (O₀ a) (A₀ y)) i *
            kronId (emb.proj a) (D₀ y) →
        actTensor (O a) (rotatePhysical E (A₀ x)) i =
          kronId (emb.incl a) (D₀ x) * rotatePhysical E (actTensor (O₀ a) (A₀ x)) i *
            kronId (emb.proj a) (D₀ x) := by rintro _ rfl h'; exact h'
    exact aux (σ.apply_symm_apply x) h
  fusion_restrict := emb.fusion_restrict

end BlockReindexing

end MPSTensor.MPOSymmetry
