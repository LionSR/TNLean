/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
public import TNLean.MPS.Symmetry.GappedPath.ConvexGappedPath
public import TNLean.MPS.Symmetry.MPOSymmetry.Action.AdjointAction
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.MetricMixedPath
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockUnconditionalPhaseClassification

/-!
# Equal action associators give one symmetric phase

Two block-injective tensors with symmetry operators of one fusion ring, the same transitions and
gauge equivalent action associators are connected by a symmetric gapped path between their
canonical parent interactions, inside one enlarged on-site space.

The path is the segment from the canonical parent of the first tensor to the interaction of the
mixed path at parameter `0`, the mixed path in the crossing metric, and the segment to the
canonical parent of the second tensor. Along the two segments the periodic ground spaces do not
move, since the crossing letters never occur in a periodic state at an endpoint.

Together with the invariance of the associators along symmetric gapped paths this is the
classification of phases by orbits of the action associators.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1240–1331
(definition of phases and statement) and lines 1580–1777 (the path).
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor.MPOSymmetry

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-! ### Canonical parents of block-injective tensors -/

section CanonicalParent

variable {d s : ℕ} {D : Fin s → ℕ} {A : ∀ x : Fin s, MPSTensor d (D x)}

/-- The canonical two-site parent interaction of a family of blocks. -/
noncomputable abbrev blockParent (A : ∀ x : Fin s, MPSTensor d (D x)) :
    MPOTensor.ChainOperator d 2 :=
  LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A) 2)

theorem nonempty_of_wordTupleSpanTop (hs : 0 < s) (hD : ∀ x, 0 < D x)
    (hspan : WordTupleSpanTop A 1) : Nonempty (Fin d) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : NeZero (D ⟨0, hs⟩) := ⟨(hD _).ne'⟩
  have h1 : (1 : Matrix (Fin (D ⟨0, hs⟩)) (Fin (D ⟨0, hs⟩)) ℂ) ∈
      Submodule.span ℂ (Set.range (A ⟨0, hs⟩)) := hspan.isInjective_one ⟨0, hs⟩ ▸ Submodule.mem_top
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Source: arXiv:2011.12127, Section IV.C, lines 2114–2129. -/
theorem ker_hamiltonian_blockParent (hs : 0 < s) (hD : ∀ x, 0 < D x)
    (hspan : WordTupleSpanTop A 1) {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N (blockParent A)).hamiltonian) =
      (blockPeriodicMpvMapES A N).range := by
  have := nonempty_of_wordTupleSpanTop hs hD hspan
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  exact ker_hamiltonian_parentRingInteraction_toTensorFromBlocks_eq_range_blockPeriodicMpvMapES
    (fun _ ↦ 1) A (fun _ ↦ one_ne_zero) one_pos hspan le_rfl hN

/-- Source: arXiv:2011.12127, Section IV.C, lines 2183–2187. -/
theorem exists_hamiltonian_blockParent_gap (hs : 0 < s) (hD : ∀ x, 0 < D x)
    (hspan : WordTupleSpanTop A 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (translationInvariant N (blockParent A)).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  have := nonempty_of_wordTupleSpanTop hs hD hspan
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  obtain ⟨δ, hδ, h⟩ :=
    exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
      (fun _ ↦ 1) A (fun _ ↦ one_ne_zero) one_pos hspan le_rfl
  exact ⟨δ, hδ, fun N hN ↦ haveI : NeZero N := ⟨by omega⟩; h N⟩

theorem blockPeriodicMpvMapES_injective_of_span (hD : ∀ x, 0 < D x)
    (hspan : WordTupleSpanTop A 1) {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (blockPeriodicMpvMapES A N) :=
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  blockPeriodicMpvMapES_injective_of_wordTupleSpanTop _ (wordTupleSpanTop_of_ge _ one_pos hspan hN)

end CanonicalParent

/-! ### Paths along which the operators act with their adjoints -/

/-- A symmetric gapped path of positive interactions whose periodic ground spaces are, at every
parameter, spanned by blocks on which the operators act together with their adjoints is a path of
exact matrix product ground spaces with unital blocks.
Source: arXiv:2203.12563, Section 5, lines 1240–1331. -/
theorem nonempty_groundPath_of_actsWithAdjoint {r d s b : ℕ} (hb : 0 < b) {χ : Fin r → ℕ}
    {O : ∀ a, MPOTensor d (χ a)} {M : Fin r → Fin s → Fin s → ℕ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2} (P : MPOSymmetricGappedPath O h₀ h₁)
    (h : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∃ (D : Fin s → ℕ) (A : ∀ x, MPSTensor d (D x)),
      (∀ x, 0 < D x) ∧ (∀ x, D x ≤ b) ∧ WordTupleSpanTop A 1 ∧ ActsWithAdjoint O M A ∧
        IsMultiBlockGroundSpace (P.interaction γ) A) :
    Nonempty (MultiBlockFusionPointwiseNormalMPSGroundPath s P) := by
  refine ⟨⟨b, hb, fun γ hγ ↦ ?_⟩⟩
  obtain ⟨D, A, hD, hDb, hspan, ⟨⟨V, W, hA⟩, V', W', hA'⟩, hG⟩ := h γ hγ
  obtain ⟨B, VB, WB, hn, hu, hsep, hray, hB⟩ :=
    exists_unital_isBiorthogonalDecomposition hspan hD hA hA'
  exact ⟨D, hD, hDb, B, M, VB, WB, hn, hu, hsep, isMultiBlockGroundSpace_of_samePositiveMpvRay hG
    hray, hB⟩

/-! ### The enlarged tensor at the endpoints -/

section Endpoint

/-- Inserting the projection `V V†` in every bond replaces the letters `B_p` by their compressions
`V† B_p V`. Source context: arXiv:2203.12563, `defAgamma`, line 1589. -/
theorem mpv_mul_projection {d D D' N : ℕ} {B : MPSTensor d D} {C : MPSTensor d D'}
    (V : Matrix (Fin D) (Fin D') ℂ) (h : ∀ p, Vᴴ * B p * V = C p) (hN : 1 ≤ N)
    (σ : Fin N → Fin d) :
    mpv (fun p ↦ B p * (V * Vᴴ)) σ = mpv C σ := by
  have hword (w : List (Fin d)) : Vᴴ * Kraus.evalWord (fun p ↦ B p * (V * Vᴴ)) w =
      Kraus.evalWord C w * Vᴴ := by
    induction w with
    | nil => simp
    | cons p w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons, Matrix.mul_assoc (C p), ← ih, ← h p]
      simp only [Matrix.mul_assoc]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [mpv, coeff, mpv, coeff, List.ofFn_succ, Kraus.evalWord_cons, Kraus.evalWord_cons,
    ← h (σ 0)]
  simp only [Matrix.mul_assoc]
  rw [hword, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
  (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))

private theorem second_projection (n₀ n₁ : ℕ) :
    Matrix.coordinateInclusion (Fin.natAddEmb n₀ : Fin n₁ ↪ Fin (n₀ + n₁)) *
      (Matrix.coordinateInclusion (Fin.natAddEmb n₀))ᴴ = bondInterpolationMatrix n₀ n₁ 1 := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [Matrix.coordinateInclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.natAddEmb_apply, bondInterpolationMatrix, bondInterpolationWeight,
      Matrix.diagonal_apply, eq_comm, Fin.castAdd_ne_natAdd]

private theorem second_compression (x : Fin s) (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    (Matrix.coordinateInclusion (Fin.natAddEmb (D₀ x) : Fin (D₁ x) ↪ Fin (D₀ x + D₁ x)))ᴴ *
        jointMixedEndpointBase A₀ A₁ x p * Matrix.coordinateInclusion (Fin.natAddEmb (D₀ x)) =
      rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x) p := by
  rw [Matrix.coordinateInclusion_compression,
    rotatePhysical_jointMixedPhysicalEmbeddingRight_eq_swap]
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  ext a b
  simp only [jointMixedEndpointBase, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fin.natAddEmb_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.symm_apply_apply,
    jointMixedEndpointLeftTensor, jointMixedEndpointPhysicalSwap, Equiv.trans_apply]
  rcases q with j | ⟨y, c, e⟩ | ⟨y, c, e⟩ | j
  · rfl
  · by_cases h : x = y
    · subst y; simp [jointMixedEndpointLetter, jointMixedPhysicalSwap]
    · simp [jointMixedEndpointLetter, jointMixedPhysicalSwap, Pi.single_eq_of_ne h]
  · by_cases h : x = y
    · subst y; simp [jointMixedEndpointLetter, jointMixedPhysicalSwap]
    · simp [jointMixedEndpointLetter, jointMixedPhysicalSwap, Pi.single_eq_of_ne h]
  · rfl

variable {R : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
  (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ}

theorem IsCrossingMetric.mul_embeddingLeft (hR : IsCrossingMetric R) :
    R * jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁ =
      jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁ := by
  ext p i
  rw [jointMixedPhysicalEmbeddingLeft, Matrix.mul_coordinateInclusion]
  simp only [Matrix.submatrix_apply, id]
  rw [hR.endpoint false _ _ (by simp [physSector, jointMixedLeftPhysicalEmb, jointSector,
    JointSector.diag])]
  simp [Matrix.coordinateInclusion]

theorem IsCrossingMetric.mul_embeddingRight (hR : IsCrossingMetric R) :
    R * jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁ =
      jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁ := by
  ext p i
  rw [jointMixedPhysicalEmbeddingRight, Matrix.mul_coordinateInclusion]
  simp only [Matrix.submatrix_apply, id]
  rw [hR.endpoint true _ _ (by simp [physSector, jointMixedRightPhysicalEmb, jointSector,
    JointSector.diag])]
  simp [Matrix.coordinateInclusion]

/-- The periodic states of the path at parameter `0` are those of the first tensor.
Source: arXiv:2203.12563, Section 5, lines 1695–1726. -/
theorem blockPeriodicMpvMapES_rotatedJointMixedInterpolation_zero (hR : IsCrossingMetric R)
    {N : ℕ} (hN : 1 ≤ N) :
    blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ 0) N =
      blockPeriodicMpvMapES
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)) N := by
  ext c σ
  simp only [blockPeriodicMpvMapES_apply]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (c x * ·) ?_
  rw [← hR.mul_embeddingLeft, ← rotatePhysical_rotatePhysical, rotatedJointMixedInterpolation,
    mpv_rotatePhysical, mpv_rotatePhysical]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (_ * ·) ?_
  rw [rotatePhysical_jointMixedPhysicalEmbeddingLeft_eq,
    ← mpv_mul_projection _ (jointMixedEndpointBase_first_compression A₀ A₁ x) hN,
    coordinateInclusion_first_projection_eq_bondWeight]
  rfl

/-- The periodic states of the path at parameter `1` are those of the second tensor.
Source: arXiv:2203.12563, Section 5, lines 1695–1726. -/
theorem blockPeriodicMpvMapES_rotatedJointMixedInterpolation_one (hR : IsCrossingMetric R)
    {N : ℕ} (hN : 1 ≤ N) :
    blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ 1) N =
      blockPeriodicMpvMapES
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x)) N := by
  ext c σ
  simp only [blockPeriodicMpvMapES_apply]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (c x * ·) ?_
  rw [← hR.mul_embeddingRight, ← rotatePhysical_rotatePhysical, rotatedJointMixedInterpolation,
    mpv_rotatePhysical, mpv_rotatePhysical]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (_ * ·) ?_
  rw [← mpv_mul_projection _ (second_compression A₀ A₁ x) hN, second_projection]
  rfl

end Endpoint

/-- An embedding of an endpoint is an embedding into the operators conjugated by an on-site
operator that fixes the image. Source: arXiv:2203.12563, Section 5, lines 1255–1264. -/
def MultiBlockFusionEndpointEmbedding.similarPhysical {r s d₀ d : ℕ} {D₀ : Fin s → ℕ}
    {χ₀ χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (emb : MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ O WF E)
    {R : Matrix (Fin d) (Fin d) ℂ} (hR : R⁻¹ * R = 1) (hRE : R * E = E) :
    MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ (fun a ↦ MPOTensor.similarPhysical R (O a)) WF E
    where
  isometry := emb.isometry
  proj := emb.proj
  incl := emb.incl
  retract := emb.retract
  act_restrict a x i := by
    have h {D' : ℕ} (B : MPSTensor d₀ D') :
        rotatePhysical E B = rotatePhysical R (rotatePhysical E B) := by
      rw [rotatePhysical_rotatePhysical, hRE]
    rw [h (A₀ x), MPOTensor.actTensor_similarPhysical hR, h (MPOTensor.actTensor (O₀ a) (A₀ x))]
    simp only [rotatePhysical_apply R, emb.act_restrict, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  fusion_restrict := emb.fusion_restrict

end MPSTensor.MPOSymmetry
