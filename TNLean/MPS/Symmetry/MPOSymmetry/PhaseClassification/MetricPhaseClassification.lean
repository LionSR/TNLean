/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedNormality
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MetricPhasePath
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryMultiplicity
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum

/-!
# Classification of symmetric phases by action associators

Two block-injective tensors with matrix product operator symmetries of one fusion ring and one
`F`-symbol are in the same symmetric phase if and only if their action associators agree up to a
permutation of the blocks and a change of basis of the action multiplicity spaces.

No normalization of the endpoint tensors is needed: neither the dimensions of the blocks nor the
Gram matrices of the letters nor the unitarity of the associators enter. The operators of the
fusion ring determine a metric on the crossing letters of the mixed tensor in which the adjoint of
every symmetry operator preserves the path of ground spaces.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1240–1331 and
1551–1777.

**Local fix (crossing metric):** the source places the crossing letters of the mixed tensor in an
orthonormal basis. In that basis the adjoint of a mixed operator does not in general preserve the
path; the crossing letters are therefore rotated by the square root of the transfer metric. See
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-- A positive interaction whose periodic kernels are spanned by the states of a block-injective
tensor has these states as its ground spaces. -/
theorem isMultiBlockGroundSpace_of_span {d s : ℕ} {D : Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hs : 0 < s) (hD : ∀ x, 0 < D x)
    (hspan : WordTupleSpanTop A 1) {h : MPOTensor.ChainOperator d 2} (hp : h.PosSemidef)
    (hker : ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h).hamiltonian) =
        (blockPeriodicMpvMapES A N).range) : IsMultiBlockGroundSpace h A :=
  isMultiBlockGroundSpace_of_posSemidef_ker hs hp hker fun N hN ↦ by
    have : NeZero N := ⟨by omega⟩
    rw [hker N hN, LinearMap.finrank_range_of_inj
      (blockPeriodicMpvMapES_injective_of_span hD hspan (by omega)), finrank_euclideanSpace_fin]

/-- The segment from the canonical parent of a tensor to another gapped symmetric interaction with
the same periodic ground spaces. Source context: arXiv:2203.12563, Section 5, lines 1240–1259. -/
theorem exists_segment {ι : Type*} {d s : ℕ} {χ : ι → ℕ} {D : Fin s → ℕ}
    {O : ∀ a, MPOTensor d (χ a)} {M : ι → Fin s → Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hs : 0 < s) (hD : ∀ x, 0 < D x)
    (hspan : WordTupleSpanTop A 1) (hO : ActsWithAdjoint O M A)
    {h : MPOTensor.ChainOperator d 2} (hp : h.PosSemidef) (hn : ‖h‖ ≤ 1)
    (hker : ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h).hamiltonian) =
        (blockPeriodicMpvMapES A N).range)
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (translationInvariant N h).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ)
    (hc : ∀ a (X : Matrix (Fin (χ a)) (Fin (χ a)) ℂ),
      Commute h (MPOTensor.mpoWithBoundary (O a) X 2)) :
    ∃ P : MPOSymmetricGappedPath O (blockParent A) h,
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, IsMultiBlockGroundSpace (P.interaction γ) A := by
  have hp₀ : (blockParent A).PosSemidef := posSemidef_toMatrix'_parentInteraction _ 2
  have hker₀ (N : ℕ) (hN : 2 ≤ N) : haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N (blockParent A)).hamiltonian) =
        (blockPeriodicMpvMapES A N).range :=
    haveI : NeZero N := ⟨by omega⟩
    ker_hamiltonian_blockParent hs hD hspan hN
  refine ⟨.ofConvex hp₀ hp (parentInteraction_toMatrix'_norm_le_one _ 2) hn
    (fun N hN ↦ (hker₀ N hN).trans (hker N hN).symm) (fun N hN ↦ ?_)
    (exists_hamiltonian_blockParent_gap hs hD hspan) hgap (fun a N hN ↦ ?_) (fun a N hN ↦ ?_),
    fun γ hγ ↦ ?_⟩
  · rw [hker₀ N hN, ← Submodule.one_le_finrank_iff, LinearMap.finrank_range_of_inj
      (blockPeriodicMpvMapES_injective_of_span hD hspan (by omega)), finrank_euclideanSpace_fin]
    exact hs
  · have : NeZero N := ⟨by omega⟩
    exact MPOTensor.commute_hamiltonian_translationInvariant_mpo
      (hO.commute_parentInteraction a two_pos) hN
  · have : NeZero N := ⟨by omega⟩
    exact MPOTensor.commute_hamiltonian_translationInvariant_mpo (hc a) hN
  · refine isMultiBlockGroundSpace_of_span hs hD hspan
      (posSemidef_convexInteraction hp₀ hp hγ) fun N hN ↦ ?_
    have : NeZero N := ⟨by omega⟩
    exact (ker_hamiltonian_convexInteraction hp₀ hp hγ
      ((hker₀ N hN).trans (hker N hN).symm)).trans (hker₀ N hN)

section Endpoints

variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ}
  {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
  {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}

/-- Embedded blocks inherit the joint action of the operators and their adjoints. -/
theorem ActsWithAdjoint.of_embedding {d : ℕ} {χ : Fin r → ℕ} {O : ∀ a, MPOTensor d (χ a)}
    {Nf Nf' : Fin r → Fin r → Fin r → ℕ} {E : Matrix (Fin d) (Fin d₀) ℂ}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {WF₀' : ∀ a b c, Fin (Nf' a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF' : ∀ a b c, Fin (Nf' a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (h : ActsWithAdjoint O₀ M A₀)
    (emb : MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ O WF E)
    (emb' : MultiBlockFusionEndpointEmbedding A₀
      (fun a ↦ MPOTensor.physicalAdjointTensor (O₀ a)) WF₀'
      (fun a ↦ MPOTensor.physicalAdjointTensor (O a)) WF' E) :
    ActsWithAdjoint O M fun x ↦ rotatePhysical E (A₀ x) := by
  obtain ⟨⟨V, W, hA⟩, V', W', hA'⟩ := h
  obtain ⟨X, Y, hX, -⟩ := emb.exists_exact_action_lMatrix_eq hA
  obtain ⟨X', Y', hX', -⟩ := emb'.exists_exact_action_lMatrix_eq (M := fun a x y ↦ M a y x) hA'
  exact ⟨⟨X, Y, hX⟩, X', Y', hX'⟩

/-- **The mixed path.** Operators that act, together with their adjoints, along the whole mixed path
in a crossing metric and on both embedded endpoints are symmetries of a gapped path between the
canonical parents of the endpoints. Source: arXiv:2203.12563, Section 5, lines 1580–1777. -/
theorem exists_mixed_groundPath {χ : Fin r → ℕ}
    {R : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ} (hR : IsCrossingMetric R)
    {J : ∀ a, MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (χ a)}
    (hs : 0 < s) (hspan₀ : WordTupleSpanTop A₀ 1) (hspan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hmid : ∀ γ : ℝ, ActsWithAdjoint J M (rotatedJointMixedInterpolation R A₀ A₁ γ))
    (hE₀ : ActsWithAdjoint J M
      fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x))
    (hE₁ : ActsWithAdjoint J M
      fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x)) :
    ∃ P : MPOSymmetricGappedPath J
        (blockParent fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x))
        (blockParent fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x)),
      Nonempty (MultiBlockFusionPointwiseNormalMPSGroundPath s P) := by
  have hspanE₀ : WordTupleSpanTop
      (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)) 1 := by
    unfold WordTupleSpanTop at hspan₀ ⊢
    rwa [span_wordTuple_rotatePhysical_eq_of_leftInverse
      (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) _ (Matrix.coordinateInclusion_isometry _)]
  have hspanE₁ : WordTupleSpanTop
      (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x)) 1 := by
    unfold WordTupleSpanTop at hspan₁ ⊢
    rwa [span_wordTuple_rotatePhysical_eq_of_leftInverse
      (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) _ (Matrix.coordinateInclusion_isometry _)]
  -- the mixed path
  have hcomm {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) a (X : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) :
      Commute (rotatedJointMixedInteraction R A₀ A₁ γ) (MPOTensor.mpoWithBoundary (J a) X 2) :=
    rotatedJointMixedInteraction_commute_mpoWithBoundary hR hspan₀ hspan₁ hD₀ hD₁
      (fun γ ↦ (hmid γ).isBoundaryCompatible a) (fun γ ↦ (hmid γ).isBoundaryCompatible_adjoint a)
      hγ X
  have hker {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) (hN : 2 ≤ N) :=
    ker_hamiltonian_translationInvariant_rotatedJointMixedInteraction A₀ A₁ hR hspan₀ hspan₁
      hD₀ hD₁ ⟨γ, hγ⟩ hN
  have hker₀ (N : ℕ) (hN : 2 ≤ N) : haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        (rotatedJointMixedInteraction R A₀ A₁ 0)).hamiltonian) =
      (blockPeriodicMpvMapES
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x)) N).range := by
    rw [hker (Set.left_mem_Icc.mpr zero_le_one) N hN,
      blockPeriodicMpvMapES_rotatedJointMixedInterpolation_zero A₀ A₁ hR (by omega)]
  have hker₁ (N : ℕ) (hN : 2 ≤ N) : haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        (rotatedJointMixedInteraction R A₀ A₁ 1)).hamiltonian) =
      (blockPeriodicMpvMapES
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x)) N).range
      := by
    rw [hker (Set.right_mem_Icc.mpr zero_le_one) N hN,
      blockPeriodicMpvMapES_rotatedJointMixedInterpolation_one A₀ A₁ hR (by omega)]
  obtain ⟨δ, hδ, hgap⟩ :=
    exists_uniform_rotatedJointMixedInteraction_gap A₀ A₁ hR hspan₀ hspan₁ hD₀ hD₁
  have hpos := posSemidef_rotatedJointMixedInteraction R A₀ A₁
  have hnorm := rotatedJointMixedInteraction_norm_le_one R A₀ A₁
  obtain ⟨left, hleft⟩ := exists_segment hs hD₀ hspanE₀ hE₀ (hpos 0) (hnorm 0) hker₀
    ⟨δ, hδ, hgap ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
    (hcomm (Set.left_mem_Icc.mpr zero_le_one))
  obtain ⟨right, hright⟩ := exists_segment hs hD₁ hspanE₁ hE₁ (hpos 1) (hnorm 1) hker₁
    ⟨δ, hδ, hgap ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩⟩
    (hcomm (Set.right_mem_Icc.mpr zero_le_one))
  have hground₀ := isMultiBlockGroundSpace_of_span hs hD₀ hspanE₀ (hpos 0) hker₀
  have hground₁ := isMultiBlockGroundSpace_of_span hs hD₁ hspanE₁ (hpos 1) hker₁
  have hD x : 0 < D₀ x + D₁ x := Nat.add_pos_left (hD₀ x) _
  have hground {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :=
    isMultiBlockGroundSpace_of_span hs hD
      (wordTupleSpanTop_rotatedJointMixedInterpolation A₀ A₁ hR hspan₀ hspan₁ hγ) (hpos γ)
      (hker (Set.Ioo_subset_Icc_self hγ))
  let mid : MPOSymmetricGappedPath J (rotatedJointMixedInteraction R A₀ A₁ 0)
      (rotatedJointMixedInteraction R A₀ A₁ 1) :=
    { interaction := rotatedJointMixedInteraction R A₀ A₁
      interaction_zero := rfl
      interaction_one := rfl
      hermitian := fun γ _ ↦ (hpos γ).isHermitian
      norm_le_one := fun γ _ ↦ hnorm γ
      continuous :=
        (continuous_rotatedJointMixedInteraction A₀ A₁ hR hspan₀ hspan₁ hD₀ hD₁).continuousOn
      gap := ⟨δ, hδ, fun γ hγ N hN ↦ by
        have : NeZero N := ⟨by omega⟩
        refine ⟨0, ?_, fun μ hμ ↦ by simpa using hgap ⟨γ, hγ⟩ N hN μ hμ⟩
        rw [ManyBody.groundSpace_zero, hker hγ N hN, ← Submodule.one_le_finrank_iff,
          LinearMap.finrank_range_of_inj
            (blockPeriodicMpvMapES_rotatedJointMixedInterpolation_injective A₀ A₁ hR hspan₀ hspan₁
              hD₀ hD₁ ⟨γ, hγ⟩ (by omega)), finrank_euclideanSpace_fin]
        exact hs⟩
      symmetric := fun γ hγ a N hN ↦ by
        have : NeZero N := ⟨by omega⟩
        exact MPOTensor.commute_hamiltonian_translationInvariant_mpo (hcomm hγ a) hN }
  refine ⟨left.trans (mid.trans right.reverse),
    nonempty_groundPath_of_actsWithAdjoint (M := M) (b := ∑ x, (D₀ x + D₁ x))
      ((hD ⟨0, hs⟩).trans_le (Finset.single_le_sum (f := fun x ↦ D₀ x + D₁ x)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))) _ fun γ _ ↦ ?_⟩
  have hb x : D₀ x + D₁ x ≤ ∑ x, (D₀ x + D₁ x) :=
    Finset.single_le_sum (f := fun x ↦ D₀ x + D₁ x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hb₀ x : D₀ x ≤ ∑ x, (D₀ x + D₁ x) := (Nat.le_add_right _ _).trans (hb x)
  have hb₁ x : D₁ x ≤ ∑ x, (D₀ x + D₁ x) := (Nat.le_add_left _ _).trans (hb x)
  rcases left.trans_mem (mid.trans right.reverse) γ with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · rw [h]
    exact ⟨D₀, _, hD₀, hb₀, hspanE₀, hE₀, hleft t ht⟩
  rw [h]
  rcases mid.trans_mem right.reverse t with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
  · rw [h]
    rcases hu.1.eq_or_lt with rfl | hu₀
    · exact ⟨D₀, _, hD₀, hb₀, hspanE₀, hE₀, hground₀⟩
    rcases hu.2.eq_or_lt with rfl | hu₁
    · exact ⟨D₁, _, hD₁, hb₁, hspanE₁, hE₁, hground₁⟩
    · exact ⟨_, _, hD, hb, wordTupleSpanTop_rotatedJointMixedInterpolation A₀ A₁ hR hspan₀ hspan₁
        ⟨hu₀, hu₁⟩, hmid u, hground ⟨hu₀, hu₁⟩⟩
  · rw [h]
    exact ⟨D₁, _, hD₁, hb₁, hspanE₁, hE₁, hright (1 - u) (Set.Icc.one_sub_mem hu)⟩

/-- **Equal action associators give one symmetric phase.** Only the exact action of the operators
and of their adjoints on the two block-injective tensors is used.
Source: arXiv:2203.12563, Section 5, lines 1240–1331 and 1551–1777. -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_actionLMatrix_eq
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf}
    (hs : 0 < s) (hspan₀ : WordTupleSpanTop A₀ 1) (hspan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (hχ₀ : ∀ a, 0 < χ₀ a)
    {VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F)
    (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)
    (hnormal₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hnormal₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hM : ∀ a, ∃ x y, 0 < M a x y)
    (h₀ : ActsWithAdjoint O₀ M A₀) (h₁ : ActsWithAdjoint O₁ M A₁)
    (hL : ∀ a b x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  obtain ⟨r₀, ρ₀, Λ₀, m₀⟩ := exists_transferMetric hspan₀ hD₀
  obtain ⟨r₁, ρ₁, Λ₁, m₁⟩ := exists_transferMetric hspan₁ hD₁
  have hR := isCrossingMetric_crossingRoot (d₀ := d₀) (d₁ := d₁)
    m₀.right_posDef m₀.left_posDef m₁.right_posDef m₁.left_posDef
  have hadj a := physicalAdjointTensor_similarPhysical_jointMixedMPO
    m₀.right_posDef m₀.left_posDef m₁.right_posDef m₁.left_posDef (O₀ a) (O₁ a)
    (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
  set R := crossingRoot (d₀ := d₀) (d₁ := d₁) ρ₀ Λ₀ ρ₁ Λ₁
  let J a := MPOTensor.similarPhysical R
    (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
  let WF a b c μ := mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ)
  let V₀' a := ofAnalysisSlice (M := fun y x ↦ M a x y)
    fun y x μ β ↦ (Λ₀ x)⁻¹ * (analysisSlice (VA₀ a) x y μ β)ᴴ * Λ₀ y
  let W₀' a := ofSynthesisSlice (M := fun y x ↦ M a x y)
    fun y x μ β ↦ ρ₀ y * (synthesisSlice (WA₀ a) x y μ β)ᴴ * (ρ₀ x)⁻¹
  let V₁' a := ofAnalysisSlice (M := fun y x ↦ M a x y)
    fun y x μ β ↦ (Λ₁ x)⁻¹ * (analysisSlice (VA₁ a) x y μ β)ᴴ * Λ₁ y
  let W₁' a := ofSynthesisSlice (M := fun y x ↦ M a x y)
    fun y x μ β ↦ ρ₁ y * (synthesisSlice (WA₁ a) x y μ β)ᴴ * (ρ₁ x)⁻¹
  -- the operators and their adjoints act along the whole path
  have hmid (γ : ℝ) : ActsWithAdjoint J M (rotatedJointMixedInterpolation R A₀ A₁ γ) := by
    refine ⟨⟨fun a x y μ ↦ blockMixedMPOAnalysis (VA₀ a x y μ) (VA₁ a x y μ),
      fun a x y μ ↦ blockMixedMPOSynthesis (WA₀ a x y μ) (WA₁ a x y μ), fun a x ↦
        isBiorthogonalDecomposition_similarPhysical_jointMixedMPO hR x (hA₀ a x) (hA₁ a x) γ⟩,
      fun a x y μ ↦ blockMixedMPOAnalysis (V₀' a x y μ) (V₁' a x y μ),
      fun a x y μ ↦ blockMixedMPOSynthesis (W₀' a x y μ) (W₁' a x y μ), fun a x ↦ ?_⟩
    rw [hadj]
    exact isBiorthogonalDecomposition_similarPhysical_jointMixedMPO (M := fun y x ↦ M a x y) hR x
      (h₀.metricAdjoint hspan₀ hD₀ m₀ hA₀ a x) (h₁.metricAdjoint hspan₁ hD₁ m₁ hA₁ a x) γ
  -- the endpoints embed
  let emb₀ := (multiBlockFusionEndpointEmbedding_jointMixedMPO_left A₀ O₀ O₁ WF₀ WF₁
    VA₀ VA₁ WA₀ WA₁).similarPhysical hR.inv_mul hR.mul_embeddingLeft
  let emb₁ := (multiBlockFusionEndpointEmbedding_jointMixedMPO_right A₁ O₀ O₁ WF₀ WF₁
    VA₀ VA₁ WA₀ WA₁).similarPhysical hR.inv_mul hR.mul_embeddingRight
  have hE₀ : ActsWithAdjoint J M
      fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (A₀ x) := by
    refine h₀.of_embedding (Nf' := fun _ _ _ ↦ 0) (WF₀' := fun _ _ _ ↦ Fin.elim0)
      (WF' := fun _ _ _ μ ↦ mixedEndpointMPOFusionSynthesis μ.elim0 μ.elim0) emb₀ ?_
    simp only [J, hadj]
    exact (multiBlockFusionEndpointEmbedding_jointMixedMPO_left (M := fun a y x ↦ M a x y)
      A₀ _ _ _ (fun _ _ _ ↦ Fin.elim0) _ _ _ _).similarPhysical hR.inv_mul hR.mul_embeddingLeft
  have hE₁ : ActsWithAdjoint J M
      fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (A₁ x) := by
    refine h₁.of_embedding (Nf' := fun _ _ _ ↦ 0) (WF₀' := fun _ _ _ ↦ Fin.elim0)
      (WF' := fun _ _ _ μ ↦ mixedEndpointMPOFusionSynthesis μ.elim0 μ.elim0) emb₁ ?_
    simp only [J, hadj]
    exact (multiBlockFusionEndpointEmbedding_jointMixedMPO_right (M := fun a y x ↦ M a x y)
      A₁ _ _ (fun _ _ _ ↦ Fin.elim0) _ _ _ _ _).similarPhysical hR.inv_mul hR.mul_embeddingRight
  obtain ⟨P, hP⟩ := exists_mixed_groundPath hR hs hspan₀ hspan₁ hD₀ hD₁ hmid hE₀ hE₁
  have hret₀ a x y μ : VA₀ a x y μ * WA₀ a x y μ = 1 := (hA₀ a x).retract ⟨y, μ⟩
  have hret₁ a x y μ : VA₁ a x y μ * WA₁ a x y μ = 1 := (hA₁ a x).retract ⟨y, μ⟩
  have horth₀ a x y μ ν (h : μ ≠ ν) : VA₀ a x y μ * WA₀ a x y ν = 0 :=
    (hA₀ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ fun he ↦ h (by cases he; rfl)
  have horth₁ a x y μ ν (h : μ ≠ ν) : VA₁ a x y μ * WA₁ a x y ν = 0 :=
    (hA₁ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ fun he ↦ h (by cases he; rfl)
  exact ⟨_, fun a ↦ χ₀ a + χ₁ a, fun a ↦ Nat.add_pos_left (hχ₀ a) _, J,
    fun a ↦ MPOTensor.isNormal_similarPhysical hR.inv_mul
      (isNormal_jointMixedMPO_of_isNormal (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) hD₀ hD₁
        (hM a) (hnormal₀ a) (hnormal₁ a) (hret₀ a) (hret₁ a) (horth₀ a) (horth₁ a)),
    fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ), WF, fun a b ↦
      (isBiorthogonalDecomposition_jointMixedMPO_fusion O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁
        WA₁ hF₀ hA₀ hF₁ hA₁ hspan₀ hspan₁ hD₀ hD₁ a b (hL a b)).mulTensor_similarPhysical
        hR.inv_mul,
    satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis hFmove₀ hFmove₁,
    _, _, ⟨emb₀⟩, ⟨emb₁⟩, P, hP⟩

/-- **Classification of phases.** Two block-injective tensors with matrix product operator
symmetries of one fusion ring and one `F`-symbol, whose unit fixes every block, are in the same
symmetric phase if and only if their action associators agree up to a permutation of the blocks
and a change of basis of the action multiplicity spaces.
Source: arXiv:2203.12563, Section 5, lines 1240–1331 and 1551–1777. -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_of_isFusionRing
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hs : 0 < s) (hspan₀ : WordTupleSpanTop A₀ 1) (hspan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (hχ₀ : ∀ a, 0 < χ₀ a) (hχ₁ : ∀ a, 0 < χ₁ a)
    {VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F)
    (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)
    (hnormal₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hnormal₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hdual₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual)
    (hdual₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual)
    (hunit₀ : ∀ x y, M₀ e x y = if x = y then 1 else 0)
    (hunit₁ : ∀ x y, M₁ e x y = if x = y then 1 else 0) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  have hM₀ : MPOTensor.IsNIMRep Nf M₀ := MPOTensor.isNIMRep_of_periodic_expansions_of_isNormal
    (MPOTensor.isMPOFusionAlgebra_of_biorthogonalDecompositions VF₀ WF₀ hF₀)
    (MPOTensor.isMPOSymmetricFamily_of_biorthogonalDecompositions VA₀ WA₀ hA₀)
    (fun x ↦ (hspan₀.isInjective_one x).isNormal) hD₀ (hspan₀.blocksNotGaugePhaseEquiv hD₀)
  have hM₁ : MPOTensor.IsNIMRep Nf M₁ := MPOTensor.isNIMRep_of_periodic_expansions_of_isNormal
    (MPOTensor.isMPOFusionAlgebra_of_biorthogonalDecompositions VF₁ WF₁ hF₁)
    (MPOTensor.isMPOSymmetricFamily_of_biorthogonalDecompositions VA₁ WA₁ hA₁)
    (fun x ↦ (hspan₁.isInjective_one x).isNormal) hD₁ (hspan₁.blocksNotGaugePhaseEquiv hD₁)
  have h₀ := actsWithAdjoint_of_isFusionRing hN hM₀ hunit₀ hdual₀ hnormal₀ hχ₀ hspan₀ hD₀ hA₀
  have h₁ := actsWithAdjoint_of_isFusionRing hN hM₁ hunit₁ hdual₁ hnormal₁ hχ₁ hspan₁ hD₁ hA₁
  refine ⟨fun h ↦ h.actionLMatrixPermGaugeEquiv_of_isFusionRing hs hD₀ hD₁ hspan₀ hspan₁ hA₀ hA₁
    hN hunit₀, ?_⟩
  rintro ⟨σ, rfl, hG⟩
  have hA₁σ a x := isBiorthogonalDecomposition_reindexBlocks σ (hA₁ a) x
  obtain ⟨VA₁', WA₁', hA₁', hL⟩ := exists_regauged_actionLMatrix_eq_of_gaugeEquiv hA₁σ hG
  have h₁σ : ActsWithAdjoint O₁ (fun a x y ↦ M₁ a (σ x) (σ y)) fun x ↦ A₁ (σ x) := by
    obtain ⟨-, V', W', hA'⟩ := h₁
    exact ⟨⟨_, _, hA₁'⟩, fun a x y ↦ V' a (σ x) (σ y), fun a x y ↦ W' a (σ x) (σ y), fun a x ↦
      isBiorthogonalDecomposition_reindexBlocks (M := fun x y ↦ M₁ a y x) σ (hA' a) x⟩
  refine .of_reindex_right σ ?_
  exact isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_actionLMatrix_eq
    hs hspan₀ (wordTupleSpanTop_reindexBlocks σ hspan₁) hD₀ (fun x ↦ hD₁ (σ x)) hχ₀
    hF₀ hA₀ hF₁ hA₁' hFmove₀ hFmove₁ hnormal₀ hnormal₁
    (fun a ↦ (hM₀.exists_pos hN hunit₀ a ⟨0, hs⟩).imp fun x hx ↦ ⟨_, hx⟩) h₀ h₁σ hL

end Endpoints

end MPSTensor.MPOSymmetry
