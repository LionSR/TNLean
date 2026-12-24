/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import TNLean.MPS.ParentHamiltonian.Deformation.IsometricDeformationCovariance
public import TNLean.MPS.Transfer.Correlation.EntanglementSpectrum
public import TNLean.Tactic.MatrixReciprocalSmul
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
public import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
public import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
public import QICLean.Spectral.Gap.PositiveComparisonGap
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
public import TNLean.MPS.ParentHamiltonian.Deformation.ParentHamiltonianSymmetry
public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse

/-!
# Parent-Hamiltonian symmetry along the constructed polar deformation

Let \(P=QW\) be the joint left polar decomposition of a block family,
with the positive factor extended by the identity outside its physical
support. Suppose that a physical unitary \(U\) commutes with \(Q\) and
preserves the original two-site MPS space. Then the canonical parent
projections and the inverse-conjugated positive interactions along
\(P_\gamma=(\gamma Q+(1-\gamma)I)W\) commute with \(U^{\otimes2}\).
Their open and periodic sums commute with \(U^{\otimes N}\) for every
\(N\geq2\).

These are consequences of Schuch--Pérez-García--Cirac, arXiv:1010.3732,
lines 645--676, stated first with the invariance of the original local space
and the commutation of the positive factor as explicit hypotheses. The
single-block section also derives a unitary virtual action, polar covariance,
and both parent-symmetry hypotheses from exact state symmetry for a one-site
injective tensor in the dual unital canonical orientation
\(\sum_i A_i A_i^\dagger=I\) (without imposing a faithful adjoint fixed point
as an extra hypothesis). For the printed trace-preserving normalization
\(\sum_i A_i^\dagger A_i=I\) (\(\operatorname{tr}_{\mathrm{left}}(P^\dagger P)=I\)
in the coordinates \(P_{i,(a,b)}=A_i(a,b)\)), one or several jointly injective
blocks under symmetry up to a phase are treated in
`TNLean.MPS.ParentHamiltonian.Deformation.BlockIsometricDeformationSymmetry`.

**Scope restriction (exact vector symmetry, unital single block):** The
single-block derived statements here assume that the tensor is one-site
injective in the unital canonical orientation and that its matrix product
vectors are invariant, not only invariant up to a phase. Symmetry up to a phase
is derived for one or several blocks in the printed trace-preserving
normalization in
`TNLean.MPS.ParentHamiltonian.Deformation.BlockIsometricDeformationSymmetry`;
see docs/paper-gaps/spc11_isometric_symmetry_unitary_virtual.tex
(https://sirui-lu.com/TNLean/paper-gaps/spc11_isometric_symmetry_unitary_virtual.pdf).
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker BigOperators MatrixOrder ComplexOrder

namespace MPSTensor

section SingleBlockUnitalCovariance

variable {G : Type*} [Monoid G] {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Exact on-site symmetry of an injective unital-normalized tensor admits
unitary virtual conjugations. Source: arXiv:1010.3732, lines 652--660.
The faithful adjoint fixed point needed to normalize the gauge is derived. -/
theorem exists_unitary_virtual_of_isOnSiteSymmetric [NeZero D]
    (A : MPTensor α (Fin D)) (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix α α ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup α ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) :
    ∃ V : Matrix (Fin D) (Fin D) ℂ,
      V ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
      ∀ i, twistedTensor A U g i = V * A i * Vᴴ := by
  obtain ⟨Λ, hΛ, hΛfix⟩ := exists_posDef_adjoint_fixedPoint_of_isInjective_unital hA hNorm
  obtain ⟨X, hX⟩ := gaugeEquiv_twistedTensor_of_injective A hA U hSymm g
  obtain ⟨V, hVV, hVV', -, c, hc, hXV⟩ :=
    exists_unitary_gauge_of_symmetry hA hNorm hΛ hΛfix
      (by simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (hU g))
      one_ne_zero (fun i => by simpa only [one_smul, twistedTensor] using hX i)
  have hInv : (↑X⁻¹ : Matrix (Fin D) (Fin D) ℂ) = c⁻¹ • Vᴴ := by
    apply Units.inv_eq_of_mul_eq_one_left
    simp (disch := exact hc) only [hXV, matrix_reciprocal_smul, hVV']
  refine ⟨V, Matrix.mem_unitaryGroup_iff.mpr (by
    simpa only [Matrix.star_eq_conjTranspose] using hVV), ?_⟩
  simpa (disch := exact hc) only [hXV, hInv, matrix_reciprocal_smul] using hX

private def singletonEntryEquiv (D : ℕ) :
    BlockEntryIndex (fun _ : Fin 1 => D) ≃ Fin D × Fin D where
  toFun := fun p => p.2
  invFun := fun p => ⟨0, p⟩
  left_inv := fun _ => Sigma.ext (Subsingleton.elim _ _) HEq.rfl
  right_inv := fun _ => rfl

private noncomputable def singletonVirtualAction (V : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (BlockEntryIndex (fun _ : Fin 1 => D))
      (BlockEntryIndex (fun _ : Fin 1 => D)) ℂ :=
  Matrix.reindex (singletonEntryEquiv D).symm (singletonEntryEquiv D).symm (Vᵀ ⊗ₖ Vᴴ)

private theorem singletonVirtualAction_mem_unitaryGroup
    (V : Matrix (Fin D) (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    singletonVirtualAction V ∈ Matrix.unitaryGroup
      (BlockEntryIndex (fun _ : Fin 1 => D)) ℂ :=
  Matrix.reindex_mem_unitaryGroup _ _ (Matrix.kronecker_mem_unitary
    (Matrix.transpose_mem_unitaryGroup_iff.mpr hV) (Unitary.star_mem hV))

omit [DecidableEq α] in
private theorem blockPhysicalMatrix_singleton_covariance
    (A : MPTensor α (Fin D)) (u : Matrix α α ℂ)
    (V : Matrix (Fin D) (Fin D) ℂ)
    (hCov : ∀ i, rotatePhysical u A i = V * A i * Vᴴ) :
    u * blockPhysicalMatrix (fun _ : Fin 1 => A) =
      blockPhysicalMatrix (fun _ : Fin 1 => A) * singletonVirtualAction V := by
  ext i p
  have hvec := congrFun (Matrix.vec_vecMul_kronecker Vᴴ (A i)ᵀ Vᵀ) p.2
  simp only [← Matrix.transpose_mul, Matrix.vec,
    Matrix.transpose_apply] at hvec
  have hlocal : rotatePhysical u A i p.2.1 p.2.2 =
      ((A i)ᵀ.vec ᵥ* (Vᵀ ⊗ₖ Vᴴ)) p.2 :=
    (congrFun (congrFun (hCov i) p.2.1) p.2.2).trans
      (by simpa only [Matrix.mul_assoc] using hvec.symm)
  simpa [Matrix.mul_apply, blockPhysicalMatrix, singletonVirtualAction,
    Matrix.reindex_apply, singletonEntryEquiv, Matrix.vecMul, dotProduct,
    Fintype.sum_sigma, Fintype.sum_prod_type, rotatePhysical, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul] using hlocal

/-- A unital-normalized injective tensor with exact on-site symmetry has
unitary covariance on its joint physical map. Source: arXiv:1010.3732,
lines 652--660, in the already-blocked single-block case. -/
theorem exists_blockPhysicalMatrix_unitary_covariance_of_isOnSiteSymmetric [NeZero D]
    (A : MPTensor α (Fin D)) (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix α α ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup α ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) :
    ∃ X : Matrix (BlockEntryIndex (fun _ : Fin 1 => D))
        (BlockEntryIndex (fun _ : Fin 1 => D)) ℂ,
      X ∈ Matrix.unitaryGroup (BlockEntryIndex (fun _ : Fin 1 => D)) ℂ ∧
      U g * blockPhysicalMatrix (fun _ : Fin 1 => A) =
        blockPhysicalMatrix (fun _ : Fin 1 => A) * X := by
  exact (exists_unitary_virtual_of_isOnSiteSymmetric A hA hNorm U hU hSymm g).elim
    fun V hV => ⟨singletonVirtualAction V,
      singletonVirtualAction_mem_unitaryGroup V hV.1,
      blockPhysicalMatrix_singleton_covariance A (U g) V hV.2⟩

/-- The positive factor of the constructed polar deformation commutes with
an exact on-site symmetry of an injective unital-normalized tensor.
Source: arXiv:1010.3732, lines 660--676. -/
theorem commute_leftPolarPhysicalFactor_of_isOnSiteSymmetric [NeZero D]
    (A : MPTensor α (Fin D)) (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix α α ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup α ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) :
    Commute (U g) (leftPolarPhysicalFactor (fun _ : Fin 1 => A)) := by
  exact (exists_blockPhysicalMatrix_unitary_covariance_of_isOnSiteSymmetric
    A hA hNorm U hU hSymm g).elim fun X hX =>
      commute_leftPolarPhysicalFactor_of_unitary_covariance
        (fun _ : Fin 1 => A) (U g) X (hU g) hX.1 hX.2

/-- A virtual unitary derived from exact on-site symmetry intertwines the
entire constructed single-block isometric deformation. Source:
arXiv:1010.3732, lines 672--676. The same virtual unitary works at every
parameter; no adjoint fixed point is supplied as a hypothesis. -/
theorem exists_isometricDeformationBlocks_unitary_covariance_of_isOnSiteSymmetric
    [NeZero D] (A : MPTensor α (Fin D)) (hA : Kraus.IsInjective A)
    (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix α α ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup α ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) :
    ∃ X : Matrix (BlockEntryIndex (fun _ : Fin 1 => D))
        (BlockEntryIndex (fun _ : Fin 1 => D)) ℂ,
      X ∈ Matrix.unitaryGroup (BlockEntryIndex (fun _ : Fin 1 => D)) ℂ ∧
      ∀ γ : unitInterval,
        U g * blockPhysicalMatrix (isometricDeformationBlocks (fun _ : Fin 1 => A) γ) =
          blockPhysicalMatrix (isometricDeformationBlocks (fun _ : Fin 1 => A) γ) * X := by
  exact (exists_blockPhysicalMatrix_unitary_covariance_of_isOnSiteSymmetric
    A hA hNorm U hU hSymm g).elim fun X hX => ⟨X, hX.1,
      fun γ => blockPhysicalMatrix_isometricDeformationBlocks_covariance
        (fun _ : Fin 1 => A) (U g) X (hU g) hX.1 hX.2 γ⟩

end SingleBlockUnitalCovariance

variable {d D : ℕ}

/-- Commuting physical matrices give commuting operators on every finite chain.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem blockKron_commute {U Q : Matrix (Fin d) (Fin d) ℂ}
    (h : Commute U Q) (L : ℕ) :
    Commute (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U))
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ Q)) := by
  apply (commute_iff_eq _ _).2
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  simp only [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, Matrix.piKronecker_mul, h.eq]

/-- A unitary on-site action preserving the supplied local ground space commutes with the matrix
of its canonical parent projection.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem toMatrix'_parentInteraction_commute_blockKron_of_invariant
    (A : MPSTensor d D) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (L : ℕ)
    (hInv : ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
        (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
      ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    Commute (LinearMap.toMatrix' (parentInteraction A L))
      (Matrix.piKronecker fun _ : Fin L ↦ U) := by
  refine Commute.of_map (Matrix.toLpLinAlgEquiv 2).injective ?_
  change Commute (Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction A L)))
    (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U))
  rw [toEuclideanLin_toMatrix'_parentInteraction]
  let T := Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)
  let G := ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)
  have hadj : T.adjoint ∘ₗ T = 1 := by
    apply LinearMap.ext
    intro v
    change T.adjoint (T v) = v
    dsimp only [T]
    have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_piKronecker,
      toEuclideanLin_blockKron_mul_apply, hU', Matrix.piKronecker_one]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hinner (x y : EuclideanSpace ℂ (Cfg d L)) : inner ℂ (T x) (T y) = inner ℂ x y := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hadj, one_apply_eq_self]
  let I := T.isometryOfInner hinner
  have hG : G.map I.toLinearMap = G := by
    simpa only [I, LinearMap.isometryOfInner_toLinearMap] using hInv
  let : G.HasOrthogonalProjection := inferInstance
  let : (G.map I.toLinearMap).HasOrthogonalProjection := by rw [hG]; infer_instance
  have hproj (v : EuclideanSpace ℂ (Cfg d L)) :
      T (G.starProjection v) = G.starProjection (T v) := by
    have h := I.map_starProjection G v
    have h' : I (G.starProjection v) = G.starProjection (I v) := by
      simpa only [hG] using h
    exact h'
  apply LinearMap.ext
  intro v
  change (Gᗮ).starProjection (T v) = T ((Gᗮ).starProjection v)
  rw [Submodule.starProjection_orthogonal]
  simp only [sub_apply, ContinuousLinearMap.id_apply]
  rw [map_sub, hproj]

/-- A commuting physical rotation transports invariance of the local MPS space.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem map_groundSpace_invariant_rotatePhysical_of_commute
    (A : MPSTensor d D) (U Q : Matrix (Fin d) (Fin d) ℂ) (hComm : Commute U Q)
    (L : ℕ) (hInv : ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
        (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
      ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    ((groundSpace (rotatePhysical Q A) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
        ((groundSpace (rotatePhysical Q A) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  rw [map_groundSpace_rotatePhysical, ← Submodule.map_comp]
  rw [← Module.End.mul_eq_comp, (blockKron_commute hComm L).eq,
    Module.End.mul_eq_comp, Submodule.map_comp, hInv]

private theorem commute_matrix_inv_of_isUnit {U Q : Matrix (Fin d) (Fin d) ℂ}
    (hQ : IsUnit Q) (hComm : Commute U Q) : Commute U Q⁻¹ := by
  rcases hQ with ⟨q, rfl⟩
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using
    Commute.units_inv_right hComm

/-- An invertible commuting physical rotation preserves and reflects invariance of the local MPS
space.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem map_groundSpace_invariant_rotatePhysical_iff_of_commute
    (A : MPSTensor d D) (U Q : Matrix (Fin d) (Fin d) ℂ) (hQ : IsUnit Q)
    (hComm : Commute U Q) (L : ℕ) :
    (((groundSpace (rotatePhysical Q A) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
        ((groundSpace (rotatePhysical Q A) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) ↔
      (((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
          (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
        ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) := by
  constructor
  · intro hInv
    simpa only [rotatePhysical_rotatePhysical,
      Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQ),
      rotatePhysical_one] using
        map_groundSpace_invariant_rotatePhysical_of_commute (rotatePhysical Q A) U Q⁻¹
          (commute_matrix_inv_of_isUnit hQ hComm) L hInv
  · exact map_groundSpace_invariant_rotatePhysical_of_commute A U Q hComm L

private theorem placeAlong_chainWindow_commute_blockKron {R N : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (a : ℕ) (ha : a + R ≤ N)
    (K : Matrix (Cfg d R) (Cfg d R) ℂ) (hK : Commute K (Matrix.piKronecker fun _ : Fin R ↦ U)) :
    Commute (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a ha) K)
      (Matrix.piKronecker fun _ : Fin N ↦ U) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine (commute_iff_eq _ _).2 (Matrix.ext fun σ τ ↦ ?_)
    obtain rfl : σ = default := Subsingleton.elim _ _
    obtain rfl : τ = default := Subsingleton.elim _ _
    simp only [Matrix.mul_apply, Fintype.sum_unique, mul_comm]
  by_cases haN : a < N
  · have hw : ManyBody.chainWindow a ha = ManyBody.ringWindow (by omega) ⟨a, haN⟩ :=
      Function.Embedding.ext fun j ↦ Fin.ext (by
        have hj : a + j.val < N := by have := j.isLt; omega
        simp only [ManyBody.val_chainWindow, ManyBody.ringWindow_apply, Fin.val_add,
          Fin.val_castLE, Nat.mod_eq_of_lt hj])
    rw [hw]
    exact placeAlong_ringWindow_commute_blockKron U R _ _ K hK
  · obtain rfl : R = 0 := by omega
    have hw : ManyBody.chainWindow a ha = ManyBody.ringWindow (by omega) ⟨0, hN⟩ :=
      Function.Embedding.ext fun j ↦ j.elim0
    rw [hw]
    exact placeAlong_ringWindow_commute_blockKron U 0 _ _ K hK

/-- The Hamiltonian of the translates on the open chain of a local matrix commuting with the
on-site action commutes with the global on-site action.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem hamiltonian_chainTranslates_commute_blockKron {R : ℕ}
    (h : Matrix (Cfg d R) (Cfg d R) ℂ) (U : Matrix (Fin d) (Fin d) ℂ) (N : ℕ)
    (hComm : Commute h (Matrix.piKronecker fun _ : Fin R ↦ U)) :
    Commute (ManyBody.Interaction.chainTranslates R N h).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U) :=
  Commute.sum_left _ _ _ fun i _ ↦
    placeAlong_chainWindow_commute_blockKron U i.val (by omega) h hComm

/-- Inverse conjugation by a commuting invertible Hermitian physical matrix preserves the
symmetry of a local interaction.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem deformedInteraction_commute_blockKron
    (Q U : Matrix (Fin d) (Fin d) ℂ) (hQ : Q.IsHermitian) (hUnit : IsUnit Q)
    (hQU : Commute U Q) (L : ℕ) (h : Matrix (Cfg d L) (Cfg d L) ℂ)
    (hComm : Commute h (Matrix.piKronecker fun _ : Fin L ↦ U)) :
    Commute (deformedInteraction L Q h) (Matrix.piKronecker fun _ : Fin L ↦ U) := by
  have hc : Commute (Matrix.piKronecker fun _ : Fin L ↦ U)
      (Matrix.piKronecker fun _ : Fin L ↦ Q⁻¹) := by
    rw [commute_iff_eq, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
      (commute_matrix_inv_of_isUnit hUnit hQU).eq]
  rw [deformedInteraction, hQ.inv]
  exact (hc.symm.mul_left hComm).mul_left hc.symm

variable {r : ℕ} {dim : Fin r → ℕ}

/-- Supplied invariance of the original local space passes to its joint left polar blocks when
the positive factor commutes with the physical action.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem map_groundSpace_invariant_leftPolarBlocks
    (A : (j : Fin r) → MPSTensor d (dim j)) (U : Matrix (Fin d) (Fin d) ℂ)
    (hComm : Commute U (leftPolarPhysicalFactor A)) (L : ℕ)
    (hInv : ((groundSpace (toTensorFromBlocks (fun _ => 1) A) L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) A) L).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) :
    (((groundSpace (toTensorFromBlocks (fun _ => 1) (leftPolarBlocks A)) L).map (WithLp.linearEquiv
        2 ℂ _).symm.toLinearMap)).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) (leftPolarBlocks A)) L).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  apply (map_groundSpace_invariant_rotatePhysical_iff_of_commute
    (toTensorFromBlocks (fun _ => 1) (leftPolarBlocks A)) U (leftPolarPhysicalFactor A)
      (leftPolarPhysicalFactor_posDef A).isUnit hComm L).mp
  simpa only [rotatePhysical_toTensorFromBlocks,
    rotatePhysical_leftPolarPhysicalFactor_leftPolarBlocks] using hInv

/-- Supplied invariance of the original local space persists throughout the constructed
isometric deformation when its positive factor commutes with the physical action.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem map_groundSpace_invariant_isometricDeformationBlocks
    (A : (j : Fin r) → MPSTensor d (dim j)) (U : Matrix (Fin d) (Fin d) ℂ)
    (hComm : Commute U (leftPolarPhysicalFactor A)) (L : ℕ)
    (hInv : ((groundSpace (toTensorFromBlocks (fun _ => 1) A) L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) A) L).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) (γ : unitInterval) :
    (((groundSpace (toTensorFromBlocks (fun _ => 1) (isometricDeformationBlocks A γ)) L).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) (isometricDeformationBlocks A γ)) L).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  unfold isometricDeformationBlocks
  simpa only [rotatePhysical_toTensorFromBlocks] using
    map_groundSpace_invariant_rotatePhysical_of_commute
      (toTensorFromBlocks (fun _ => 1) (leftPolarBlocks A)) U
      (positivePhysicalDeformation (leftPolarPhysicalFactor A) γ)
      (commute_positivePhysicalDeformation U _ hComm γ) L
      (map_groundSpace_invariant_leftPolarBlocks A U hComm L hInv)

/-- The source inverse-conjugated positive interactions along the constructed deformation retain
a supplied symmetry of the original two-site space.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem isometricDeformationInteraction_commute
    (A : (j : Fin r) → MPSTensor d (dim j)) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hComm : Commute U (leftPolarPhysicalFactor A))
    (hInv : ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin 2 ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) (γ : unitInterval) :
    Commute (isometricDeformationInteraction A γ) (Matrix.piKronecker fun _ : Fin 2 ↦ U) := by
  exact deformedInteraction_commute_blockKron _ U
    (positivePhysicalDeformation_posDef _ (leftPolarPhysicalFactor_posDef A) γ).isHermitian
    (positivePhysicalDeformation_isUnit _ (leftPolarPhysicalFactor_posDef A) γ)
    (commute_positivePhysicalDeformation U _ hComm γ) 2 _
    (toMatrix'_parentInteraction_commute_blockKron_of_invariant _ U hU 2
      (map_groundSpace_invariant_leftPolarBlocks A U hComm 2 hInv))

/-- The periodic sums of the source positive interactions along the constructed deformation
retain a supplied symmetry on every ring of length at least two.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem isometricDeformation_hamiltonian_translationInvariant_commute
    (A : (j : Fin r) → MPSTensor d (dim j)) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hComm : Commute U (leftPolarPhysicalFactor A))
    (hInv : ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin 2 ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap))
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (ManyBody.Interaction.translationInvariant N
        (isometricDeformationInteraction A γ)).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U) :=
  haveI : NeZero N := ⟨by omega⟩
  hamiltonian_translationInvariant_commute_blockKron U _
    (isometricDeformationInteraction_commute A U hU hComm hInv γ)

/-- The open sums of the source positive interactions along the constructed deformation retain a
supplied symmetry on every chain of length at least two.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem isometricDeformation_hamiltonian_chainTranslates_commute
    (A : (j : Fin r) → MPSTensor d (dim j)) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hComm : Commute U (leftPolarPhysicalFactor A))
    (hInv : ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin 2 ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap))
    (γ : unitInterval) (N : ℕ) :
    Commute (ManyBody.Interaction.chainTranslates 2 N
        (isometricDeformationInteraction A γ)).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U) :=
  hamiltonian_chainTranslates_commute_blockKron _ U N
    (isometricDeformationInteraction_commute A U hU hComm hInv γ)

variable {G : Type*} [Monoid G]

/-- Exact on-site symmetry of an injective tensor preserves every local space of its singleton
block assembly.
Source: arXiv:1010.3732, lines 645--676, in the already-blocked
single injective case in the unital canonical orientation. -/
theorem map_groundSpace_singletonBlocks_invariant_of_isOnSiteSymmetric
    (A : MPSTensor d D) (hA : Kraus.IsInjective A)
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (hSymm : IsOnSiteSymmetric A U)
    (g : G) (L : ℕ) :
    (((groundSpace (toTensorFromBlocks (fun _ : Fin 1 => 1) (fun _ : Fin 1 => A)) L).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L ↦ U g)) =
        ((groundSpace (toTensorFromBlocks (fun _ : Fin 1 => 1) (fun _ : Fin 1 => A)) L).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  have hCov : GaugeEquiv A (rotatePhysical (U g) A) :=
    gaugeEquiv_twistedTensor_of_injective A hA U hSymm g
  simpa only [map_groundSpace_toTensorFromBlocks_eq_iSup _ _
    (fun _ : Fin 1 => one_ne_zero) L, iSup_const] using
      map_groundSpace_invariant_of_gauge_covariance A (U g) hCov L

variable [NeZero D]

/-- Exact state symmetry of a normalized injective tensor persists in the inverse-conjugated
positive interaction along its constructed polar deformation.
Source: arXiv:1010.3732, lines 645--676, in the already-blocked
single injective case in the unital canonical orientation. -/
theorem isometricDeformationInteraction_commute_of_isOnSiteSymmetric
    (A : MPSTensor d D) (hA : Kraus.IsInjective A) (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) (γ : unitInterval) :
    Commute (isometricDeformationInteraction (fun _ : Fin 1 => A) γ)
      (Matrix.piKronecker fun _ : Fin 2 ↦ U g) := by
  exact isometricDeformationInteraction_commute _ (U g) (hU g)
    (commute_leftPolarPhysicalFactor_of_isOnSiteSymmetric A hA hNorm U hU hSymm g)
    (map_groundSpace_singletonBlocks_invariant_of_isOnSiteSymmetric A hA U hSymm g 2) γ

/-- Exact state symmetry of a normalized injective tensor persists in the periodic sum of
inverse-conjugated positive interactions along its constructed polar deformation.
Source: arXiv:1010.3732, lines 645--676, in the already-blocked
single injective case in the unital canonical orientation. -/
theorem isometricDeformation_hamiltonian_translationInvariant_commute_of_isOnSiteSymmetric
    (A : MPSTensor d D) (hA : Kraus.IsInjective A) (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) (γ : unitInterval)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (ManyBody.Interaction.translationInvariant N
        (isometricDeformationInteraction (fun _ : Fin 1 => A) γ)).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U g) :=
  haveI : NeZero N := ⟨by omega⟩
  hamiltonian_translationInvariant_commute_blockKron (U g) _
    (isometricDeformationInteraction_commute_of_isOnSiteSymmetric A hA hNorm U hU hSymm g γ)

/-- Exact state symmetry of a normalized injective tensor persists in the open sum of
inverse-conjugated positive interactions along its constructed polar deformation.
Source: arXiv:1010.3732, lines 645--676, in the already-blocked
single injective case in the unital canonical orientation. -/
theorem isometricDeformation_hamiltonian_chainTranslates_commute_of_isOnSiteSymmetric
    (A : MPSTensor d D) (hA : Kraus.IsInjective A) (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) (γ : unitInterval)
    (N : ℕ) :
    Commute (ManyBody.Interaction.chainTranslates 2 N
        (isometricDeformationInteraction (fun _ : Fin 1 => A) γ)).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U g) :=
  hamiltonian_chainTranslates_commute_blockKron _ (U g) N
    (isometricDeformationInteraction_commute_of_isOnSiteSymmetric A hA hNorm U hU hSymm g γ)

end MPSTensor

/-! ### The interaction Hamiltonians

The symmetry facts for the matrix of the canonical parent interaction and for the Hamiltonians
of the translates of a local matrix on the ring (`ManyBody.Interaction.translationInvariant`)
and on the open chain (`ManyBody.Interaction.chainTranslates`), in particular of the parent
interactions `parentRingInteraction` and `parentChainInteraction`. -/

namespace MPSTensor

open scoped Matrix

variable {d D : ℕ}

variable {r : ℕ} {dim : Fin r → ℕ}

/-- The matrices of the canonical two-site parent projections along the constructed deformation
retain a supplied symmetry of the original two-site space.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem toMatrix'_parentInteraction_isometricDeformation_commute
    (A : (j : Fin r) → MPSTensor d (dim j)) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hComm : Commute U (leftPolarPhysicalFactor A))
    (hInv : ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin 2 ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) (γ : unitInterval) :
    Commute (LinearMap.toMatrix' (parentInteraction
      (toTensorFromBlocks (fun _ => 1) (isometricDeformationBlocks A γ)) 2))
      (Matrix.piKronecker fun _ : Fin 2 ↦ U) :=
  toMatrix'_parentInteraction_commute_blockKron_of_invariant _ U hU 2
    (map_groundSpace_invariant_isometricDeformationBlocks A U hComm 2 hInv γ)

/-- The canonical periodic parents along the constructed deformation retain a supplied symmetry
of the original two-site space on every ring of length at least two.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem hamiltonian_parentRingInteraction_isometricDeformation_commute
    (A : (j : Fin r) → MPSTensor d (dim j)) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hComm : Commute U (leftPolarPhysicalFactor A))
    (hInv : ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin 2 ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap))
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (parentRingInteraction
        (toTensorFromBlocks (fun _ => 1) (isometricDeformationBlocks A γ)) 2 N).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U) := by
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.Interaction.hamiltonian_translationInvariant_of_le _ hN]
  exact Commute.sum_left _ _ _ fun i _ ↦ placeAlong_ringWindow_commute_blockKron U 2 hN i _
    (toMatrix'_parentInteraction_isometricDeformation_commute A U hU hComm hInv γ)

/-- The canonical open parents along the constructed deformation retain a supplied symmetry of
the original two-site space on every chain.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem hamiltonian_parentChainInteraction_isometricDeformation_commute
    (A : (j : Fin r) → MPSTensor d (dim j)) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hComm : Commute U (leftPolarPhysicalFactor A))
    (hInv : ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).map
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin 2 ↦ U)) =
        ((groundSpace (toTensorFromBlocks (fun _ => 1) A) 2).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap))
    (γ : unitInterval) (N : ℕ) :
    Commute (parentChainInteraction
      (toTensorFromBlocks (fun _ => 1) (isometricDeformationBlocks A γ)) 2 N).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U) :=
  hamiltonian_chainTranslates_commute_blockKron _ U N
    (toMatrix'_parentInteraction_isometricDeformation_commute A U hU hComm hInv γ)

variable {G : Type*} [Monoid G] [NeZero D]

/-- Exact state symmetry of a normalized injective tensor persists in the matrix of the
canonical two-site parent projection along its constructed polar deformation.
Source: arXiv:1010.3732, lines 645--676, in the already-blocked
single injective case in the unital canonical orientation. -/
theorem toMatrix'_parentInteraction_isometricDeformation_commute_of_isOnSiteSymmetric
    (A : MPSTensor d D) (hA : Kraus.IsInjective A) (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) (γ : unitInterval) :
    Commute (LinearMap.toMatrix' (parentInteraction
      (toTensorFromBlocks (fun _ : Fin 1 => 1)
        (isometricDeformationBlocks (fun _ : Fin 1 => A) γ)) 2))
      (Matrix.piKronecker fun _ : Fin 2 ↦ U g) :=
  toMatrix'_parentInteraction_isometricDeformation_commute _ (U g) (hU g)
    (commute_leftPolarPhysicalFactor_of_isOnSiteSymmetric A hA hNorm U hU hSymm g)
    (map_groundSpace_singletonBlocks_invariant_of_isOnSiteSymmetric A hA U hSymm g 2) γ

/-- Exact state symmetry of a normalized injective tensor persists in the periodic canonical
parent Hamiltonian along its constructed polar deformation.
Source: arXiv:1010.3732, lines 645--676, in the already-blocked
single injective case in the unital canonical orientation. -/
theorem hamiltonian_parentRingInteraction_isometricDeformation_commute_of_isOnSiteSymmetric
    (A : MPSTensor d D) (hA : Kraus.IsInjective A) (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) (γ : unitInterval)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (parentRingInteraction
      (toTensorFromBlocks (fun _ : Fin 1 => 1)
        (isometricDeformationBlocks (fun _ : Fin 1 => A) γ)) 2 N).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U g) := by
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.Interaction.hamiltonian_translationInvariant_of_le _ hN]
  exact Commute.sum_left _ _ _ fun i _ ↦
    placeAlong_ringWindow_commute_blockKron (U g) 2 hN i _
      (toMatrix'_parentInteraction_isometricDeformation_commute_of_isOnSiteSymmetric
        A hA hNorm U hU hSymm g γ)

/-- Exact state symmetry of a normalized injective tensor persists in the open canonical
parent Hamiltonian along its constructed polar deformation.
Source: arXiv:1010.3732, lines 645--676, in the already-blocked
single injective case in the unital canonical orientation. -/
theorem hamiltonian_parentChainInteraction_isometricDeformation_commute_of_isOnSiteSymmetric
    (A : MPSTensor d D) (hA : Kraus.IsInjective A) (hNorm : Kraus.mapLM A 1 = 1)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U) (g : G) (γ : unitInterval) (N : ℕ) :
    Commute (parentChainInteraction
      (toTensorFromBlocks (fun _ : Fin 1 => 1)
        (isometricDeformationBlocks (fun _ : Fin 1 => A) γ)) 2 N).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U g) :=
  hamiltonian_chainTranslates_commute_blockKron _ (U g) N
    (toMatrix'_parentInteraction_isometricDeformation_commute_of_isOnSiteSymmetric
      A hA hNorm U hU hSymm g γ)

end MPSTensor
