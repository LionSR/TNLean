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
Their open and periodic sums then commute with \(U^{\otimes N}\), because
the sum of the translates of a symmetric local term is symmetric.

These are consequences of Schuch--Pérez-García--Cirac, arXiv:1010.3732,
lines 645--676, with the invariance of the original local space and the
commutation of the positive factor as explicit hypotheses. Both hypotheses are
derived from symmetry of the state up to a phase, for one or several jointly
injective blocks in the printed normalization, in
`TNLean.MPS.ParentHamiltonian.Deformation.BlockIsometricDeformationSymmetry`.
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker BigOperators MatrixOrder ComplexOrder

namespace MPSTensor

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

end MPSTensor
