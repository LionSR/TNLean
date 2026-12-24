/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalDeformation
public import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
public import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
public import QICLean.Spectral.Gap.PositiveComparisonGap
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
public import TNLean.MPS.Operator.Interaction.PhysicalGibbsEmbedding

/-!
# Symmetry of canonical MPS parent Hamiltonians

An exact physical covariance of a tensor, up to invertible virtual gauge,
preserves every finite-window MPS ground space. A unitary physical action
therefore commutes with the canonical parent projection.

Source: arXiv:1010.3732, Section II.F.2 and Appendix A.

The commutation is stated for the matrix of the canonical parent projection
(`parentInteraction_matrix_commute_blockKron`) and, in the last section, for the terms and
the Hamiltonian of the parent interaction on the ring (`parentRingInteraction`).
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker

open ManyBody

namespace MPSTensor

/-- If physical rotation is an invertible virtual gauge change, the
finite-window ground space is invariant under the tensor power of the
physical rotation. Source: arXiv:1010.3732, Section II.F.2. -/
theorem map_groundSpace_invariant_of_gauge_covariance {d D : ℕ}
    (A : MPSTensor d D) (U : Matrix (Fin d) (Fin d) ℂ)
    (hCov : GaugeEquiv A (rotatePhysical U A)) (L : ℕ) :
    ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map (Matrix.toEuclideanLin
        (Matrix.piKronecker fun _ : Fin L ↦ U)) =
      ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  rw [← map_groundSpace_rotatePhysical]
  rw [← hCov.groundSpace_eq L]

/-- A local matrix placed on the window of `L` consecutive sites starting at
`i` (`ManyBody.placeAlong` along `ManyBody.ringWindow`) commutes with the
global on-site tensor power whenever it commutes with the corresponding local
tensor power. Source: arXiv:1010.3732, Section II.F.2. -/
theorem placeAlong_ringWindow_commute_blockKron {d N : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (L : ℕ) (hLN : L ≤ N)
    (i : Fin N) (K : Matrix (Cfg d L) (Cfg d L) ℂ)
    (hcomm : Commute K (Matrix.piKronecker fun _ : Fin L ↦ U)) :
    Commute (placeAlong (X := fun _ ↦ Fin d) (ringWindow hLN i) K)
      (Matrix.piKronecker fun _ : Fin N ↦ U) := by
  let e := MPOTensor.windowComplementEquiv (d := d) L N hLN i
  apply (commute_iff_eq _ _).2
  apply (Matrix.reindex e e).injective
  change (Matrix.reindexLinearEquiv ℂ ℂ e e)
      (placeAlong (X := fun _ ↦ Fin d) (ringWindow hLN i) K *
        (Matrix.piKronecker fun _ : Fin N ↦ U)) =
    (Matrix.reindexLinearEquiv ℂ ℂ e e)
      ((Matrix.piKronecker fun _ : Fin N ↦ U) *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow hLN i) K)
  rw [← Matrix.reindexLinearEquiv_mul ℂ ℂ e e e,
    ← Matrix.reindexLinearEquiv_mul ℂ ℂ e e e]
  simp only [Matrix.coe_reindexLinearEquiv, e]
  rw [MPOTensor.reindex_placeAlong_ringWindow_windowComplement,
    MPOTensor.reindex_piKronecker_windowComplement]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simpa only [Matrix.one_mul, Matrix.mul_one] using congrArg
    (fun H : Matrix (Cfg d L) (Cfg d L) ℂ ↦
      H ⊗ₖ (Matrix.piKronecker fun _ : Fin (N - L) ↦ U)) hcomm.eq

/-- Summing the translates around a ring of an on-site symmetric local interaction preserves its
on-site symmetry; on a ring shorter than the range the sum is zero. Unitarity is not needed for
this algebraic identity. Source context: arXiv:1010.3732, Sections II.C.2 and II.F.2;
lines 672--676. -/
theorem hamiltonian_translationInvariant_commute_blockKron {d R N : ℕ} [NeZero N]
    (U : Matrix (Fin d) (Fin d) ℂ) (A : MPOTensor.ChainOperator d R)
    (hA : Commute A (Matrix.piKronecker fun _ : Fin R ↦ U)) :
    Commute (ManyBody.Interaction.translationInvariant N A).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U) :=
  Commute.sum_left _ _ _ fun i _ ↦
    ManyBody.Interaction.forall_translationInvariant_term
      (P := fun M ↦ Commute M (Matrix.piKronecker fun _ : Fin N ↦ U)) (Commute.zero_left _)
      (fun hk i ↦ placeAlong_ringWindow_commute_blockKron U R hk i A hA) i

/-- A unitary on-site action preserving the supplied local ground space commutes with the matrix
of its canonical parent projection.
Source: arXiv:1010.3732, lines 672--676; invariance of the local space is
supplied explicitly where required. -/
theorem toMatrix'_parentInteraction_commute_blockKron_of_invariant {d D : ℕ}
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

/-- The canonical parent matrix commutes with the finite-window physical
symmetry. Source: arXiv:1010.3732, Section II.F.2. -/
theorem parentInteraction_matrix_commute_blockKron {d D : ℕ}
    (A : MPSTensor d D) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hCov : GaugeEquiv A (rotatePhysical U A)) (L : ℕ) :
    Commute (LinearMap.toMatrix' (parentInteraction A L))
      (Matrix.piKronecker fun _ : Fin L ↦ U) :=
  toMatrix'_parentInteraction_commute_blockKron_of_invariant A U hU L
    (map_groundSpace_invariant_of_gauge_covariance A U hCov L)

/-! ### The parent interaction on the ring -/

section RingInteraction

/-- Every cyclic translate of the canonical parent interaction commutes with
the on-site physical symmetry. Source: arXiv:1010.3732, Section II.F.2. -/
theorem commute_parentRingInteraction_term_blockKron {d D N : ℕ}
    (A : MPSTensor d D) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hCov : GaugeEquiv A (rotatePhysical U A))
    {L : ℕ} (hLN : L ≤ N) (i : Fin N) :
    haveI : NeZero N := NeZero.of_pos i.pos;
    Commute ((parentRingInteraction A L N).term i)
      (Matrix.piKronecker fun _ : Fin N ↦ U) := by
  have : NeZero N := NeZero.of_pos i.pos
  rw [ManyBody.Interaction.translationInvariant_term_of_le _ hLN i]
  exact placeAlong_ringWindow_commute_blockKron U L hLN i
    (LinearMap.toMatrix' (parentInteraction A L))
    (parentInteraction_matrix_commute_blockKron A U hU hCov L)

/-- On every periodic chain at least as long as the interaction range, the
canonical parent Hamiltonian commutes with the on-site tensor power.
Source: arXiv:1010.3732, Section II.F.2 and Appendix A. -/
theorem commute_hamiltonian_parentRingInteraction_blockKron {d D N : ℕ} [NeZero N]
    (A : MPSTensor d D) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hCov : GaugeEquiv A (rotatePhysical U A))
    {L : ℕ} (hLN : L ≤ N) :
    Commute (parentRingInteraction A L N).hamiltonian
      (Matrix.piKronecker fun _ : Fin N ↦ U) :=
  Commute.sum_left _ _ _ fun i _ ↦
    commute_parentRingInteraction_term_blockKron A U hU hCov hLN i

end RingInteraction

end MPSTensor
