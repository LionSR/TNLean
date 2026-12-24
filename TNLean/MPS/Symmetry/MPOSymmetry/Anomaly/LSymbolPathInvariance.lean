/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.GeneralizedCocycle
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.AnomalyObstruction
import TNLean.MPS.Symmetry.Projective.ProjectivePathInvariance
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Tensor.Reduction.ReductionResidual
import TNLean.MPS.Tensor.Reduction.ReductionUniqueness

/-!
# Relative action two-cocycles and continuous cocycle paths

Every scalar two-cocycle of a finite group has its regular projective representation. Its
determinant gives a continuous nonzero cochain whose coboundary is the group-order power of
the cocycle, so endpoint class invariance follows directly from continuity of the cocycles,
without supplied virtual matrices. This combines the regular determinant construction of
arXiv:2502.20257, `lemma:G_cocycle`, with the path-lifting argument of arXiv:1010.3732,
Section II.F.2.

For reductions between tensors, the source bond dimension gives a common long-word threshold
for comparing reductions. Two invariant normal states of the same normal group MPO family have
a relative scalar two-cocycle: their common associator cancels.
-/

@[expose] public section

open scoped Matrix ScalarCohomology
open ScalarCohomology

namespace TNLean.Algebra

/-- A continuous scalar two-cocycle path on a finite group has cohomologous endpoints.
The regular representation is constructed from the cocycle; no virtual path is assumed.
Source ingredients: arXiv:2502.20257, `lemma:G_cocycle`, and arXiv:1010.3732, Section II.F.2. -/
theorem isMulCoboundary₂_div_of_continuous_cocyclePath
    {G : Type} [Group G] [Finite G]
    (ω : unitInterval → ScalarCocycle G)
    (hω : ∀ t, groupCohomology.IsMulCocycle₂ (ω t))
    (hc : ∀ g h, Continuous fun t ↦ (ω t (g, h) : ℂ)) :
    groupCohomology.IsMulCoboundary₂ (ω 1 / ω 0) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let F : unitInterval → G × G → PermutationCochains.representation G Unit ℂˣ :=
    fun t ↦ PermutationCochains.constCochain (G := G) (X := Unit) (ω t)
  have hF (t : unitInterval) :
      F t ∈ groupCohomology.cocycles₂ (PermutationCochains.representation G Unit ℂˣ) := by
    rw [PermutationCochains.mem_cocycles₂_iff_label]
    intro x g h k
    simpa only [F, PermutationCochains.twoCochainEquiv_symm_constCochain] using
      ((isMulCocycle₂_iff (ω t)).1 (hω t) g h k).symm
  have hmatrix (g : G) : Continuous fun t ↦ PermutationCochains.regularMatrix (F t) g () := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    by_cases hik : i = g * k
    · simpa only [PermutationCochains.regularMatrix_apply_of_eq _ _ _ _ _ hik, F,
        PermutationCochains.twoCochainEquiv_symm_constCochain] using hc g k
    · simpa only [PermutationCochains.regularMatrix_apply_of_ne _ _ _ _ _ hik] using
        (continuous_const : Continuous fun _ : unitInterval ↦ (0 : ℂ))
  apply MPSTensor.projectiveFactor_endpoints_cohomologous_of_det_path (D := Fintype.card G)
    Fintype.card_pos ω (fun t g ↦ PermutationCochains.regularDeterminant (F t) g ()) hc
  · intro g
    exact (hmatrix g).matrix_det
  · intro t g
    exact PermutationCochains.regularDeterminant_ne_zero (F t) g ()
  · intro t g h
    have heq := congrArg Matrix.det (PermutationCochains.regularMatrix_mul (hF t) () g h)
    simpa only [Matrix.det_mul, Matrix.det_smul, PermutationCochains.regularDeterminant, F,
      PermutationCochains.twoCochainEquiv_symm_constCochain] using heq

/-- The native degree-two classes at the ends of a continuous finite-group cocycle path
are equal. This concerns cocycles; existence of a continuous cocycle along a physical
Hamiltonian path is not part of the statement. -/
theorem H2π_eq_of_continuous_cocyclePath
    {G : Type} [Group G] [Finite G]
    (ω : unitInterval → ScalarCocycle G)
    (hω : ∀ t, groupCohomology.IsMulCocycle₂ (ω t))
    (hc : ∀ g h, Continuous fun t ↦ (ω t (g, h) : ℂ)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ (hω 1)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ (hω 0)) :=
  (H2π_eq_iff_isMulCoboundary₂_div (hω 1) (hω 0)).2
    (isMulCoboundary₂_div_of_continuous_cocyclePath ω hω hc)

end TNLean.Algebra

namespace MPTensor

variable {α : Type*} {D E : ℕ}

/-- The selected reduction scalar compares every word longer than twice the source bond
dimension. The bound is uniform over the reductions and target tensor. This combines
MGSC18, Theorem 22, with the derived residual bond-dimension bound. -/
theorem IsReduction.mul_evalWord_eq_dressedScalar_smul
    {B : MPTensor α (Fin E)} {A : MPTensor α (Fin D)}
    {V V' : Matrix (Fin D) (Fin E) ℂ} {W W' : Matrix (Fin E) (Fin D) ℂ}
    (h : IsReduction B A V W) (h' : IsReduction B A V' W')
    (hA : Kraus.IsNormal A) (hD : 0 < D) (hSame : SameMPV₂Pos B A)
    (w : List α) (hw : 2 * E < w.length) :
    V * Kraus.evalWord B w =
      (MPSTensor.dressedScalar B V V' : ℂ) • (V' * Kraus.evalWord B w) := by
  obtain ⟨z, hz, hwords⟩ := h.exists_boundary_dressed_proportional h' hA
    (h.bondDim_isReductionResidualNilpotencyBound hSame)
    (h'.bondDim_isReductionResidualNilpotencyBound hSame)
  have hrel : IsDressedProportional B V V' z :=
    ⟨2 * E + 1, fun u hu ↦ (hwords u (by omega)).1⟩
  have heq : z = MPSTensor.dressedScalar B V V' :=
    hrel.eq_of_forall_exists_ne_zero
      (MPSTensor.isDressedProportional_dressedScalar ⟨z, hz, hrel⟩)
      (h.exists_mul_evalWord_ne_zero hA hD)
  simpa only [heq] using (hwords w hw).1

end MPTensor

namespace MPOTensor

namespace GroupFamily.ActionData

variable {α : Type*} [Fintype α] {G : Type} [Group G] {D E : ℕ} {F : GroupFamily G α}

/-- The common associator cancels between the actual L-symbols of two invariant states,
so their ratio satisfies Mathlib's scalar two-cocycle condition. This requires neither
a trivial anomaly representative nor a normalized choice of reductions. -/
theorem relative_lSymbol_isMulCocycle₂
    (hF : F.IsNormalRepresentation) {A : MPTensor α (Fin D)} {B : MPTensor α (Fin E)}
    (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B) (hD : 0 < D) (hE : 0 < E)
    (hinvA : ∀ g, FixesMPV (F.tensor g) A) (hinvB : ∀ g, FixesMPV (F.tensor g) B)
    (fd : FusionData F) (ad : ActionData F A) (bd : ActionData F B) :
    groupCohomology.IsMulCocycle₂
      (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () p.1 p.2 /
          PermutationCochains.twoCochainEquiv.symm (bd.lSymbol fd) () p.1 p.2) := by
  have hd : groupCohomology.d₂₃ (PermutationCochains.representation G Unit ℂˣ)
      (ad.lSymbol fd - bd.lSymbol fd) = 0 := by
    rw [map_sub, ad.d₂₃_lSymbol hF hA hD hinvA, bd.d₂₃_lSymbol hF hB hE hinvB, sub_self]
  have hmem : ad.lSymbol fd - bd.lSymbol fd ∈
      groupCohomology.cocycles₂ (PermutationCochains.representation G Unit ℂˣ) := hd
  apply (isMulCocycle₂_iff _).2
  intro g h k
  have hr := (PermutationCochains.mem_cocycles₂_iff_label _).1 hmem () g h k
  have hk : k • () = () := Subsingleton.elim _ _
  rw [hk] at hr
  simpa only [PermutationCochains.twoCochainEquiv_symm_sub] using hr.symm

end GroupFamily.ActionData

end MPOTensor
