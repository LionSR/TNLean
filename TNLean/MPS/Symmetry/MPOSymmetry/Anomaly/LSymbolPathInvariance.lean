/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Cohomology.GeneralizedCocycle
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceMapContinuity
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolComputation
import TNLean.MPS.Symmetry.Projective.ProjectivePathInvariance

/-!
# Relative action classes along continuous reduction paths

Every scalar two-cocycle of a finite group has its regular projective representation. Its
determinant gives a continuous nonzero cochain whose coboundary is the group-order power of
the cocycle, so endpoint class invariance follows directly from continuity of the cocycles,
without supplied virtual matrices.

For reductions between tensors, the source bond dimension gives a common long-word threshold
for comparing reductions. A nonzero entry of one dressed boundary extracts their scalar by a
quotient near each parameter, so continuous tensors and continuous left reduction caps give
continuous comparison scalars. No continuity of the right caps is needed.

Two invariant normal states of the same normal group MPO family have a relative scalar
two-cocycle: their common associator cancels. For finite groups, continuous tensor paths
with continuous left action caps therefore have constant relative class.

This combines the regular determinant construction of arXiv:2502.20257, `lemma:G_cocycle`,
the path-lifting argument of arXiv:1010.3732, Section II.F.2, and the scalar continuity step
in arXiv:2203.12563, Section 4, lines 1361--1390.

**Scope restriction (continuous action caps):** This proves the scalar class step of
arXiv:2203.12563, Section 4, for fixed state bond dimensions and continuous actual left
action reductions. It does not construct those reductions from an independent physical
Hamiltonian path or handle changing minimal dimensions. The physical theorem remains open;
see `docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.
-/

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

/-- Continuous source tensors and left reduction caps give a continuous selected scalar
when both reductions have the same normal positive-dimensional target and the same
positive-length periodic vectors. Right caps and target tensors need not be continuous.
Source context: arXiv:2203.12563, Section 4, lines 1361--1390. -/
theorem continuous_dressedScalar_of_reductions
    {X : Type*} [TopologicalSpace X] [Finite α]
    (B : X → MPTensor α (Fin E)) (A : X → MPTensor α (Fin D))
    (V V' : X → Matrix (Fin D) (Fin E) ℂ)
    (W W' : X → Matrix (Fin E) (Fin D) ℂ)
    (hB : Continuous B) (hV : Continuous V) (hV' : Continuous V')
    (h : ∀ x, IsReduction (B x) (A x) (V x) (W x))
    (h' : ∀ x, IsReduction (B x) (A x) (V' x) (W' x))
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : 0 < D)
    (hSame : ∀ x, SameMPV₂Pos (B x) (A x)) :
    Continuous fun x ↦ (MPSTensor.dressedScalar (B x) (V x) (V' x) : ℂ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨w, hw, hne⟩ := (h' x₀).exists_mul_evalWord_ne_zero (hA x₀) hD (2 * E + 1)
  obtain ⟨i, j, hij⟩ : ∃ i j, (V' x₀ * Kraus.evalWord (B x₀) w) i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext fun i j ↦ hall i j)
  have hnum := (hV.matrix_mul (MPSTensor.continuous_evalWord_family B hB w)).matrix_elem i j
  have hden := (hV'.matrix_mul (MPSTensor.continuous_evalWord_family B hB w)).matrix_elem i j
  apply (hnum.continuousAt.div hden.continuousAt hij).congr
  filter_upwards [hden.continuousAt.eventually_ne hij] with x hx
  simp only [Pi.div_apply]
  have heq := congrArg (fun M ↦ M i j)
    ((h x).mul_evalWord_eq_dressedScalar_smul (h' x) (hA x) hD (hSame x) w (by omega))
  simpa only [Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hx] using
    congrArg (fun z : ℂ ↦ z / (V' x * Kraus.evalWord (B x) w) i j) heq

end MPTensor

namespace MPOTensor

/-- Acting by a fixed MPO tensor preserves continuity of a fixed-dimensional state
tensor family, since each output letter is a finite sum of Kronecker products. -/
theorem continuous_actTensor_family
    {X : Type*} [TopologicalSpace X] {α : Type*} [Fintype α] {D E : ℕ}
    (T : MPTensor (α × α) (Fin E)) (A : X → MPTensor α (Fin D)) (hA : Continuous A) :
    Continuous fun x ↦ actTensor T (A x) := by
  apply continuous_pi
  intro i
  exact (continuous_finsetSum _ fun j _ ↦
    (continuous_const.matrix_kronecker ((continuous_apply j).comp hA))).matrix_submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm

namespace GroupFamily.ActionData

variable {α : Type*} [Fintype α] {G : Type} [Group G] {D E : ℕ} {F : GroupFamily G α}

omit [Group G] in
/-- Continuous left action caps give continuous successive-action trees. -/
theorem continuous_actV
    {X : Type*} [TopologicalSpace X] {A : X → MPTensor α (Fin D)}
    (ad : ∀ x, ActionData F (A x)) (hc : ∀ g, Continuous fun x ↦ (ad x).V g)
    (g h : G) : Continuous fun x ↦ (ad x).actV g h := by
  have hi : Continuous fun x ↦ idKron (F.bondDim g) ((ad x).V h) :=
    (continuous_const.matrix_kronecker (hc h)).matrix_submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm
  exact ((hc g).matrix_mul hi).matrix_mul continuous_const

/-- Continuous left action caps give continuous fusion-then-action trees for fixed
fusion reductions. -/
theorem continuous_fuseV
    {X : Type*} [TopologicalSpace X] {A : X → MPTensor α (Fin D)}
    (fd : FusionData F) (ad : ∀ x, ActionData F (A x))
    (hc : ∀ g, Continuous fun x ↦ (ad x).V g) (g h : G) :
    Continuous fun x ↦ (ad x).fuseV fd g h :=
  (hc (g * h)).matrix_mul continuous_const

/-- The actual single-block action L-symbol varies continuously with the state tensor
and left action caps, for a fixed symmetry and fixed fusion reductions. Normality,
positive fixed bond dimension and periodic invariance ensure that the scalar is the
one selected by actual reductions. Source context: arXiv:2203.12563, Section 4,
lines 1361--1390. Constructing continuous action caps from a physical path remains separate. -/
theorem continuous_lSymbol
    {X : Type*} [TopologicalSpace X]
    (fd : FusionData F) (A : X → MPTensor α (Fin D)) (ad : ∀ x, ActionData F (A x))
    (hc : Continuous A) (hV : ∀ g, Continuous fun x ↦ (ad x).V g)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : 0 < D)
    (hinv : ∀ x g, FixesMPV (F.tensor g) (A x)) (g h : G) :
    Continuous fun x ↦
      ((PermutationCochains.twoCochainEquiv.symm ((ad x).lSymbol fd) () g h : ℂˣ) : ℂ) := by
  choose W hW using fun x ↦ (ad x).exists_isReduction_actV g h
  choose W' hW' using fun x ↦ (ad x).exists_isReduction_fuseV fd g h
  simpa only [twoCochainEquiv_symm_lSymbol] using
    MPTensor.continuous_dressedScalar_of_reductions
      (fun x ↦ actTensor (mulTensor (F.tensor g) (F.tensor h)) (A x)) A
      (fun x ↦ (ad x).actV g h) (fun x ↦ (ad x).fuseV fd g h) W W'
      (continuous_actTensor_family _ A hc) (continuous_actV ad hV g h)
      (continuous_fuseV fd ad hV g h) hW hW' hA hD
      (fun x ↦ ((hinv x g).mulTensor (hinv x h)).sameMPV₂Pos_actTensor
        (MPTensor.SameMPV₂Pos.refl (A x)))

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

/-- Actual relative action classes are constant along continuous normal invariant tensor
paths of fixed positive dimensions, when their left action caps are continuous. The
common fusion reductions are fixed. This connects continuity of the reductions to invariance
of the relative class without a supplied virtual projective path; deriving the continuous
caps and tensor realization from a physical Hamiltonian path is a separate obligation. -/
theorem relative_lSymbol_endpoints_H2π_eq [Finite G]
    (hF : F.IsNormalRepresentation) (fd : FusionData F)
    (A : unitInterval → MPTensor α (Fin D)) (B : unitInterval → MPTensor α (Fin E))
    (ad : ∀ t, ActionData F (A t)) (bd : ∀ t, ActionData F (B t))
    (hcA : Continuous A) (hcB : Continuous B)
    (hV : ∀ g, Continuous fun t ↦ (ad t).V g)
    (hV' : ∀ g, Continuous fun t ↦ (bd t).V g)
    (hA : ∀ t, Kraus.IsNormal (A t)) (hB : ∀ t, Kraus.IsNormal (B t))
    (hD : 0 < D) (hE : 0 < E)
    (hinvA : ∀ t g, FixesMPV (F.tensor g) (A t))
    (hinvB : ∀ t g, FixesMPV (F.tensor g) (B t)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (relative_lSymbol_isMulCocycle₂ hF (hA 1) (hB 1) hD hE
          (hinvA 1) (hinvB 1) fd (ad 1) (bd 1))) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (relative_lSymbol_isMulCocycle₂ hF (hA 0) (hB 0) hD hE
          (hinvA 0) (hinvB 0) fd (ad 0) (bd 0))) := by
  apply TNLean.Algebra.H2π_eq_of_continuous_cocyclePath
    (fun t p ↦
      PermutationCochains.twoCochainEquiv.symm ((ad t).lSymbol fd) () p.1 p.2 /
        PermutationCochains.twoCochainEquiv.symm ((bd t).lSymbol fd) () p.1 p.2)
    (fun t ↦ relative_lSymbol_isMulCocycle₂ hF (hA t) (hB t) hD hE
      (hinvA t) (hinvB t) fd (ad t) (bd t))
  intro g h
  convert (continuous_lSymbol fd A ad hcA hV hA hD hinvA g h).div
      (continuous_lSymbol fd B bd hcB hV' hB hE hinvB g h)
      (fun t ↦ (PermutationCochains.twoCochainEquiv.symm ((bd t).lSymbol fd) () g h).ne_zero)
      using 1
  funext t
  exact Units.val_div_eq_div_val _ _

end GroupFamily.ActionData

end MPOTensor
