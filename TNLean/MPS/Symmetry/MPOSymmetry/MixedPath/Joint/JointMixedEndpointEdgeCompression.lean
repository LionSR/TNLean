/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointEdgeProjectors
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointCornerSupport
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointFrameSupport
public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
import QICLean.Spectral.Gap.ReducingProjectionGap
import QICLean.Spectral.Gap.SupportedParentProjection
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointEmbedding
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointOpenKernel
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointInsertedOpenKernel
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointReducingSectors
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Spectral.Eigenvalue.MatrixReindexEuclidean

/-!
# Termwise two-site edge compressions for the arbitrary-alphabet joint endpoint

At `γ = 0`, compressing the continuous extended two-site interaction
`jointMixedEndpointParentInteraction A₀ A₁ 0` along the left boundary polar frame `U_L`,
the shared first-endpoint physical embedding `ι₀`, and the right boundary polar frame `U_R`
recovers the exact two-site edge projections on the active chain:

* on the first bond `(U_L ⊗ ι₀)`, the compressed interaction equals the orthogonal projection onto
  `(jointMixedFirstEdgeCompressedSupportES A₀ A₁)ᗮ`;
* on the last bond `(ι₀ ⊗ U_R)`, the compressed interaction equals the orthogonal projection onto
  `(jointMixedLastEdgeCompressedSupportES A₀ A₁)ᗮ`;
* on every interior bond `(ι₀ ⊗ ι₀)`, the compressed interaction equals the canonical two-site
  parent interaction of the first endpoint block family `toTensorFromBlocks (fun _ ↦ 1) A₀`.

The module also establishes the site-placement intertwining and kernel-transport identities for
`ManyBody.placeAlong` and `Matrix.piKronecker`, together with the commutation and lower-bound
inequalities of the boundary and interior site projections against
`jointMixedEndpointParentInteraction A₀ A₁ 0`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1695–1777.
-/

@[expose] public section

open MPTensor ManyBody

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder InnerProductSpace

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

noncomputable section

section SitePlacementLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem toEuclideanLin_mul_rect {m k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    Matrix.toEuclideanLin (A * B) = (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  ext x i
  simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]

/-- The Euclidean linear map of the identity matrix is the identity linear endomorphism. -/
theorem toEuclideanLin_one {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix.toEuclideanLin (1 : Matrix n n ℂ) = LinearMap.id := by
  ext x i
  simp

/-- Two square complex matrices commute iff their induced Euclidean linear endomorphisms commute. -/
theorem commute_toEuclideanLin_iff_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} :
    Commute (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) ↔ Commute A B :=
  commute_map_iff (f := Matrix.toLpLinAlgEquiv (R := ℂ) (n := n) 2)
    (Matrix.toLpLinAlgEquiv 2).injective

/-- A matrix induces a symmetric projection on Euclidean space iff it is Hermitian and
idempotent. -/
theorem isSymmetricProjection_toEuclideanLin_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} :
    (Matrix.toEuclideanLin P).IsSymmetricProjection ↔ P * P = P ∧ P.IsHermitian := by
  constructor
  · rintro ⟨hidem, hsym⟩
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mp hsym⟩
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_mul]
    exact hidem
  · rintro ⟨hidem, hherm⟩
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr hherm⟩
    change Matrix.toEuclideanLin P ∘ₗ Matrix.toEuclideanLin P = Matrix.toEuclideanLin P
    rw [← Matrix.toEuclideanLin_mul, hidem]

/-- Placing a symmetric projection matrix along an embedded window yields a symmetric projection. -/
theorem isSymmetricProjection_toEuclideanLin_placeAlong
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {W : Type*} [Fintype W] [DecidableEq W] (w : W ↪ V)
    {K : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ}
    (hK : (Matrix.toEuclideanLin K).IsSymmetricProjection) :
    (Matrix.toEuclideanLin (placeAlong (X := X) w K)).IsSymmetricProjection := by
  obtain ⟨hidem, hherm⟩ := isSymmetricProjection_toEuclideanLin_iff.mp hK
  exact isSymmetricProjection_toEuclideanLin_iff.mpr
    ⟨by rw [← placeAlong_mul, hidem], isHermitian_placeAlong w hherm⟩

private theorem listProd_isSymmetricProjection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    ∀ (l : List (E →ₗ[ℂ] E)),
      (∀ P ∈ l, P.IsSymmetricProjection) →
      (∀ P ∈ l, ∀ Q ∈ l, Commute P Q) →
      l.prod.IsSymmetricProjection
  | [], _, _ => ⟨IsIdempotentElem.one, LinearMap.IsSymmetric.id⟩
  | Q :: qs, hP, hcomm =>
    (hP Q (List.mem_cons_self ..)).mul_of_commute
      (listProd_isSymmetricProjection qs
        (fun R hR ↦ hP R (List.mem_cons_of_mem _ hR))
        (fun R hR S hS ↦ hcomm R (List.mem_cons_of_mem _ hR) S (List.mem_cons_of_mem _ hS)))
      (Commute.list_prod_right _ _ fun R hR ↦
        hcomm Q (List.mem_cons_self ..) R (List.mem_cons_of_mem _ hR))

/-- Union bound for a finite list of pairwise commuting symmetric projections:
`1 - ∏ Pᵢ ≤ ∑ (1 - Pᵢ)` in the Loewner order. -/
theorem one_sub_listProd_le_listSum_of_commute {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    ∀ (l : List (E →ₗ[ℂ] E)),
      (∀ P ∈ l, P.IsSymmetricProjection) →
      (∀ P ∈ l, ∀ Q ∈ l, Commute P Q) →
      1 - l.prod ≤ (l.map (fun P ↦ 1 - P)).sum
  | [], _, _ => by simp
  | P :: l, hP, hcomm => by
    have hP0 : P.IsSymmetricProjection := hP P (List.mem_cons_self ..)
    have hlP : ∀ Q ∈ l, Q.IsSymmetricProjection := fun Q hQ ↦ hP Q (List.mem_cons_of_mem _ hQ)
    have hlcomm : ∀ Q ∈ l, ∀ R ∈ l, Commute Q R := fun Q hQ R hR ↦
      hcomm Q (List.mem_cons_of_mem _ hQ) R (List.mem_cons_of_mem _ hR)
    have hP_comm_prod : Commute P l.prod :=
      Commute.list_prod_right _ _ fun Q hQ ↦
        hcomm P (List.mem_cons_self ..) Q (List.mem_cons_of_mem _ hQ)
    have hstep := hP0.one_sub_mul_le_add_one_sub
      (listProd_isSymmetricProjection l hlP hlcomm) hP_comm_prod
    have hih := one_sub_listProd_le_listSum_of_commute l hlP hlcomm
    simpa only [List.prod_cons, List.map_cons, List.sum_cons] using
      hstep.trans (add_le_add_right hih _)

private theorem ker_toEuclideanLin_place_comap_piKronecker
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (D : Finset V)
    (F G : (v : V) → Matrix (X v) (X v) ℂ)
    (hGF : ∀ v, G v * F v = 1)
    (K K' : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)
    (hlocal : ∀ u : EuclideanSpace ℂ (RegionConfig X D),
      Matrix.toEuclideanLin K'
        (Matrix.toEuclideanLin
          (Matrix.piKronecker (ι := fun w : {v // v ∈ D} ↦ X w.val)
            (κ := fun w ↦ X w.val) (fun w ↦ F w.val)) u) = 0 ↔
        Matrix.toEuclideanLin K u = 0)
    (v : EuclideanSpace ℂ (Config X)) :
    Matrix.toEuclideanLin (place D K') (Matrix.toEuclideanLin (Matrix.piKronecker F) v) = 0 ↔
      Matrix.toEuclideanLin (place D K) v = 0 := by
  classical
  let e := cutEquiv X D
  let U : EuclideanSpace ℂ (Config X) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (RegionConfig X D × ComplConfig X D) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let FD : Matrix (RegionConfig X D) (RegionConfig X D) ℂ :=
    Matrix.piKronecker (ι := fun w : {v // v ∈ D} ↦ X w.val) (κ := fun w ↦ X w.val)
      (fun w ↦ F w.val)
  let FC : Matrix (ComplConfig X D) (ComplConfig X D) ℂ :=
    Matrix.piKronecker (ι := fun w : {v // v ∉ D} ↦ X w.val) (κ := fun w ↦ X w.val)
      (fun w ↦ F w.val)
  let GC : Matrix (ComplConfig X D) (ComplConfig X D) ℂ :=
    Matrix.piKronecker (ι := fun w : {v // v ∉ D} ↦ X w.val) (κ := fun w ↦ X w.val)
      (fun w ↦ G w.val)
  have hGCFC : GC * FC = 1 := by
    simp only [GC, FC, Matrix.piKronecker_mul, hGF, Matrix.piKronecker_one]
  have hplace_zero (M : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)
      (w : EuclideanSpace ℂ (RegionConfig X D × ComplConfig X D)) :
      Matrix.toEuclideanLin (M ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ)) w = 0 ↔
        ∀ s : ComplConfig X D,
          Matrix.toEuclideanLin M (WithLp.toLp 2 fun a ↦ w (a, s)) = 0 := by
    constructor
    · intro hw s
      apply PiLp.ext
      intro a
      have h := congrArg (fun z : EuclideanSpace ℂ _ ↦ z (a, s)) hw
      simp only [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, PiLp.zero_apply] at h ⊢
      simpa only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] using h
    · intro hw
      apply PiLp.ext
      rintro ⟨a, s⟩
      have h := congrArg (fun z : EuclideanSpace ℂ _ ↦ z a) (hw s)
      simp only [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, PiLp.zero_apply] at h ⊢
      simpa only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] using h
  have hprod_mul :
      Matrix.toEuclideanLin (place D K') (Matrix.toEuclideanLin (Matrix.piKronecker F) v) =
      Matrix.toEuclideanLin (place D K' * Matrix.piKronecker F) v := by
    rw [Matrix.toEuclideanLin_mul, LinearMap.comp_apply]
  rw [hprod_mul, ← U.map_eq_zero_iff, ← U.map_eq_zero_iff,
    ← Matrix.toEuclideanLin_reindex_piLpCongrLeft e,
    ← Matrix.toEuclideanLin_reindex_piLpCongrLeft e]
  have hcut1 : Matrix.reindex e e (place D K' * Matrix.piKronecker F) = (K' * FD) ⊗ₖ FC := by
    rw [Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv (place D K') (Matrix.piKronecker F) _
      e.symm _, ← Matrix.reindex_apply, ← Matrix.reindex_apply,
      show Matrix.reindex e e (place D K') = K' ⊗ₖ 1 from cutOperator_place K',
      reindex_cutEquiv_piKronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hcut1, show Matrix.reindex e e (place D K) = K ⊗ₖ 1 from cutOperator_place K]
  have hsplit : (K' * FD) ⊗ₖ FC =
      ((1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ FC) *
        ((K' * FD) ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hinj : Function.Injective
      (Matrix.toEuclideanLin ((1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ FC)) := by
    intro x y hxy
    have hinv := congrArg
      (Matrix.toEuclideanLin ((1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ GC)) hxy
    simp only [← LinearMap.comp_apply, ← Matrix.toEuclideanLin_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hGCFC, Matrix.one_kronecker_one, toEuclideanLin_one,
      LinearMap.id_apply] at hinv
    exact hinv
  rw [hsplit, Matrix.toEuclideanLin_mul, LinearMap.comp_apply]
  have hzero_iff :
      Matrix.toEuclideanLin ((1 : Matrix _ _ ℂ) ⊗ₖ FC)
          (Matrix.toEuclideanLin ((K' * FD) ⊗ₖ 1) (U v)) = 0 ↔
        Matrix.toEuclideanLin ((K' * FD) ⊗ₖ 1) (U v) = 0 :=
    ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
  rw [hzero_iff, hplace_zero (K' * FD), hplace_zero K]
  refine forall_congr' fun s ↦ ?_
  rw [Matrix.toEuclideanLin_mul, LinearMap.comp_apply]
  exact hlocal _

/-- Kernel transport for a placed operator under a left-invertible product map
`Matrix.piKronecker F`: a local kernel equivalence on the window `w` lifts to the full chain. -/
theorem ker_toEuclideanLin_placeAlong_comap_piKronecker
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {W : Type*} [Fintype W] [DecidableEq W] (w : W ↪ V)
    (F G : (v : V) → Matrix (X v) (X v) ℂ)
    (hGF : ∀ v, G v * F v = 1)
    (K K' : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ)
    (hlocal : ∀ u : EuclideanSpace ℂ (Config fun u ↦ X (w u)),
      Matrix.toEuclideanLin K'
        (Matrix.toEuclideanLin (Matrix.piKronecker fun u : W ↦ F (w u)) u) = 0 ↔
        Matrix.toEuclideanLin K u = 0)
    (v : EuclideanSpace ℂ (Config X)) :
    Matrix.toEuclideanLin (placeAlong (X := X) w K')
        (Matrix.toEuclideanLin (Matrix.piKronecker F) v) = 0 ↔
      Matrix.toEuclideanLin (placeAlong (X := X) w K) v = 0 := by
  rw [placeAlong, placeAlong]
  refine ker_toEuclideanLin_place_comap_piKronecker (Finset.univ.map w) F G hGF _ _ ?_ v
  intro u
  let ew := windowConfigEquiv (X := X) w
  let Uw : EuclideanSpace ℂ (Config fun a : W ↦ X (w a)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (RegionConfig X (Finset.univ.map w)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ew
  have hconj (M : Matrix (Config fun a : W ↦ X (w a)) (Config fun a : W ↦ X (w a)) ℂ)
      (z : EuclideanSpace ℂ (RegionConfig X (Finset.univ.map w))) :
      Matrix.toEuclideanLin (Matrix.reindex ew ew M) z =
        Uw (Matrix.toEuclideanLin M (Uw.symm z)) := by
    have h := Matrix.toEuclideanLin_reindex_piLpCongrLeft ew M (Uw.symm z)
    simpa only [Uw, LinearIsometryEquiv.apply_symm_apply] using h
  have hgoal :
      Matrix.toEuclideanLin (Matrix.reindex ew ew K')
          (Matrix.toEuclideanLin (Matrix.reindex ew ew
            (Matrix.piKronecker fun a : W ↦ F (w a))) u) = 0 ↔
        Matrix.toEuclideanLin (Matrix.reindex ew ew K) u = 0 := by
    rw [hconj, hconj, hconj, LinearIsometryEquiv.symm_apply_apply,
      Uw.map_eq_zero_iff, Uw.map_eq_zero_iff]
    exact hlocal (Uw.symm u)
  refine Iff.trans ?_ hgoal
  refine iff_of_eq (congrArg (fun z ↦ Matrix.toEuclideanLin (Matrix.reindex ew ew K') z = 0) ?_)
  apply PiLp.ext; intro a
  simp only [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg (· * u b) ?_
  simp only [Matrix.piKronecker_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  convert (Fintype.prod_equiv (windowEquiv w)
    (fun k : W ↦ F (w k) (ew.symm a k) (ew.symm b k))
    (fun v : {v // v ∈ Finset.univ.map w} ↦ F v.val (a v) (b v))
    fun k ↦ rfl).symm

/-- A local intertwining identity across a window `w` lifts via `Matrix.piKronecker` to
`ManyBody.placeAlong`. -/
theorem piKronecker_mul_placeAlong
    {X Y : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
    {W : Type*} [Fintype W] [DecidableEq W] (w : W ↪ V)
    (m : (v : V) → Matrix (X v) (Y v) ℂ)
    {K : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ}
    {K' : Matrix (Config fun u ↦ Y (w u)) (Config fun u ↦ Y (w u)) ℂ}
    (h : Matrix.piKronecker (fun u : W ↦ m (w u)) * K' =
      K * Matrix.piKronecker (fun u : W ↦ m (w u))) :
    Matrix.piKronecker m * placeAlong (X := Y) w K' =
      placeAlong (X := X) w K * Matrix.piKronecker m := by
  rw [placeAlong, placeAlong]
  refine piKronecker_mul_place m ?_
  let eX := windowConfigEquiv (X := X) w
  let eY := windowConfigEquiv (X := Y) w
  have hmD : Matrix.piKronecker (ι := fun a : {v // v ∈ Finset.univ.map w} ↦ X a.val)
      (κ := fun a ↦ Y a.val) (fun a ↦ m a.val) =
      Matrix.reindex eX eY (Matrix.piKronecker fun u : W ↦ m (w u)) := by
    ext a b
    simp only [Matrix.piKronecker_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    convert (Fintype.prod_equiv (windowEquiv w)
      (fun k : W ↦ m (w k) (eX.symm a k) (eY.symm b k))
      (fun v : {v // v ∈ Finset.univ.map w} ↦ m v.val (a v) (b v))
      fun k ↦ rfl).symm
  convert_to Matrix.reindex eX eY (Matrix.piKronecker fun u : W ↦ m (w u)) *
      Matrix.reindex eY eY K' =
    Matrix.reindex eX eX K *
      Matrix.reindex eX eY (Matrix.piKronecker fun u : W ↦ m (w u))
  · congr 1; convert hmD
  · congr 1; convert hmD
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

private theorem isometry_compression_eq_orthogonal_starProjection
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℂ) (hJ : Jᴴ * J = 1)
    (H : Matrix ι ι ℂ) (hH : (Matrix.toEuclideanLin H).IsSymmetricProjection)
    (hcomm : Commute (J * Jᴴ) H)
    (T : Submodule ℂ (EuclideanSpace ℂ κ))
    (hker : (LinearMap.ker (Matrix.toEuclideanLin H)).map (Matrix.toEuclideanLin Jᴴ) = T) :
    Matrix.toEuclideanLin (Jᴴ * H * J) = Tᗮ.starProjection.toLinearMap := by
  obtain ⟨hHidem, hHherm⟩ := isSymmetricProjection_toEuclideanLin_iff.mp hH
  let U : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin J).isometryOfInner fun v w ↦ by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_rect,
        hJ, toEuclideanLin_one, LinearMap.id_apply]
  have hU_comm : Commute (U.toLinearMap ∘ₗ U.toLinearMap.adjoint) (Matrix.toEuclideanLin H) := by
    change Commute (Matrix.toEuclideanLin J ∘ₗ (Matrix.toEuclideanLin J).adjoint) _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_rect]
    exact commute_toEuclideanLin_iff_matrix.mpr hcomm
  have hcomp_eq : U.compression (Matrix.toEuclideanLin H) = Matrix.toEuclideanLin (Jᴴ * H * J) := by
    change (Matrix.toEuclideanLin J).adjoint ∘ₗ _ ∘ₗ Matrix.toEuclideanLin J = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_rect,
      ← toEuclideanLin_mul_rect, Matrix.mul_assoc]
  have hproj : (Matrix.toEuclideanLin (Jᴴ * H * J)).IsSymmetricProjection := by
    refine isSymmetricProjection_toEuclideanLin_iff.mpr ⟨?_, ?_⟩
    · calc
        Jᴴ * H * J * (Jᴴ * H * J) = Jᴴ * (H * (J * Jᴴ)) * H * J := by simp only [Matrix.mul_assoc]
        _ = Jᴴ * ((J * Jᴴ) * H) * H * J := by rw [hcomm.eq]
        _ = (Jᴴ * J) * Jᴴ * (H * H) * J := by simp only [Matrix.mul_assoc]
        _ = Jᴴ * H * J := by rw [hJ, Matrix.one_mul, hHidem]
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hHherm.eq, Matrix.mul_assoc]
  rw [← hcomp_eq]
  apply symmetricProjections_eq_of_ker_eq (hcomp_eq ▸ hproj)
    (Submodule.isSymmetricProjection_starProjection _)
  rw [U.ker_compression_eq_map_adjoint_of_commute (Matrix.toEuclideanLin H) hU_comm,
    Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
  change (LinearMap.ker (Matrix.toEuclideanLin H)).map (Matrix.toEuclideanLin J).adjoint = T
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact hker

private theorem kronecker_submatrix_finTwo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) :
    (P ⊗ₖ Q).submatrix (finTwoArrowEquiv _) (finTwoArrowEquiv _) =
      placeAt (X := fun _ : Fin 2 ↦ ι) (0 : Fin 2) P *
        placeAt (X := fun _ : Fin 2 ↦ ι) (1 : Fin 2) Q := by
  rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker, Matrix.piKronecker_mul]
  ext σ τ
  simp [Matrix.piKronecker_apply, Fin.prod_univ_two]

private theorem kronecker_submatrix_finTwo_mul_conjTranspose
    {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ₁] [Fintype κ₂]
    (A : Matrix ι κ₁ ℂ) (B : Matrix ι κ₂ ℂ) :
    ((A ⊗ₖ B).submatrix (finTwoArrowEquiv _) id) *
        ((A ⊗ₖ B).submatrix (finTwoArrowEquiv _) id)ᴴ =
      placeAt (X := fun _ : Fin 2 ↦ ι) (0 : Fin 2) (A * Aᴴ) *
        placeAt (X := fun _ : Fin 2 ↦ ι) (1 : Fin 2) (B * Bᴴ) := by
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, kronecker_submatrix_finTwo]

private theorem kronecker_submatrix_finTwo_isometry
    {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq κ₁] [DecidableEq κ₂]
    {A : Matrix ι κ₁ ℂ} {B : Matrix ι κ₂ ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ((A ⊗ₖ B).submatrix (finTwoArrowEquiv _) id)ᴴ *
      (A ⊗ₖ B).submatrix (finTwoArrowEquiv _) id = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one, Matrix.submatrix_id_id]

private theorem toEuclideanLin_kronecker_submatrix_conjTranspose_apply
    {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ₁ ℂ) (B : Matrix ι κ₂ ℂ) (v : EuclideanSpace ℂ (Fin 2 → ι)) (p : κ₁ × κ₂) :
    Matrix.toEuclideanLin ((A ⊗ₖ B).submatrix (finTwoArrowEquiv _) id)ᴴ v p =
      ∑ a, ∑ b, star (A a p.1 * B b p.2) * v ![a, b] := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv ι) _ _ fun σ ↦ by
    simp [Matrix.kroneckerMap_apply,
      show ![σ 0, σ 1] = σ from (finTwoArrowEquiv ι).symm_apply_apply σ]

end SitePlacementLemmas

section JointTwoSiteEdgeCompressions

variable {d₀ d₁ r : ℕ} {D₀ D₁ : Fin r → ℕ}

/-- Embedding of the shared first-endpoint alphabet into the four-summand joint physical space. -/
def jointMixedFirstPhysicalEmb (d₁ : ℕ) (D₀ D₁ : Fin r → ℕ) :
    Fin d₀ ↪ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁) where
  toFun := jointMixedFirstPhysicalIndex d₁ D₀ D₁
  inj' _ _ h := Sum.inl.inj ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).injective h)

private theorem jointMixedFirstPhysicalEmb_apply (i : Fin d₀) :
    jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁ i = jointMixedFirstPhysicalIndex d₁ D₀ D₁ i :=
  rfl

/-- The projection `ι₀ ι₀ᴴ` onto the first-endpoint physical summand equals the product of the
joint row-sector and column-sector diagonal projections. -/
theorem jointMixedFirstPhysicalProj_eq_diagonal :
    Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁) *
        (Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁))ᴴ =
      Matrix.diagonal fun p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁) ↦
        jointMixedRowWeight p * jointMixedColumnWeight p := by
  classical
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.coordinateInclusion,
    Matrix.diagonal_apply, jointMixedFirstPhysicalEmb_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    rcases hp : (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm p with
      i | ⟨x, a, b⟩ | ⟨x, a, b⟩ | i
    · have hp' : p = jointMixedFirstPhysicalIndex d₁ D₀ D₁ i := by
        rw [jointMixedFirstPhysicalIndex, ← hp, Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single i]
      · simp [hp', jointMixedRowWeight, jointMixedColumnWeight, jointMixedFirstPhysicalIndex]
      · intro j _ hji
        have hne : p ≠ jointMixedFirstPhysicalIndex d₁ D₀ D₁ j := by
          rw [hp']
          exact fun h ↦ hji ((jointMixedFirstPhysicalEmb d₁ D₀ D₁).injective h).symm
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    all_goals
      have hne : ∀ j : Fin d₀, p ≠ jointMixedFirstPhysicalIndex d₁ D₀ D₁ j := fun j h ↦ by
        have := congrArg (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm h
        rw [hp, jointMixedFirstPhysicalIndex, Equiv.symm_apply_apply] at this
        cases this
      simp [hne, jointMixedRowWeight, jointMixedColumnWeight, hp]
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : p = jointMixedFirstPhysicalIndex d₁ D₀ D₁ j
    · subst h1
      simp [Ne.symm hpq]
    · simp [h1]

/-- Placing `ι₀ ι₀ᴴ` at site `k` on a chain of length `N` coincides with the product of the joint
row-sector and column-sector projections at site `k`. -/
theorem toEuclideanLin_placeAt_firstPhysicalProj {N : ℕ} (k : Fin N) :
    Matrix.toEuclideanLin
        (placeAt (X := fun _ : Fin N ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) k
          (Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁) *
            (Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁))ᴴ)) =
      jointMixedRowSector d₀ d₁ D₀ D₁ k * jointMixedColumnSector d₀ d₁ D₀ D₁ k := by
  rw [jointMixedFirstPhysicalProj_eq_diagonal, placeAt_diagonal]
  ext v σ
  simp only [Matrix.toEuclideanLin_diagonal_apply, mul_apply_eq_comp,
    jointMixedRowSector_apply, jointMixedColumnSector_apply, mul_assoc]

private theorem isSymmetricProjection_jointMixedEndpointParentInteraction_zero
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) :
    (Matrix.toEuclideanLin
      (jointMixedEndpointParentInteraction A₀ A₁ 0)).IsSymmetricProjection := by
  rw [toEuclideanLin_jointMixedEndpointParentInteraction]
  exact ⟨(Submodule.isSymmetricProjection_starProjection _).isIdempotentElem.one_sub,
    LinearMap.IsSymmetric.id.sub (Submodule.isSymmetricProjection_starProjection _).isSymmetric⟩

/-- An isometry `U` at one site whose range projection fixes the two-site polar frame. -/
private theorem placeAt_polar_commute_and_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (site : Fin 2)
    (U : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) κ ℂ) (hU : Uᴴ * U = 1)
    (hframe : placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) site
      (U * Uᴴ) * jointMixedTwoSitePolarFrame A₀ A₁ = jointMixedTwoSitePolarFrame A₀ A₁) :
    let P := placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) site (U * Uᴴ)
    Commute P (jointMixedEndpointParentInteraction A₀ A₁ 0) ∧
      1 - P ≤ jointMixedEndpointParentInteraction A₀ A₁ 0 := by
  intro P
  have hP_proj : (Matrix.toEuclideanLin P).IsSymmetricProjection := by
    refine isSymmetricProjection_toEuclideanLin_iff.mpr
      ⟨?_, isHermitian_placeAt (Matrix.isHermitian_mul_conjTranspose_self U)⟩
    rw [← placeAt_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  have hP_eq_star : Matrix.toEuclideanLin P =
      (LinearMap.range (Matrix.toEuclideanLin P)).starProjection.toLinearMap :=
    hP_proj.ext (Submodule.isSymmetricProjection_starProjection _)
      (by rw [Submodule.range_starProjection])
  have hS_le : (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2).range ≤
        LinearMap.range (Matrix.toEuclideanLin P) := by
    refine (range_blockInsertedBoundaryMap_jointMixed_le_polarFrame A₀ A₁).trans ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨Matrix.toEuclideanLin (jointMixedTwoSitePolarFrame A₀ A₁) v, ?_⟩
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_rect, hframe]
  constructor
  · rw [← commute_toEuclideanLin_iff_matrix, toEuclideanLin_jointMixedEndpointParentInteraction,
      hP_eq_star]
    exact Submodule.commute_starProjection_one_sub_starProjection_of_le hS_le
  · rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, map_sub, toEuclideanLin_one,
      toEuclideanLin_jointMixedEndpointParentInteraction, hP_eq_star]
    exact Submodule.one_sub_starProjection_le_one_sub_starProjection_of_le hS_le

/-- The left boundary polar frame projection at site `0` commutes with
`jointMixedEndpointParentInteraction A₀ A₁ 0` and its complement is bounded above by it. -/
theorem toEuclideanLin_placeAt_polarFirst_commute_and_le
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) :
    let UL := Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁)
    let PL := placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (0 : Fin 2)
      (UL * ULᴴ)
    Commute PL (jointMixedEndpointParentInteraction A₀ A₁ 0) ∧
      1 - PL ≤ jointMixedEndpointParentInteraction A₀ A₁ 0 := by
  have hUL : (Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁))ᴴ *
      Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁) = 1 :=
    Matrix.isIsometry_polarIso_of_injective _ (jointMixedFirstBoundaryColumns_injective A₀ A₁ h₀ h₁)
  refine placeAt_polar_commute_and_le A₀ A₁ 0 _ hUL ?_
  have h := kronecker_submatrix_finTwo (Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁) *
    (Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁))ᴴ) 1
  rw [placeAt_one, Matrix.mul_one] at h
  rw [← h, jointMixedTwoSitePolarFrame, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_assoc, hUL, Matrix.mul_one, Matrix.one_mul]

/-- The right boundary polar frame projection at site `1` commutes with
`jointMixedEndpointParentInteraction A₀ A₁ 0` and its complement is bounded above by it. -/
theorem toEuclideanLin_placeAt_polarLast_commute_and_le
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) :
    let UR := Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁)
    let PR := placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (1 : Fin 2)
      (UR * URᴴ)
    Commute PR (jointMixedEndpointParentInteraction A₀ A₁ 0) ∧
      1 - PR ≤ jointMixedEndpointParentInteraction A₀ A₁ 0 := by
  have hUR : (Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁))ᴴ *
      Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁) = 1 :=
    Matrix.isIsometry_polarIso_of_injective _ (jointMixedLastBoundaryColumns_injective A₀ A₁ h₀ h₁)
  refine placeAt_polar_commute_and_le A₀ A₁ 1 _ hUR ?_
  have h := kronecker_submatrix_finTwo 1 (Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁) *
    (Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁))ᴴ)
  rw [placeAt_one, Matrix.one_mul] at h
  rw [← h, jointMixedTwoSitePolarFrame, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_assoc, hUR, Matrix.mul_one, Matrix.one_mul]

/-- The first-alphabet site projection `ι₀ ι₀ᴴ` at either site of a bond commutes with
`jointMixedEndpointParentInteraction A₀ A₁ 0`. -/
theorem toEuclideanLin_placeAt_firstPhysicalProj_commute
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (site : Fin 2) :
    Commute
      (placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) site
        (Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁) *
          (Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁))ᴴ))
      (jointMixedEndpointParentInteraction A₀ A₁ 0) := by
  rw [← commute_toEuclideanLin_iff_matrix, toEuclideanLin_placeAt_firstPhysicalProj]
  exact (jointMixedRowSector_commute_parentInteraction_zero A₀ A₁ site).mul_left
    (jointMixedColumnSector_commute_parentInteraction_zero A₀ A₁ site)

/-- An isometry whose range projection commutes with the interaction compresses it to the projection
onto the complement of the compressed two-site ground space. -/
private theorem compression_jointMixedEndpointParentInteraction_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (J : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) κ ℂ) (hJ : Jᴴ * J = 1)
    (hcomm : Commute (J * Jᴴ) (jointMixedEndpointParentInteraction A₀ A₁ 0))
    (T : Submodule ℂ (EuclideanSpace ℂ κ))
    (hT : (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2).range.map (Matrix.toEuclideanLin Jᴴ) =
        T) :
    Matrix.toEuclideanLin (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J) =
      Tᗮ.starProjection.toLinearMap := by
  refine isometry_compression_eq_orthogonal_starProjection J hJ _
    (isSymmetricProjection_jointMixedEndpointParentInteraction_zero A₀ A₁) hcomm T ?_
  rw [← hT, toEuclideanLin_jointMixedEndpointParentInteraction]
  congr 1
  ext v; exact mem_ker_blockInsertedParentInteraction_iff _ _ v

/-- The compressed ground space is the range of the map which gives the compressed coefficients. -/
private theorem map_range_blockInsertedBoundaryMap_eq
    {κ : Type*}
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (C : Matrix κ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) ℂ)
    (Φ : ((x : Fin r) → Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ) →ₗ[ℂ] (κ → ℂ))
    (hΦ : ∀ X p, Matrix.toEuclideanLin C
      (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2 (blockBoundaryEquiv.symm X)) p =
      Φ X p) :
    (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2).range.map (Matrix.toEuclideanLin C) =
      Φ.range.map (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm.toLinearMap := by
  ext w
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨X, rfl⟩ := blockBoundaryEquiv.symm.surjective v
    exact ⟨Φ X, ⟨X, rfl⟩, PiLp.ext fun p ↦ (hΦ X p).symm⟩
  · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
    exact ⟨_, ⟨blockBoundaryEquiv.symm X, rfl⟩, PiLp.ext fun p ↦ hΦ X p⟩

/-- Compressing `jointMixedEndpointParentInteraction A₀ A₁ 0` by `U_L ⊗ ι₀` yields the orthogonal
projection onto the complement of `jointMixedFirstEdgeCompressedSupportES A₀ A₁`. -/
theorem jointMixedFirstEdge_compression_eq_supportProj
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) :
    let UL := Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁)
    let I₀ := Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁)
    let J : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
        (JointMixedFirstBoundaryIndex D₀ D₁ × Fin d₀) ℂ :=
      (UL ⊗ₖ I₀).submatrix (finTwoArrowEquiv _) id
    Matrix.toEuclideanLin (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J) =
      (jointMixedFirstEdgeCompressedSupportES A₀ A₁)ᗮ.starProjection.toLinearMap := by
  intro UL I₀ J
  have hUL : ULᴴ * UL = 1 :=
    Matrix.isIsometry_polarIso_of_injective _ (jointMixedFirstBoundaryColumns_injective A₀ A₁ h₀ h₁)
  refine compression_jointMixedEndpointParentInteraction_zero A₀ A₁ J
    (kronecker_submatrix_finTwo_isometry hUL (Matrix.coordinateInclusion_isometry _)) ?_ _
    (map_range_blockInsertedBoundaryMap_eq A₀ A₁ Jᴴ (jointMixedFirstEdgeCompressedMap A₀ A₁)
      fun X p ↦ ?_)
  · rw [kronecker_submatrix_finTwo_mul_conjTranspose]
    exact (toEuclideanLin_placeAt_polarFirst_commute_and_le A₀ A₁ h₀ h₁).1.mul_left
      (toEuclideanLin_placeAt_firstPhysicalProj_commute A₀ A₁ 1)
  · rw [toEuclideanLin_kronecker_submatrix_conjTranspose_apply]
    simp only [jointMixedFirstEdgeCompressedMap, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine (Finset.sum_eq_single (jointMixedFirstPhysicalIndex d₁ D₀ D₁ p.2)
      (fun b _ hb ↦ by simp [I₀, Matrix.coordinateInclusion, jointMixedFirstPhysicalEmb_apply, hb])
      (by simp)).trans ?_
    have hX : blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2 (blockBoundaryEquiv.symm X)
          ![a, jointMixedFirstPhysicalIndex d₁ D₀ D₁ p.2] =
        jointMixedFirstEdgeBoundaryMap A₀ A₁ X (a, p.2) := rfl
    simp [UL, I₀, Matrix.coordinateInclusion, jointMixedFirstPhysicalEmb_apply, Matrix.one_apply,
      hX]

/-- Compressing `jointMixedEndpointParentInteraction A₀ A₁ 0` by `ι₀ ⊗ U_R` yields the orthogonal
projection onto the complement of `jointMixedLastEdgeCompressedSupportES A₀ A₁`. -/
theorem jointMixedLastEdge_compression_eq_supportProj
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) :
    let UR := Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁)
    let I₀ := Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁)
    let J : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
        (Fin d₀ × JointMixedLastBoundaryIndex D₀ D₁) ℂ :=
      (I₀ ⊗ₖ UR).submatrix (finTwoArrowEquiv _) id
    Matrix.toEuclideanLin (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J) =
      (jointMixedLastEdgeCompressedSupportES A₀ A₁)ᗮ.starProjection.toLinearMap := by
  intro UR I₀ J
  have hUR : URᴴ * UR = 1 :=
    Matrix.isIsometry_polarIso_of_injective _ (jointMixedLastBoundaryColumns_injective A₀ A₁ h₀ h₁)
  refine compression_jointMixedEndpointParentInteraction_zero A₀ A₁ J
    (kronecker_submatrix_finTwo_isometry (Matrix.coordinateInclusion_isometry _) hUR) ?_ _
    (map_range_blockInsertedBoundaryMap_eq A₀ A₁ Jᴴ (jointMixedLastEdgeCompressedMap A₀ A₁)
      fun X p ↦ ?_)
  · rw [kronecker_submatrix_finTwo_mul_conjTranspose]
    exact (toEuclideanLin_placeAt_firstPhysicalProj_commute A₀ A₁ 0).mul_left
      (toEuclideanLin_placeAt_polarLast_commute_and_le A₀ A₁ h₀ h₁).1
  · rw [toEuclideanLin_kronecker_submatrix_conjTranspose_apply, Finset.sum_comm]
    simp only [jointMixedLastEdgeCompressedMap, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine (Finset.sum_eq_single (jointMixedFirstPhysicalIndex d₁ D₀ D₁ p.1)
      (fun b _ hb ↦ by simp [I₀, Matrix.coordinateInclusion, jointMixedFirstPhysicalEmb_apply, hb])
      (by simp)).trans ?_
    have hX : blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2 (blockBoundaryEquiv.symm X)
          ![jointMixedFirstPhysicalIndex d₁ D₀ D₁ p.1, b] =
        jointMixedLastEdgeBoundaryMap A₀ A₁ X (p.1, b) := rfl
    simp [UR, I₀, Matrix.coordinateInclusion, jointMixedFirstPhysicalEmb_apply, Matrix.one_apply,
      hX]

/-- Compressing `jointMixedEndpointParentInteraction A₀ A₁ 0` by `ι₀ ⊗ ι₀` on any interior bond
recovers the canonical two-site parent interaction of `toTensorFromBlocks (fun _ ↦ 1) A₀`. -/
theorem jointMixedInteriorEdge_compression_eq_parentInteraction
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) :
    let I₀ := Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁)
    let J : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) (Cfg d₀ 2) ℂ :=
      Matrix.piKronecker fun _ : Fin 2 ↦ I₀
    Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J =
      LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A₀) 2) := by
  dsimp only
  let I₀ := Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁)
  let J : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) (Cfg d₀ 2) ℂ :=
    Matrix.piKronecker fun _ : Fin 2 ↦ I₀
  have hI₀ : I₀ᴴ * I₀ = 1 := Matrix.coordinateInclusion_isometry _
  have hJ_iso : Jᴴ * J = 1 := by
    simp only [J, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, hI₀,
      Matrix.piKronecker_one]
  have hJJH : J * Jᴴ =
      placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (0 : Fin 2)
          (I₀ * I₀ᴴ) *
        placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (1 : Fin 2)
          (I₀ * I₀ᴴ) := by
    rw [show J * Jᴴ = Matrix.piKronecker fun _ : Fin 2 ↦ I₀ * I₀ᴴ by
      simp only [J, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]]
    rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1; funext k; fin_cases k <;> simp
  have hcomm : Commute (J * Jᴴ) (jointMixedEndpointParentInteraction A₀ A₁ 0) := by
    rw [hJJH]
    exact (toEuclideanLin_placeAt_firstPhysicalProj_commute A₀ A₁ 0).mul_left
      (toEuclideanLin_placeAt_firstPhysicalProj_commute A₀ A₁ 1)
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_toMatrix'_parentInteraction]
  refine compression_jointMixedEndpointParentInteraction_zero A₀ A₁ J hJ_iso hcomm _ ?_
  have hJ_adj_apply (v : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2))
      (τ : Cfg d₀ 2) :
      Matrix.toEuclideanLin Jᴴ v τ = v (fun k ↦ jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ k)) := by
    simp only [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, J,
      Matrix.conjTranspose_apply, Matrix.piKronecker_apply, I₀, Matrix.coordinateInclusion,
      jointMixedFirstPhysicalEmb_apply]
    rw [Finset.sum_eq_single (fun k ↦ jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ k))]
    · simp
    · intro σ _ hσ
      have hex : ∃ k : Fin 2, σ k ≠ jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ k) := by
        by_contra hall; push Not at hall; exact hσ (funext hall)
      rcases hex with ⟨k, hk⟩
      fin_cases k
      · change σ 0 ≠ jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ 0) at hk
        simp [Fin.prod_univ_two, hk]
      · change σ 1 ≠ jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ 1) at hk
        simp [Fin.prod_univ_two, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
    ← range_blockGroundSpaceMapES]
  let V (x : Fin r) : Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x)) ℂ :=
    Matrix.coordinateInclusion (Fin.castAddEmb (D₁ x) : Fin (D₀ x) ↪ Fin (D₀ x + D₁ x))
  have hact (X : (x : Fin r) → Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ) :
      Matrix.toEuclideanLin Jᴴ
        (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
          (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2 (blockBoundaryEquiv.symm X)) =
      blockGroundSpaceMapES A₀ 2 (blockBoundaryEquiv.symm fun x ↦ (V x)ᴴ * X x * V x) := by
    apply PiLp.ext
    intro τ
    rw [hJ_adj_apply, blockInsertedBoundaryMap_two_apply, blockGroundSpaceMapES_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hP : bondInterpolationMatrix (D₀ x) (D₁ x) 0 = V x * (V x)ᴴ :=
      coordinateInclusion_first_projection_eq_bondWeight.symm
    rw [hP]
    have h0 := jointMixedEndpointBase_firstPhysical_mul_inclusion A₀ A₁ x (τ 0)
    have h1 := jointMixedEndpointBase_inclusion_adjoint_mul_firstPhysical A₀ A₁ x (τ 1)
    have htrace : Matrix.trace (jointMixedEndpointBase A₀ A₁ x
          (jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ 0)) * (V x * (V x)ᴴ) *
          jointMixedEndpointBase A₀ A₁ x (jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ 1)) * X x) =
        Matrix.trace (A₀ x (τ 0) * A₀ x (τ 1) * ((V x)ᴴ * X x * V x)) := by
      calc
        Matrix.trace (jointMixedEndpointBase A₀ A₁ x
            (jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ 0)) * (V x * (V x)ᴴ) *
            jointMixedEndpointBase A₀ A₁ x (jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ 1)) * X x) =
          Matrix.trace ((jointMixedEndpointBase A₀ A₁ x
            (jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ 0)) * V x) *
            ((V x)ᴴ * jointMixedEndpointBase A₀ A₁ x
              (jointMixedFirstPhysicalIndex d₁ D₀ D₁ (τ 1))) * X x) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((V x * A₀ x (τ 0)) * (A₀ x (τ 1) * (V x)ᴴ) * X x) := by rw [h0, h1]
        _ = Matrix.trace (V x * (A₀ x (τ 0) * A₀ x (τ 1) * ((V x)ᴴ * X x))) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((A₀ x (τ 0) * A₀ x (τ 1) * ((V x)ᴴ * X x)) * V x) :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace (A₀ x (τ 0) * A₀ x (τ 1) * ((V x)ᴴ * X x * V x)) := by
            simp only [Matrix.mul_assoc]
    rw [htrace]
    have hmat : Matrix.of (fun a b ↦
        (blockBoundaryEquiv.symm fun y ↦ (V y)ᴴ * X y * V y) ⟨x, (b, a)⟩) =
        (V x)ᴴ * X x * V x := rfl
    simp only [groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
      Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one, hmat]
  ext w
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨X, rfl⟩ := blockBoundaryEquiv.symm.surjective v
    exact ⟨_, (hact X).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨Y, rfl⟩ := blockBoundaryEquiv.symm.surjective v
    refine ⟨blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2
      (blockBoundaryEquiv.symm fun x ↦ V x * Y x * (V x)ᴴ), ⟨_, rfl⟩, ?_⟩
    change Matrix.toEuclideanLin Jᴴ _ = blockGroundSpaceMapES A₀ 2 (blockBoundaryEquiv.symm Y)
    rw [hact]
    congr 1
    apply congrArg blockBoundaryEquiv.symm
    funext x
    have hV : (V x)ᴴ * V x = 1 := Matrix.coordinateInclusion_isometry _
    calc
      (V x)ᴴ * (V x * Y x * (V x)ᴴ) * V x = ((V x)ᴴ * V x) * Y x * ((V x)ᴴ * V x) := by
        simp only [Matrix.mul_assoc]
      _ = Y x := by rw [hV, Matrix.one_mul, Matrix.mul_one]

end JointTwoSiteEdgeCompressions

end
end MPSTensor.MPOSymmetry
