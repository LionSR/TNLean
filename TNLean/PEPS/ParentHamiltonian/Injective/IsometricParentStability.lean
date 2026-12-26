/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveNearestNeighborParent
import QICLean.Algebra.Kronecker.PiKroneckerRange
import QICLean.Algebra.Matrix.RankOneSandwich
import QICLean.ManyBody.Hamiltonian.Stability.Commuting
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.ManyBody.Sites.Placement.RegionPlacement
import TNLean.PEPS.ParentHamiltonian.Injective.RegionVertexImageSupport
import TNLean.PEPS.ParentHamiltonian.Injective.VertexBondRegionConstraint
import TNLean.PEPS.ParentHamiltonian.Injective.VertexVirtualParentTransport

/-!
# Stability of the parent Hamiltonian of an isometric PEPS

A PEPS is isometric if every site tensor is an isometry from the bond spaces at the site to the
physical space. Let `H = ∑ₑ hₑ` be the sum over the edges of a finite graph of the projections with
`ker hₑ = 𝒢ₑ`, the regional ground space of the two endpoints of `e`. The ground state of `H` is
the image of a product of Bell pairs under the product `W` of the site tensors. If no vertex is
isolated, the terms commute, and for a ball `B` of radius `r + l`, `l ≥ 1`, and an operator `O` on
the concentric ball of radius `r`, `P_B O P_B` is a multiple of the ground projection `P_B`. So the
stability theorem of Bravyi, Hastings and Michalakis applies: the gap and the uniqueness of the
ground state persist under small perturbations of rapid decay, uniformly in the graph, in the
physical dimension and in the bond dimensions.

The bonds form a simple graph, and there is no boundary: every bond of the tensor is an edge of the
graph, so an open or a periodic lattice is a choice of the graph. The terms `hₑ` have weight one.
The perturbation is a sum of Hermitian operators on balls, of norm at most `J f r` on a ball of
radius `r`; the constants depend on `f` and on the growth of the balls, but not on the graph or the
tensor.

This is the injective case: an isometric tensor in this sense is injective. In the review the
stability of a PEPS with commuting parent Hamiltonian is asserted in general (arXiv:2011.12127,
line 2256); the GHZ state is a counterexample, and isometric PEPS are a class for which the
assertion holds. Tensors that are isometric only on an invariant subspace (`G`-isometric,
MPO-isometric) are not treated.

## Proof

In the coordinates given by `W` the projection onto the ground space of a region is a product of
Bell projections on the edges inside the region. An operator on a region `B` that lives on the image
of the site tensors of `B` is zero if its compression `Wᴴ C W` is zero. Apply this to a commutator
of two terms and to `P_B O P_B - z P_B`.

## Main results

* `TNLean.PEPS.Tensor.IsIsometric` — the site tensors are isometries, and no bond space is zero.
* `TNLean.PEPS.Tensor.IsIsometric.commute_parentInteraction_term` — the terms commute.
* `TNLean.PEPS.Tensor.IsIsometric.exists_compression_parentInteraction` — operators on a ball are
  scalars on the ground space of a larger ball.
* `TNLean.PEPS.Tensor.IsIsometric.trace_regionGroundProjection_univ` — the ground state is unique.
* `TNLean.PEPS.exists_isometricPEPS_stability` — the stability theorem.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*
- [arXiv:1001.0344](https://arxiv.org/abs/1001.0344) -- S. Bravyi, M. B. Hastings, S. Michalakis,
  *Topological quantum order: stability under local perturbations*
- [arXiv:1109.1588](https://arxiv.org/abs/1109.1588) -- S. Michalakis, J. P. Zwolak, *Stability of
  frustration-free Hamiltonians*
-/

public section

open Matrix
open ManyBody (Config Edge HasRapidDecay HasStretchedRate Interaction IsUniformlyLocal graphBall
  mem_graphBall graphBall_mono supportedOperators supportedOperators_mono
  supportedOperators_induction piKronecker_mem_supportedOperators placeAt placeAt_mulVec_apply
  placeAt_eq_piKronecker mul_apply_of_mem_supportedOperators_of_disjoint
  commute_of_mem_supportedOperators_of_disjoint isStarProjection_place
  exists_band_stability_of_commute)
open scoped MatrixOrder ComplexOrder

namespace TNLean.PEPS

universe u

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- A PEPS tensor is **isometric** if every bond space is nonzero and at every vertex the map from
the bond spaces to the physical space is an isometry. A constant factor at a site does not change
the ground spaces, so the norm of the site tensors is fixed to one. Source: arXiv:2011.12127, line
2256; this is the case of the trivial group of `G`-isometry, arXiv:1001.3807, Definition
`def:iso:isopeps`. -/
structure Tensor.IsIsometric (A : Tensor Γ d) : Prop where
  /-- No bond space is zero. -/
  bondDim_pos : ∀ e, 0 < A.bondDim e
  /-- The vectors of the site tensor are orthonormal. -/
  isometry : ∀ v η η',
    ∑ s, star (A.component v η s) * A.component v η' s = if η = η' then 1 else 0

/-! ### Operators on disjoint regions -/

omit [Fintype V] [LinearOrder V] in
/-- If the product of two operators on disjoint regions is zero, one of them is zero. This lemma
about `ManyBody.supportedOperators` belongs in QICLean. -/
private lemma eq_zero_or_eq_zero_of_mul_eq_zero {E : Type*} [Fintype E] [DecidableEq E]
    {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] {D D' : Finset E}
    {K L : Matrix (Config X) (Config X) ℂ} (hK : K ∈ supportedOperators X D)
    (hL : L ∈ supportedOperators X D') (hD : Disjoint D D') (h : K * L = 0) : K = 0 ∨ L = 0 := by
  refine or_iff_not_imp_right.mpr fun hL0 ↦ Matrix.ext fun σ τ ↦ ?_
  obtain ⟨s, t, hst⟩ : ∃ s t, L s t ≠ 0 := by
    by_contra! h'
    exact hL0 (Matrix.ext h')
  by_cases hστ : ∃ v ∉ D, σ v ≠ τ v
  · exact hK.1 σ τ hστ
  push Not at hστ
  have h1 := congrFun (congrFun h fun v ↦ if v ∈ D then σ v else s v)
    fun v ↦ if v ∈ D then τ v else t v
  rw [mul_apply_of_mem_supportedOperators_of_disjoint hK hL hD] at h1
  refine Eq.trans (hK.2 σ τ _ _ ?_ ?_ hστ ?_) ((mul_eq_zero.mp h1).resolve_right fun h2 ↦ hst ?_)
  · exact fun v hv ↦ by simp [hv]
  · exact fun v hv ↦ by simp [hv]
  · exact fun v hv ↦ by simp [hv]
  · refine (hL.2 s t _ _ (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_) fun v hv ↦ ?_).trans h2
    · simp [Finset.disjoint_right.mp hD hv]
    · simp [Finset.disjoint_right.mp hD hv]
    · by_contra hne
      exact hst (hL.1 s t ⟨v, hv, hne⟩)
    · by_cases hvD : v ∈ D
      · simp [hvD]
      · have : s v = t v := by
          by_contra hne
          exact hst (hL.1 s t ⟨v, hv, hne⟩)
        simpa [hvD] using this

/-! ### The isometry from the edge pairs to the sites -/

/-- The matrix of a site tensor. -/
private noncomputable abbrev siteMatrix (A : Tensor Γ d) (v : V) :
    Matrix (Fin d) (LocalVirtualConfig A v) ℂ := LinearMap.toMatrix' (localTensorMap A v)

variable {A : Tensor Γ d}

private lemma siteMatrix_apply (v : V) (s : Fin d) (η : LocalVirtualConfig A v) :
    siteMatrix A v s η = A.component v η s := by
  simp [siteMatrix, LinearMap.toMatrix'_apply]

private lemma siteMatrix_isometry (hA : A.IsIsometric) (v : V) :
    (siteMatrix A v)ᴴ * siteMatrix A v = 1 := by
  refine Matrix.ext fun η η' ↦ Eq.trans ?_
    ((hA.isometry v η η').trans (Matrix.one_apply (α := ℂ)).symm)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [conjTranspose_apply, siteMatrix_apply, siteMatrix_apply]

/-- An isometric PEPS is injective. -/
theorem Tensor.IsIsometric.isInjective (hA : A.IsIsometric) : A.IsInjective := by
  refine ⟨fun v ↦ ?_, hA.bondDim_pos⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg η
  have h := congrArg (fun f : Fin d → ℂ ↦ ∑ s, star (A.component v η s) * f s) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero] at h
  rw [Finset.sum_comm] at h
  simp only [mul_left_comm _ (g _), ← Finset.mul_sum, hA.isometry] at h
  simpa using h

/-- The product `W` of the site tensors, as a matrix from the pairs of labels on the edges. -/
private noncomputable def bondIsometry (A : Tensor Γ d) :
    Matrix (V → Fin d) (EdgePairVirtualConfig A) ℂ :=
  (piKronecker (siteMatrix A)).submatrix id (vertexVirtualConfigEquivEdgePair A).symm

private lemma bondIsometry_conjTranspose_mul_self (hA : A.IsIsometric) :
    (bondIsometry A)ᴴ * bondIsometry A = 1 := by
  rw [bondIsometry, conjTranspose_submatrix, conjTranspose_piKronecker,
    submatrix_mul _ _ _ id _ Function.bijective_id |>.symm, piKronecker_mul]
  rw [show (fun v ↦ (siteMatrix A v)ᴴ * siteMatrix A v) = fun v ↦ 1 from
    funext (siteMatrix_isometry hA), piKronecker_one]
  exact submatrix_one_equiv _

private lemma bondIsometry_mulVec (x : RegionVertexVirtualConfig A Finset.univ → ℂ) :
    bondIsometry A *ᵥ fullRegionVertexVectorEquivEdgePair A x = globalVertexTensorMap A x := by
  funext σ
  rw [globalVertexTensorMap_apply, mulVec, dotProduct]
  refine (Fintype.sum_equiv (fullRegionVertexConfigEquivEdgePair A) _ _ fun η ↦ ?_).symm
  change _ = (∏ v, siteMatrix A v (σ v) ((vertexVirtualConfigEquivEdgePair A).symm
    ((vertexVirtualConfigEquivEdgePair A) (fullRegionVertexConfigEquiv A η)) v)) *
      x ((fullRegionVertexConfigEquivEdgePair A).symm (fullRegionVertexConfigEquivEdgePair A η))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- For an operator `O` on `S`, the operator `Wᴴ O W` acts only on the edges that meet `S`. -/
private lemma bondIsometry_conj_mem_supportedOperators (hA : A.IsIsometric) {S : Finset V}
    {F : Finset (Edge Γ)} (hF : ∀ e : Edge Γ, e.val.1 ∈ S ∨ e.val.2 ∈ S → e ∈ F)
    {O : Matrix (V → Fin d) (V → Fin d) ℂ} (hO : O ∈ supportedOperators (fun _ : V ↦ Fin d) S) :
    (bondIsometry A)ᴴ * O * bondIsometry A ∈
      supportedOperators (fun e : Edge Γ ↦ Fin (A.bondDim e) × Fin (A.bondDim e)) F := by
  induction hO using supportedOperators_induction with
  | prod n hn =>
    have h1 : (bondIsometry A)ᴴ * piKronecker n * bondIsometry A =
        (piKronecker fun v ↦ (siteMatrix A v)ᴴ * n v * siteMatrix A v).submatrix
          (vertexVirtualConfigEquivEdgePair A).symm (vertexVirtualConfigEquivEdgePair A).symm := by
      rw [← piKronecker_mul, ← piKronecker_mul, ← conjTranspose_piKronecker]
      rfl
    rw [h1]
    have h2 (v : V) (hv : v ∉ S) : (siteMatrix A v)ᴴ * n v * siteMatrix A v = 1 := by
      rw [hn v hv, Matrix.mul_one, siteMatrix_isometry hA]
    have h3 (ζ ζ' : EdgePairVirtualConfig A) (v : V)
        (h : ∀ e : Edge Γ, e.val.1 = v ∨ e.val.2 = v → ζ e = ζ' e) :
        (vertexVirtualConfigEquivEdgePair A).symm ζ v =
          (vertexVirtualConfigEquivEdgePair A).symm ζ' v := by
      funext e
      change (if _ then _ else _) = if _ then _ else _
      rw [h e.val e.property]
    refine ⟨fun σ τ ⟨e, he, hne⟩ ↦ ?_, fun σ τ σ' τ' h4 h5 h6 h7 ↦ ?_⟩
    · obtain ⟨α, rfl⟩ := (vertexVirtualConfigEquivEdgePair A).surjective σ
      obtain ⟨β, rfl⟩ := (vertexVirtualConfigEquivEdgePair A).surjective τ
      have he' : e.val.1 ∉ S ∧ e.val.2 ∉ S := by
        rw [← not_or]; exact fun h ↦ he (hF e h)
      rw [submatrix_apply, piKronecker_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      by_cases h : α e.val.1 = β e.val.1
      · have h' : α e.val.2 ≠ β e.val.2 := fun h' ↦ hne (Prod.ext (congrFun h _) (congrFun h' _))
        exact Finset.prod_eq_zero (Finset.mem_univ e.val.2) (by rw [h2 _ he'.2, one_apply_ne h'])
      · exact Finset.prod_eq_zero (Finset.mem_univ e.val.1) (by rw [h2 _ he'.1, one_apply_ne h])
    · rw [submatrix_apply, submatrix_apply, piKronecker_apply, piKronecker_apply]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ S
      · have hvS {e : Edge Γ} (he : e.val.1 = v ∨ e.val.2 = v) : e.val.1 ∈ S ∨ e.val.2 ∈ S := by
          rcases he with rfl | rfl
          exacts [Or.inl hv, Or.inr hv]
        rw [h3 σ σ' v fun e he ↦ h4 e (hF e (hvS he)),
          h3 τ τ' v fun e he ↦ h5 e (hF e (hvS he))]
      · rw [h2 v hv]
        refine (Matrix.one_apply (α := ℂ)).trans
          ((if_congr ?_ rfl rfl).trans (Matrix.one_apply (α := ℂ)).symm)
        rw [funext_iff, funext_iff]
        refine forall_congr' fun e ↦ ?_
        change ((if _ then _ else _) = if _ then _ else _) ↔
          ((if _ then _ else _) = if _ then _ else _)
        by_cases he : e.val ∈ F
        · rw [h4 _ he, h5 _ he]
        · rw [h6 _ he, h7 _ he]
          exact iff_of_true rfl rfl
  | add O O' _ _ h h' =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact add_mem h h'
  | smul c O _ h =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact SMulMemClass.smul_mem c h

/-! ### The projection onto the image of the site tensors -/

/-- The projection onto the image of a site tensor. -/
private noncomputable abbrev siteProjection (A : Tensor Γ d) (v : V) : Matrix (Fin d) (Fin d) ℂ :=
  siteMatrix A v * (siteMatrix A v)ᴴ

private lemma siteProjection_mulVec (hA : A.IsIsometric) (v : V) {q : Fin d → ℂ}
    (hq : q ∈ (localTensorMap A v).range) : siteProjection A v *ᵥ q = q := by
  obtain ⟨x, rfl⟩ := hq
  have h : localTensorMap A v x = siteMatrix A v *ᵥ x := (LinearMap.toMatrix'_mulVec _ x).symm
  rw [h, mulVec_mulVec, Matrix.mul_assoc, siteMatrix_isometry hA, Matrix.mul_one]

/-- The projection onto the images of the site tensors at the sites of `S`. -/
private noncomputable def imageProjection (A : Tensor Γ d) (S : Finset V) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  piKronecker fun v ↦ if v ∈ S then siteProjection A v else 1

private lemma imageProjection_mem (S : Finset V) :
    imageProjection A S ∈ supportedOperators (fun _ : V ↦ Fin d) S :=
  piKronecker_mem_supportedOperators fun _ hv ↦ ite_eq_right hv

private lemma imageProjection_isHermitian (S : Finset V) : (imageProjection A S).IsHermitian := by
  rw [IsHermitian, imageProjection, conjTranspose_piKronecker]
  congr 1
  funext v
  split_ifs <;> simp [siteProjection]

private lemma bondIsometry_mul_conjTranspose :
    bondIsometry A * (bondIsometry A)ᴴ = imageProjection A Finset.univ := by
  rw [bondIsometry, conjTranspose_submatrix, conjTranspose_piKronecker, submatrix_mul_equiv,
    piKronecker_mul]
  simp [imageProjection, siteProjection]

private lemma imageProjection_mul (hA : A.IsIsometric) (S T : Finset V) :
    imageProjection A S * imageProjection A T = imageProjection A (S ∪ T) := by
  rw [imageProjection, imageProjection, imageProjection, piKronecker_mul]
  congr 1
  funext v
  have h : siteProjection A v * siteProjection A v = siteProjection A v := by
    rw [siteProjection, Matrix.mul_assoc, ← Matrix.mul_assoc _ (siteMatrix A v),
      siteMatrix_isometry hA, Matrix.one_mul]
  by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ T <;> simp [h1, h2, h]

private lemma imageProjection_mul_bondIsometry (hA : A.IsIsometric) (S : Finset V) :
    imageProjection A S * bondIsometry A = bondIsometry A := by
  have h : bondIsometry A = imageProjection A Finset.univ * bondIsometry A := by
    rw [← bondIsometry_mul_conjTranspose, Matrix.mul_assoc, bondIsometry_conjTranspose_mul_self hA,
      Matrix.mul_one]
  rw [h, ← Matrix.mul_assoc, imageProjection_mul hA,
    Finset.union_eq_right.mpr (Finset.subset_univ S)]

/-- An operator on `B` that lives on the image of the site tensors and vanishes there is zero. -/
private lemma eq_zero_of_conj_eq_zero (hA : A.IsIsometric) {B : Finset V}
    {C : Matrix (V → Fin d) (V → Fin d) ℂ} (hC : C ∈ supportedOperators (fun _ : V ↦ Fin d) B)
    (h1 : imageProjection A B * C = C) (h2 : C * imageProjection A B = C)
    (h0 : (bondIsometry A)ᴴ * C * bondIsometry A = 0) : C = 0 := by
  have hU : imageProjection A B * imageProjection A Bᶜ = imageProjection A Finset.univ := by
    rw [imageProjection_mul hA, Finset.union_compl]
  have hC' : C * imageProjection A Bᶜ = C * imageProjection A Finset.univ := by
    rw [← hU, ← Matrix.mul_assoc, h2]
  have hc : imageProjection A Finset.univ * C = C * imageProjection A Finset.univ := by
    calc imageProjection A Finset.univ * C = imageProjection A Bᶜ * (imageProjection A B * C) := by
          rw [← Matrix.mul_assoc, imageProjection_mul hA, Finset.union_comm, Finset.union_compl]
      _ = C * imageProjection A Finset.univ := by
          rw [h1, ← hC', (commute_of_mem_supportedOperators_of_disjoint hC (imageProjection_mem _)
            disjoint_compl_right).eq]
  refine (eq_zero_or_eq_zero_of_mul_eq_zero hC (imageProjection_mem (A := A) Bᶜ)
    disjoint_compl_right
    ?_).resolve_right fun h ↦ ?_
  · calc C * imageProjection A Bᶜ
        = imageProjection A Finset.univ * C * imageProjection A Finset.univ := by
          rw [hc, Matrix.mul_assoc, imageProjection_mul hA, Finset.union_self, hC']
      _ = bondIsometry A * ((bondIsometry A)ᴴ * C * bondIsometry A) * (bondIsometry A)ᴴ := by
          simp only [← bondIsometry_mul_conjTranspose, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · have h3 := imageProjection_mul_bondIsometry hA Bᶜ
    rw [h, Matrix.zero_mul] at h3
    have h4 := bondIsometry_conjTranspose_mul_self hA
    rw [← h3, Matrix.mul_zero] at h4
    let ζ : EdgePairVirtualConfig A := fun e ↦ (⟨0, hA.bondDim_pos e⟩, ⟨0, hA.bondDim_pos e⟩)
    exact zero_ne_one ((congrFun (congrFun h4 ζ) ζ).trans (Matrix.one_apply_eq ζ))

/-! ### Bell projections -/

/-- The projection onto the Bell vector of an edge. -/
private noncomputable def bellProjection (A : Tensor Γ d) (e : Edge Γ) :
    Matrix (Fin (A.bondDim e) × Fin (A.bondDim e)) (Fin (A.bondDim e) × Fin (A.bondDim e)) ℂ :=
  (A.bondDim e : ℂ)⁻¹ • vecMulVec (virtualBondBell A.bondDim e) (virtualBondBell A.bondDim e)

omit [Fintype V] in
private lemma bellProjection_apply (e : Edge Γ) (a b) : bellProjection A e a b =
    (A.bondDim e : ℂ)⁻¹ * (virtualBondBell A.bondDim e a * virtualBondBell A.bondDim e b) :=
  rfl

/-- The Bell projection of the edge `e`, acting on all edges. -/
private noncomputable abbrev bellAt (A : Tensor Γ d) (e : Edge Γ) :
    Matrix (EdgePairVirtualConfig A) (EdgePairVirtualConfig A) ℂ :=
  placeAt (X := fun e : Edge Γ ↦ Fin (A.bondDim e) × Fin (A.bondDim e)) e (bellProjection A e)

omit [Fintype V] in
private lemma sum_bell_mul_bell (e : Edge Γ) :
    ∑ b, virtualBondBell A.bondDim e b * virtualBondBell A.bondDim e b = A.bondDim e := by
  simp [virtualBondBell, Fintype.sum_prod_type]

private lemma bellAt_mulVec (e : Edge Γ) (x : EdgePairVirtualConfig A → ℂ)
    (ζ : EdgePairVirtualConfig A) :
    (bellAt A e *ᵥ x) ζ = (A.bondDim e : ℂ)⁻¹ * virtualBondBell A.bondDim e (ζ e) *
      ∑ b, virtualBondBell A.bondDim e b * x (Function.update ζ e b) := by
  rw [bellAt, placeAt_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bellProjection_apply]
  ring

private lemma bellAt_mulVec_eq_self_iff (hA : A.IsIsometric) (e : Edge Γ)
    (x : EdgePairVirtualConfig A → ℂ) :
    bellAt A e *ᵥ x = x ↔ ∀ ζ, virtualBondSlice A.bondDim e ζ x ∈
      Submodule.span ℂ {virtualBondBell A.bondDim e} := by
  have hD : (A.bondDim e : ℂ) ≠ 0 := by exact_mod_cast (hA.bondDim_pos e).ne'
  refine ⟨fun h ζ ↦ ?_, fun h ↦ funext fun ζ ↦ ?_⟩
  · refine Submodule.mem_span_singleton.mpr ⟨(A.bondDim e : ℂ)⁻¹ *
      ∑ b, virtualBondBell A.bondDim e b * x (Function.update ζ e b), funext fun p ↦ ?_⟩
    change _ = x (Function.update ζ e p)
    rw [← h, bellAt_mulVec, h]
    simp only [Function.update_self, Function.update_idem, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ζ)
    have hc' (p) : x (Function.update ζ e p) = c * virtualBondBell A.bondDim e p :=
      (congrFun hc p).symm
    rw [bellAt_mulVec]
    simp only [hc', mul_left_comm _ c]
    rw [← Finset.mul_sum, sum_bell_mul_bell]
    have h1 := hc' (ζ e)
    rw [Function.update_eq_self] at h1
    rw [h1]
    field_simp

/-- The product of the Bell projections of the edges in `F`. -/
private noncomputable def bellProd (A : Tensor Γ d) (F : Finset (Edge Γ)) :
    Matrix (EdgePairVirtualConfig A) (EdgePairVirtualConfig A) ℂ :=
  piKronecker (κ := fun e : Edge Γ ↦ Fin (A.bondDim e) × Fin (A.bondDim e))
    fun e ↦ if e ∈ F then bellProjection A e else 1

private lemma bellProjection_mul_self (hA : A.IsIsometric) (e : Edge Γ) :
    bellProjection A e * bellProjection A e = bellProjection A e := by
  have hD : (A.bondDim e : ℂ) ≠ 0 := by exact_mod_cast (hA.bondDim_pos e).ne'
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.mul_apply, bellProjection_apply]
  calc _ = (A.bondDim e : ℂ)⁻¹ * (A.bondDim e : ℂ)⁻¹ * (virtualBondBell A.bondDim e a *
        virtualBondBell A.bondDim e b) *
        ∑ c, virtualBondBell A.bondDim e c * virtualBondBell A.bondDim e c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [bellProjection_apply, bellProjection_apply]
        ring
    _ = _ := by
        rw [sum_bell_mul_bell]
        field_simp

private lemma bellProd_mul (hA : A.IsIsometric) (F F' : Finset (Edge Γ)) :
    bellProd A F * bellProd A F' = bellProd A (F ∪ F') := by
  rw [bellProd, bellProd, bellProd, piKronecker_mul]
  congr 1
  funext e
  have h := bellProjection_mul_self hA e
  by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ F' <;> simp [h1, h2, h]

private lemma bellAt_eq (e : Edge Γ) : bellAt A e = bellProd A {e} := by
  rw [bellAt, placeAt_eq_piKronecker, bellProd]
  congr 1
  funext f
  by_cases h : f = e
  · subst h; simp
  · simp [h]

private lemma bellProd_isHermitian (F : Finset (Edge Γ)) : (bellProd A F).IsHermitian := by
  rw [IsHermitian, bellProd, conjTranspose_piKronecker]
  congr 1
  funext e
  split_ifs
  · refine Matrix.ext fun a b ↦ ?_
    rw [conjTranspose_apply, bellProjection_apply, bellProjection_apply]
    simp only [virtualBondBell]
    split_ifs <;> simp
  · exact conjTranspose_one

/-! ### Regional ground projections in virtual coordinates -/

/-- The operator `Wᴴ P W` on the edge pairs. -/
private noncomputable abbrev pull (A : Tensor Γ d) (P : Matrix (V → Fin d) (V → Fin d) ℂ) :
    Matrix (EdgePairVirtualConfig A) (EdgePairVirtualConfig A) ℂ :=
  (bondIsometry A)ᴴ * P * bondIsometry A

private lemma pull_sub (K K' : Matrix (V → Fin d) (V → Fin d) ℂ) :
    pull A (K - K') = pull A K - pull A K' := by
  rw [pull, Matrix.mul_sub, Matrix.sub_mul]

section Region

variable {P : Matrix (V → Fin d) (V → Fin d) ℂ} {B : Finset V} {F : Finset (Edge Γ)}

/-- `P` is an operator on `B`, the projection onto the vectors that satisfy the parent conditions of
the edges in `F`, and these edges cover `B`. -/
private structure IsEdgeGround (A : Tensor Γ d) (P : Matrix (V → Fin d) (V → Fin d) ℂ)
    (B : Finset V) (F : Finset (Edge Γ)) : Prop where
  proj : IsStarProjection P
  mem : P ∈ supportedOperators (fun _ : V ↦ Fin d) B
  fix : ∀ ψ, P *ᵥ ψ = ψ ↔
    ψ ∈ regionParentGroundSpace A fun f : {f // f ∈ F} ↦ edgePairRegion f.val
  cover : ∀ v ∈ B, ∃ f ∈ F, v ∈ edgePairRegion f

private lemma IsEdgeGround.imageProjection_mul (hA : A.IsIsometric) (h : IsEdgeGround A P B F) :
    imageProjection A B * P = P := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← mulVec_mulVec]
  set ψ := P *ᵥ Pi.single j 1
  have hψ : P *ᵥ ψ = ψ := by rw [mulVec_mulVec, h.proj.isIdempotentElem.eq]
  have h1 := (mem_regionParentGroundSpace_iff _ _ _).mp ((h.fix ψ).mp hψ)
  refine piKronecker_mulVec_eq_self_of_slice _ _ fun v τ ↦ ?_
  split_ifs with hv
  · obtain ⟨f, hf, hvf⟩ := h.cover v hv
    exact siteProjection_mulVec hA v
      (vertexPhysicalSlice_mem_localTensorMap_range A _ hvf τ (h1 ⟨f, hf⟩))
  · exact one_mulVec _

private lemma IsEdgeGround.mul_imageProjection (hA : A.IsIsometric) (h : IsEdgeGround A P B F) :
    P * imageProjection A B = P := by
  have h1 := congrArg conjTranspose (h.imageProjection_mul hA)
  rwa [conjTranspose_mul, (imageProjection_isHermitian B).eq,
    show Pᴴ = P from h.proj.isSelfAdjoint] at h1

private lemma IsEdgeGround.mul_bondIsometry (hA : A.IsIsometric) (h : IsEdgeGround A P B F) :
    P * bondIsometry A = bondIsometry A * pull A P := by
  have hc : Commute P (imageProjection A Bᶜ) :=
    commute_of_mem_supportedOperators_of_disjoint h.mem (imageProjection_mem _)
      disjoint_compl_right
  have h1 : imageProjection A Finset.univ * P * bondIsometry A = P * bondIsometry A := by
    rw [← Finset.union_compl B, Finset.union_comm, ← _root_.TNLean.PEPS.imageProjection_mul hA,
      Matrix.mul_assoc _ _ P, h.imageProjection_mul hA, ← hc.eq, Matrix.mul_assoc,
      imageProjection_mul_bondIsometry hA]
  rw [← h1, ← bondIsometry_mul_conjTranspose]
  simp only [Matrix.mul_assoc]

private lemma IsEdgeGround.pull_isHermitian (h : IsEdgeGround A P B F) :
    (pull A P).IsHermitian := by
  rw [IsHermitian, pull, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    show Pᴴ = P from h.proj.isSelfAdjoint, Matrix.mul_assoc]

private lemma IsEdgeGround.pull_mul (hA : A.IsIsometric) (h : IsEdgeGround A P B F)
    (K : Matrix (V → Fin d) (V → Fin d) ℂ) : pull A P * pull A K = pull A (P * K) := by
  have h1 := h.mul_bondIsometry hA
  have h2 := congrArg conjTranspose h1
  rw [conjTranspose_mul, conjTranspose_mul, h.pull_isHermitian.eq,
    show Pᴴ = P from h.proj.isSelfAdjoint] at h2
  calc pull A P * pull A K = pull A P * (bondIsometry A)ᴴ * K * bondIsometry A := by
        simp only [Matrix.mul_assoc]
    _ = pull A (P * K) := by
        rw [← h2]
        simp only [Matrix.mul_assoc]

private lemma IsEdgeGround.bellAt_mul_pull (hA : A.IsIsometric) (h : IsEdgeGround A P B F)
    {f : Edge Γ} (hf : f ∈ F) : bellAt A f * pull A P = pull A P := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← mulVec_mulVec]
  set y := pull A P *ᵥ Pi.single j 1
  have h0 : P * (bondIsometry A * pull A P) = bondIsometry A * pull A P := by
    rw [← h.mul_bondIsometry hA, ← Matrix.mul_assoc, h.proj.isIdempotentElem.eq]
  have h1 : P *ᵥ (bondIsometry A *ᵥ y) = bondIsometry A *ᵥ y := by
    rw [show bondIsometry A *ᵥ y = (bondIsometry A * pull A P) *ᵥ Pi.single j 1 from
      mulVec_mulVec _ _ _, mulVec_mulVec, h0]
  obtain ⟨x, hx⟩ := (fullRegionVertexVectorEquivEdgePair A).surjective y
  have h2 : bondIsometry A *ᵥ y ∈ (vertexVirtualParentGroundSpace A
      fun f : {f // f ∈ F} ↦ edgePairRegion f.val).map (globalVertexTensorMap A) := by
    rw [vertexVirtualParentGroundSpace_map_globalVertexTensorMap A hA.isInjective.isVertexInjective]
    refine ⟨?_, (h.fix _).mp h1⟩
    rw [← hx, bondIsometry_mulVec]
    exact globalVertexTensorMap_mem_vertexImageGroundSpace A hA.isInjective.isVertexInjective x
  obtain ⟨x', hx', hxy⟩ := h2
  rw [← bondIsometry_mulVec] at hxy
  have h3 := congrArg ((bondIsometry A)ᴴ *ᵥ ·) hxy
  simp only [mulVec_mulVec, bondIsometry_conjTranspose_mul_self hA, one_mulVec] at h3
  rw [bellAt_mulVec_eq_self_iff hA, ← h3]
  exact virtualBondSlice_mem_span_of_regionVirtualSlices A (edgePairRegion f) f
    (by simp [edgePairRegion]) (by simp [edgePairRegion])
    ((mem_vertexVirtualParentGroundSpace_iff A _ x').mp hx' ⟨f, hf⟩)

/-- In the coordinates given by `W` a ground projection is a product of Bell projections. -/
private lemma IsEdgeGround.pull_eq (hA : A.IsIsometric) (h : IsEdgeGround A P B F) :
    pull A P = bellProd A F := by
  have h1 : ∀ F' ⊆ F, bellProd A F' * pull A P = pull A P := by
    intro F'
    induction F' using Finset.induction with
    | empty => intro _; simp [bellProd]
    | insert f F' _ ih =>
      intro hF
      rw [Finset.insert_eq, ← bellProd_mul hA, Matrix.mul_assoc,
        ih ((Finset.subset_insert _ _).trans hF), ← bellAt_eq,
        h.bellAt_mul_pull hA (hF (Finset.mem_insert_self _ _))]
  have h2 : P * (bondIsometry A * bellProd A F) = bondIsometry A * bellProd A F := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.fix]
    set x := bellProd A F *ᵥ Pi.single j 1
    have hx (f) (hf : f ∈ F) : bellAt A f *ᵥ x = x := by
      rw [mulVec_mulVec, bellAt_eq, bellProd_mul hA, ← Finset.insert_eq,
        Finset.insert_eq_self.mpr hf]
    obtain ⟨y, hy⟩ := (fullRegionVertexVectorEquivEdgePair A).surjective x
    have h3 : y ∈ vertexVirtualParentGroundSpace A
        fun f : {f // f ∈ F} ↦ edgePairRegion f.val := by
      rw [mem_vertexVirtualParentGroundSpace_iff]
      refine fun f ↦ (dependentRegionSlice_edgePairRegion_mem_range_iff hA.bondDim_pos f.val).mpr ?_
      rw [hy, ← bellAt_mulVec_eq_self_iff hA]
      exact hx _ f.property
    have h4 := Submodule.mem_map_of_mem (f := globalVertexTensorMap A) h3
    rw [vertexVirtualParentGroundSpace_map_globalVertexTensorMap A
      hA.isInjective.isVertexInjective] at h4
    rw [← hy, bondIsometry_mulVec]
    exact h4.2
  have h3 : pull A P * bellProd A F = bellProd A F := by
    rw [pull, Matrix.mul_assoc, Matrix.mul_assoc, h2, ← Matrix.mul_assoc,
      bondIsometry_conjTranspose_mul_self hA, Matrix.one_mul]
  have h4 := congrArg conjTranspose (h1 F subset_rfl)
  rw [conjTranspose_mul, (bellProd_isHermitian F).eq, h.pull_isHermitian.eq] at h4
  exact h4.symm.trans h3

private lemma commute_imageProjection (hA : A.IsIsometric) (h : IsEdgeGround A P B F)
    (S : Finset V) : Commute P (imageProjection A S) := by
  have h1 : imageProjection A S * imageProjection A B =
      imageProjection A (S \ B) * imageProjection A B := by
    rw [imageProjection_mul hA, imageProjection_mul hA, Finset.sdiff_union_self_eq_union]
  have h2 : imageProjection A B * imageProjection A S =
      imageProjection A B * imageProjection A (S \ B) := by
    rw [imageProjection_mul hA, imageProjection_mul hA, Finset.union_sdiff_self_eq_union]
  have h3 : Commute P (imageProjection A (S \ B)) :=
    commute_of_mem_supportedOperators_of_disjoint h.mem (imageProjection_mem _)
      Finset.disjoint_sdiff
  calc P * imageProjection A S = P * (imageProjection A B * imageProjection A S) := by
        rw [← Matrix.mul_assoc, h.mul_imageProjection hA]
    _ = imageProjection A (S \ B) * P := by
        rw [h2, ← Matrix.mul_assoc, h.mul_imageProjection hA, h3.eq]
    _ = imageProjection A S * imageProjection A B * P := by
        rw [h1, Matrix.mul_assoc, h.imageProjection_mul hA]
    _ = imageProjection A S * P := by rw [Matrix.mul_assoc, h.imageProjection_mul hA]

private lemma IsEdgeGround.commute (hA : A.IsIsometric) (h : IsEdgeGround A P B F)
    {P' : Matrix (V → Fin d) (V → Fin d) ℂ} {B' : Finset V} {F' : Finset (Edge Γ)}
    (h' : IsEdgeGround A P' B' F') : Commute P P' := by
  have hBB' : imageProjection A (B ∪ B') = imageProjection A B * imageProjection A B' :=
    (_root_.TNLean.PEPS.imageProjection_mul hA _ _).symm
  have hl {P P' : Matrix (V → Fin d) (V → Fin d) ℂ} {B B' : Finset V} {F F' : Finset (Edge Γ)}
      (h : IsEdgeGround A P B F) (h' : IsEdgeGround A P' B' F') :
      imageProjection A (B ∪ B') * (P * P') = P * P' := by
    rw [← _root_.TNLean.PEPS.imageProjection_mul hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ P, ← (commute_imageProjection hA h B').eq, Matrix.mul_assoc P,
      h'.imageProjection_mul hA, ← Matrix.mul_assoc, h.imageProjection_mul hA]
  have hr {P P' : Matrix (V → Fin d) (V → Fin d) ℂ} {B B' : Finset V} {F F' : Finset (Edge Γ)}
      (h : IsEdgeGround A P B F) (h' : IsEdgeGround A P' B' F') :
      P * P' * imageProjection A (B ∪ B') = P * P' := by
    rw [← _root_.TNLean.PEPS.imageProjection_mul hA, ← Matrix.mul_assoc, Matrix.mul_assoc P,
      (commute_imageProjection hA h' B).eq, ← Matrix.mul_assoc, h.mul_imageProjection hA,
      Matrix.mul_assoc, h'.mul_imageProjection hA]
  have hp {P P' : Matrix (V → Fin d) (V → Fin d) ℂ} {B B' : Finset V} {F F' : Finset (Edge Γ)}
      (h : IsEdgeGround A P B F) (h' : IsEdgeGround A P' B' F') :
      pull A (P * P') = bellProd A (F ∪ F') := by
    rw [← h.pull_mul hA, h.pull_eq hA, h'.pull_eq hA, bellProd_mul hA]
  have hm := h.mem
  have hm' := h'.mem
  refine sub_eq_zero.mp (eq_zero_of_conj_eq_zero hA (B := B ∪ B') ?_ ?_ ?_ ?_)
  · exact sub_mem
      (mul_mem (supportedOperators_mono Finset.subset_union_left hm)
        (supportedOperators_mono Finset.subset_union_right hm'))
      (mul_mem (supportedOperators_mono Finset.subset_union_right hm')
        (supportedOperators_mono Finset.subset_union_left hm))
  · rw [Matrix.mul_sub, hl h h', Finset.union_comm, hl h' h]
  · rw [Matrix.sub_mul, hr h h', Finset.union_comm, hr h' h]
  · change pull A (P * P' - P' * P) = 0
    rw [pull_sub, hp h h', hp h' h, Finset.union_comm, sub_self]

private lemma bellProd_mem (F : Finset (Edge Γ)) : bellProd A F ∈
    supportedOperators (fun e : Edge Γ ↦ Fin (A.bondDim e) × Fin (A.bondDim e)) F :=
  piKronecker_mem_supportedOperators fun _ h ↦ ite_eq_right h

private lemma trace_bellProd_univ (hA : A.IsIsometric) : (bellProd A Finset.univ).trace = 1 := by
  rw [bellProd, trace_piKronecker]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  have hD : (A.bondDim e : ℂ) ≠ 0 := by exact_mod_cast (hA.bondDim_pos e).ne'
  rw [ite_eq_left (Finset.mem_univ e), Matrix.trace]
  simp only [diag_apply, bellProjection_apply]
  rw [← Finset.mul_sum, sum_bell_mul_bell, inv_mul_cancel₀ hD]

/-- The compression of an operator on `F` to the Bell vectors of the edges in `F` is a scalar: the
product `Q` over all edges has rank one, so this holds for `Q`, and the factors outside `F` can be
cancelled. -/
private lemma exists_bellProd_mul_mul (hA : A.IsIsometric) {F : Finset (Edge Γ)}
    {K : Matrix (EdgePairVirtualConfig A) (EdgePairVirtualConfig A) ℂ}
    (hK : K ∈ supportedOperators (fun e : Edge Γ ↦ Fin (A.bondDim e) × Fin (A.bondDim e)) F) :
    ∃ z : ℂ, bellProd A F * K * bellProd A F = z • bellProd A F := by
  have hQ : bellProd A Finset.univ = vecMulVec
      (fun ζ ↦ ∏ e, (A.bondDim e : ℂ)⁻¹ * virtualBondBell A.bondDim e (ζ e))
      fun ζ ↦ ∏ e, virtualBondBell A.bondDim e (ζ e) := by
    ext ζ ζ'
    rw [bellProd, piKronecker_apply, vecMulVec_apply, ← Finset.prod_mul_distrib]
    simp [bellProjection_apply, mul_assoc]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, bellProd A Finset.univ * K * bellProd A Finset.univ =
      z • bellProd A Finset.univ := by
    rw [hQ]
    exact ⟨_, vecMulVec_mul_mul_vecMulVec_eq_trace_smul _ _ K⟩
  have hU : bellProd A F * bellProd A Fᶜ = bellProd A Finset.univ := by
    rw [bellProd_mul hA, Finset.union_compl]
  have hc : bellProd A Fᶜ * K = K * bellProd A Fᶜ :=
    (commute_of_mem_supportedOperators_of_disjoint hK (bellProd_mem _) disjoint_compl_right).eq.symm
  have hz' : bellProd A Finset.univ * K * bellProd A Finset.univ =
      bellProd A F * K * bellProd A Finset.univ := by
    nth_rw 1 [← hU]
    rw [Matrix.mul_assoc (bellProd A F) (bellProd A Fᶜ), hc, Matrix.mul_assoc _ (K * _),
      Matrix.mul_assoc K, bellProd_mul hA, Finset.union_eq_right.mpr (Finset.subset_univ _),
      ← Matrix.mul_assoc]
  refine ⟨z, sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (sub_mem (mul_mem (mul_mem
    (bellProd_mem F) hK) (bellProd_mem F)) (Subalgebra.smul_mem _ (bellProd_mem F) z))
    (bellProd_mem Fᶜ) disjoint_compl_right ?_).resolve_right fun h ↦ ?_)⟩
  · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc _ (bellProd A F), hU, sub_eq_zero, ← hz,
      hz']
  · have h1 := trace_bellProd_univ hA
    rw [← hU, h, Matrix.mul_zero, trace_zero] at h1
    exact zero_ne_one h1

private lemma IsEdgeGround.trace_eq_one (hA : A.IsIsometric)
    (h : IsEdgeGround A P Finset.univ Finset.univ) : P.trace = 1 := by
  have h1 : P.trace = (pull A P).trace := by
    rw [pull, trace_mul_comm, ← Matrix.mul_assoc, bondIsometry_mul_conjTranspose,
      h.imageProjection_mul hA]
  rw [h1, h.pull_eq hA, trace_bellProd_univ hA]

private lemma IsEdgeGround.exists_compression (hA : A.IsIsometric) (h : IsEdgeGround A P B F)
    {S : Finset V} (hS : S ⊆ B) (hF : ∀ e : Edge Γ, e.val.1 ∈ S ∨ e.val.2 ∈ S → e ∈ F)
    {O : Matrix (V → Fin d) (V → Fin d) ℂ} (hO : O ∈ supportedOperators (fun _ : V ↦ Fin d) S) :
    ∃ z : ℂ, P * O * P = z • P := by
  obtain ⟨z, hz⟩ :=
    exists_bellProd_mul_mul hA (bondIsometry_conj_mem_supportedOperators hA hF hO)
  refine ⟨z, sub_eq_zero.mp (eq_zero_of_conj_eq_zero hA (B := B) ?_ ?_ ?_ ?_)⟩
  · exact sub_mem (mul_mem (mul_mem h.mem (supportedOperators_mono hS hO)) h.mem)
      (Subalgebra.smul_mem _ h.mem z)
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul,
      h.imageProjection_mul hA]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul, h.mul_imageProjection hA]
  · have h1 : pull A (P * O * P) = z • pull A P := by
      have h2 : pull A (P * O * P) = pull A (P * O) * pull A P := by
        calc pull A (P * O * P) = (bondIsometry A)ᴴ * (P * O) * (P * bondIsometry A) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [h.mul_bondIsometry hA]
              simp only [Matrix.mul_assoc]
      rw [h2, ← h.pull_mul hA, h.pull_eq hA]
      exact hz
    change pull A (P * O * P - z • P) = 0
    rw [pull_sub, h1, sub_eq_zero, pull, pull, Matrix.mul_smul, Matrix.smul_mul]

end Region

/-! ### The parent Hamiltonian -/

section Parent

open scoped Matrix.Norms.L2Operator

variable {H : (e : Edge Γ) → Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
    (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ}

/-- The interaction with the term `hₑ` on the two endpoints of every edge `e`. -/
noncomputable abbrev edgeParentInteraction (H : (e : Edge Γ) →
    Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
      (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ) :
    Interaction (fun _ : V ↦ Fin d) (edgePairRegion (Γ := Γ)) :=
  Interaction.ofPlace edgePairRegion H

omit [DecidableRel Γ.Adj] [Fintype V] in
private lemma exists_edge_of_adj {v w : V} (h : Γ.Adj v w) :
    ∃ e : Edge Γ, v ∈ edgePairRegion e ∧ edgePairRegion e ⊆ {v, w} := by
  rcases lt_or_gt_of_ne h.ne with h1 | h1
  · exact ⟨⟨(v, w), h1, h⟩, by simp [edgePairRegion], by simp [edgePairRegion]⟩
  · refine ⟨⟨(w, v), h1, h.symm⟩, by simp [edgePairRegion], ?_⟩
    simp [edgePairRegion, Finset.pair_comm]

omit [DecidableRel Γ.Adj] in
/-- In a graph without isolated vertices every site of a ball of positive radius lies on an edge
inside the ball. -/
private lemma exists_edge_of_mem_graphBall (hΓ : ∀ v, ∃ w, Γ.Adj v w) {u v : V} {n : ℕ}
    (hn : 1 ≤ n) (hv : v ∈ graphBall Γ u n) :
    ∃ e : Edge Γ, edgePairRegion e ⊆ graphBall Γ u n ∧ v ∈ edgePairRegion e := by
  suffices h : ∃ w, Γ.Adj v w ∧ w ∈ graphBall Γ u n by
    obtain ⟨w, h, hw⟩ := h
    obtain ⟨e, he, he'⟩ := exists_edge_of_adj h
    exact ⟨e, he'.trans (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)), he⟩
  by_cases huv : u = v
  · subst huv
    obtain ⟨w, hw⟩ := hΓ u
    refine ⟨w, hw, mem_graphBall.mpr ?_⟩
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hw]
    exact_mod_cast hn
  · rw [mem_graphBall] at hv
    have hr : Γ.Reachable u v :=
      SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hv)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    have hnil : ¬ p.Nil := fun h ↦ huv h.eq
    refine ⟨p.penultimate, (p.adj_penultimate hnil).symm, mem_graphBall.mpr ?_⟩
    refine (SimpleGraph.edist_le p.dropLast).trans ((Nat.cast_le.mpr ?_).trans (hp.le.trans hv))
    simp [SimpleGraph.Walk.dropLast, SimpleGraph.Walk.take_length]

omit [DecidableRel Γ.Adj] in
private lemma term_isStarProjection (hH : ∀ e, IsStarProjection (H e)) (e : Edge Γ) :
    IsStarProjection ((edgeParentInteraction H).term e) := by
  rw [Interaction.ofPlace_term]
  exact isStarProjection_place _ (hH e)

omit [DecidableRel Γ.Adj] in
private lemma term_posSemidef (hH : ∀ e, IsStarProjection (H e)) (e : Edge Γ) :
    ((edgeParentInteraction H).term e).PosSemidef :=
  nonneg_iff_posSemidef.mp (term_isStarProjection hH e).nonneg

private lemma isEdgeGround_term (hH : ∀ e, IsStarProjection (H e))
    (hp : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (H e)) (e : Edge Γ) :
    IsEdgeGround A (1 - (edgeParentInteraction H).term e) (edgePairRegion e) {e} where
  proj := (term_isStarProjection hH e).one_sub
  mem := sub_mem (one_mem _) ((edgeParentInteraction H).mem e)
  fix ψ := by
    rw [sub_mulVec, one_mulVec, sub_eq_self, Interaction.ofPlace_term,
      place_mulVec_eq_zero_iff A _ (hp e), mem_regionParentGroundSpace_iff]
    refine ⟨fun h f ↦ ?_, fun h ↦ h ⟨e, Finset.mem_singleton_self e⟩⟩
    obtain ⟨f, hf⟩ := f
    obtain rfl := Finset.mem_singleton.mp hf
    exact h
  cover v hv := ⟨e, Finset.mem_singleton_self e, hv⟩

private lemma isEdgeGround_regionGroundProjection (hH : ∀ e, IsStarProjection (H e))
    (hp : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (H e)) {B : Finset V}
    (hB : ∀ v ∈ B, ∃ e : Edge Γ, edgePairRegion e ⊆ B ∧ v ∈ edgePairRegion e) :
    IsEdgeGround A ((edgeParentInteraction H).regionGroundProjection B) B
      {e | edgePairRegion e ⊆ B} where
  proj := Interaction.isStarProjection_regionGroundProjection _ B
  mem := Interaction.regionGroundProjection_mem_supportedOperators _ B
  fix ψ := by
    rw [Interaction.regionGroundProjection_mulVec_eq_self_iff (term_posSemidef hH),
      mem_regionParentGroundSpace_iff]
    simp only [Interaction.ofPlace_term, place_mulVec_eq_zero_iff A _ (hp _)]
    exact ⟨fun h f ↦ h f.val (Finset.mem_filter.mp f.property).2,
      fun h f hf ↦ h ⟨f, by simpa using hf⟩⟩
  cover v hv := by simpa using hB v hv

/-- **The parent Hamiltonian of an isometric PEPS is commuting.** The projections `hₑ` with
`ker hₑ = 𝒢ₑ` on the pairs of neighbours commute. Source: arXiv:2011.12127, line 2256. -/
theorem Tensor.IsIsometric.commute_parentInteraction_term (hA : A.IsIsometric)
    (hH : ∀ e, IsStarProjection (H e))
    (hp : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (H e)) (e f : Edge Γ) :
    Commute ((edgeParentInteraction H).term e)
      ((edgeParentInteraction H).term f) := by
  have h := (isEdgeGround_term hH hp e).commute hA (isEdgeGround_term hH hp f)
  simpa only [sub_sub_cancel] using
    (Commute.one_right _).sub_right ((Commute.one_left _).sub_left h)

/-- **Topological order of an isometric PEPS.** On a graph without isolated vertices let `P` be the
projection onto the ground space of the ball of radius `r + l`, `l ≥ 1`, about `u`. For an operator
`O` on the ball of radius `r`, `P O P` is a multiple of `P`. An isolated vertex carries no term, so
there every operator would act on the ground space. This gives the conditions TQO-1 and TQO-2 of
Bravyi, Hastings and Michalakis, arXiv:1001.0344. -/
theorem Tensor.IsIsometric.exists_compression_parentInteraction (hA : A.IsIsometric)
    (hΓ : ∀ v, ∃ w, Γ.Adj v w) (hH : ∀ e, IsStarProjection (H e))
    (hp : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (H e)) (u : V) (r : ℕ) {l : ℕ}
    (hl : 1 ≤ l) {O : Matrix (V → Fin d) (V → Fin d) ℂ}
    (hO : O ∈ supportedOperators (fun _ : V ↦ Fin d) (graphBall Γ u r)) :
    let P := (edgeParentInteraction H).regionGroundProjection (graphBall Γ u (r + l))
    ∃ z : ℂ, P * O * P = z • P := by
  intro P
  refine (isEdgeGround_regionGroundProjection hH hp fun v hv ↦
    exists_edge_of_mem_graphBall hΓ (by omega) hv).exists_compression hA
      (graphBall_mono Γ u (by omega)) (fun e he ↦ ?_) hO
  have h1 {v w : V} (hvw : Γ.Adj v w) (hv : v ∈ graphBall Γ u r) :
      w ∈ graphBall Γ u (r + l) := by
    rw [mem_graphBall] at hv ⊢
    calc Γ.edist u w ≤ Γ.edist u v + Γ.edist v w := Γ.edist_triangle
      _ ≤ r + 1 := add_le_add hv (SimpleGraph.edist_eq_one_iff_adj.mpr hvw).le
      _ ≤ (r + l : ℕ) := by exact_mod_cast Nat.add_le_add_left hl r
  have h2 := graphBall_mono Γ u (Nat.le_add_right r l)
  rw [Finset.mem_filter_univ, edgePairRegion, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rcases he with he | he
  · exact ⟨h2 he, h1 e.property.2 he⟩
  · exact ⟨h1 e.property.2.symm he, h2 he⟩

/-- The ground state of the parent Hamiltonian of an isometric PEPS on a graph without isolated
vertices is unique: the trace of the ground projection is one. -/
theorem Tensor.IsIsometric.trace_regionGroundProjection_univ (hA : A.IsIsometric)
    (hΓ : ∀ v, ∃ w, Γ.Adj v w) (hH : ∀ e, IsStarProjection (H e))
    (hp : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (H e)) :
    ((edgeParentInteraction H).regionGroundProjection Finset.univ).trace = 1 := by
  have h := isEdgeGround_regionGroundProjection hH hp (B := Finset.univ) fun v _ ↦ by
    obtain ⟨w, hw⟩ := hΓ v
    obtain ⟨e, he, _⟩ := exists_edge_of_adj hw
    exact ⟨e, Finset.subset_univ _, he⟩
  simp only [Finset.subset_univ, Finset.filter_true] at h
  exact h.trace_eq_one hA

private lemma isUniformlyLocal_parentInteraction (hH : ∀ e, IsStarProjection (H e)) {K : ℝ} {k : ℕ}
    (hK : ∀ x (n : ℕ), ((Finset.univ.filter fun y ↦ Γ.edist x y = n).card : ℝ) ≤
      K * ((n : ℝ) + 1) ^ k) :
    IsUniformlyLocal Γ (edgeParentInteraction H) 1 2 (K * 2 ^ k) K k where
  nonempty e := ⟨e.val.1, by simp [edgePairRegion]⟩
  edist_le e x hx y hy := by
    have h1 := e.property.2
    have h2 : Γ.edist e.val.1 e.val.2 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h1
    simp only [edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [h2, SimpleGraph.edist_comm]
  card_le e := Finset.card_le_two
  sum_norm_le x := by
    calc ∑ e with x ∈ edgePairRegion e, ‖(edgeParentInteraction H).term e‖
        ≤ ∑ e : Edge Γ with x ∈ edgePairRegion e, 1 :=
          Finset.sum_le_sum fun e _ ↦ (term_isStarProjection hH e).norm_le
      _ = ((Finset.univ.filter fun e : Edge Γ ↦ x ∈ edgePairRegion e).card : ℝ) := by simp
      _ ≤ ((Finset.univ.filter fun y ↦ Γ.edist x y = (1 : ℕ)).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
            (fun e ↦ if e.val.1 = x then e.val.2 else e.val.1) (fun e he ↦ ?_) ?_)
          · have h1 := e.property.2
            simp only [edgePairRegion, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Nat.cast_one,
              SimpleGraph.edist_eq_one_iff_adj] at he ⊢
            split_ifs with h
            · exact h ▸ h1
            · rw [he.resolve_left (Ne.symm h)]
              exact h1.symm
          · intro e he f hf hef
            simp only [edgePairRegion, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at he hf hef
            have h1 := e.property.1
            have h2 := f.property.1
            refine Subtype.ext (Prod.ext ?_ ?_) <;> grind
      _ ≤ K * 2 ^ k := (hK x 1).trans_eq (by norm_num)
  card_sphere_le := hK

/-- **Stability of the parent Hamiltonian of an isometric PEPS.** Let `f ≥ 0` decay faster than
every power. There are a threshold `J₀ > 0`, a constant `c₁`, a function `ε` that decays faster
than every power and a length `M₀`, which depend only on `K`, `k`, `f`, `α` and `β`, with the
following property. Let `A` be an isometric PEPS on a finite graph without isolated vertices, whose
spheres of radius `n` have at most `K (n + 1) ^ k` vertices, with at most `K (M + 1) ^ k` vertices
in total and `M ≥ M₀`. Let `H₀` be the sum of the projections `hₑ` with `ker hₑ = 𝒢ₑ` over the
edges, and `Ψ` a sum of Hermitian operators `V_{x,r}` on the balls of radius `r` about the sites
`x`, with `‖V_{x,r}‖ ≤ J f r` and `J ≤ J₀`. Then there are a projection `P` of rank one that
commutes with `H = H₀ + Ψ` and an energy `e` such that `H` is within `ε M` of `e` on the range of
`P`, and `H ≥ e + 1 / 2` on its orthogonal complement. Moreover, for the eigenvalues in decreasing
order, `λᵢ(H)` differs from `e + λᵢ(H₀)` by at most `J c₁ λᵢ(H₀) + ε M`. If `f` decays like a
stretched exponential with the exponent `α`, then `ε` does with the exponent `β < α`.

The review asserts stability for every PEPS with a commuting parent Hamiltonian, arXiv:2011.12127,
line 2256. This is a class of examples for which it holds, by the theorem of Bravyi, Hastings and
Michalakis, arXiv:1001.0344, Theorem `thm:main`, in the form of Michalakis and Zwolak,
arXiv:1109.1588. -/
theorem exists_isometricPEPS_stability (K : ℝ) (k : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasRapidDecay ε ∧
      (HasStretchedRate f α → HasStretchedRate ε β) ∧ ∃ M₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
        {A : Tensor Γ d}, A.IsIsometric → (∀ v, ∃ w, Γ.Adj v w) →
        (∀ x (n : ℕ), ((Finset.univ.filter fun y ↦ Γ.edist x y = n).card : ℝ) ≤
          K * ((n : ℝ) + 1) ^ k) →
        ∀ {H : (e : Edge Γ) → Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
          (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ},
        (∀ e, IsStarProjection (H e)) →
        (∀ e, IsRegionParentInteraction A (edgePairRegion e) (H e)) →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ K * ((M : ℝ) + 1) ^ k →
        ∀ (N : ℕ) (Ψ : Interaction (fun _ : V ↦ Fin d)
          (fun x : V × Fin N ↦ graphBall Γ x.1 (x.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ x, (Ψ.term x).IsHermitian) → (∀ x, ‖Ψ.term x‖ ≤ J * f x.2) →
        let H₀ := (edgeParentInteraction H).hamiltonian
        ∃ (P : Matrix (V → Fin d) (V → Fin d) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (H₀ + Ψ.hamiltonian) P ∧ P.trace = 1 ∧
          ‖(H₀ + Ψ.hamiltonian - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + 1 / 2 : ℝ) : ℂ) • (1 - P) ≤ (H₀ + Ψ.hamiltonian) * (1 - P) ∧
          ∀ (h₀ : H₀.IsHermitian) (h : (H₀ + Ψ.hamiltonian).IsHermitian) i,
            |h.eigenvalues₀ i - (e + h₀.eigenvalues₀ i)| ≤ J * c₁ * h₀.eigenvalues₀ i + ε M := by
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, hε, hεs, M₀, h⟩ :=
    exists_band_stability_of_commute.{u, 0, u} 1 2 1 (K * 2 ^ k) K k hf hf0 hβ hβα hα1
  refine ⟨J₀, hJ₀, c₁, hc₁, ε, hε, hεs, M₀, ?_⟩
  intro V _ _ Γ _ d A hA hΓ hK H hH hp M hM hV N Ψ J hJ hJ1 hΨ hΨn H₀
  have htr := hA.trace_regionGroundProjection_univ hΓ hH hp
  have h0 : (edgeParentInteraction H).zeroSpace ≠ ⊥ := by
    intro h0
    have h1 : (edgeParentInteraction H).regionGroundProjection Finset.univ = 0 := by
      refine Matrix.ext_of_mulVec_single fun j ↦ ?_
      have h2 := (Interaction.regionGroundProjection_univ_mulVec_eq_self_iff
        (Φ := edgeParentInteraction H) (term_posSemidef hH)
        (ψ := WithLp.toLp 2 ((edgeParentInteraction H).regionGroundProjection
          Finset.univ *ᵥ Pi.single j 1))).mp (by
          rw [mulVec_mulVec, (Interaction.isStarProjection_regionGroundProjection
            _ _).isIdempotentElem.eq])
      rw [h0, Submodule.mem_bot] at h2
      rw [zero_mulVec]
      exact (WithLp.toLp_eq_zero 2).mp h2
    rw [h1, trace_zero] at htr
    exact zero_ne_one htr
  obtain ⟨P, e, hP, hc, htrP, h1, h2, h3⟩ := h Γ (edgeParentInteraction H)
    (isUniformlyLocal_parentInteraction hH hK) (term_posSemidef hH)
    (fun e ↦ (term_isStarProjection hH e).isIdempotentElem.eq.ge)
    (hA.commute_parentInteraction_term hH hp) h0 M hM hV
    (fun u r l _ hl _ O hO ↦ hA.exists_compression_parentInteraction hΓ hH hp u r hl hO)
    N Ψ J hJ hJ1 hΨ hΨn
  exact ⟨P, e, hP, hc, htrP.trans htr, h1, h2, h3⟩

end Parent

end TNLean.PEPS
