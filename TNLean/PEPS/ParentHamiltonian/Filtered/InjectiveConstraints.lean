/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Hamiltonian.SquareGap
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import TNLean.PEPS.ParentHamiltonian.Injective.VertexBondCoordinates

/-!
# Bell constraints of a PEPS in vertex coordinates

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Eq. (6) for PEPS:
the virtual registers at a vertex form one site, and the constraint `P_e` of an edge `e` is the
projector onto the complement of the Bell pair of the edge. It acts on the two endpoints of `e`.

## Main results

* `VertexBell.constraints` — the projections `P_e`.
* `VertexBell.constraints_kernel_eq_span` — their common kernel is the product of Bell pairs.
* `VertexBell.isGapped_sum` — the gap `1` of `∑ P_e`.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.VertexBell

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
  (A : Tensor Γ d)

/-- The projection onto the Bell pair of one edge. -/
def bondProjection (D : ℕ) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then (D : ℂ)⁻¹ else 0

private theorem bondProjection_mulVec (D : ℕ) (x : Fin D × Fin D → ℂ) (p : Fin D × Fin D) :
    (bondProjection D *ᵥ x) p =
      if p.1 = p.2 then (D : ℂ)⁻¹ * ∑ a, x (a, a) else 0 := by
  change ∑ q, (if p.1 = p.2 ∧ q.1 = q.2 then (D : ℂ)⁻¹ else 0) * x q = _
  by_cases hp : p.1 = p.2
  · simp [hp, Fintype.sum_prod_type, Finset.mul_sum, ite_mul]
  · simp [hp]

theorem bondProjection_isStarProjection (D : ℕ) : IsStarProjection (bondProjection D) := by
  constructor
  · apply Matrix.mulVec_injective
    funext x p
    rw [← mulVec_mulVec, bondProjection_mulVec, bondProjection_mulVec]
    have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos p.1).ne'
    simp only [bondProjection_mulVec, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hD]
  · ext p q
    simp only [star_apply, bondProjection, of_apply, apply_ite star, star_inv₀, star_natCast,
      star_zero, and_comm]

/-- The constraint of the edge `e` in edge coordinates. -/
def edgeConstraint (e : Edge Γ) :
    Matrix (EdgePairVirtualConfig A) (EdgePairVirtualConfig A) ℂ :=
  placeAt (X := fun e ↦ Fin (A.bondDim e) × Fin (A.bondDim e)) e (1 - bondProjection (A.bondDim e))

private theorem edgeConstraint_isStarProjection (e : Edge Γ) :
    IsStarProjection (edgeConstraint A e) := by
  have h := (bondProjection_isStarProjection (A.bondDim e)).one_sub
  constructor
  · change edgeConstraint A e * edgeConstraint A e = _
    rw [edgeConstraint, ← placeAt_mul, h.isIdempotentElem.eq]
  · change (edgeConstraint A e)ᴴ = _
    rw [edgeConstraint, ← placeAt_conjTranspose]
    exact congrArg _ h.isSelfAdjoint

private theorem edgeConstraint_commute (e f : Edge Γ) :
    Commute (edgeConstraint A e) (edgeConstraint A f) := by
  by_cases h : e = f
  · subst h; exact Commute.refl _
  · exact commute_of_mem_supportedOperators_of_disjoint
      (placeAt_mem_supportedOperators (X := fun e ↦ Fin (A.bondDim e) × Fin (A.bondDim e)) e _)
      (placeAt_mem_supportedOperators (X := fun e ↦ Fin (A.bondDim e) × Fin (A.bondDim e)) f _)
      (Finset.disjoint_singleton.mpr h)

private theorem edgeConstraint_mulVec_eq_zero_iff (e : Edge Γ) (x : EdgePairVirtualConfig A → ℂ) :
    edgeConstraint A e *ᵥ x = 0 ↔
      ∀ ζ, virtualBondSlice A.bondDim e ζ x ∈ Submodule.span ℂ {virtualBondBell A.bondDim e} := by
  have h1 : ∀ ζ, (edgeConstraint A e *ᵥ x) ζ = x ζ - if (ζ e).1 = (ζ e).2 then
      (A.bondDim e : ℂ)⁻¹ * ∑ a, x (Function.update ζ e (a, a)) else 0 := fun ζ ↦ by
    rw [edgeConstraint, placeAt_mulVec_apply]
    have h2 := congrFun (sub_mulVec 1 (bondProjection (A.bondDim e))
      (virtualBondSlice A.bondDim e ζ x)) (ζ e)
    rw [one_mulVec, Pi.sub_apply, bondProjection_mulVec] at h2
    refine Eq.trans h2 ?_
    change x (Function.update ζ e (ζ e)) - _ = _
    rw [Function.update_eq_self]
    rfl
  constructor
  · intro h ζ
    refine Submodule.mem_span_singleton.mpr
      ⟨(A.bondDim e : ℂ)⁻¹ * ∑ a, x (Function.update ζ e (a, a)), funext fun p ↦ ?_⟩
    have h2 := (h1 (Function.update ζ e p)).symm.trans (congrFun h _)
    simp only [Function.update_self, Function.update_idem] at h2
    change _ * virtualBondBell A.bondDim e p = x (Function.update ζ e p)
    rw [sub_eq_zero.mp h2, virtualBondBell, mul_ite, mul_one, mul_zero]
  · intro h
    funext ζ
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ζ)
    have h2 : ∀ p, x (Function.update ζ e p) = c * virtualBondBell A.bondDim e p :=
      fun p ↦ (congrFun hc p).symm
    have hD : (A.bondDim e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (ζ e).1).ne'
    have h3 := h2 (ζ e)
    rw [Function.update_eq_self] at h3
    rw [h1, h3]
    simp only [h2, virtualBondBell, ite_true, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hD, mul_ite, mul_zero, sub_self,
      Pi.zero_apply]

/-- The virtual registers at a vertex as one site. -/
abbrev VertexSites (A : Tensor Γ d) := Config (LocalVirtualConfig A)

/-- The two endpoints of an edge. -/
def ends (e : Edge Γ) : Finset V := {e.val.1, e.val.2}

/-- The constraints `P_e` of Eq. (6) of arXiv:1508.00570v2 on the endpoints of the edges. -/
def constraints : Interaction (LocalVirtualConfig A) (ends (Γ := Γ)) where
  term e := (edgeConstraint A e).submatrix (vertexVirtualConfigEquivEdgePair A)
    (vertexVirtualConfigEquivEdgePair A)
  mem e := by
    have hne : ∀ (σ τ : VertexSites A) (g : Edge Γ),
        σ g.val.1 = τ g.val.1 → σ g.val.2 = τ g.val.2 →
          vertexVirtualConfigEquivEdgePair A σ g = vertexVirtualConfigEquivEdgePair A τ g :=
      fun σ τ g h1 h2 ↦ Prod.ext (congrFun h1 _) (congrFun h2 _)
    refine mem_supportedOperators_iff.mpr ⟨?_, ?_⟩
    · rintro σ τ ⟨v, hv, hστ⟩
      rw [submatrix_apply, edgeConstraint, placeAt_apply]
      refine ite_eq_right fun h ↦ hστ (funext fun ie ↦ ?_)
      have h1 : ie.val ≠ e := by
        rintro rfl
        rcases ie.property with h | h <;> simp [ends, ← h] at hv
      have h2 := h _ h1
      rcases ie with ⟨g, rfl | rfl⟩
      · exact congrArg Prod.fst h2
      · exact congrArg Prod.snd h2
    · intro σ τ σ' τ' hσ hτ h h'
      have h1 : e.val.1 ∈ ends e := by simp [ends]
      have h2 : e.val.2 ∈ ends e := by simp [ends]
      have hσe := hne σ σ' e (hσ _ h1) (hσ _ h2)
      have hτe := hne τ τ' e (hτ _ h1) (hτ _ h2)
      have key : ∀ (g : Edge Γ), vertexVirtualConfigEquivEdgePair A σ g =
          vertexVirtualConfigEquivEdgePair A τ g ↔ vertexVirtualConfigEquivEdgePair A σ' g =
            vertexVirtualConfigEquivEdgePair A τ' g := fun g ↦ by
        have hv : ∀ (v : V) (i : IncidentEdge Γ v), σ v i = τ v i ↔ σ' v i = τ' v i :=
          fun v i ↦ by
            by_cases hv : v ∈ ends e
            · rw [hσ v hv, hτ v hv]
            · rw [h v hv, h' v hv]; simp
        rw [Prod.ext_iff, Prod.ext_iff]
        exact and_congr (hv _ _) (hv _ _)
      simp only [submatrix_apply, edgeConstraint, placeAt_apply, hσe, hτe]
      exact if_congr (forall_congr' fun g ↦ imp_congr_right fun _ ↦ key g) rfl rfl

theorem constraints_isStarProjection (e : Edge Γ) :
    IsStarProjection ((constraints A).term e) := by
  have h := edgeConstraint_isStarProjection A e
  constructor
  · change (edgeConstraint A e).submatrix _ _ * (edgeConstraint A e).submatrix _ _ = _
    rw [submatrix_mul_equiv, h.isIdempotentElem.eq]; rfl
  · change ((edgeConstraint A e).submatrix _ _)ᴴ = _
    rw [conjTranspose_submatrix]
    exact congrArg (submatrix · _ _) h.isSelfAdjoint

theorem constraints_positive (e : Edge Γ) : ((constraints A).term e).PosSemidef :=
  (constraints_isStarProjection A e).nonneg.posSemidef

theorem constraints_norm_le (e : Edge Γ) : ‖(constraints A).term e‖ ≤ 1 :=
  IsStarProjection.norm_le _ (constraints_isStarProjection A e)

theorem constraints_commute (e f : Edge Γ) :
    Commute ((constraints A).term e) ((constraints A).term f) := by
  change (edgeConstraint A e).submatrix _ _ * (edgeConstraint A f).submatrix _ _ =
    (edgeConstraint A f).submatrix _ _ * (edgeConstraint A e).submatrix _ _
  rw [submatrix_mul_equiv, submatrix_mul_equiv, (edgeConstraint_commute A e f).eq]

/-- The unnormalized product of the Bell pairs of all edges. -/
def bellVector : EuclideanSpace ℂ (VertexSites A) :=
  WithLp.toLp 2 (virtualBondProduct A.bondDim ∘ vertexVirtualConfigEquivEdgePair A)

theorem bellVector_ne_zero (hD : ∀ e, 0 < A.bondDim e) : bellVector A ≠ 0 := by
  intro h
  refine (virtualBondProduct_ne_zero_iff A.bondDim).mpr hD (funext fun ζ ↦ ?_)
  have h1 := congrFun (congrArg WithLp.ofLp h) ((vertexVirtualConfigEquivEdgePair A).symm ζ)
  simpa [bellVector] using h1

/-- The normalized product of the Bell pairs of all edges, the initial state of the algorithm. -/
def bellState : EuclideanSpace ℂ (VertexSites A) :=
  ((‖bellVector A‖⁻¹ : ℝ) : ℂ) • bellVector A

theorem bellState_norm (hD : ∀ e, 0 < A.bondDim e) : ‖bellState A‖ = 1 := by
  rw [bellState, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (bellVector_ne_zero A hD))]

/-- The common kernel of the constraints is spanned by the product of Bell pairs. -/
theorem constraints_kernel_eq_span (hD : ∀ e, 0 < A.bondDim e)
    (x : EuclideanSpace ℂ (VertexSites A)) :
    (∀ e, (constraints A).term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {bellState A} := by
  have h1 : ∀ e, (constraints A).term e *ᵥ x.ofLp = 0 ↔
      edgeConstraint A e *ᵥ (x.ofLp ∘ (vertexVirtualConfigEquivEdgePair A).symm) = 0 := fun e ↦ by
    change (edgeConstraint A e).submatrix _ _ *ᵥ x.ofLp = 0 ↔ _
    rw [submatrix_mulVec_equiv]
    refine ⟨fun h ↦ funext fun ζ ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    simpa using congrFun h ((vertexVirtualConfigEquivEdgePair A).symm ζ)
  have hn : ((‖bellVector A‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (bellVector_ne_zero A hD)))
  simp only [h1, edgeConstraint_mulVec_eq_zero_iff]
  rw [← mem_virtualBondGroundSpace_iff, virtualBondGroundSpace_eq_span, bellState,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hn), Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  refine exists_congr fun c ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply WithLp.ofLp_injective
    funext a
    simpa [bellVector] using congrFun h (vertexVirtualConfigEquivEdgePair A a)
  · rw [← h]
    funext ζ
    simp [bellVector]

/-- The sum of the constraints has the gap `1`. -/
theorem isGapped_sum (hD : ∀ e, 0 < A.bondDim e) :
    IsGapped (constraints A).hamiltonian 0 1 := by
  refine isGapped_zero_sum_of_commute (constraints_isStarProjection A) (constraints_commute A) _ ?_
  rw [groundSpace_zero, Submodule.ne_bot_iff]
  have h1 := (constraints_kernel_eq_span A hD (bellState A)).mpr
    (Submodule.mem_span_singleton_self _)
  refine ⟨bellState A, congrArg (WithLp.toLp 2) (?_ : _ *ᵥ (bellState A).ofLp = 0), ?_⟩
  · rw [sum_mulVec]
    exact Finset.sum_eq_zero fun e _ ↦ h1 e
  · intro h0
    have h2 := bellState_norm A hD
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2

end TNLean.PEPS.VertexBell
