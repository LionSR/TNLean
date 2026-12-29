/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.AnticommutatorBound
public import TNLean.PEPS.ParentHamiltonian.Injective.IsometricParentStability
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TNLean.PEPS.ParentHamiltonian.Gap.StarDeformation
import TNLean.PEPS.ParentHamiltonian.Gap.TorusPlaquetteGap
import TNLean.PEPS.ParentHamiltonian.Region.RegionPhysicalDeformation
import QICLean.ManyBody.Hamiltonian.KernelGap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# The gap of an injective PEPS close to an isometric one

For a finite graph without isolated vertices, let the Gram matrices of the site tensors
satisfy `qᵥ I ≤ Aᵥᴴ Aᵥ ≤ I` with `0 < qᵥ ≤ 1`. The two-site parent with projection terms has
a unique ground state and a gap of at least `min_{uv} (gᵤ + gᵥ - 1)`, where
`gᵥ = nᵥ qᵥ / (nᵥ - 1 + qᵥ)` for a vertex of degree `nᵥ`. In particular, a uniform Gram lower
bound `q` gives a gap of at least `2q - 1` on graphs of arbitrary degree. For maximum degree
`Δ ≥ 1` the bound improves to `2Δq / (Δ - 1 + q) - 1`. For `Δ = 4` this is positive for
`q > 3/7`, i.e. for singular values above `√(3/7)` after normalizing each site to norm one.

This quantifies the discussion of gapped neighbourhoods in arXiv:2011.12127, Section IV.C.3.
The site tensors are `Aᵥ = Rᵥ Wᵥ` with isometries `Wᵥ` and `√qᵥ ≤ Rᵥ ≤ 1`. The projections
`kₑ` of the isometric PEPS commute. Congruence by the inverse filters gives operators whose
kernels are the required local ground spaces. On a star, only the central filter can spoil
commutation. Estimating a whole star at once saves a factor of the degree in the gap loss.

## Main statements

* `TNLean.PEPS.edgeTerms_gap_deform_of_commute` — the bound for inverse-conjugated interactions.
* `TNLean.PEPS.isGapped_edgeParent_of_local_gram` — the criterion for positive edge terms.
* `TNLean.PEPS.isGapped_edgeParent_of_gram_near_one` — the uniform bound for projection terms.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*
- [arXiv:1010.3732](https://arxiv.org/abs/1010.3732) -- N. Schuch, D. Pérez-García, J. I. Cirac,
  *Classifying quantum phases using matrix product states and projected entangled pair states*
-/

public section

open Matrix
open ManyBody (Edge)
open scoped ComplexOrder MatrixOrder

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- Two different edges have at most one vertex in common. -/
private lemma card_edgePairRegion_inter_le {e f : Edge Γ} (h : e ≠ f) :
    (edgePairRegion e ∩ edgePairRegion f).card ≤ 1 := by
  by_contra! hc
  have h1 (g : Edge Γ) : (edgePairRegion g).card ≤ 2 := Finset.card_le_two
  have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left ((h1 e).trans hc)
  have h3 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right ((h1 f).trans hc)
  have h4 : edgePairRegion e = edgePairRegion f := h2.symm.trans h3
  refine h (Subtype.ext (Prod.ext ?_ ?_)) <;>
  · have a1 : e.val.1 ∈ edgePairRegion f := h4 ▸ by simp [edgePairRegion]
    have a2 : e.val.2 ∈ edgePairRegion f := h4 ▸ by simp [edgePairRegion]
    have l1 := e.property.1
    have l2 := f.property.1
    simp only [edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at a1 a2
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> simp_all [lt_asymm]

/-- Specialize the estimate for general supports to the edges of a simple graph. -/
private lemma edgeTerms_gap_of_local_filters {α : Type*} [Fintype α] [DecidableEq α]
    {P K : (e : Edge Γ) → Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) (edgePairRegion e))
      (ManyBody.RegionConfig (fun _ : V ↦ α) (edgePairRegion e)) ℂ}
    (hP : ∀ e, (P e).PosSemidef) {c : ℝ} (hc : 0 < c) (hcP : ∀ e, c • P e ≤ P e * P e)
    (hK : ∀ e, (K e).IsHermitian)
    (hcomm : ∀ e f, Commute (ManyBody.place (edgePairRegion e) (K e))
      (ManyBody.place (edgePairRegion f) (K f)))
    (T : V → Matrix α α ℂ) (hT : ∀ v, (T v).IsHermitian)
    (hk : ∀ e, (toEuclideanLin (ManyBody.place (X := fun _ ↦ α) (edgePairRegion e) (P e))).ker =
      (toEuclideanLin (ManyBody.place (X := fun _ ↦ α) (edgePairRegion e)
        (conjProduct T (edgePairRegion e) (K e)))).ker)
    (q g : V → ℝ) (hq : ∀ v, 0 < q v) (hg : ∀ v, 0 ≤ g v)
    (h1 : ∀ v, 1 ≤ T v * T v) (h2 : ∀ v, T v * T v ≤ (q v)⁻¹ • 1)
    (hstar : ∀ v, g v * ((Γ.degree v : ℝ) - 1 + q v) ≤ Γ.degree v * q v)
    {γ : ℝ} (hγ : ∀ e : Edge Γ, γ + 1 ≤ g e.val.1 + g e.val.2) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin
      (∑ e, ManyBody.place (X := fun _ ↦ α) (edgePairRegion e) (P e))) μ →
      μ = 0 ∨ ((c * γ : ℝ) : ℂ) ≤ μ := by
  refine forall_hasEigenvalue_sum_of_local_filters (ι := Edge Γ) (α := α) edgePairRegion
    (fun _ _ ↦ card_edgePairRegion_inter_le) _
    (fun e ↦ ManyBody.place (edgePairRegion e) (K e))
    (fun e ↦ ManyBody.posSemidef_place (hP e)) hc ?_
    (fun e ↦ ManyBody.isHermitian_place (hK e))
    (fun _ ↦ ManyBody.place_mem_supportedOperators _)
    (fun _ ↦ ManyBody.place_mem_supportedOperators _)
    hcomm T hT ?_ q g hq hg h1 h2 ?_ ?_
  · intro e
    rw [← ManyBody.place_mul, ← Complex.coe_smul, ← ManyBody.place_smul, Complex.coe_smul]
    exact ManyBody.place_le_place (hcP e)
  · intro e
    rw [← place_conjProduct]
    exact hk e
  · intro v
    simpa only [card_filter_mem_edgePairRegion] using hstar v
  · intro e
    rw [edgePairRegion, Finset.card_pair e.property.1.ne, Finset.sum_pair e.property.1.ne]
    norm_num
    exact hγ e

omit [Fintype V] [DecidableRel Γ.Adj] in
private lemma uniform_star_bound {n Δ : ℕ} {q : ℝ} (hd : n ≤ Δ)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ (Δ : ℝ) * q / (Δ - 1 + q) ∧
      (Δ : ℝ) * q / (Δ - 1 + q) * (n - 1 + q) ≤ n * q := by
  by_cases hz : Δ = 0
  · simp [hz, Nat.eq_zero_of_le_zero (hz ▸ hd)]
  have hΔ : 1 ≤ (Δ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hpos := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hΔ) hq
  refine ⟨div_nonneg (by positivity) hpos.le, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have hd' : (n : ℝ) ≤ Δ := by exact_mod_cast hd
  linarith only [mul_nonneg hq.le (mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hq1))]

/-- **Deformations of commuting projections on the edges of a graph.** Let every vertex have
at most `Δ` neighbours, let `Kₑ` be commuting projections on the edges and `r ≤ Rᵥ ≤ 1`
with `r > 0`. Every nonzero eigenvalue of `∑ₑ (R⁻¹ ⊗ R⁻¹) Kₑ (R⁻¹ ⊗ R⁻¹)` is at least
`2Δr² / (Δ - 1 + r²) - 1`. Compare arXiv:1010.3732, Appendix E. -/
theorem edgeTerms_gap_deform_of_commute {α : Type*} [Fintype α] [DecidableEq α] {Δ : ℕ}
    (hdeg : ∀ v, Γ.degree v ≤ Δ)
    {K : (e : Edge Γ) → Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) (edgePairRegion e))
      (ManyBody.RegionConfig (fun _ : V ↦ α) (edgePairRegion e)) ℂ}
    (hK : ∀ e, IsStarProjection (K e))
    (hcomm : ∀ e f, Commute (ManyBody.place (edgePairRegion e) (K e))
      (ManyBody.place (edgePairRegion f) (K f)))
    {R : V → Matrix α α ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hR1 : ∀ v, r • 1 ≤ R v)
    (hR2 : ∀ v, R v ≤ 1) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (toEuclideanLin (∑ e, ManyBody.place (edgePairRegion e)
      (conjProduct (fun v ↦ (R v)⁻¹) (edgePairRegion e) (K e)))) μ) :
    μ = 0 ∨ ((2 * ((Δ : ℝ) * r ^ 2 / (Δ - 1 + r ^ 2)) - 1 : ℝ) : ℂ) ≤ μ := by
  let T v := (R v)⁻¹
  have hT v := one_le_inv_mul_inv_le hr (hR1 v) (hR2 v)
  have h1 v := (hT v).2.1
  have h2 v := (hT v).2.2
  have hs v := uniform_star_bound (hdeg v) (sq_pos_of_pos hr) (pow_le_one₀ hr.le hr1)
  have hK' (e) : (K e).IsHermitian := (hK e).isSelfAdjoint
  let H (e : Edge Γ) := conjProduct T (edgePairRegion e) (K e)
  have hH (e) : (H e).PosSemidef :=
    nonneg_iff_posSemidef.mp (conjProduct_nonneg (fun v ↦ (hT v).1) (hK e).nonneg)
  have hgap := edgeTerms_gap_of_local_filters hH zero_lt_one
    (fun e ↦ by
      rw [one_smul]
      exact conjProduct_le_mul_self (fun v ↦ (hT v).1) (inv_nonneg.mpr (sq_nonneg r))
        h1 h2 (hK' e) (hK e).isIdempotentElem)
    hK' hcomm T (fun v ↦ (hT v).1) (fun _ ↦ rfl) (fun _ ↦ r ^ 2)
    (fun _ ↦ (Δ : ℝ) * r ^ 2 / (Δ - 1 + r ^ 2)) (fun _ ↦ sq_pos_of_pos hr)
    (fun v ↦ (hs v).1) h1 h2 (fun v ↦ (hs v).2)
    (γ := 2 * ((Δ : ℝ) * r ^ 2 / (Δ - 1 + r ^ 2)) - 1) (fun _ ↦ by linarith only)
    μ hμ
  simpa only [one_mul] using hgap

/-- A Hermitian matrix with a positive lower bound is invertible. -/
private lemma isUnit_det_of_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} {r : ℝ} (hr : 0 < r) (h : r • 1 ≤ P) : IsUnit P.det := by
  have := ((PosDef.one (n := n) (R := ℂ)).smul (a := r) hr).add_posSemidef (le_iff.mp h)
  rw [add_sub_cancel] at this
  exact (isUnit_iff_isUnit_det P).mp this.isUnit

open scoped Matrix.Norms.L2Operator in
/-- **Polar decomposition on the left.** If `r² ≤ Mᴴ M ≤ 1` with `0 < r ≤ 1`, then `M = R W` with
an isometry `W` and `r ≤ R ≤ 1`. -/
private lemma exists_mul_isometry {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    [DecidableEq n] (M : Matrix m n ℂ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (h1 : (r ^ 2) • 1 ≤ Mᴴ * M) (h2 : Mᴴ * M ≤ 1) :
    ∃ (R : Matrix m m ℂ) (W : Matrix m n ℂ), M = R * W ∧ Wᴴ * W = 1 ∧ r • 1 ≤ R ∧ R ≤ 1 := by
  cases nonempty_fintype n
  have hG : 0 ≤ Mᴴ * M := nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self M)
  set P := CFC.sqrt (Mᴴ * M) with hP
  have hPP : P * P = Mᴴ * M := CFC.sqrt_mul_sqrt_self _ hG
  have hP0 : 0 ≤ P := CFC.sqrt_nonneg _
  have hP1 : P ≤ 1 := by
    have := CFC.sqrt_le_sqrt _ _ h2
    rwa [CFC.sqrt_one] at this
  have hPr : r • 1 ≤ P := by
    have := CFC.sqrt_le_sqrt _ _ h1
    rwa [CFC.sqrt_unique (b := r • (1 : Matrix n n ℂ)) (by
      rw [smul_mul_smul_comm, one_mul, pow_two]) (smul_nonneg hr.le zero_le_one)] at this
  have hPH : Pᴴ = P := (nonneg_iff_posSemidef.mp hP0).isHermitian.eq
  have hu : IsUnit P.det := isUnit_det_of_smul_one_le hr hPr
  have hW : (M * P⁻¹)ᴴ * (M * P⁻¹) = 1 := by
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, hPH, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ,
      ← hPP, Matrix.mul_assoc P, mul_nonsing_inv P hu, Matrix.mul_one, nonsing_inv_mul P hu]
  set W := M * P⁻¹
  have hWW : W * Wᴴ ≤ 1 := by
    have hproj : IsStarProjection (1 - W * Wᴴ) := by
      refine IsStarProjection.one_sub ⟨?_, ?_⟩
      · rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
      · exact isHermitian_mul_conjTranspose_self W
    exact sub_nonneg.mp hproj.nonneg
  have hconj {X : Matrix n n ℂ} (hX : 0 ≤ X) : 0 ≤ W * X * Wᴴ :=
    nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp hX).mul_mul_conjTranspose_same W)
  refine ⟨W * P * Wᴴ + (1 - W * Wᴴ), W, ?_, hW, sub_nonneg.mp ?_, sub_nonneg.mp ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_assoc _ Wᴴ, hW, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_assoc W Wᴴ, hW, Matrix.mul_one, Matrix.one_mul, sub_self, add_zero,
      Matrix.mul_assoc M, nonsing_inv_mul P hu, Matrix.mul_one]
  · refine (add_nonneg (hconj (sub_nonneg.mpr hPr))
      (smul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hWW))).trans_eq ?_
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    module
  · refine (hconj (sub_nonneg.mpr hP1)).trans_eq ?_
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel

/-- **A gap from the Gram matrices of individual PEPS tensors.** At each vertex of
degree `n` with `q v ≤ Aᵥᴴ Aᵥ ≤ 1` one can take `g v = n * q v / (n - 1 + q v)` or
simply `g v = q v`. For positive edge terms with local gap at least `c`,
every nonzero eigenvalue of their sum is at least `c * γ` if `γ + 1 ≤ g u + g v` on every edge.
Positive bond dimensions and the absence of isolated vertices give a unique ground state.
Compare arXiv:2011.12127, Section IV.C.3, on the gap near a commuting parent. -/
theorem isGapped_edgeParent_of_local_gram {d : ℕ}
    (hΓ : ∀ v, ∃ w, Γ.Adj v w) (A : Tensor Γ d) (hA : ∀ e, 0 < A.bondDim e) (q g : V → ℝ)
    (hq : ∀ v, 0 < q v) (hq1 : ∀ v, q v ≤ 1) (hg : ∀ v, 0 ≤ g v)
    (hstar : ∀ v, g v * ((Γ.degree v : ℝ) - 1 + q v) ≤ Γ.degree v * q v)
    {γ : ℝ} (hγ : ∀ e : Edge Γ, γ + 1 ≤ g e.val.1 + g e.val.2)
    (hA1 : ∀ v, q v • 1 ≤ gram ℂ fun η ↦ WithLp.toLp 2 (A.component v η))
    (hA2 : ∀ v, (gram ℂ fun η ↦ WithLp.toLp 2 (A.component v η)) ≤ 1)
    {h : (e : Edge Γ) → Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
      (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ}
    {c : ℝ} (hc : 0 < c) (hlocal : ∀ e, c • h e ≤ h e * h e)
    (hp : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (h e)) :
    (edgeParentInteraction h).hamiltonian.mulVecLin.ker = Submodule.span ℂ {stateCoeff A} ∧
      stateCoeff A ≠ 0 ∧
      ManyBody.IsGapped (edgeParentInteraction h).hamiltonian 0 (c * γ) := by
  let r (v : V) := √(q v)
  have hrq (v) : r v ^ 2 = q v := Real.sq_sqrt (hq v).le
  have hr (v) : 0 < r v := Real.sqrt_pos.mpr (hq v)
  have hr1 (v) : r v ≤ 1 := Real.sqrt_le_one.mpr (hq1 v)
  have hgram (v : V) : (gram ℂ fun η ↦ WithLp.toLp 2 (A.component v η)) =
      (of fun s η ↦ A.component v η s)ᴴ * of fun s η ↦ A.component v η s := by
    refine Matrix.ext fun η η' ↦ Eq.trans ?_ (Matrix.mul_apply ..).symm
    simp [gram_apply, PiLp.inner_apply, mul_comm]
  choose R W hRW hW hR1 hR2 using fun v ↦ exists_mul_isometry
    (of fun s η ↦ A.component v η s) (hr v) (hr1 v) (by rw [hrq, ← hgram]; exact hA1 v)
    (by rw [← hgram]; exact hA2 v)
  let B : Tensor Γ d := ⟨A.bondDim, fun v η s ↦ W v s η⟩
  have hB : B.IsIsometric := ⟨hA, fun v η η' ↦ (Matrix.mul_apply ..).symm.trans
    ((congrFun (congrFun (hW v) η) η').trans (Matrix.one_apply (α := ℂ)))⟩
  have hu (v : V) : IsUnit (R v).det := isUnit_det_of_smul_one_le (hr v) (hR1 v)
  have hT v := one_le_inv_mul_inv_le (hr v) (hR1 v) (hR2 v)
  let E (v : V) : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    toLin'OfInv (nonsing_inv_mul _ (hu v)) (mul_nonsing_inv _ (hu v))
  have hE (v : V) : LinearMap.toMatrix' (E v).toLinearMap = R v :=
    (congrArg LinearMap.toMatrix' (LinearMap.ext fun _ ↦ rfl)).trans (toMatrix'_mulVecLin (R v))
  have hBA : physicalDeform B (fun v ↦ LinearMap.toMatrix' (E v).toLinearMap) = A := by
    simp only [hE, physicalDeform, B]
    congr 1
    funext v η s
    exact (congrFun (congrFun (hRW v) s) η).symm
  -- The commuting projections of the isometric PEPS and their deformations.
  let K (e : Edge Γ) := canonicalRegionParentInteraction B (edgePairRegion e)
  have hK (e : Edge Γ) : IsStarProjection (K e) :=
    (regionGroundSpaceES B (edgePairRegion e))ᗮ.isStarProjection_starProjectionMatrix
  have hKp (e : Edge Γ) : IsRegionParentInteraction B (edgePairRegion e) (K e) :=
    isRegionParentInteraction_canonical B _
  let K' (e : Edge Γ) := conjProduct (fun v ↦ (R v)⁻¹) (edgePairRegion e) (K e)
  have hK'p (e : Edge Γ) : IsRegionParentInteraction A (edgePairRegion e) (K' e) := by
    have := (hKp e).physicalDeform B _ E
    rw [hBA, deformedRegionInteraction_eq_conjProduct _ E fun v ↦ by
      rw [hE, ← nonsing_inv_nonsing_inv (R v) (hu v)]; exact (hT v).1.inv] at this
    simpa only [hE] using this
  have hinj : A.IsInjective := by
    refine ⟨fun v ↦ ?_, hA⟩
    have hcomp : A.component v = (E v).toLinearMap ∘ B.component v := by
      funext η s
      exact congrFun (congrFun (hRW v) s) η
    rw [hcomp]
    exact (hB.isInjective.isVertexInjective v).map' _ (E v).ker
  have hker := ker_hamiltonian_ofPlace_edgePairs_eq_span A hinj.isVertexInjective hΓ
  have hne : stateCoeff A ≠ 0 := fun h0 ↦ by
    have := finrank_regionParentGroundSpace_edgePairs_eq_one A hinj hΓ
    rw [regionParentGroundSpace_edgePairs_eq_span A hinj.isVertexInjective hΓ, h0,
      Submodule.span_zero_singleton, finrank_bot] at this
    exact zero_ne_one this
  refine ⟨hker h hp, hne, ManyBody.isGapped_zero_iff.mpr ⟨?_, ?_⟩⟩
  · refine (Submodule.ne_bot_iff _).mpr ⟨WithLp.toLp 2 (stateCoeff A), ?_, by simpa using hne⟩
    rw [ManyBody.mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul]
    exact LinearMap.mem_ker.mp ((hker h hp).ge (Submodule.mem_span_singleton_self _))
  · rw [ManyBody.Interaction.hamiltonian_ofPlace]
    refine edgeTerms_gap_of_local_filters (P := h) (K := K) (fun e ↦ (hp e).1) hc hlocal
      (fun e ↦ (hK e).isSelfAdjoint)
      (fun e f ↦ by simpa using hB.commute_parentInteraction_term hK hKp e f)
      (fun v ↦ (R v)⁻¹) (fun v ↦ (hT v).1) ?_ q g hq hg
      (fun v ↦ (hT v).2.1) (fun v ↦ by rw [← hrq]; exact (hT v).2.2) hstar hγ
    intro e
    ext ψ
    simp only [← ManyBody.groundSpace_zero, ManyBody.mem_groundSpace_iff_mulVec,
      Complex.ofReal_zero, zero_smul]
    exact (place_mulVec_eq_zero_iff A _ (hp e) _).trans
      (place_mulVec_eq_zero_iff A _ (hK'p e) _).symm

/-- **An injective PEPS close to an isometric one is gapped.** For projection
interactions on pairs of neighbours of a finite graph without isolated vertices,
a uniform Gram lower bound `q` and upper bound `1` give a gap of at least
`2Δq / (Δ - 1 + q) - 1` for degree bound `Δ ≥ 1`. This is positive for
`q > (Δ - 1) / (2Δ - 1)`. Compare arXiv:2011.12127, Section IV.C.3. -/
theorem isGapped_edgeParent_of_gram_near_one {d Δ : ℕ} (hdeg : ∀ v, Γ.degree v ≤ Δ)
    (hΓ : ∀ v, ∃ w, Γ.Adj v w) (A : Tensor Γ d) (hA : ∀ e, 0 < A.bondDim e) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hA1 : ∀ v, q • 1 ≤ gram ℂ fun η ↦ WithLp.toLp 2 (A.component v η))
    (hA2 : ∀ v, (gram ℂ fun η ↦ WithLp.toLp 2 (A.component v η)) ≤ 1)
    {h : (e : Edge Γ) → Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
      (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ}
    (hh : ∀ e, IsStarProjection (h e))
    (hp : ∀ e, IsRegionParentInteraction A (edgePairRegion e) (h e)) :
    (edgeParentInteraction h).hamiltonian.mulVecLin.ker = Submodule.span ℂ {stateCoeff A} ∧
      stateCoeff A ≠ 0 ∧
      ManyBody.IsGapped (edgeParentInteraction h).hamiltonian 0
        (2 * ((Δ : ℝ) * q / (Δ - 1 + q)) - 1) := by
  let t := (Δ : ℝ) * q / (Δ - 1 + q)
  have hs v := uniform_star_bound (hdeg v) hq hq1
  have hgap := isGapped_edgeParent_of_local_gram hΓ A hA (fun _ ↦ q) (fun _ ↦ t)
    (fun _ ↦ hq) (fun _ ↦ hq1) (fun v ↦ (hs v).1) (fun v ↦ (hs v).2)
    (γ := 2 * t - 1) (fun _ ↦ by linarith only) hA1 hA2 zero_lt_one
    (fun e ↦ by rw [one_smul, (hh e).isIdempotentElem.eq]) hp
  simpa only [one_mul] using hgap

end TNLean.PEPS
