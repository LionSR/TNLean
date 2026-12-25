/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.AnticommutatorBound
public import TNLean.PEPS.ParentHamiltonian.Injective.IsometricParentStability
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TNLean.PEPS.ParentHamiltonian.Gap.TorusPlaquetteGap
import TNLean.PEPS.ParentHamiltonian.Region.RegionPhysicalDeformation
import QICLean.Analysis.Order.PosSemidefCommute
import QICLean.ManyBody.Hamiltonian.KernelGap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# The gap of an injective PEPS close to an isometric one

Let every vertex of a finite graph without isolated vertices have at most `Δ` neighbours. For an
injective PEPS `A` let `h_e` be the projection whose kernel is the ground space of the two endpoints
of the edge `e`. If the Gram matrix of the vectors of every site tensor lies between `q > 0` and
`1`, the Hamiltonian `∑ₑ h_e` has a unique ground state and a gap of at least
`q² - (Δ - 1) (1 - q)`. This is positive if `q² > (Δ - 1) (1 - q)`, uniformly in the size of the
graph; the growth of the graph and the bond dimensions do not matter. For `Δ = 4`, the square
lattice, the condition is `q > (√21 - 3) / 2 ≈ 0.791`, that is, all singular values of the site
tensors are above `0.890`.

This is the statement of arXiv:2011.12127, line 2192, that a PEPS close to one with a commuting
parent Hamiltonian has a gap, for nearest-neighbour terms on an arbitrary graph. For `2 × 2` blocks
on the torus it is `TNLean.PEPS.torusParent_deform_gap`. A constant factor at a site does not change
the ground spaces, so the condition on the Gram matrices says that the square of the condition
number of every site tensor is at most `1 / q`.

The method is that of arXiv:1010.3732, Appendix "Robustness of the 2D gap" (lines 2920–3033). The
site tensors are `A_v = R_v W_v` with isometries `W_v` and `√q ≤ R_v ≤ 1`. The projections `k_e` of
the isometric PEPS `W` commute. The terms `h'_e = (R⁻¹ ⊗ R⁻¹) k_e (R⁻¹ ⊗ R⁻¹)` have the kernels of
`h_e`, and `h'_e ≤ q⁻² h_e`. Two different edges have at most one common site, and an edge meets at
most `2 (Δ - 1)` others, so the anticommutator criterion gives the gap of `∑ₑ h'_e`.

## Main statements

* `TNLean.PEPS.edgeTerms_gap_deform_of_commute` — the bound for deformed commuting projections.
* `TNLean.PEPS.isGapped_edgeParent_of_gram_near_one` — the unique ground state and the gap.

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

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- An edge has at most one vertex outside another edge that it meets. -/
private lemma card_edgePairRegion_sdiff_le {e f : Edge Γ}
    (h : ¬ Disjoint (edgePairRegion e) (edgePairRegion f)) :
    (edgePairRegion e \ edgePairRegion f).card ≤ 1 := by
  have h1 : (edgePairRegion e).card ≤ 2 := Finset.card_le_two
  have h2 := Finset.card_sdiff_add_card_inter (edgePairRegion e) (edgePairRegion f)
  have h3 := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h)
  omega

/-- An edge meets at most `2 (Δ - 1)` other edges. -/
private lemma card_meeting_edges_le {Δ : ℕ} (hdeg : ∀ v, Γ.degree v ≤ Δ) (e : Edge Γ) :
    ((Finset.univ.filter fun f : Edge Γ ↦ f ≠ e ∧
      ¬ Disjoint (edgePairRegion e) (edgePairRegion f)).card : ℝ) ≤ 2 * ((Δ : ℝ) - 1) := by
  let S (v : V) := Finset.univ.filter fun f : Edge Γ ↦ v ∈ edgePairRegion f
  have hS (v : V) : (S v).card ≤ Δ := (card_filter_mem_edgePairRegion v).trans_le (hdeg v)
  have hsub : (Finset.univ.filter fun f : Edge Γ ↦ f ≠ e ∧
      ¬ Disjoint (edgePairRegion e) (edgePairRegion f)) ⊆
      (S e.val.1).erase e ∪ (S e.val.2).erase e := by
    intro f hf
    obtain ⟨hne, hd⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hd
    rw [edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [S, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with rfl | rfl
    · exact Or.inl ⟨hne, hv'⟩
    · exact Or.inr ⟨hne, hv'⟩
  have h1 : e ∈ S e.val.1 := by simp [S, edgePairRegion]
  have h2 : e ∈ S e.val.2 := by simp [S, edgePairRegion]
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 := Finset.card_erase_add_one h1
  have h5 := Finset.card_erase_add_one h2
  have h6 := hS e.val.1
  have h7 := hS e.val.2
  have h8 : (Finset.univ.filter fun f : Edge Γ ↦ f ≠ e ∧
      ¬ Disjoint (edgePairRegion e) (edgePairRegion f)).card + 2 ≤ 2 * Δ := by omega
  have h9 : (((Finset.univ.filter fun f : Edge Γ ↦ f ≠ e ∧
      ¬ Disjoint (edgePairRegion e) (edgePairRegion f)).card + 2 : ℕ) : ℝ) ≤ (2 * Δ : ℕ) := by
    exact_mod_cast h8
  push_cast at h9
  linarith

/-- **Deformations of commuting projections on the edges of a graph.** Let every vertex have at most
`Δ` neighbours, let `h_e` be commuting projections on the edges, and let `r ≤ R_v ≤ 1` with `r > 0`.
Every eigenvalue of `∑ₑ (R⁻¹ ⊗ R⁻¹) h_e (R⁻¹ ⊗ R⁻¹)` is `0` or at least `1 - (Δ - 1) x (x - 1)`
with `x = r⁻²`. The method is that of arXiv:1010.3732, lines 2920–3033. -/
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
    μ = 0 ∨ ((1 - ((Δ : ℝ) - 1) * ((r ^ 2)⁻¹ * ((r ^ 2)⁻¹ - 1)) : ℝ) : ℂ) ≤ μ := by
  have hT v := (one_le_inv_mul_inv_le hr (hR1 v) (hR2 v)).1
  have hT1 v := (one_le_inv_mul_inv_le hr (hR1 v) (hR2 v)).2.1
  have hT2 v := (one_le_inv_mul_inv_le hr (hR1 v) (hR2 v)).2.2
  set x := (r ^ 2)⁻¹
  have hx1 : 1 ≤ x := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hr.le hr1)
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hc0 : 0 ≤ x * (x - 1) / 2 := by have := sub_nonneg.mpr hx1; positivity
  have hherm (e : Edge Γ) : (K e).IsHermitian := (hK e).isSelfAdjoint
  have hplace (e : Edge Γ) {M : Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) (edgePairRegion e))
      (ManyBody.RegionConfig (fun _ : V ↦ α) (edgePairRegion e)) ℂ} (hM : 0 ≤ M) :
      0 ≤ ManyBody.place (edgePairRegion e) M :=
    nonneg_iff_posSemidef.mpr (ManyBody.posSemidef_place (nonneg_iff_posSemidef.mp hM))
  have hpos (e : Edge Γ) := hplace e (conjProduct_nonneg hT (hK e).nonneg)
  have hprod {P Q : Matrix (V → α) (V → α) ℂ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : Commute P Q) :
      0 ≤ P * Q + Q * P := by
    have : 0 ≤ P * Q := nonneg_iff_posSemidef.mpr
      (PosSemidef.mul_of_commute (nonneg_iff_posSemidef.mp hP) (nonneg_iff_posSemidef.mp hQ) h.eq)
    exact add_nonneg this (h.eq ▸ this)
  refine eq_zero_or_le_of_hasEigenvalue_of_smul_le_mul_self (Finset.sum_nonneg fun e _ ↦ hpos e)
    (smul_sum_le_sum_mul_sum hpos (fun e ↦ ?_)
      (c := fun e f ↦ if Disjoint (edgePairRegion e) (edgePairRegion f) then 0
        else x * (x - 1) / 2)
      (fun e f ↦ by simp only [disjoint_comm]) (fun e f hef ↦ ?_) (fun e ↦ ?_)) hμ
  · rw [← ManyBody.place_mul]
    exact ManyBody.place_le_place (conjProduct_le_mul_self hT hx0 hT1 hT2 (hherm e)
      (hK e).isIdempotentElem)
  · by_cases hd : Disjoint (edgePairRegion e) (edgePairRegion f)
    · simp only [hd, ite_true, zero_smul, add_zero]
      exact hprod (hpos e) (hpos f) (ManyBody.commute_of_mem_supportedOperators_of_disjoint
        (ManyBody.place_mem_supportedOperators _) (ManyBody.place_mem_supportedOperators _) hd)
    · have h2 := anticommutator_place_deform_nonneg (hherm e) (hK e).isIdempotentElem (hherm f)
        (hK f).isIdempotentElem hT hx1 le_rfl hT1 hT2 (a := 1) (b := 1)
        (card_edgePairRegion_sdiff_le hd)
        (card_edgePairRegion_sdiff_le fun h ↦ hd h.symm) (card_edgePairRegion_inter_le hef) (by
          rw [zero_smul, add_zero]
          exact hprod (hplace e (hK e).nonneg) (hplace f (hK f).nonneg) (hcomm e f))
      simpa only [hd, ite_false, pow_one, mul_zero, zero_add, mul_div_assoc] using h2
  · rw [sub_sub_cancel, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, Finset.filter_filter]
    refine (mul_le_mul_of_nonneg_right (card_meeting_edges_le hdeg e) hc0).trans_eq ?_
    ring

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

/-- If `P` is a projection and `0 ≤ B ≤ c` has the kernel of `P`, then `B ≤ c P`. -/
private lemma le_smul_of_ker_eq {n : Type*} [Fintype n] [DecidableEq n] {P B : Matrix n n ℂ}
    (hP : IsStarProjection P) (hB : 0 ≤ B) {c : ℝ} (hBc : B ≤ c • 1)
    (hker : P.mulVecLin.ker = B.mulVecLin.ker) : B ≤ c • P := by
  have h1 : B * (1 - P) = 0 := by
    refine Matrix.ext_of_mulVec_single fun i ↦ ?_
    rw [zero_mulVec, ← mulVec_mulVec, ← mulVecLin_apply, ← LinearMap.mem_ker, ← hker,
      LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, mul_sub, mul_one, hP.isIdempotentElem.eq,
      sub_self, zero_mulVec]
  have h2 : B * P = B := by rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at h1
  have hPH : Pᴴ = P := hP.isSelfAdjoint
  have h3 : P * B = B := by
    simpa [hPH, (nonneg_iff_posSemidef.mp hB).isHermitian.eq] using congrArg conjTranspose h2
  have := star_left_conjugate_le_conjugate hBc P
  rwa [star_eq_conjTranspose, hPH, h3, h2, mul_smul_comm, mul_one, smul_mul_assoc,
    hP.isIdempotentElem.eq] at this

/-- **An injective PEPS close to an isometric one is gapped.** Let every vertex of a finite graph
without isolated vertices have at most `Δ` neighbours, and let `A` be a PEPS with nonzero bond
spaces such that the Gram matrix of the vectors of every site tensor lies between `q > 0` and `1`.
Let `h_e` be the projections whose kernels are the ground spaces of the pairs of neighbours. Then
the kernel of `∑ₑ h_e` is spanned by the state of `A`, which is not zero, and all other eigenvalues
are at least `q² - (Δ - 1) (1 - q)`, which is positive if `q² > (Δ - 1) (1 - q)`.
Source: arXiv:2011.12127, line 2192, for nearest-neighbour terms; the method is that of
arXiv:1010.3732, lines 2920–3033. -/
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
        (q ^ 2 - ((Δ : ℝ) - 1) * (1 - q)) := by
  set r := √q
  have hrq : r ^ 2 = q := Real.sq_sqrt hq.le
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hgram (v : V) : (gram ℂ fun η ↦ WithLp.toLp 2 (A.component v η)) =
      (of fun s η ↦ A.component v η s)ᴴ * of fun s η ↦ A.component v η s := by
    refine Matrix.ext fun η η' ↦ Eq.trans ?_ (Matrix.mul_apply ..).symm
    simp [gram_apply, PiLp.inner_apply, mul_comm]
  choose R W hRW hW hR1 hR2 using fun v ↦ exists_mul_isometry
    (of fun s η ↦ A.component v η s) hr hr1 (by rw [hrq, ← hgram]; exact hA1 v)
    (by rw [← hgram]; exact hA2 v)
  let B : Tensor Γ d := ⟨A.bondDim, fun v η s ↦ W v s η⟩
  have hB : B.IsIsometric := ⟨hA, fun v η η' ↦ (Matrix.mul_apply ..).symm.trans
    ((congrFun (congrFun (hW v) η) η').trans (Matrix.one_apply (α := ℂ)))⟩
  have hu (v : V) : IsUnit (R v).det := isUnit_det_of_smul_one_le hr (hR1 v)
  have hT v := (one_le_inv_mul_inv_le hr (hR1 v) (hR2 v)).1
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
      rw [hE, ← nonsing_inv_nonsing_inv (R v) (hu v)]; exact (hT v).inv] at this
    simpa only [hE] using this
  have hle (e : Edge Γ) : K' e ≤ (q ^ 2)⁻¹ • h e := by
    refine le_smul_of_ker_eq (hh e) (nonneg_iff_posSemidef.mpr (hK'p e).1) ?_
      ((hp e).2.trans (hK'p e).2.symm)
    refine (conjProduct_le_pow_smul_one hT (inv_nonneg.mpr (sq_nonneg r))
      (fun v ↦ (one_le_inv_mul_inv_le hr (hR1 v) (hR2 v)).2.1)
      (fun v ↦ (one_le_inv_mul_inv_le hr (hR1 v) (hR2 v)).2.2) (hK e).le_one).trans_eq ?_
    rw [hrq, inv_pow, edgePairRegion, Finset.card_pair e.property.1.ne]
  have hinj : A.IsInjective := by
    refine ⟨fun v ↦ ?_, hA⟩
    have hcomp : A.component v = (E v).toLinearMap ∘ B.component v := by
      funext η s
      exact congrFun (congrFun (hRW v) s) η
    rw [hcomp]
    exact (hB.isInjective.isVertexInjective v).map' _ (E v).ker
  have hker := ker_hamiltonian_ofPlace_edgePairs_eq_span A hinj.isVertexInjective hΓ
  have hsum {k : (e : Edge Γ) → Matrix (RegionPhysicalConfig (d := d) (edgePairRegion e))
      (RegionPhysicalConfig (d := d) (edgePairRegion e)) ℂ} (hk : ∀ e, (k e).PosSemidef) :
      (edgeParentInteraction k).hamiltonian.PosSemidef := by
    rw [ManyBody.Interaction.hamiltonian_ofPlace]
    exact posSemidef_sum _ fun e _ ↦ ManyBody.posSemidef_place (hk e)
  have hne : stateCoeff A ≠ 0 := fun h0 ↦ by
    have := finrank_regionParentGroundSpace_edgePairs_eq_one A hinj hΓ
    rw [regionParentGroundSpace_edgePairs_eq_span A hinj.isVertexInjective hΓ, h0,
      Submodule.span_zero_singleton, finrank_bot] at this
    exact zero_ne_one this
  refine ⟨hker h hp, hne, ManyBody.isGapped_zero_iff.mpr ⟨?_, ?_⟩⟩
  · refine (Submodule.ne_bot_iff _).mpr ⟨WithLp.toLp 2 (stateCoeff A), ?_, by simpa using hne⟩
    rw [ManyBody.mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul]
    exact LinearMap.mem_ker.mp ((hker h hp).ge (Submodule.mem_span_singleton_self _))
  · have hgap (μ : ℂ) (hμ : Module.End.HasEigenvalue
        (toEuclideanLin (edgeParentInteraction K').hamiltonian) μ) :=
      edgeTerms_gap_deform_of_commute hdeg hK
        (fun e f ↦ by simpa using hB.commute_parentInteraction_term hK hKp e f) hr hr1 hR1 hR2
        (μ := μ) (by rwa [ManyBody.Interaction.hamiltonian_ofPlace] at hμ)
    have hH := hsum fun e ↦ (hp e).1
    have hH' := hsum fun e ↦ (hK'p e).1
    have hHH : (edgeParentInteraction K').hamiltonian ≤
        (q ^ 2)⁻¹ • (edgeParentInteraction h).hamiltonian := by
      simp only [ManyBody.Interaction.hamiltonian_ofPlace, Finset.smul_sum]
      refine Finset.sum_le_sum fun e _ ↦ (ManyBody.place_le_place (hle e)).trans_eq ?_
      rw [← Complex.coe_smul, ManyBody.place_smul, Complex.coe_smul]
    rw [ManyBody.forall_hasEigenvalue_iff_re_inner hH'] at hgap
    rw [ManyBody.forall_hasEigenvalue_iff_re_inner hH]
    intro v hv
    have hker' : LinearMap.ker (toEuclideanLin (edgeParentInteraction K').hamiltonian) =
        LinearMap.ker (toEuclideanLin (edgeParentInteraction h).hamiltonian) := by
      ext ψ
      have := (Submodule.ext_iff.mp ((hker K' hK'p).trans (hker h hp).symm)) (WithLp.ofLp ψ)
      simpa only [← ManyBody.groundSpace_zero, ManyBody.mem_groundSpace_iff_mulVec,
        Complex.ofReal_zero, zero_smul, LinearMap.mem_ker, mulVecLin_apply] using this
    have h1 := hgap v (by rwa [hker'])
    have h2 := (isPositive_toEuclideanLin_iff.mpr (le_iff.mp hHH)).re_inner_nonneg_right v
    rw [← Complex.coe_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, inner_smul_right, map_sub, sub_nonneg] at h2
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg q)
    simp only [hrq, RCLike.re_to_complex, Complex.re_ofReal_mul] at h3
    calc _ = q ^ 2 * ((1 - ((Δ : ℝ) - 1) * (q⁻¹ * (q⁻¹ - 1))) * ‖v‖ ^ 2) := by
          field_simp
      _ ≤ _ := h3
      _ = _ := by field_simp

end TNLean.PEPS
