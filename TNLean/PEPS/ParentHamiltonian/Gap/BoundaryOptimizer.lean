/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryKernel
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# One optimal correction for every left attachment

Fix the middle and right tensors. To bound the projection defect for
all left tensors one can optimize over a single linear correction acting
on the right virtual space with its physical spectator. Singular tensors
are allowed. The required inequality is a convex quadratic constraint,
or equivalently a semidefinite feasibility problem.

The proof passes from separate corrections to one common correction
without changing the constant, using separation of convex sets.
-/

@[expose] public section

noncomputable section

open Finset Module Filter
open scoped Topology

namespace TNLean.PEPS.Overlap

section Envelope

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] {C : Set (ι → H)}

private def upper (C : Set (ι → H)) : Set (ι → ℝ) :=
  {b | ∃ y ∈ C, ∀ i, ‖y i‖ ^ 2 ≤ b i}

omit [ProperSpace H] [Fintype ι] in
private lemma upper_convex (hc : Convex ℝ C) : Convex ℝ (upper C) := by
  rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩ s t hs ht he
  refine ⟨s • x + t • y, hc hx hy hs ht he, fun i ↦ ?_⟩
  have h := ((convexOn_norm (s := (Set.univ : Set H)) convex_univ).pow
    (fun _ _ ↦ norm_nonneg _) 2).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) hs ht he
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (ha i) hs)
    (mul_le_mul_of_nonneg_left (hb i) ht))

omit [NormedSpace ℝ H] [ProperSpace H] in
private lemma tuple_bound {y : ι → H} {b : ι → ℝ} (h : ∀ i, ‖y i‖ ^ 2 ≤ b i)
    {r : ℝ} (hr : ‖b‖ ≤ r) : y ∈ Metric.closedBall (0 : ι → H) (Real.sqrt r) := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i ↦ Real.le_sqrt_of_sq_le ((h i).trans
    ((le_abs_self _).trans ((norm_le_pi_norm b i).trans hr)))

omit [NormedSpace ℝ H] [Fintype ι] in
private lemma upper_closed [Finite ι] (hc : IsClosed C) : IsClosed (upper C) := by
  let := Fintype.ofFinite ι
  apply IsSeqClosed.isClosed
  intro b a hb ha
  choose y hy h using hb
  obtain ⟨r, hr⟩ := ha.norm.bddAbove_range
  obtain ⟨z, _, φ, hφ, hz⟩ :=
    (isCompact_closedBall (0 : ι → H) (Real.sqrt r)).tendsto_subseq
      (fun n ↦ tuple_bound (h n) (hr ⟨n, rfl⟩))
  refine ⟨z, hc.mem_of_tendsto hz (Eventually.of_forall fun i ↦ hy (φ i)), fun i ↦ ?_⟩
  exact le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.mp hz i).norm.pow 2)
    ((tendsto_pi_nhds.mp ha i).comp hφ.tendsto_atTop) fun n ↦ h (φ n) i

/-- A common bound on every nonnegative weighted sum implies a
simultaneous coordinatewise bound. -/
private lemma upper_mem (hc : Convex ℝ C) (hcl : IsClosed C) {b : ι → ℝ}
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
      ∃ y ∈ C, ∑ i, w i * ‖y i‖ ^ 2 ≤ ∑ i, w i * b i) : b ∈ upper C := by
  classical
  by_contra hn
  obtain ⟨f, u, hfu, hu⟩ :=
    geometric_hahn_banach_point_closed (upper_convex hc) (upper_closed hcl) hn
  let c := fun i ↦ f (Pi.single i 1)
  have hf (a : ι → ℝ) : f a = ∑ i, c i * a i := by
    have he : a = ∑ i, a i • (Pi.single i 1 : ι → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    calc
      _ = f (∑ i, a i • (Pi.single i 1 : ι → ℝ)) := congrArg f he
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  let w := fun i ↦ max (c i) 0
  obtain ⟨y, hy, ht⟩ := h w fun _ ↦ le_max_right _ _
  let a := fun i ↦ if 0 ≤ c i then ‖y i‖ ^ 2 else max (‖y i‖ ^ 2) (b i)
  have ha : a ∈ upper C := ⟨y, hy, fun i ↦ by
    dsimp [a]
    split
    · exact le_rfl
    · exact le_max_left _ _⟩
  apply (hu a ha).not_ge
  apply le_trans _ hfu.le
  rw [hf, hf, ← sub_nonpos, ← Finset.sum_sub_distrib]
  rw [← sub_nonpos, ← Finset.sum_sub_distrib] at ht
  refine le_trans (Finset.sum_le_sum (fun i _ ↦ ?_)) ht
  by_cases hi : 0 ≤ c i
  · simp only [a, ite_eq_left hi, w, max_eq_left hi, le_refl]
  · simp only [a, ite_eq_right hi, w, max_eq_right (le_of_not_ge hi), zero_mul, sub_zero]
    exact sub_nonpos.mpr (mul_le_mul_of_nonpos_left (le_max_right _ _) (le_of_not_ge hi))

end Envelope

section Simultaneous

variable {ι D J H : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup J] [Module ℂ J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]
    (P R : D →ₗ[ℂ] H) (L : J →ₗ[ℂ] D →ₗ[ℂ] H)

private def tuples (x : ι → D) : Set (ι → H) :=
  Set.range fun u ↦ fun i ↦ (R + L u) (x i)

private def evaluateAt (x : ι → D) : J →ₗ[ℂ] (ι → H) where
  toFun u i := L u (x i)
  map_add' v w := by rw [map_add]; rfl
  map_smul' z v := by rw [map_smul]; rfl

private lemma tuples_closed [Finite ι] (x : ι → D) : IsClosed (tuples R L x) := by
  let := Fintype.ofFinite ι
  have he : tuples R L x = (fun y ↦ y - R ∘ x) ⁻¹' Set.range (evaluateAt L x) := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, (add_sub_cancel_left (R ∘ x) (evaluateAt L x u)).symm⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (eq_add_of_sub_eq' hu.symm).symm⟩
  rw [he]
  exact (evaluateAt L x).range.isClosed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const)

omit [FiniteDimensional ℂ H] in
private lemma tuples_convex (x : ι → D) : Convex ℝ (tuples R L x) := by
  have he : tuples R L x =
      (fun y ↦ R ∘ x + y) '' ((evaluateAt L x).range.restrictScalars ℝ : Set (ι → H)) := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
  rw [he]
  exact ((evaluateAt L x).range.restrictScalars ℝ).convex.translate _

variable {r : ℝ}

private lemma simultaneous_finite [Finite ι] (hr : 0 < r)
    (h : ∀ n : ℕ, ∀ x : Fin n → D, ∃ u : J,
      r * (∑ i, ‖(R + L u) (x i)‖ ^ 2) ≤ ∑ i, ‖P (x i)‖ ^ 2)
    (x : ι → D) : ∃ u : J, ∀ i, ‖(R + L u) (x i)‖ ^ 2 ≤ ‖P (x i)‖ ^ 2 / r := by
  let := Fintype.ofFinite ι
  let := FiniteDimensional.proper ℂ H
  let b := fun i ↦ ‖P (x i)‖ ^ 2 / r
  suffices b ∈ upper (tuples R L x) by
    obtain ⟨_, ⟨u, rfl⟩, ht⟩ := this
    exact ⟨u, ht⟩
  refine upper_mem (tuples_convex R L x) (tuples_closed R L x) fun w hw ↦ ?_
  let f := fun i ↦ (Real.sqrt (w i) : ℂ) • x i
  let e := (Fintype.equivFin ι).symm
  obtain ⟨u, hu⟩ := h _ (f ∘ e)
  have he (S : D →ₗ[ℂ] H) :
      ∑ i, ‖S ((f ∘ e) i)‖ ^ 2 = ∑ i, w i * ‖S (x i)‖ ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [Function.comp_apply]
    simp only [f, map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (hw _)]
  rw [he, he, mul_comm r] at hu
  refine ⟨_, ⟨u, rfl⟩, ?_⟩
  simp only [b, ← mul_div_assoc, ← Finset.sum_div]
  exact (le_div_iff₀ hr).mpr hu

/-- **Simultaneous quadratic bound for an affine family of residuals.**
If the parameter may be chosen separately for each stack of boundary
vectors, the same bound holds pointwise with a single parameter. -/
theorem uniform_residual [FiniteDimensional ℂ D] (hr : 0 < r)
    (h : ∀ n : ℕ, ∀ x : Fin n → D, ∃ u : J,
      r * (∑ i, ‖(R + L u) (x i)‖ ^ 2) ≤ ∑ i, ‖P (x i)‖ ^ 2) :
    ∃ u : J, ∀ x, r * ‖(R + L u) x‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  classical
  let := FiniteDimensional.proper ℂ H
  let I := Fin (finrank ℂ D)
  let b := finBasis ℂ D
  let q : I → ℝ := fun i ↦ ‖P (b i)‖ ^ 2 / r
  let C := Metric.closedBall (0 : I → H) (Real.sqrt ‖q‖) ∩ tuples R L b
  have hc : IsCompact C :=
    (isCompact_closedBall _ _).inter_right (tuples_closed R L _)
  let eval (x : D) (y : I → H) := ∑ i, b.repr x i • y i
  let T (x : D) := {y | ‖eval x y‖ ^ 2 ≤ ‖P x‖ ^ 2 / r}
  have ht (x : D) : IsClosed (T x) := by
    have he : Continuous (eval x) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.smul (continuous_apply i)
    exact isClosed_le (he.norm.pow 2) continuous_const
  have hv (x : D) (S : D →ₗ[ℂ] H) : eval x (fun i ↦ S (b i)) = S x := by
    simpa only [map_sum, map_smul] using congrArg S (b.sum_repr x)
  have hi (s : Finset D) : (C ∩ ⋂ x ∈ s, T x).Nonempty := by
    let x : I ⊕ s → D := Sum.elim b Subtype.val
    obtain ⟨u, hu⟩ := simultaneous_finite P R L hr h x
    let y := fun i ↦ (R + L u) (b i)
    have hb : ∀ i, ‖y i‖ ^ 2 ≤ q i := fun i ↦ hu (Sum.inl i)
    refine ⟨y, ⟨tuple_bound hb le_rfl, ⟨u, rfl⟩⟩, Set.mem_iInter₂.mpr fun z hz ↦ ?_⟩
    change ‖eval z (fun i ↦ (R + L u) (b i))‖ ^ 2 ≤ _
    rw [hv]
    exact hu (Sum.inr ⟨z, hz⟩)
  obtain ⟨_, ⟨_, ⟨u, rfl⟩⟩, hu⟩ := hc.inter_iInter_nonempty T ht hi
  refine ⟨u, fun x ↦ ?_⟩
  have hx := Set.mem_iInter.mp hu x
  change ‖eval x (fun i ↦ (R + L u) (b i))‖ ^ 2 ≤ ‖P x‖ ^ 2 / r at hx
  rw [hv] at hx
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hr).mp hx)

open scoped InnerProductSpace Matrix ComplexOrder

omit [FiniteDimensional ℂ H] in
private lemma energy_gram [Fintype ι] {σ : Type*} [Fintype σ] (A : Matrix ι σ ℂ) (v : σ → H) :
    ((∑ i, ‖∑ j, A i j • v j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, (Aᴴ * A) j k * ⟪v j, v k⟫_ℂ := by
  rw [Complex.ofReal_sum]
  have he (x : H) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ :=
    by rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  simp only [he, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
    Matrix.conjTranspose_apply, sum_mul, mul_assoc, starRingEnd_apply]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  simp only [mul_left_comm]

omit [FiniteDimensional ℂ H] in
open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma compress_stack [Fintype ι] [FiniteDimensional ℂ D] (x : ι → D) :
    ∃ y : Fin (finrank ℂ D) → D, ∀ T : D →ₗ[ℂ] H,
      ∑ i, ‖T (x i)‖ ^ 2 = ∑ j, ‖T (y j)‖ ^ 2 := by
  classical
  let b := finBasis ℂ D
  let A : Matrix ι (Fin (finrank ℂ D)) ℂ := Matrix.of fun i j ↦ b.repr (x i) j
  obtain ⟨S, hs⟩ : ∃ S, Aᴴ * A = (S : Matrix (Fin (finrank ℂ D)) (Fin (finrank ℂ D)) ℂ)ᴴ * S :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  refine ⟨fun i ↦ ∑ j, S i j • b j, fun T ↦ ?_⟩
  have h (i) : T (x i) = ∑ j, A i j • T (b j) := by
    simpa only [A, Matrix.of_apply, map_sum, map_smul] using (congrArg T (b.sum_repr (x i))).symm
  apply Complex.ofReal_injective
  simp only [h, map_sum, map_smul]
  have ha := energy_gram A (T ∘ b)
  rw [hs] at ha
  exact ha.trans (energy_gram S (T ∘ b)).symm

/-- It suffices to test stacks no larger than the input dimension. -/
theorem uniform_residual_of_finrank [FiniteDimensional ℂ D] (hr : 0 < r)
    (h : ∀ x : Fin (finrank ℂ D) → D, ∃ u : J,
      r * (∑ i, ‖(R + L u) (x i)‖ ^ 2) ≤ ∑ i, ‖P (x i)‖ ^ 2) :
    ∃ u : J, ∀ x, r * ‖(R + L u) x‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  refine uniform_residual P R L hr fun n x ↦ ?_
  obtain ⟨y, hy⟩ := compress_stack (H := H) x
  obtain ⟨u, hu⟩ := h y
  exact ⟨u, by rw [hy (R + L u), hy P]; exact hu⟩

end Simultaneous

section Angle

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ε : ℝ}

private lemma distance_le (V : Submodule ℂ H) {x y : H} (h : x - y ∈ V) :
    ‖Vᗮ.starProjection x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have he := Submodule.starProjection_orthogonal_apply_eq_zero h
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (Vᗮ.norm_starProjection_apply_le y) _

private lemma projection_bound_iff (V : Submodule ℂ H) (x : H) (hε : 0 ≤ ε) :
    ‖V.starProjection x‖ ≤ ε * ‖x‖ ↔
      (1 - ε ^ 2) * ‖x‖ ^ 2 ≤ ‖Vᗮ.starProjection x‖ ^ 2 := by
  have hp := V.norm_sq_eq_add_norm_sq_starProjection x
  constructor
  · intro h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at hs
    linarith only [hp, hs]
  · intro h
    apply le_of_sq_le_sq _ (mul_nonneg hε (norm_nonneg _))
    rw [mul_pow]
    linarith only [hp, h]

/-- The norm test is equivalent to finding one joint correction per
left vector that works for every right vector. -/
theorem angle_iff_distance (U V W : Submodule ℂ H) (hu : W ≤ U) (hv : W ≤ V)
    (hε : 0 ≤ ε) (he : ε < 1) :
    ‖U.starProjection ∘L V.starProjection - W.starProjection‖ ≤ ε ↔
    ∀ x ∈ U, ∃ z ∈ W, ∀ y ∈ V, (1 - ε ^ 2) * ‖x - z‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  constructor
  · intro h x hx
    let z := W.starProjection x
    have hz : z ∈ W := W.starProjection_apply_mem x
    let := FiniteDimensional.completeSpace ℂ H
    let F := U.starProjection ∘L V.starProjection - W.starProjection
    have ha : ContinuousLinearMap.adjoint F (x - z) = V.starProjection (x - z) := by
      apply ext_inner_left ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪U.starProjection (V.starProjection y) - W.starProjection y, x - z⟫_ℂ = _
      rw [inner_sub_left, U.inner_starProjection_left_eq_right,
        W.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr
          (U.sub_mem hx (hu hz)), W.starProjection_apply_eq_zero_iff.mpr
          (Submodule.sub_starProjection_mem_orthogonal x), inner_zero_right, sub_zero,
        V.inner_starProjection_left_eq_right]
    have hp : ‖V.starProjection (x - z)‖ ≤ ε * ‖x - z‖ := by
      rw [← ha]
      exact (ContinuousLinearMap.adjoint F).le_of_opNorm_le
        ((ContinuousLinearMap.adjoint.norm_map F).trans_le h) _
    refine ⟨z, hz, fun y hy ↦ ((projection_bound_iff V _ hε).mp hp).trans
      (distance_le V ?_)⟩
    rw [sub_sub_sub_cancel_left]
    exact V.sub_mem hy (hv hz)
  · intro h
    refine (overlap_of_corrections U V W hu hv hε he ?_).2
    intro x hx
    obtain ⟨z, hz, ht⟩ := h x hx
    have hp := ht _ (V.add_mem (hv hz) (V.starProjection_apply_mem (x - z)))
    rw [← sub_sub, ← Submodule.starProjection_orthogonal_val] at hp
    refine ⟨z, hz, fun y hy ↦ ?_⟩
    calc
      _ = ‖⟪y, V.starProjection (x - z)⟫_ℂ‖ := by
        rw [← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hy]
      _ ≤ _ := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((projection_bound_iff V _ hε).mpr hp) (norm_nonneg _))

end Angle

section Lift

variable {L W H : Type*} [Finite L] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {r : ℝ}

private lemma uniform_projection (P : (L → W) →ₗ[ℂ] H) (Y : Submodule ℂ W)
    (hr : 0 < r)
    (h : ∀ (s : (W ⧸ Y) →ₗ[ℂ] W)
        (q : Fin (finrank ℂ (L → W ⧸ Y)) → L → W ⧸ Y),
      ∃ F : (W ⧸ Y) →ₗ[ℂ] W, (∀ z, F z ∈ Y) ∧
        ∀ y : Fin (finrank ℂ (L → W ⧸ Y)) → L → W, (∀ i l, y i l ∈ Y) →
          r * (∑ i, ‖P (s ∘ q i - F ∘ q i)‖ ^ 2) ≤ ∑ i, ‖P (s ∘ q i - y i)‖ ^ 2) :
    ∃ T : W →ₗ[ℂ] W, (∀ z, T z ∈ Y) ∧ (∀ z ∈ Y, T z = z) ∧
      ∀ x, r * ‖P (x - T ∘ x)‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Y.mkQ
    (LinearMap.range_eq_top.mpr Y.mkQ_surjective)
  have hπ (z) : Y.mkQ (s z) = z := LinearMap.congr_fun hs z
  let V := (Submodule.pi Set.univ fun _ : L ↦ Y).map P
  let R := P.comp (s.compLeft L)
  let Q := Vᗮ.starProjection.toLinearMap.comp R
  let B : ((W ⧸ Y) →ₗ[ℂ] Y) →ₗ[ℂ] (L → W ⧸ Y) →ₗ[ℂ] H :=
    { toFun u := -(P.comp ((Y.subtype.comp u).compLeft L))
      map_add' u v := by
        ext x
        change -P ((Y.subtype.comp u) ∘ x + (Y.subtype.comp v) ∘ x) = -P _ + -P _
        rw [map_add, neg_add]
        rfl
      map_smul' c u := by
        ext x
        change -P (c • ((Y.subtype.comp u) ∘ x)) = c • -P _
        rw [map_smul, smul_neg]
        rfl }
  have hu (u : (W ⧸ Y) →ₗ[ℂ] Y) (x) :
      (R + B u) x = P (s ∘ x - (Y.subtype.comp u) ∘ x) := by
    rw [map_sub, sub_eq_add_neg]
    rfl
  have hq (q : Fin (finrank ℂ (L → W ⧸ Y)) → L → W ⧸ Y) :
      ∃ u, r * (∑ i, ‖(R + B u) (q i)‖ ^ 2) ≤ ∑ i, ‖Q (q i)‖ ^ 2 := by
    obtain ⟨F, hf, ht⟩ := h s q
    choose y hy he using fun i ↦ V.starProjection_apply_mem (R (q i))
    refine ⟨F.codRestrict Y hf, ?_⟩
    have he' (i) : Q (q i) = P (s ∘ q i - y i) := by
      change Vᗮ.starProjection (R (q i)) = _
      rw [Submodule.starProjection_orthogonal_val, ← he i, map_sub]
      rfl
    simp only [hu, he']
    exact ht y fun i l ↦ Submodule.mem_pi.mp (hy i) l (Set.mem_univ _)
  obtain ⟨u, hb⟩ := uniform_residual_of_finrank Q R B hr hq
  let F := Y.subtype.comp u
  let T := LinearMap.id - s.comp Y.mkQ + F.comp Y.mkQ
  have hy (z) : s (Y.mkQ z) - z ∈ Y := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Y.mkQ _ = 0
    rw [map_sub, hπ, sub_self]
  refine ⟨T, fun z ↦ Y.add_mem (by simpa only [neg_sub] using! Y.neg_mem (hy z))
    (u _).property, fun z hz ↦ ?_, fun x ↦ ?_⟩
  · have hz' : Y.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hz
    change z - s (Y.mkQ z) + F (Y.mkQ z) = z
    rw [hz', map_zero, map_zero, sub_zero, add_zero]
  · let q := Y.mkQ ∘ x
    have hq' : x - T ∘ x = s ∘ q - F ∘ q := by
      funext l
      change x l - (x l - s (q l) + F (q l)) = s (q l) - F (q l)
      rw [← sub_sub, sub_sub_cancel]
    rw [hq', ← hu]
    refine (hb q).trans (distance_le V ?_)
    exact ⟨s ∘ q - x, Submodule.mem_pi.mpr fun l _ ↦ hy _, P.map_sub _ _⟩

end Lift

section Attachments

variable {L E R α γ a c H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H) (C : c → R → γ → ℂ) (A : a → α → L → ℂ)

/-- Apply the middle tensor with only the right physical spectator. -/
def column (γ : Type*) : (L → E → R → γ → ℂ) →ₗ[ℂ] PiLp 2 (fun _ : γ ↦ H) where
  toFun x := WithLp.toLp 2 fun q ↦ M (fun l e r ↦ x l e r q)
  map_add' x y := by
    ext q
    exact M.map_add (fun l e r ↦ x l e r q) (fun l e r ↦ y l e r q)
  map_smul' z x := by
    ext q
    exact M.map_smul z (fun l e r ↦ x l e r q)

variable [Fintype γ] {ε : ℝ}

/-- A single projection onto the right constraint with norm control in
the seminorm induced by the middle tensor. The bound is on its complement. -/
def HasCorrection (ε : ℝ) : Prop :=
  ∃ T : (E → R → γ → ℂ) →ₗ[ℂ] (E → R → γ → ℂ),
    (∀ z, T z ∈ rightSpace C) ∧ (∀ z ∈ rightSpace C, T z = z) ∧
      ∀ x, (1 - ε ^ 2) * ‖column M γ (x - T ∘ x)‖ ^ 2 ≤ ‖column M γ x‖ ^ 2

private lemma contract_norm_sq [Fintype α] (x : Amplitude α L E R γ) :
    ‖contract M x‖ ^ 2 = ∑ p, ‖column M γ (x p)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

variable [FiniteDimensional ℂ H]

/-- Bound the physical projection defect, with the joint space distinguished.
If the intersection is too large, the defect is one. -/
def Angle [Fintype α] (ε : ℝ) : Prop :=
  let U := (left (γ := γ) A).map (contract M)
  let V := (right (α := α) C).map (contract M)
  let W := (both A C).map (contract M)
  ‖U.starProjection ∘L V.starProjection - W.starProjection‖ ≤ ε

theorem angle_iff [Fintype α] (hε : 0 ≤ ε) (he : ε < 1) :
    Angle M C A ε ↔ ∀ x ∈ left A, ∃ z ∈ both A C, ∀ y ∈ right C,
      (1 - ε ^ 2) * ‖contract M (x - z)‖ ^ 2 ≤ ‖contract M (x - y)‖ ^ 2 := by
  unfold Angle
  dsimp only
  rw [angle_iff_distance _ _ _ (Submodule.map_mono (both_le_left A C))
    (Submodule.map_mono (both_le_right A C)) hε he]
  simp only [map_sub]
  constructor
  · intro h x hx
    obtain ⟨_, ⟨z, hz, rfl⟩, ht⟩ := h _ (Submodule.mem_map_of_mem hx)
    exact ⟨z, hz, fun y hy ↦ ht _ (Submodule.mem_map_of_mem hy)⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, ht⟩ := h x hx
    refine ⟨_, Submodule.mem_map_of_mem hz, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ht y hy

/-- A uniform correction gives the defect bound for any left tensor. -/
theorem HasCorrection.angle [Finite L] [Fintype α] (hε : 0 ≤ ε) (he : ε < 1)
    (h : HasCorrection M C ε) : Angle M C A ε := by
  obtain ⟨T, hr, hf, ht⟩ := h
  refine (angle_iff M C A hε he).mpr fun x hx ↦ ⟨_, act_mem_both C A T hr hx, fun y hy ↦ ?_⟩
  rw [contract_norm_sq, contract_norm_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hs : x p - y p - T ∘ (x p - y p) = x p - T ∘ x p := by
    funext l
    simp only [Pi.sub_apply, Function.comp_apply, map_sub, hf _ ((mem_right_iff C).mp hy p l),
      sub_sub_sub_cancel_right]
  exact (show (1 - ε ^ 2) * ‖column M γ (x p - T ∘ x p)‖ ^ 2 ≤
    ‖column M γ (x p - y p)‖ ^ 2 by rw [← hs]; exact ht _)

private lemma small_residual {D : Type*} [AddCommGroup D] [Module ℂ D]
    (P F : D →ₗ[ℂ] H) (hk : ∀ x, P x = 0 → F x = 0) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ ∀ x, (1 - ε ^ 2) * ‖F x‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective P.rangeRestrict
    P.range_rangeRestrict
  let U := (F.comp s).toContinuousLinearMap
  have hu (x) : F x = U (P.rangeRestrict x) := by
    apply sub_eq_zero.mp
    change F x - F (s (P.rangeRestrict x)) = 0
    rw [← map_sub]
    apply hk
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x)).symm
  have hp : 0 < 1 + ‖U‖ ^ 2 := by positivity
  have hn : 0 ≤ 1 - 1 / (1 + ‖U‖ ^ 2) := sub_nonneg.mpr
    ((div_le_iff₀ hp).mpr (by linarith only [sq_nonneg ‖U‖]))
  refine ⟨_, Real.sqrt_nonneg (1 - 1 / (1 + ‖U‖ ^ 2)),
    (Real.sqrt_lt' one_pos).mpr ?_, fun x ↦ ?_⟩
  · rw [one_pow]
    exact sub_lt_self _ (one_div_pos.mpr hp)
  rw [Real.sq_sqrt hn, sub_sub_cancel, one_div, inv_mul_le_iff₀ hp, hu]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm (P.rangeRestrict x)) 2
  rw [mul_pow] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) (sq_nonneg _))

/-- For fixed right data the linear gluing test already implies a strictly
subunit bound uniform in the other tensor, possibly very close to one. -/
theorem SplitsRows.exists_correction (h : SplitsRows (spectatorKernel γ M) (rightSpace C)) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ HasCorrection M C ε := by
  obtain ⟨T, hr, hf, hk⟩ := h
  let P := column M γ
  let F := P.comp (LinearMap.id - T.compLeft L)
  have ht (x) (hx : P x = 0) : F x = 0 := by
    have hx' : x ∈ spectatorKernel γ M := fun q ↦ congrArg (fun w ↦ w q) hx
    have he : P (T ∘ x) = 0 := by ext q; exact hk _ hx' q
    change P (x - T ∘ x) = 0
    rw [map_sub, hx, he, sub_zero]
  obtain ⟨ε, hε, he, hb⟩ := small_residual P F ht
  exact ⟨ε, hε, he, T, hr, hf, hb⟩

variable [Finite L] [Finite E] [Finite R]

/-- The quotient records the rows still violating the right constraint. -/
abbrev RightQuotient (E : Type*) (C : c → R → γ → ℂ) :=
  (E → R → γ → ℂ) ⧸ rightSpace C

/-- **Exact semidefinite criterion for a fixed right tensor.** Test all
left tensors of just one prescribed size. A common correction is necessary,
even though no linearity or compatibility is assumed of individual tests. -/
theorem hasCorrection_iff_test (hε : 0 ≤ ε) (he : ε < 1) :
    HasCorrection M C ε ↔
      ∀ A : Fin (finrank ℂ (RightQuotient E C)) →
          Fin (finrank ℂ (L → RightQuotient E C)) → L → ℂ, Angle M C A ε := by
  refine ⟨fun h A ↦ h.angle M C A hε he, fun h ↦ ?_⟩
  have hr : 0 < 1 - ε ^ 2 := sub_pos.mpr (pow_lt_one₀ hε he (by decide))
  refine uniform_projection (column M γ) (rightSpace C) hr fun s q ↦ ?_
  let A := leftCoordinates (rightSpace C) q
  obtain ⟨z, hz, ht⟩ :=
    (angle_iff M C A hε he).mp (h A) _ (lift_mem_leftCoordinates (rightSpace C) q s)
  obtain ⟨F, hf, heq⟩ := form_of_both_leftCoordinates C q hz
  refine ⟨F, hf, fun y hy ↦ ?_⟩
  have hb := ht y ((mem_right_iff C).mpr hy)
  have hF : z = fun i ↦ F ∘ q i := funext fun i ↦ funext fun l ↦ (heq i l).symm
  rw [hF, contract_norm_sq, contract_norm_sq] at hb
  exact hb

/-- The same certificate characterizes a uniform bound over every left
physical dimension and every number of open boundary labels. -/
theorem hasCorrection_iff_all (hε : 0 ≤ ε) (he : ε < 1) :
    HasCorrection M C ε ↔
      ∀ n m : ℕ, ∀ A : Fin n → Fin m → L → ℂ, Angle M C A ε :=
  ⟨fun h _ _ A ↦ h.angle M C A hε he,
    fun h ↦ (hasCorrection_iff_test M C hε he).mpr (h _ _)⟩

omit [FiniteDimensional ℂ H] [Finite L] [Finite E] [Finite R] in
/-- A strictly subunit uniform correction also solves exact gluing. -/
theorem HasCorrection.splitsRows (hε : 0 ≤ ε) (he : ε < 1) (h : HasCorrection M C ε) :
    SplitsRows (spectatorKernel γ M) (rightSpace C) := by
  obtain ⟨T, hr, hf, ht⟩ := h
  refine ⟨T, hr, hf, fun x hx ↦ ?_⟩
  have hx' : column M γ x = 0 := by ext q; exact hx q
  have hs := ht x
  rw [hx', norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  have hp : 0 < 1 - ε ^ 2 := sub_pos.mpr (pow_lt_one₀ hε he (by decide))
  have hz : column M γ (x - T ∘ x) = 0 := by
    by_contra hn
    exact (mul_pos hp (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge hs
  rw [map_sub, hx', zero_sub, neg_eq_zero] at hz
  exact fun q ↦ congrArg (fun w ↦ w q) hz

end Attachments

/-- The one-boundary factorization supplies a correction for every right tensor. -/
theorem HasFactorization.hasCorrection {L E R γ c H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype L] [Fintype E] [Fintype R]
    [Fintype γ] (M : (L → E → R → ℂ) →ₗ[ℂ] H) (C : c → R → γ → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1) (hf : HasFactorization M ε) :
    HasCorrection M C ε := by
  obtain ⟨S, T, B, h⟩ := hf
  exact (hasCorrection_iff_test M C hε he).mpr fun A ↦ (h.overlap hε he A C).2

end TNLean.PEPS.Overlap
