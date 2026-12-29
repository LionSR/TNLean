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
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Channel.PSDConeAutomorphism.MeasurementRankReduction
import QICLean.Channel.Dilation.GramEffectInterval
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

end Simultaneous

open scoped InnerProductSpace Matrix ComplexOrder

private lemma lower_rank_gram {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] E)
    (hn : finrank ℝ E < n ^ 2) :
    ∃ m < n, ∃ B : Matrix (Fin m) (Fin n) ℂ, F (Bᴴ * B) = F 1 := by
  classical
  let T : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℝ] E :=
    { toFun H := F H.val
      map_add' H K := F.map_add _ _
      map_smul' z H := F.map_smul _ _ }
  have hT : ¬ Function.Injective T := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Matrix.finrank_selfAdjoint_matrix, Fintype.card_fin] at h
    exact hn.not_ge h
  obtain ⟨X, hX, hne⟩ := (Submodule.ne_bot_iff _).mp (mt LinearMap.ker_eq_bot.mp hT)
  let A := X.val
  have hA : A.IsHermitian := X.property
  have hF : F A = 0 := hX
  have hne' : hA.eigenvalues ≠ 0 := fun h ↦ hne (Subtype.ext (hA.eigenvalues_eq_zero_iff.mp h))
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne'
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j ↦ |hA.eigenvalues j|) ⟨k, mem_univ _⟩
  let a := hA.eigenvalues i
  have ha : 0 < |a| := (abs_pos.mpr hk).trans_le (hi k (mem_univ _))
  let d := fun j ↦ (1 : ℂ) - (↑a⁻¹ : ℂ) * (hA.eigenvalues j : ℂ)
  have hd : (Matrix.diagonal d).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun j ↦ ?_
    have h : hA.eigenvalues j / a ≤ 1 :=
      (le_abs_self _).trans (by rw [abs_div]; exact (div_le_one ha).mpr (hi j (mem_univ _)))
    have hc : (↑(hA.eigenvalues j / a) : ℂ) ≤ ↑(1 : ℝ) := by exact_mod_cast h
    simpa only [d, div_eq_inv_mul, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
      using sub_nonneg.mpr hc
  have hr : (Matrix.diagonal d).rank < n := by
    rw [Matrix.rank_diagonal]
    have hz : d i = 0 := by
      have : a ≠ 0 := abs_pos.mp ha
      simp [d, ← show a = hA.eigenvalues i from rfl, this]
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_lt (p := fun j ↦ d j ≠ 0) (not_not.mpr hz)
  let U := hA.eigenvectorUnitary
  let Z := Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal d)
  have he : Z = 1 - a⁻¹ • A := by
    have he' : Matrix.diagonal d =
        1 - (↑a⁻¹ : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      rfl
    unfold Z
    rw [he', map_sub, map_one, map_smul, Complex.coe_smul]
    exact congrArg (fun X ↦ 1 - a⁻¹ • X) hA.spectral_theorem.symm
  have hZ : Z.PosSemidef := by
    unfold Z
    rw [Unitary.conjStarAlgAut_apply]
    exact hd.mul_mul_conjTranspose_same _
  have hl : Z.rank < n := by
    unfold Z
    rw [Unitary.conjStarAlgAut_apply]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans_lt hr
  obtain ⟨B, _, hB, _⟩ := hZ.exists_rank_gram_factor_rightInverse
  exact ⟨_, hl, B, by rw [hB, he, map_sub, map_smul, hF, smul_zero, sub_zero]⟩

section Rank

variable {ι D J H : Type*} [Fintype ι] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup J] [Module ℂ J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P R : D →ₗ[ℂ] H) (L : J →ₗ[ℂ] D →ₗ[ℂ] H)

private def stacked (x : ι → D) (T : D →ₗ[ℂ] H) : PiLp 2 (fun _ : ι ↦ H) :=
  WithLp.toLp 2 fun i ↦ T (x i)

private def stackGrad (x : ι → D) : J →ₗ[ℂ] PiLp 2 (fun _ : ι ↦ H) where
  toFun u := stacked x (L u)
  map_add' u v := by ext; simp [stacked]
  map_smul' c u := by ext; simp [stacked]

private lemma exists_normal [FiniteDimensional ℂ H] (x : ι → D) :
    ∃ u, ∀ v, ⟪stacked x (R + L u), stacked x (L v)⟫_ℂ = 0 := by
  let V := (stackGrad L x).range
  obtain ⟨u, hu⟩ := V.starProjection_apply_mem (stacked x R)
  have he : stacked x (R + L (-u)) = stacked x R - V.starProjection (stacked x R) := by
    rw [← hu, map_neg, ← sub_eq_add_neg]
    rfl
  refine ⟨-u, fun v ↦ ?_⟩
  rw [he]
  exact (V.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal _)
    _ ⟨v, rfl⟩

private lemma normal_minimal (x : ι → D) {u : J}
    (hn : ∀ v, ⟪stacked x (R + L u), stacked x (L v)⟫_ℂ = 0) (w : J) :
    ‖stacked x (R + L u)‖ ^ 2 ≤ ‖stacked x (R + L w)‖ ^ 2 := by
  have he : stacked x (R + L w) = stacked x (R + L u) + stacked x (L (w - u)) := by
    rw [map_sub]
    ext i
    simp only [stacked, WithLp.ofLp_toLp, PiLp.add_apply, LinearMap.add_apply, LinearMap.sub_apply]
    abel
  rw [he, norm_add_sq (𝕜 := ℂ), hn, map_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

private def gramEval (x : ι → D) (S T : D →ₗ[ℂ] H) (X : Matrix ι ι ℂ) : ℂ :=
  ∑ j, ∑ k, X j k * ⟪S (x j), T (x k)⟫_ℂ

private def normalConstraints (x : ι → D) (S : D →ₗ[ℂ] H) (r : ℝ) :
    Matrix ι ι ℂ →ₗ[ℝ] (J →ₗ[ℂ] ℂ) × ℝ where
  toFun X :=
    ( { toFun v := gramEval x S (L v) X
        map_add' v w := by
          simp only [gramEval, map_add, LinearMap.add_apply, inner_add_right, mul_add,
            sum_add_distrib]
        map_smul' c v := by
          simp only [gramEval, map_smul, LinearMap.smul_apply, inner_smul_right, RingHom.id_apply,
            smul_eq_mul, Finset.mul_sum, mul_left_comm] },
      r * (gramEval x S S X).re - (gramEval x P P X).re )
  map_add' X Y := by
    apply Prod.ext
    · ext1 v
      simp [gramEval, add_mul, sum_add_distrib]
    · simp [gramEval, add_mul, sum_add_distrib, mul_add]
      ring
  map_smul' c X := by
    have h (A B : D →ₗ[ℂ] H) : gramEval x A B (c • X) = c • gramEval x A B X := by
      simp only [gramEval, Matrix.smul_apply, smul_mul_assoc, Finset.smul_sum]
    apply Prod.ext
    · ext1 v
      exact h S (L v)
    · change r * (gramEval x S S (c • X)).re - (gramEval x P P (c • X)).re =
        c * (r * (gramEval x S S X).re - (gramEval x P P X).re)
      rw [h, h, Complex.real_smul, Complex.real_smul]
      simp
      ring

private lemma gramEval_mix {σ : Type*} [Fintype σ] (x : ι → D) (S T : D →ₗ[ℂ] H)
    (B : Matrix σ ι ℂ) :
    let y := fun i ↦ ∑ j, B i j • x j
    gramEval x S T (Bᴴ * B) = ⟪stacked y S, stacked y T⟫_ℂ := by
  dsimp only
  rw [PiLp.inner_apply]
  simp only [gramEval, stacked, WithLp.ofLp_toLp, map_sum, map_smul, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, mul_assoc, starRingEnd_apply]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private lemma gramEval_one [DecidableEq ι] (x : ι → D) (S T : D →ₗ[ℂ] H) :
    gramEval x S T 1 = ⟪stacked x S, stacked x T⟫_ℂ := by
  simp [gramEval, Matrix.one_apply, PiLp.inner_apply, ite_mul, stacked]

private lemma gram_self (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖v‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma compress_stack [FiniteDimensional ℂ D] (x : ι → D) :
    ∃ y : Fin (finrank ℂ D) → D, ∀ T : D →ₗ[ℂ] H,
      ∑ i, ‖T (x i)‖ ^ 2 = ∑ j, ‖T (y j)‖ ^ 2 := by
  classical
  let b := finBasis ℂ D
  let A : Matrix ι (Fin (finrank ℂ D)) ℂ := Matrix.of fun i j ↦ b.repr (x i) j
  obtain ⟨S, hs⟩ : ∃ S, Aᴴ * A = (S : Matrix (Fin (finrank ℂ D)) (Fin (finrank ℂ D)) ℂ)ᴴ * S :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  refine ⟨fun i ↦ ∑ j, S i j • b j, fun T ↦ ?_⟩
  have hx : (fun i ↦ ∑ j, A i j • b j) = x := funext fun i ↦ b.sum_repr _
  have ha := gramEval_mix b T T A
  rw [hs, gramEval_mix, hx] at ha
  have he := congrArg Complex.re ha
  rw [gram_self, gram_self, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at he
  exact he.symm

/-- It suffices to test stacks no larger than the input dimension. -/
theorem uniform_residual_of_finrank [FiniteDimensional ℂ H] [FiniteDimensional ℂ D]
    {r : ℝ} (hr : 0 < r)
    (h : ∀ x : Fin (finrank ℂ D) → D, ∃ u : J,
      r * (∑ i, ‖(R + L u) (x i)‖ ^ 2) ≤ ∑ i, ‖P (x i)‖ ^ 2) :
    ∃ u : J, ∀ x, r * ‖(R + L u) x‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  refine uniform_residual P R L hr fun n x ↦ ?_
  obtain ⟨y, hy⟩ := compress_stack (H := H) x
  obtain ⟨u, hu⟩ := h y
  exact ⟨u, by rw [hy (R + L u), hy P]; exact hu⟩

/-- **Rank bound for a violating stack.** It suffices to test tuples of
length at most the square root of one plus twice the number of complex
parameters. A Hermitian perturbation preserves the normal equations and
the optimal residual error simultaneously. -/
theorem uniform_residual_of_parameters [FiniteDimensional ℂ H] [FiniteDimensional ℂ D]
    [FiniteDimensional ℂ J] {r : ℝ} (hr : 0 < r)
    (h : ∀ n : ℕ, n ^ 2 ≤ 2 * finrank ℂ J + 1 → ∀ x : Fin n → D, ∃ u : J,
      r * (∑ i, ‖(R + L u) (x i)‖ ^ 2) ≤ ∑ i, ‖P (x i)‖ ^ 2) :
    ∃ u : J, ∀ x, r * ‖(R + L u) x‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  refine uniform_residual P R L hr ?_
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ^ 2 ≤ 2 * finrank ℂ J + 1
    · exact h n hn
    intro x
    obtain ⟨u, hu⟩ := exists_normal R L x
    let S := R + L u
    have ht : finrank ℝ ((J →ₗ[ℂ] ℂ) × ℝ) < n ^ 2 := by
      rw [finrank_prod, finrank_linearMap, Complex.finrank_real_complex, finrank_self,
        mul_comm]
      exact lt_of_not_ge hn
    obtain ⟨m, hm, B, hB⟩ := lower_rank_gram (normalConstraints P L x S r) ht
    let y := fun i ↦ ∑ j, B i j • x j
    have hg (v) : ⟪stacked y S, stacked y (L v)⟫_ℂ = 0 := by
      have he : gramEval x S (L v) (Bᴴ * B) = gramEval x S (L v) 1 :=
        congrArg (fun z ↦ z.1 v) hB
      rw [gramEval_mix, gramEval_one] at he
      exact he.trans (hu v)
    have he : r * (gramEval x S S (Bᴴ * B)).re - (gramEval x P P (Bᴴ * B)).re =
        r * (gramEval x S S 1).re - (gramEval x P P 1).re := congrArg Prod.snd hB
    simp only [gramEval_mix, gramEval_one, gram_self] at he
    obtain ⟨w, hw⟩ := ih m hm y
    have hl : r * ‖stacked y S‖ ^ 2 ≤ ‖stacked y P‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (normal_minimal R L y hg w) hr.le).trans ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact hw
    have hx := sub_nonpos.mp (he.symm.trans_le (sub_nonpos.mpr hl))
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hx
    exact ⟨u, hx⟩

/-- Number of inputs in a single test. -/
def stackSize (D J : Type*) [AddCommGroup D] [Module ℂ D] [AddCommGroup J] [Module ℂ J] :=
  min (finrank ℂ D) (Nat.sqrt (2 * finrank ℂ J + 1))

/-- Choose the smaller of the Gram and parameter bounds. -/
theorem uniform_residual_of_size [FiniteDimensional ℂ H] [FiniteDimensional ℂ D]
    [FiniteDimensional ℂ J] {r : ℝ} (hr : 0 < r)
    (h : ∀ x : Fin (stackSize D J) → D, ∃ u : J,
      r * (∑ i, ‖(R + L u) (x i)‖ ^ 2) ≤ ∑ i, ‖P (x i)‖ ^ 2) :
    ∃ u : J, ∀ x, r * ‖(R + L u) x‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  unfold stackSize at h
  rcases le_total (finrank ℂ D) (Nat.sqrt (2 * finrank ℂ J + 1)) with hl | hl
  · rw [min_eq_left hl] at h
    exact uniform_residual_of_finrank P R L hr h
  rw [min_eq_right hl] at h
  refine uniform_residual_of_parameters P R L hr fun n hn x ↦ ?_
  have hl' : n ≤ (2 * finrank ℂ J + 1).sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl'
  rw [hk] at h
  obtain ⟨u, hu⟩ := h (Fin.addCases x fun _ : Fin k ↦ 0)
  exact ⟨u, by simpa [Fin.sum_univ_add] using hu⟩

end Rank

section Angle

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ε : ℝ}

/-- The distance to a subspace is bounded by every admissible error. -/
lemma projected_distance_le (V : Submodule ℂ H) {x y : H} (h : x - y ∈ V) :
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
      (projected_distance_le V ?_)⟩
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

/-- The smaller of the input and parameter bounds for the left physical dimension. -/
def testHeight (L : Type*) {W : Type*} [AddCommGroup W] [Module ℂ W] (Y : Submodule ℂ W) :=
  stackSize (L → W ⧸ Y) ((W ⧸ Y) →ₗ[ℂ] Y)

omit [Finite L] in
theorem testHeight_eq [Fintype L] (Y : Submodule ℂ W) :
    testHeight L Y = min (Fintype.card L * finrank ℂ (W ⧸ Y))
      (Nat.sqrt (2 * (finrank ℂ (W ⧸ Y) * finrank ℂ Y) + 1)) := by
  simp [testHeight, stackSize, finrank_pi_fintype, finrank_linearMap]

private lemma uniform_projection (P : (L → W) →ₗ[ℂ] H) (Y : Submodule ℂ W)
    (hr : 0 < r)
    (h : ∀ (s : (W ⧸ Y) →ₗ[ℂ] W)
        (q : Fin (testHeight L Y) → L → W ⧸ Y),
      ∃ F : (W ⧸ Y) →ₗ[ℂ] W, (∀ z, F z ∈ Y) ∧
        ∀ y : Fin (testHeight L Y) → L → W, (∀ i l, y i l ∈ Y) →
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
  have hq (q : Fin (testHeight L Y) → L → W ⧸ Y) :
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
  obtain ⟨u, hb⟩ := uniform_residual_of_size Q R B hr hq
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
    refine (hb q).trans (projected_distance_le V ?_)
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

section Effective

variable {W H' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (p : (E → R → γ → ℂ) →ₗ[ℂ] W) (hp : Function.Surjective p)
    (Y : Submodule ℂ W) (hY : (rightSpace C).map p = Y)
    (P : (L → W) →ₗ[ℂ] H') (hP : ∀ x, ‖P (p ∘ x)‖ ^ 2 = ‖column M γ x‖ ^ 2)

include hp hY hP in
/-- One left coordinate tensor enforces a joint least-squares estimate on
the entire chosen stack. The row space can already be compressed. -/
theorem residual_for_stack [Finite L] [Fintype α] (hε : 0 ≤ ε) (he : ε < 1) (x : α → L → W)
    (h : Angle M C (leftCoordinates Y (fun i ↦ Y.mkQ ∘ x i)) ε) :
    ∃ T : End ℂ W, (∀ w, w - T w ∈ Y) ∧ (∀ w ∈ Y, T w = 0) ∧
      ∀ y : α → L → W, (∀ i l, y i l ∈ Y) →
        (1 - ε ^ 2) * ∑ i, ‖P (T ∘ x i)‖ ^ 2 ≤ ∑ i, ‖P (x i - y i)‖ ^ 2 := by
  let q := fun i ↦ Y.mkQ ∘ x i
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Y.mkQ
    (LinearMap.range_eq_top.mpr Y.mkQ_surjective)
  obtain ⟨u, hu⟩ := LinearMap.exists_rightInverse_of_surjective p
    (LinearMap.range_eq_top.mpr hp)
  have hpu (w) : p (u w) = w := LinearMap.congr_fun hu w
  have hs' (w) : w - s (Y.mkQ w) ∈ Y := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Y.mkQ _ = 0
    rw [map_sub, show Y.mkQ (s (Y.mkQ w)) = Y.mkQ w from LinearMap.congr_fun hs _, sub_self]
  obtain ⟨z, hz, ht⟩ := (angle_iff M C _ hε he).mp h _
    (lift_mem_leftCoordinates Y q (u.comp s))
  obtain ⟨F, hf, heq⟩ := form_of_both_leftCoordinates C (Y := Y) q hz
  let T := (s - p.comp F).comp Y.mkQ
  refine ⟨T, fun w ↦ ?_, fun w hw ↦ ?_, fun y hy ↦ ?_⟩
  · have hf' : p (F (Y.mkQ w)) ∈ Y := by
      have hv := Submodule.mem_map_of_mem (f := p) (hf (Y.mkQ w))
      rwa [hY] at hv
    change w - (s (Y.mkQ w) - p (F (Y.mkQ w))) ∈ Y
    rw [← sub_add]
    exact Y.add_mem (hs' w) hf'
  · change (s - p.comp F) (Y.mkQ w) = 0
    rw [show Y.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero Y).mpr hw, map_zero]
  · have hw (i l) : s (q i l) - (x i l - y i l) ∈ (rightSpace C).map p := by
      rw [hY, ← sub_add]
      apply Y.add_mem _ (hy i l)
      simpa only [neg_sub] using! Y.neg_mem (hs' (x i l))
    choose v hv hv' using fun i l ↦ Submodule.mem_map.mp (hw i l)
    have hb := ht v ((mem_right_iff C).mpr hv)
    rw [contract_norm_sq, contract_norm_sq] at hb
    have hl (i) :
        p ∘ ((fun l ↦ u (s (q i l))) - z i) = T ∘ x i := by
      funext l
      rw [Function.comp_apply, Pi.sub_apply, map_sub, hpu, ← heq]
      rfl
    have hr (i) :
        p ∘ ((fun l ↦ u (s (q i l))) - v i) = x i - y i := by
      funext l
      rw [Function.comp_apply, Pi.sub_apply, map_sub, hpu, hv', sub_sub_cancel]
      rfl
    have hl' (i) : T ∘ x i = p ∘ ((u.comp s) ∘ q i - z i) := (hl i).symm
    have hr' (i) : x i - y i = p ∘ ((u.comp s) ∘ q i - v i) := (hr i).symm
    simp only [hl', hr', hP]
    exact hb

include hp hY hP in
/-- The finite test gives a single projection on any row quotient through
which the physical seminorm factors. Both test sizes use this quotient. -/
theorem projection_of_test [Finite L] [FiniteDimensional ℂ H']
    (hε : 0 ≤ ε) (he : ε < 1)
    (h : ∀ A : Fin (finrank ℂ (W ⧸ Y)) → Fin (testHeight L Y) → L → ℂ,
      Angle M C A ε) :
    ∃ U : End ℂ W, (∀ w, U w ∈ Y) ∧ (∀ w ∈ Y, U w = w) ∧
      ∀ x, (1 - ε ^ 2) * ‖P (x - U ∘ x)‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  have hr : 0 < 1 - ε ^ 2 := sub_pos.mpr (pow_lt_one₀ hε he (by decide))
  refine uniform_projection P Y hr fun s q ↦ ?_
  obtain ⟨T, ht, _, hb⟩ :=
    residual_for_stack M C p hp Y hY P hP hε he (fun i ↦ s ∘ q i) (h _)
  let F := (LinearMap.id - T).comp s
  refine ⟨F, fun z ↦ ht (s z), fun y hy ↦ ?_⟩
  have heq (i) : s ∘ q i - F ∘ q i = T ∘ s ∘ q i := by
    funext l
    exact sub_sub_cancel _ _
  simp only [heq]
  exact hb y hy

end Effective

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
          Fin (testHeight L (rightSpace (E := E) C)) → L → ℂ, Angle M C A ε := by
  exact ⟨fun h A ↦ h.angle M C A hε he,
    projection_of_test M C LinearMap.id Function.surjective_id _
      (Submodule.map_id _) (column M γ) (fun _ ↦ rfl) hε he⟩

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
