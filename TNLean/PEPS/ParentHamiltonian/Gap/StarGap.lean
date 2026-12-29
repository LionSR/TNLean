/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Analysis.Projection.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A gap estimate for a star of constraints

Let the ranges of \(n\) orthogonal projections become commuting subspaces after
one change of metric \(q I \le T^*T \le I\). The sum of the projections has
gap at least \(nq/(n-1+q)\). The operator \(T\) will act only on the common site
of the edges. It suffices to compare differences of vectors in the ranges.

For two projections this gives the classical Wielandt estimate for angles.
For many projections, summing the pairwise bounds would lose a factor of
\(n-1\). Here a decomposition with orthogonal summands in the new metric
and a variance identity give a bound independent of \(n\).

## References

* Schuch, Pérez-García, Cirac, arXiv:1010.3732, Appendix on robustness of the
  two-dimensional gap, for the comparison by pairs.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- For commuting projections, redistribute a sum of vectors in their ranges
so that the squared norms add up to the squared norm of the sum. -/
private lemma exists_sum_norm_sq_eq_of_commute (P : ι → E →ₗ[ℂ] E) (s : Finset ι)
    (hP : ∀ i ∈ s, (P i).IsSymmetricProjection)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (P i) (P j))
    (x : ι → E) (hx : ∀ i ∈ s, P i (x i) = x i) :
    ∃ y : ι → E, (∀ i ∈ s, P i (y i) = y i) ∧
      ∑ i ∈ s, y i = ∑ i ∈ s, x i ∧ ∑ i ∈ s, ‖y i‖ ^ 2 = ‖∑ i ∈ s, x i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x, hx, rfl, by simp⟩
  | @insert i s hi ih =>
    have hsub := Finset.subset_insert i s
    have hPi := hP i (Finset.mem_insert_self i s)
    let z := ∑ j ∈ insert i s, x j
    let w j := x j - P i (x j)
    have hw (j) (hj : j ∈ s) : P j (w j) = w j := by
      have he : P j (P i (x j)) = P i (P j (x j)) :=
        LinearMap.congr_fun (hc j (hsub hj) i (Finset.mem_insert_self i s)).eq _
      simp only [w, map_sub, he, hx j (hsub hj)]
    have hsum : ∑ j ∈ s, w j = z - P i z := by
      simp only [z, w, Finset.sum_sub_distrib, Finset.sum_insert hi, map_add, map_sum,
        hx i (Finset.mem_insert_self i s)]
      abel
    obtain ⟨y, hy, hys, hyn⟩ := ih (fun j hj ↦ hP j (hsub hj))
      (fun j hj k hk ↦ hc j (hsub hj) k (hsub hk)) w hw
    let u := Function.update y i (P i z)
    have hu (j) (hj : j ∈ s) : u j = y j :=
      Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj)) _ _
    have hui : u i = P i z := Function.update_self _ _ _
    refine ⟨u, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hui]
        exact LinearMap.IsIdempotentElem.apply_apply hPi.isIdempotentElem _
      · rw [hu j hj, hy j hj]
    · change _ = z
      rw [Finset.sum_insert hi, hui, Finset.sum_congr rfl hu, hys, hsum, add_sub_cancel]
    · change _ = ‖z‖ ^ 2
      have hinner : ⟪P i z, z - P i z⟫_ℂ = 0 := by
        rw [hPi.isSymmetric, map_sub,
          LinearMap.IsIdempotentElem.apply_apply hPi.isIdempotentElem, sub_self, inner_zero_right]
      rw [Finset.sum_insert hi, hui, Finset.sum_congr (s₁ := s) (s₂ := s) (g := fun j ↦ ‖y j‖ ^ 2)
        rfl (fun j hj ↦ by rw [hu j hj]), hyn, hsum,
        pow_two, pow_two, pow_two,
        ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner, add_sub_cancel]

private lemma sum_pairwise_norm_sub_sq (s : Finset ι) (x : ι → E) :
    ∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖ ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 - ‖∑ i ∈ s, x i‖ ^ 2) := by
  simp only [norm_sub_sq (𝕜 := ℂ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← map_sum, ← inner_sum, ← sum_inner,
    inner_self_eq_norm_sq_to_K]
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re]
  ring

/-- The decomposition given by orthogonal projections of one vector minimizes
the sum of squares among decompositions in the same ranges. -/
private lemma sum_norm_sq_project_le (s : Finset ι) (P : ι → E →ₗ[ℂ] E)
    (hP : ∀ i ∈ s, (P i).IsSymmetricProjection) (v : E) (y : ι → E)
    (hy : ∀ i ∈ s, P i (y i) = y i) (hs : ∑ i ∈ s, y i = ∑ i ∈ s, P i v) :
    ∑ i ∈ s, ‖P i v‖ ^ 2 ≤ ∑ i ∈ s, ‖y i‖ ^ 2 := by
  have hinner : ∑ i ∈ s, ⟪y i, P i v⟫_ℂ = ∑ i ∈ s, ⟪P i v, P i v⟫_ℂ := by
    calc
      _ = ⟪∑ i ∈ s, y i, v⟫_ℂ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [← (hP i hi).isSymmetric, hy i hi]
      _ = _ := by
        rw [hs, sum_inner]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [← (hP i hi).isSymmetric,
            LinearMap.IsIdempotentElem.apply_apply (hP i hi).isIdempotentElem]
  have h : 0 ≤ ∑ i ∈ s, ‖y i - P i v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [norm_sub_sq (𝕜 := ℂ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← map_sum, hinner] at h
  rw [map_sum] at h
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
  linarith only [h]

/-- **A star of deformed commuting constraints.** The map \(T\) sends the
excited ranges into commuting coordinates. If \(n=|s|\ge 1\), one may take
\(g=nq/(n-1+q)\), or simply \(g=q\) for all \(n\). -/
theorem star_gap_of_commuting_ranges (s : Finset ι)
    (P : ι → E →ₗ[ℂ] E) (Q : ι → F →ₗ[ℂ] F) (T : E →ₗ[ℂ] F)
    (hP : ∀ i ∈ s, (P i).IsSymmetricProjection)
    (hQ : ∀ i ∈ s, (Q i).IsSymmetricProjection)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (Q i) (Q j))
    (hr : ∀ i ∈ s, (P i).range.map T = (Q i).range)
    {q g : ℝ} (hq : 0 < q) (hg : 0 ≤ g)
    (hT : ∀ x, q * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 ∧ ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (hcard : g * ((s.card : ℝ) - 1 + q) ≤ s.card * q) (v : E) :
    g * ∑ i ∈ s, ‖P i v‖ ^ 2 ≤ ‖∑ i ∈ s, P i v‖ ^ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : 1 ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hfix (i) (hi : i ∈ s) : Q i (T (P i v)) = T (P i v) := by
    rw [← LinearMap.IsIdempotentElem.mem_range_iff (hQ i hi).isIdempotentElem, ← hr i hi]
    exact ⟨_, LinearMap.mem_range_self _ _, rfl⟩
  obtain ⟨w, hw, hwSum, hwNorm⟩ :=
    exists_sum_norm_sq_eq_of_commute Q s hQ hc _ hfix
  have hlift (i) : ∃ y, i ∈ s → P i y = y ∧ T y = w i := by
    by_cases hi : i ∈ s
    · have hwi := (LinearMap.IsIdempotentElem.mem_range_iff
        (hQ i hi).isIdempotentElem).mpr (hw i hi)
      rw [← hr i hi] at hwi
      obtain ⟨y, hy, he⟩ := hwi
      exact ⟨y, fun _ ↦ ⟨(LinearMap.IsIdempotentElem.mem_range_iff
        (hP i hi).isIdempotentElem).mp hy, he⟩⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose y hy using hlift
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := (hT x).1
    rw [hx, norm_zero, zero_pow two_ne_zero] at h
    exact norm_eq_zero.mp (by nlinarith only [nonpos_of_mul_nonpos_right h hq])
  have hys : ∑ i ∈ s, y i = ∑ i ∈ s, P i v := by
    apply hinj
    rw [map_sum, map_sum, ← hwSum]
    exact Finset.sum_congr rfl fun i hi ↦ (hy i hi).2
  have hyn : ∑ i ∈ s, ‖T (y i)‖ ^ 2 = ‖T (∑ i ∈ s, y i)‖ ^ 2 := by
    rw [hys, map_sum, ← hwNorm]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(hy i hi).2]
  have hvar : q * ∑ i ∈ s, ∑ j ∈ s, ‖y i - y j‖ ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖T (y i) - T (y j)‖ ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (hT (y i - y j)).1.trans_eq (by rw [map_sub])
  rw [sum_pairwise_norm_sub_sq, sum_pairwise_norm_sub_sq, hyn, ← map_sum] at hvar
  have hbound : (s.card : ℝ) * q * ∑ i ∈ s, ‖y i‖ ^ 2 ≤
      ((s.card : ℝ) - 1 + q) * ‖∑ i ∈ s, y i‖ ^ 2 := by
    linarith only [hvar, mul_le_mul_of_nonneg_left (hT (∑ i ∈ s, y i)).2 (sub_nonneg.mpr hn)]
  refine (mul_le_mul_of_nonneg_left
    (sum_norm_sq_project_le s P hP v y (fun i hi ↦ (hy i hi).1) hys) hg).trans ?_
  rw [← hys]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < s.card - 1 + q by linarith only [hn, hq])
  calc
    _ = g * ((s.card : ℝ) - 1 + q) * ∑ i ∈ s, ‖y i‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ _ := hbound.trans_eq (mul_comm _ _)

section Cover

variable {V : Type*} [Fintype ι] [DecidableEq V]

private lemma sum_stars [Fintype V] (D : ι → Finset V) (f : V → ι → ℝ) :
    ∑ v, ∑ i ∈ Finset.univ.filter (v ∈ D ·), f v i = ∑ i, ∑ v ∈ D i, f v i := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private lemma sum_cross_stars [Fintype V] (D : ι → Finset V) (x : ι → E) :
    ∑ v, ‖∑ i ∈ Finset.univ.filter (v ∈ D ·), x i‖ ^ 2 =
      ∑ i, ∑ j, ((D i ∩ D j).card : ℝ) * RCLike.re ⟪x i, x j⟫_ℂ := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, inner_sum, map_sum]
  rw [sum_stars D (fun v i ↦
    ∑ j ∈ Finset.univ.filter (v ∈ D ·), RCLike.re ⟪x i, x j⟫_ℂ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- **Gap from the stars.** Suppose two different supports meet at most once
and projections on disjoint supports commute. Give the star at \(v\) a lower
gap bound \(g_v\). Each term pays a loss of \(\sum_{v\in D_i}(1-g_v)\), with
no extra factor for the number of other terms through the same vertex. -/
theorem gap_of_star_gaps [Finite V] (D : ι → Finset V) (P : ι → E →ₗ[ℂ] E)
    (hP : ∀ i, (P i).IsSymmetricProjection)
    (hD : ∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1)
    (hc : ∀ i j, Disjoint (D i) (D j) → Commute (P i) (P j))
    (g : V → ℝ) {γ : ℝ} (hγ : ∀ i, γ + ((D i).card - 1 : ℝ) ≤ ∑ v ∈ D i, g v)
    (hstar : ∀ v x, g v * ∑ i ∈ Finset.univ.filter (v ∈ D ·), ‖P i x‖ ^ 2 ≤
      ‖∑ i ∈ Finset.univ.filter (v ∈ D ·), P i x‖ ^ 2) (x : E) :
    γ * ∑ i, ‖P i x‖ ^ 2 ≤ ‖∑ i, P i x‖ ^ 2 := by
  classical
  let _ := Fintype.ofFinite V
  have hpair (i j : ι) :
      ((D i ∩ D j).card : ℝ) * RCLike.re ⟪P i x, P j x⟫_ℂ ≤
        RCLike.re ⟪P i x, P j x⟫_ℂ +
        if i = j then ((D i).card - 1 : ℝ) * ‖P i x‖ ^ 2 else 0 := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl, Finset.inter_self, inner_self_eq_norm_sq]
      exact le_of_eq (by ring)
    rw [ite_eq_right he, add_zero]
    by_cases hd : Disjoint (D i) (D j)
    · rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact (hP i).re_inner_apply_apply_nonneg_of_commute (hP j)
        (fun y ↦ LinearMap.congr_fun (hc i j hd).eq y) x
    rw [le_antisymm (hD i j he)
      (Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)), Nat.cast_one, one_mul]
  have hcost := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_right (hγ i) (sq_nonneg ‖P i x‖)
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum] at hcost
  have hlocal := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hstar v x
  simp only [Finset.mul_sum] at hlocal
  rw [sum_stars D (fun v i ↦ g v * ‖P i x‖ ^ 2), sum_cross_stars D (fun i ↦ P i x)] at hlocal
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpair i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← map_sum, ← inner_sum, ← sum_inner, inner_self_eq_norm_sq] at hsum
  exact le_of_add_le_add_right (hcost.trans (hlocal.trans hsum))

end Cover

end TNLean.PEPS
