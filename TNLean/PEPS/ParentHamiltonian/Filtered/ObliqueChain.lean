/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import QICLean.ManyBody.Hamiltonian.Martingale.MovingWindowCount

/-!
# A uniform gap for bounded commuting oblique projections on a strip

A similarity transformation of a commuting projector model need not preserve
orthogonality. On a strip of fixed width the resulting idempotents can be
grouped by consecutive row pairs. Although the common fixed space can grow
exponentially with the length, a uniform local norm bound suffices for a
uniform gap of the positive defect Hamiltonian.

The proof uses the prefix projections of the martingale method
(Nachtergaele, arXiv:cond-mat/9410110, Theorem 2.1). Here the estimate is
obtained by correcting a short window in reverse order. Only the first
correction meets the prefix boundary, and its coefficient is independent
of the window length.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

noncomputable section

namespace TNLean.PEPS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Joint fixed space of the first `i` corrections, numbered from one. -/
def stripPrefix (T : ℕ → E →L[ℂ] E) (i : ℕ) : Submodule ℂ E where
  carrier := {x | ∀ k ≤ i, T k x = x}
  add_mem' hx hy k hk := by rw [map_add, hx k hk, hy k hk]
  zero_mem' k _ := map_zero _
  smul_mem' a _ hx k hk := by rw [map_smul, hx k hk]

/-- Commuting idempotents on successive row pairs. Only operators more than one index
apart must commute with one another's adjoints. Padding by identities
at zero and beyond `n` handles windows at both ends. -/
structure IsObliqueChain (T : ℕ → E →L[ℂ] E) (K : ℝ) (n : ℕ) : Prop where
  one_le : 1 ≤ K
  padded : ∀ i, i = 0 ∨ n < i → T i = 1
  bound : ∀ i, ‖T i‖ ≤ K
  idem : ∀ i x, T i (T i x) = T i x
  comm : ∀ i j x, T i (T j x) = T j (T i x)
  distant : ∀ i j, i + 1 < j → ∀ x,
    T i (LinearMap.adjoint (T j).toLinearMap x) = LinearMap.adjoint (T j).toLinearMap (T i x)

namespace IsObliqueChain

variable {T : ℕ → E →L[ℂ] E} {K : ℝ} {n : ℕ} (h : IsObliqueChain T K n)

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
private lemma norm_sq_pair (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

omit [FiniteDimensional ℂ E] in
private lemma prefix_anti (T : ℕ → E →L[ℂ] E) {i j : ℕ} (hij : i ≤ j) :
    stripPrefix T j ≤ stripPrefix T i :=
  fun _ hx k hk ↦ hx k (hk.trans hij)

private lemma projection_loss (U V : Submodule ℂ E) (hVU : V ≤ U) (x : E) :
    ‖x - V.starProjection x‖ ^ 2 - ‖x - U.starProjection x‖ ^ 2 =
      ‖U.starProjection x - V.starProjection x‖ ^ 2 := by
  have he : V.starProjection (U.starProjection x) = V.starProjection x :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hVU) x
  have h₁ := U.norm_sq_eq_add_norm_sq_starProjection x
  have h₂ := V.norm_sq_eq_add_norm_sq_starProjection x
  have h₃ := V.norm_sq_eq_add_norm_sq_starProjection (U.starProjection x)
  have hsub (S : Submodule ℂ E) (v : E) : Sᗮ.starProjection v = v - S.starProjection v := by
    rw [Submodule.starProjection_orthogonal']
    rfl
  simp only [hsub, he] at h₁ h₂ h₃
  linarith

include h


private lemma prefix_comm {i j : ℕ} (hij : i + 1 < j) (x : E) :
    (stripPrefix T i).starProjection (T j x) = T j ((stripPrefix T i).starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · intro k hk
    have hm := (stripPrefix T i).starProjection_apply_mem x
    rw [h.comm, hm k hk]
  · intro y hy
    rw [← map_sub]
    refine (LinearMap.adjoint_inner_right (T j).toLinearMap _ y).symm.trans ?_
    apply Submodule.starProjection_inner_eq_zero
    intro k hk
    rw [h.distant k j (by omega), hy k hk]

private lemma correction_bound (i : ℕ) (x y : E) :
    ‖x - T i y‖ ^ 2 ≤ 2 * ‖x - T i x‖ ^ 2 + 2 * K ^ 2 * ‖x - y‖ ^ 2 := by
  have he : x - T i y = (x - T i x) + T i (x - y) := by rw [map_sub]; abel
  rw [he]
  refine (norm_sq_pair _ _).trans ?_
  have hb := pow_le_pow_left₀ (norm_nonneg _) ((T i).le_of_opNorm_le (h.bound i) (x - y)) 2
  rw [mul_pow] at hb
  linarith

private lemma correct_interval (x : E) (a m : ℕ) :
    ∃ y : E, (∀ j, (a ≤ j ∧ j < a + m) ∨ T j x = x → T j y = y) ∧
      ‖x - y‖ ^ 2 ≤ (2 * K ^ 2) ^ m *
        ∑ j ∈ Ico a (a + m), ‖x - T j x‖ ^ 2 := by
  induction m generalizing a with
  | zero =>
    exact ⟨x, fun _ hj ↦ hj.resolve_left (by omega), by simp⟩
  | succ m ih =>
    obtain ⟨y, hy, hb⟩ := ih (a + 1)
    refine ⟨T a y, ?_, (h.correction_bound a x y).trans ?_⟩
    · intro j hj
      by_cases hja : j = a
      · subst j
        exact h.idem _ _
      rw [h.comm, hy j (hj.imp_left fun _ ↦ by omega)]
    · have hK := h.one_le
      have hpow : 2 ≤ (2 * K ^ 2) ^ (m + 1) :=
        le_trans (by nlinarith : 2 ≤ 2 * K ^ 2)
          (le_self_pow₀ (by nlinarith) (by omega))
      rw [sum_eq_sum_Ico_succ_bot (by omega : a < a + (m + 1)),
        show a + (m + 1) = a + 1 + m by omega, mul_add]
      apply add_le_add (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
      rw [pow_succ' (2 * K ^ 2) m, mul_assoc (2 * K ^ 2)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)


private lemma initial_defect (x : E) (i : ℕ) :
    let w := (stripPrefix T (i - 1)).starProjection x
    ‖w - T i w‖ ^ 2 ≤ (1 + K) ^ 2 * ‖w - (stripPrefix T i).starProjection x‖ ^ 2 := by
  intro w
  let z := (stripPrefix T i).starProjection x
  have hz : T i z = z := (stripPrefix T i).starProjection_apply_mem x i le_rfl
  have he : w - T i w = (w - z) - T i (w - z) := by rw [map_sub, hz]; abel
  rw [← mul_pow, he]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((T i).le_of_opNorm_le (h.bound i) _))

private lemma window (x : E) (j l : ℕ) :
    let f := fun k ↦ ‖x - (stripPrefix T k).starProjection x‖ ^ 2
    f j - f (j - (l + 1)) ≤
      2 * (1 + K) ^ 2 * (f (j - l) - f (j - (l + 1))) +
      (2 * K ^ 2) ^ (l + 1) * ∑ k ∈ Icc (j - l) j, ‖x - T k x‖ ^ 2 := by
  intro f
  let i := j - l
  let w := (stripPrefix T (i - 1)).starProjection x
  obtain ⟨y, hy, hb⟩ := h.correct_interval w (i + 1) (j - i)
  have hy' : T i y ∈ stripPrefix T j := by
    intro k hk
    by_cases hki : k = i
    · subst k
      exact h.idem _ _
    rw [h.comm, hy k]
    rcases lt_or_gt_of_ne hki with hk' | hk'
    · exact Or.inr ((stripPrefix T (i - 1)).starProjection_apply_mem x k (by omega))
    · exact Or.inl (by omega)
  have hK := h.one_le
  have hlast : ‖w - y‖ ^ 2 ≤ (2 * K ^ 2) ^ l *
      ∑ k ∈ Icc i j, ‖x - T k x‖ ^ 2 := by
    refine hb.trans (mul_le_mul
      (pow_le_pow_right₀ (by nlinarith : 1 ≤ 2 * K ^ 2) (by unfold i; omega)) ?_
      (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    refine le_trans (b := ∑ k ∈ Ico (i + 1) (i + 1 + (j - i)), ‖x - T k x‖ ^ 2)
      (sum_le_sum fun k hk ↦ ?_) (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _))
    · have hmem := mem_Ico.mp hk
      by_cases hi : i = 0
      · have ht : stripPrefix T 0 = ⊤ := by
          refine top_unique fun v _ k hk' ↦ ?_
          rw [h.padded k (Or.inl (by omega))]
          rfl
        simp [w, hi, ht, Submodule.starProjection_top]
      · unfold w
        rw [← h.prefix_comm (by omega : i - 1 + 1 < k), ← map_sub]
        exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
    · intro k hk
      have := mem_Ico.mp hk
      exact mem_Icc.mpr (by unfold i at *; omega)
  have hmin : ‖w - (stripPrefix T j).starProjection x‖ ≤ ‖w - T i y‖ := by
    have he : (stripPrefix T j).starProjection w = (stripPrefix T j).starProjection x :=
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
        (prefix_anti T (by unfold i; omega : i - 1 ≤ j))) x
    rw [← he, Submodule.starProjection_minimal]
    exact ciInf_le (f := fun z : stripPrefix T j ↦ ‖w - (z : E)‖)
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ ⟨_, hy'⟩
  have hji : j - (l + 1) = i - 1 := by unfold i; omega
  unfold f
  rw [hji, projection_loss _ _ (prefix_anti T (by unfold i; omega : i - 1 ≤ j)),
    projection_loss _ _ (prefix_anti T (by unfold i; omega : i - 1 ≤ j - l))]
  refine (pow_le_pow_left₀ (norm_nonneg _) hmin 2).trans ((h.correction_bound i w y).trans ?_)
  rw [pow_succ' (2 * K ^ 2) l, mul_assoc 2 ((1 + K) ^ 2), mul_assoc (2 * K ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.initial_defect x i) (by norm_num))
    (mul_le_mul_of_nonneg_left hlast (by positivity))


omit h in
private lemma lag_sum (f : ℕ → ℝ) (hf : f 0 = 0)
    (ht : ∀ i ≥ n, f i = f n) (l N : ℕ) (hN : n + l ≤ N) :
    ∑ j ∈ range N, (f j - f (j - l)) = l * f n := by
  obtain ⟨r, hr⟩ : ∃ r, N = r + l := ⟨N - l, by omega⟩
  subst N
  rw [sum_sub_distrib, sum_range_add f r l, Nat.add_comm r l, sum_range_add]
  have h₁ : ∑ j ∈ range l, f (r + j) = l * f n := by
    rw [sum_congr rfl (g := fun _ ↦ f n) (fun j _ ↦ ht _ (by omega)), sum_const,
      card_range, nsmul_eq_mul]
  have h₂ : ∑ j ∈ range l, f (j - l) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [Nat.sub_eq_zero_of_le (mem_range.mp hj).le, hf]
  rw [h₁, h₂]
  simp

/-- Joint prefix solution spaces stop changing after the last row pair. -/
lemma prefix_eq_of_le {i : ℕ} (hi : n ≤ i) : stripPrefix T i = stripPrefix T n := by
  apply le_antisymm (prefix_anti T hi)
  intro x hx j _
  by_cases hj : j ≤ n
  · exact hx j hj
  rw [h.padded j (Or.inr (by omega))]
  rfl

/-- **Uniform strip estimate.** The coefficient on the left is positive once
the window is longer than twice the square of one plus the local bound.
Neither coefficient depends on the chain length or ground degeneracy. -/
theorem projection_loss_le (l : ℕ) (x : E) :
    ((l : ℝ) + 1 - 2 * (1 + K) ^ 2) * ‖x - (stripPrefix T n).starProjection x‖ ^ 2 ≤
      (2 * K ^ 2) ^ (l + 1) * (l + 1 : ℝ) * ∑ k ∈ range (n + 1), ‖x - T k x‖ ^ 2 := by
  let f := fun j ↦ ‖x - (stripPrefix T j).starProjection x‖ ^ 2
  let b := fun k ↦ ‖x - T k x‖ ^ 2
  let N := n + 1 + l
  have hf : f 0 = 0 := by
    have hm : x ∈ stripPrefix T 0 := by
      intro k hk
      rw [h.padded k (Or.inl (by omega))]
      rfl
    simp [f, Submodule.starProjection_eq_self_iff.mpr hm]
  have ht (i : ℕ) (hi : n ≤ i) : f i = f n := by unfold f; rw [h.prefix_eq_of_le hi]
  have hsum : ∑ j ∈ range N, (f (j - l) - f (j - (l + 1))) = f n := by
    have ha := lag_sum f hf ht (l + 1) N (by unfold N; omega)
    have hb := lag_sum f hf ht l N (by unfold N; omega)
    rw [sum_sub_distrib] at ha hb ⊢
    push_cast at ha
    linarith
  have he : ∑ k ∈ range N, b k = ∑ k ∈ range (n + 1), b k := by
    unfold N
    rw [sum_range_add, sum_eq_zero (s := range l) (by
      intro k _
      rw [show b (n + 1 + k) = ‖x - T (n + 1 + k) x‖ ^ 2 from rfl,
        h.padded _ (Or.inr (by omega))]
      change ‖x - x‖ ^ 2 = 0
      simp), add_zero]
  have hw := FrustrationFree.movingWindow_sum_range_le b l N (fun _ ↦ sq_nonneg _)
  rw [he] at hw
  have hv := sum_le_sum (s := range N) fun j _ ↦ h.window x j l
  change ∑ j ∈ range N, (f j - f (j - (l + 1))) ≤
    ∑ j ∈ range N, (2 * (1 + K) ^ 2 * (f (j - l) - f (j - (l + 1))) +
      (2 * K ^ 2) ^ (l + 1) * ∑ k ∈ Icc (j - l) j, b k) at hv
  rw [lag_sum f hf ht (l + 1) N (by unfold N; omega), sum_add_distrib,
    ← mul_sum, ← mul_sum, hsum, Nat.cast_add, Nat.cast_one] at hv
  rw [sub_mul, mul_assoc ((2 * K ^ 2) ^ (l + 1))]
  exact (sub_le_iff_le_add'.mpr hv).trans (mul_le_mul_of_nonneg_left hw (by positivity))


end IsObliqueChain

/-- A fixed-width cylinder cut at a row. The last correction closes the
cylinder and commutes with the others, with no adjoint condition across the cut. -/
structure ObliqueStrip (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (K : ℝ) (n : ℕ) where
  row : ℕ → E →L[ℂ] E
  chain : IsObliqueChain row K n
  seam : E →L[ℂ] E
  bound : ‖seam‖ ≤ K
  idem : ∀ x, seam (seam x) = seam x
  comm : ∀ i x, row i (seam x) = seam (row i x)

/-- A loss coefficient for closing the open-chain estimate. Use a window
with `2 * (1 + K)^2 < l + 1`. -/
def stripLoss (K : ℝ) (l : ℕ) : ℝ :=
  2 + 2 * K ^ 2 * (((2 * K ^ 2) ^ (l + 1) * (l + 1 : ℝ)) /
    ((l : ℝ) + 1 - 2 * (1 + K) ^ 2))

theorem stripLoss_pos {K : ℝ} {l : ℕ} (hl : 2 * (1 + K) ^ 2 < (l : ℝ) + 1) :
    0 < stripLoss K l := by
  have := sub_pos.mpr hl
  unfold stripLoss
  positivity

namespace ObliqueStrip

variable {K : ℝ} {n : ℕ} (S : ObliqueStrip E K n)

/-- Common fixed space of the strip constraints. -/
def ground : Submodule ℂ E :=
  stripPrefix S.row n ⊓ LinearMap.ker (S.seam.toLinearMap - LinearMap.id)

/-- Quadratic form of the positive defect Hamiltonian on the cylinder. -/
def energy (x : E) : ℝ :=
  ‖x - S.seam x‖ ^ 2 + ∑ k ∈ range (n + 1), ‖x - S.row k x‖ ^ 2

/-- Closing a chain incurs a size-independent cost, even for an
exponentially degenerate open-chain ground space. -/
theorem projection_loss_le {l : ℕ} (hl : 2 * (1 + K) ^ 2 < (l : ℝ) + 1) (x : E) :
    ‖x - S.ground.starProjection x‖ ^ 2 ≤ stripLoss K l * S.energy x := by
  let w := (stripPrefix S.row n).starProjection x
  have hw : w ∈ stripPrefix S.row n := Submodule.starProjection_apply_mem _ _
  have hm : S.seam w ∈ S.ground := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [S.comm, hw i hi]
    · exact sub_eq_zero.mpr (S.idem w)
  have hmin : ‖x - S.ground.starProjection x‖ ≤ ‖x - S.seam w‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le (f := fun z : S.ground ↦ ‖x - (z : E)‖)
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ ⟨_, hm⟩
  have he : x - S.seam w = (x - S.seam x) + S.seam (x - w) := by rw [map_sub]; abel
  have ha := pow_le_pow_left₀ (norm_nonneg _) (S.seam.le_of_opNorm_le S.bound (x - w)) 2
  rw [mul_pow] at ha
  have hpos := sub_pos.mpr hl
  have hb : ‖x - w‖ ^ 2 ≤ ((2 * K ^ 2) ^ (l + 1) * (l + 1 : ℝ)) /
      ((l : ℝ) + 1 - 2 * (1 + K) ^ 2) * ∑ k ∈ range (n + 1), ‖x - S.row k x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
    exact S.chain.projection_loss_le l x
  refine (pow_le_pow_left₀ (norm_nonneg _) hmin 2).trans ?_
  rw [he]
  refine (IsObliqueChain.norm_sq_pair _ _).trans ?_
  unfold stripLoss energy
  rw [mul_add, add_mul, add_mul]
  apply add_le_add
  · exact le_add_of_nonneg_right (by positivity)
  · refine le_add_of_nonneg_of_le ?_ ?_
    · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [mul_assoc (2 * K ^ 2), mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))
      (by norm_num)

end ObliqueStrip

end TNLean.PEPS
