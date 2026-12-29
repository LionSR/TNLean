/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryOptimizer
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted physical coordinates and exact PEPS intersections

If two physical amplitudes agree through degree `m` but their common
prefix has no joint lift, diagonal weights on the exterior tensors
force the squared projection defect to approach one. The distance
to the projected joint space gives an explicit constant.
-/

@[expose] public section

noncomputable section

open Finset Module Filter Topology
open scoped InnerProductSpace

namespace TNLean.PEPS.Overlap.Robust

variable {L E R H α γ J c ι : Type*}

/-- Multiply physical coordinates by powers of the same parameter. -/
def scaleLeft (p : α → ℕ) (s : ℂ) (A : J → α → L → ℂ) :
    J → α → L → ℂ := fun j i l ↦ s ^ p i * A j i l

/-- Multiply right physical coordinates by powers of the parameter. -/
def scaleRight (q : γ → ℕ) (s : ℂ) (C : c → R → γ → ℂ) :
    c → R → γ → ℂ := fun j r i ↦ s ^ q i * C j r i

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Degrees

variable (w : ι → ℕ) (m : ℕ)

/-- Keep physical coordinates of total degree at most `m`. -/
def lowDegrees : End ℂ (PiLp 2 (fun _ : ι ↦ H)) where
  toFun x := WithLp.toLp 2 fun i ↦ if w i ≤ m then x i else 0
  map_add' x y := by ext i; by_cases h : w i ≤ m <;> simp [h]
  map_smul' z x := by ext i; by_cases h : w i ≤ m <;> simp [h]

private def weighted (s : ℂ) : End ℂ (PiLp 2 (fun _ : ι ↦ H)) where
  toFun x := WithLp.toLp 2 fun i ↦ s ^ w i • x i
  map_add' x y := by ext i; exact smul_add _ _ _
  map_smul' z x := by ext i; exact smul_comm _ _ _

variable [Fintype ι] {s : ℂ}

private lemma prefix_le (hs : ‖s‖ ≤ 1) (x : PiLp 2 (fun _ : ι ↦ H)) :
    (‖s‖ ^ m) ^ 2 * ‖lowDegrees w m x‖ ^ 2 ≤ ‖weighted w s x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  change _ * ‖if w i ≤ m then x i else 0‖ ^ 2 ≤ ‖s ^ w i • x i‖ ^ 2
  by_cases h : w i ≤ m
  · rw [ite_eq_left h, norm_smul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_of_le_one (norm_nonneg _) hs h) _) (sq_nonneg _)
  · rw [ite_eq_right h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _

private lemma tail_le (hs : ‖s‖ ≤ 1) {x : PiLp 2 (fun _ : ι ↦ H)}
    (hx : lowDegrees w m x = 0) :
    ‖weighted w s x‖ ^ 2 ≤ (‖s‖ ^ (m + 1)) ^ 2 * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  change ‖s ^ w i • x i‖ ^ 2 ≤ _ * ‖x i‖ ^ 2
  by_cases h : w i ≤ m
  · have hv : (if w i ≤ m then x i else 0) = 0 := congrArg (fun y ↦ y i) hx
    rw [ite_eq_left h] at hv
    simp [hv]
  · rw [norm_smul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_of_le_one (norm_nonneg _) hs (Nat.lt_of_not_ge h)) _) (sq_nonneg _)

end Degrees

/-- Total degree of a physical coordinate. -/
def total (p : α → ℕ) (q : γ → ℕ) (i : α × γ) := p i.1 + q i.2

section Exterior

variable (M : (L → E → R → ℂ) →ₗ[ℂ] H) (C : c → R → γ → ℂ)
    (A : J → α → L → ℂ) (p : α → ℕ) (q : γ → ℕ) (s : ℂ)

private lemma weight_left :
    ((left A).map (contract M)).map (weighted (total p q) s) ≤
      (left (γ := γ) (scaleLeft p s A)).map (contract M) := by
  refine Submodule.map_le_iff_le_comap.mpr
    (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
  rintro _ ⟨⟨a, x⟩, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨(a, fun e r j ↦ s ^ q j * x e r j), rfl⟩, ?_⟩
  ext ⟨i, j⟩
  change M (fun l e r ↦ s ^ p i * A a i l * (s ^ q j * x e r j)) =
    s ^ (p i + q j) • M (fun l e r ↦ A a i l * x e r j)
  rw [← map_smul]
  apply congrArg M
  funext l e r
  exact (mul_mul_mul_comm _ _ _ _).trans
    (congrArg (· * (A a i l * x e r j)) (pow_add s _ _).symm)

private lemma weight_right :
    ((right C).map (contract M)).map (weighted (total p q) s) ≤
      (right (α := α) (scaleRight q s C)).map (contract M) := by
  refine Submodule.map_le_iff_le_comap.mpr
    (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
  rintro _ ⟨⟨a, x⟩, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨(a, fun i l e ↦ s ^ p i * x i l e), rfl⟩, ?_⟩
  ext ⟨i, j⟩
  change M (fun l e r ↦ s ^ p i * x i l e * (s ^ q j * C a r j)) =
    s ^ (p i + q j) • M (fun l e r ↦ x i l e * C a r j)
  rw [← map_smul]
  apply congrArg M
  funext l e r
  exact (mul_mul_mul_comm _ _ _ _).trans
    (congrArg (· * (x i l e * C a r j)) (pow_add s _ _).symm)

private lemma weight_both :
    (both (scaleLeft p s A) (scaleRight q s C)).map (contract M) ≤
      ((both A C).map (contract M)).map (weighted (total p q) s) := by
  refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨a, b, f⟩, rfl⟩
  refine ⟨_, Submodule.mem_map_of_mem (Submodule.subset_span ⟨(a, b, f), rfl⟩), ?_⟩
  ext ⟨i, j⟩
  change s ^ (p i + q j) • M (fun l e r ↦ A a i l * (f e * C b r j)) =
    M (fun l e r ↦ s ^ p i * A a i l * (f e * (s ^ q j * C b r j)))
  rw [← map_smul]
  apply congrArg M
  funext l e r
  change s ^ (p i + q j) * _ = _
  rw [pow_add, mul_left_comm (f e), mul_mul_mul_comm]

variable [Fintype α] [Fintype γ] [FiniteDimensional ℂ H] (d : ℕ)

/-- Squared distance between a masked vector and the masked joint space. -/
def discrepancy (x : PiLp 2 (fun _ : α × γ ↦ H)) : ℝ :=
  let P := lowDegrees (H := H) (total p q) d
  let W := ((both A C).map (contract M)).map P
  ‖Wᗮ.starProjection (P x)‖ ^ 2

/-- **Physical obstruction bound.** A shared prefix missing from the joint
space forces near-unit defect under scaling. The constant only uses
distances computed before scaling. -/
theorem discrepancy_bound {ε : ℝ} (hs : s ≠ 0) (hs' : ‖s‖ ≤ 1)
    (hε : 0 ≤ ε) (he : ε < 1) (h : Angle M (scaleRight q s C) (scaleLeft p s A) ε)
    {x y : PiLp 2 (fun _ : α × γ ↦ H)} (hx : x ∈ (left A).map (contract M))
    (hy : y ∈ (right C).map (contract M))
    (hm : lowDegrees (total p q) d x = lowDegrees (total p q) d y) :
    (1 - ε ^ 2) * discrepancy M C A p q d x ≤ ‖s‖ ^ 2 * ‖x - y‖ ^ 2 := by
  let w := total p q
  let F := weighted (H := H) w s
  let P := lowDegrees (H := H) w d
  let W := ((both A C).map (contract M)).map P
  have hu := weight_left M A p q s (Submodule.mem_map_of_mem hx)
  have hv := weight_right M C p q s (Submodule.mem_map_of_mem hy)
  obtain ⟨z, hz, hb⟩ := (angle_iff_distance _ _ _
    (Submodule.map_mono (both_le_left _ _)) (Submodule.map_mono (both_le_right _ _))
    hε he).mp h _ hu
  obtain ⟨u, hu', rfl⟩ := weight_both M C A p q s hz
  have h₁ : discrepancy M C A p q d x ≤ ‖P (x - u)‖ ^ 2 := by
    refine projected_distance_le W (x := P x) ?_
    rw [map_sub, sub_sub_cancel]
    exact Submodule.mem_map_of_mem hu'
  have h₂ : (1 - ε ^ 2) * ‖F (x - u)‖ ^ 2 ≤ ‖F (x - y)‖ ^ 2 := by
    rw [map_sub, map_sub]
    exact hb _ hv
  have hr : 0 ≤ 1 - ε ^ 2 := sub_nonneg.mpr (pow_le_one₀ hε he.le)
  apply (mul_le_mul_iff_right₀ (pow_pos (pow_pos (norm_pos_iff.mpr hs) d) 2)).mp
  rw [mul_left_comm _ (1 - ε ^ 2)]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans (prefix_le w d hs' (x - u)))
    hr).trans (h₂.trans ?_)
  have h₃ := tail_le w d hs' (x := x - y) (by rw [map_sub]; exact sub_eq_zero.mpr hm)
  rw [pow_succ ‖s‖ d, mul_pow, mul_assoc] at h₃
  exact h₃

/-- Intersection after discarding coordinates above degree `d`. -/
def GluesThrough : Prop :=
  let P := lowDegrees (H := H) (total p q) d
  ((both A C).map (contract M)).map P =
    ((left A).map (contract M)).map P ⊓ ((right C).map (contract M)).map P

theorem discrepancy_eq_zero (x : PiLp 2 (fun _ : α × γ ↦ H)) :
    discrepancy M C A p q d x = 0 ↔
      lowDegrees (total p q) d x ∈ ((both A C).map (contract M)).map
        (lowDegrees (total p q) d) := by
  unfold discrepancy
  dsimp only
  rw [sq_eq_zero_iff, norm_eq_zero, Submodule.starProjection_orthogonal_val,
    sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- **A necessary intersection condition on every prefix.** The bound
may depend on the scale, provided its squared sine dominates |s|² in
the limit. -/
theorem gluesThrough_of_sequence (t : ℕ → ℂ) (ht : ∀ n, t n ≠ 0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (he : ∀ n, ε n < 1)
    (h : ∀ n, Angle M (scaleRight q (t n) C) (scaleLeft p (t n) A) (ε n))
    (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 0))
    (hb : ∀ n, ‖t n‖ ^ 2 ≤ z n * (1 - ε n ^ 2)) :
    GluesThrough M C A p q d := by
  refine le_antisymm (le_inf
    (Submodule.map_mono (Submodule.map_mono (both_le_left A C)))
    (Submodule.map_mono (Submodule.map_mono (both_le_right A C)))) ?_
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
  apply (discrepancy_eq_zero M C A p q d x).mp
  have hl := hz.mul_const (‖x - y‖ ^ 2)
  rw [zero_mul] at hl
  refine le_antisymm (ge_of_tendsto hl ?_) (sq_nonneg _)
  refine (hz.eventually_lt_const one_pos).mono fun n hn ↦ ?_
  have hr : 0 < 1 - ε n ^ 2 := sub_pos.mpr (pow_lt_one₀ (hε n) (he n) (by decide))
  have hp := pos_of_mul_pos_left
    ((pow_pos (norm_pos_iff.mpr (ht n)) 2).trans_le (hb n)) hr.le
  have hs : ‖t n‖ ≤ 1 := by
    have h₀ := ((hb n).trans (mul_le_of_le_one_right hp.le
      (sub_le_self _ (sq_nonneg _)))).trans hn.le
    exact le_of_sq_le_sq (by rwa [one_pow]) zero_le_one
  apply (mul_le_mul_iff_right₀ hr).mp
  refine (discrepancy_bound M C A p q _ d (ht n) hs (hε n) (he n) (h n)
    hx hy hxy.symm).trans ?_
  rw [← mul_assoc, mul_comm (1 - ε n ^ 2)]
  exact mul_le_mul_of_nonneg_right (hb n) (sq_nonneg _)

/-- In particular a common angle bound along one diagonal orbit
implies all the projected intersections on that orbit's original pair. -/
theorem gluesThrough_of_bound (t : ℕ → ℂ) (ht : ∀ n, t n ≠ 0)
    (hl : Tendsto t atTop (𝓝 0)) {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1)
    (h : ∀ n, Angle M (scaleRight q (t n) C) (scaleLeft p (t n) A) ε) :
    GluesThrough M C A p q d := by
  have hr : 0 < 1 - ε ^ 2 := sub_pos.mpr (pow_lt_one₀ hε he (by decide))
  have hz := (hl.norm.pow 2).div_const (1 - ε ^ 2)
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hz
  exact gluesThrough_of_sequence M C A p q d t ht (fun _ ↦ ε)
    (fun _ ↦ hε) (fun _ ↦ he) h _ hz (fun _ ↦ (div_mul_cancel₀ _ hr.ne').symm.le)

end Exterior

end TNLean.PEPS.Overlap.Robust
