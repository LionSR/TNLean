/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoxAutocorrelation
public import TNLean.PEPS.ParentHamiltonian.Gap.BoxComparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A finite-size criterion for square patches with open boundaries

Index orthogonal projections by any finite subset of the plane. Projections
commute unless their indices differ by at most one in *both* coordinates.
This includes square plaquettes sharing only a corner.

Test all translates of an `m` by `m` window, clipped at the boundary.
The second component of a vector weight can reverse sign like a checkerboard.
This equalizes the coefficients at the four axial and four diagonal
neighbours without charging any of the eight as errors.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder

namespace TNLean.PEPS.Plaquette

open BoxWeights TNLean.PEPS.BoxWeights.Lattice BoxComparison

/-- Integer coordinates of a patch. -/
abbrev Plane := Vec 2

variable {m : ℕ} {ι α : Type*} [Fintype ι] [Fintype α]

/-- The patches have no common corner. -/
def Far (z : Plane) : Prop := ∃ i, 2 ≤ |z i|

/-- Every translated square of indices, including partial squares at the boundary. -/
def window (p : ι → Plane) (m : ℕ) (t : Plane) : Finset ι :=
  univ.filter fun i ↦ p i - t ∈ univ.image (point (d := 2) (n := m))

theorem mem_window {p : ι → Plane} {t : Plane} {i : ι} :
    i ∈ window p m t ↔ ∀ k, t k ≤ p i k ∧ p i k < t k + m := by
  simp only [window, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨x, hx⟩ k
    have h := congrFun hx k
    simp only [point, Pi.sub_apply] at h
    have := (x k).isLt
    omega
  · intro h
    rcases point_or_outside m (p i - t) with hx | ⟨k, hk⟩
    · exact hx
    · have := h k
      rw [Pi.sub_apply] at hk
      omega

/-- Pair overlap summed over all components and translations. -/
def score (w : α → Box 2 m → ℝ) (z : Plane) : ℝ :=
  ∑ a, ∑ x, w a x * extend (w a) (point x + z)

/-- Equalize the eight nearby coefficients at `k`. Other overlaps need
only be bounded above by `k`. -/
structure Test (w : α → Box 2 m → ℝ) (a : α) (S q k : ℝ) : Prop where
  mass : S ≤ ∑ x, w a x
  self : score w 0 ≤ q
  near : ∀ z, z ≠ 0 → ¬ Far z → score w z = k
  far : ∀ z, Far z → score w z ≤ k

variable (p : ι → Plane)

private def anchors (p : ι → Plane) (m : ℕ) : Finset Plane :=
  univ.biUnion fun i ↦ univ.image (fun x : Box 2 m ↦ p i - point x)

private def anchor (i : ι) (x : Box 2 m) : ↥(anchors p m) :=
  ⟨p i - point x, mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩⟩

open Classical in
private lemma sum_anchors (i : ι) (g : ↥(anchors p m) → ℝ) :
    ∑ t : ↥(anchors p m) with i ∈ window p m (t : ↥(anchors p m)).val, g t =
      ∑ x, g (anchor p i x) := by
  symm
  refine sum_bij (fun x _ ↦ anchor p i x) (fun x _ ↦ ?_) (fun x _ y _ h ↦ ?_)
    (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and, window, anchor, sub_sub_cancel]
    exact mem_image_of_mem _ (mem_univ _)
  · exact point_injective (sub_right_injective
      (show p i - point x = p i - point y from congrArg Subtype.val h))
  · obtain ⟨x, _, hx⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp ht).2).2
    exact ⟨x, mem_univ _, Subtype.ext (by simp [anchor, hx])⟩

private def translated (w : α → Box 2 m → ℝ) (b : ↥(anchors p m) × α)
    (i : ι) : ℝ := extend (w b.2) (p i - b.1.val)

omit [Fintype α] in
private lemma support (w : α → Box 2 m → ℝ) (b : ↥(anchors p m) × α)
    (i : ι) (hi : i ∉ window p m b.1) : translated p w b i = 0 := by
  exact sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦ hi
    (mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨x, mem_univ _, hx⟩⟩)

omit [Fintype α] in
private lemma translate_sum (w : α → Box 2 m → ℝ) (i : ι) (a : α)
    (g : Plane → ℝ) :
    ∑ t : ↥(anchors p m), translated p w (t, a) i * g t =
      ∑ x, w a x * g (p i - point x) := by
  classical
  have he := sum_anchors p i (fun t : ↥(anchors p m) ↦ translated p w (t, a) i * g t)
  rw [sum_subset (subset_univ _) (fun t _ ht ↦ mul_eq_zero_of_left
    (support p w (t, a) i (fun hx ↦ ht (mem_filter.mpr ⟨mem_univ _, hx⟩))) _)] at he
  simpa only [translated, anchor, sub_sub_cancel, extend_point] using he

private lemma translate_pair (w : α → Box 2 m → ℝ) (i j : ι) :
    coefficient (translated p w) i j = score w (p j - p i) := by
  rw [coefficient, Fintype.sum_prod_type, sum_comm, score]
  refine sum_congr rfl fun a _ ↦ ?_
  have h := translate_sum p w i a (fun t ↦ extend (w a) (p j - t))
  refine h.trans (sum_congr rfl fun x _ ↦ ?_)
  rw [show p j - (p i - point x) = point x + (p j - p i) by abel]

variable {p} {w : α → Box 2 m → ℝ} {a : α} {S q k : ℝ}

/-- **Open plaquette comparison.** The finite set may have defects or
holes. No translation invariance, tensor factorization or common ground
state of the projections is assumed. -/
theorem Test.gap (T : Test w a S q k) (hm : 0 < m) (hS : 0 ≤ S) (hk : 0 < k)
    (hp : Function.Injective p) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P : ι → Module.End ℂ E) (hP : ∀ i, (P i).IsSymmetricProjection)
    (hc : ∀ i j, Far (p j - p i) → Commute (P i) (P j))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : ∀ t, ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i ∈ window p m t, P i) μ →
      μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ →
      μ = 0 ∨ (((γ * (S ^ 2 / (m : ℝ) ^ 2) - (q - k)) / k : ℝ) : ℂ) ≤ μ := by
  classical
  let g (b : ↥(anchors p m) × α) : ℝ := if a = b.2 then 1 else 0
  let D (b : ↥(anchors p m) × α) := window p m b.1
  have hm' : 0 < (m : ℝ) ^ 2 := by positivity
  have hcov (i : ι) : (∑ b with i ∈ D b, g b ^ 2) ≤ (m : ℝ) ^ 2 := by
    rw [sum_filter, Fintype.sum_prod_type]
    have he (t : ↥(anchors p m)) :
        ∑ b, (if i ∈ D (t, b) then g (t, b) ^ 2 else 0) =
          if i ∈ window p m t then (1 : ℝ) else 0 := by
      by_cases h : i ∈ window p m t <;> simp [D, g, h, ite_pow]
    simp_rw [he]
    rw [← sum_filter, sum_anchors]
    simp [Box]
  have hmss (i : ι) : S ≤ ∑ b, g b * translated p w b i := by
    simp only [g, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      ite_true]
    exact T.mass.trans_eq (by simpa using (translate_sum p w i a (fun _ ↦ 1)).symm)
  have hq (i : ι) : coefficient (translated p w) i i ≤ q := by
    rw [translate_pair, sub_self]
    exact T.self
  have ht := uniform_gap (m := 0) (ε := 0) P hP D (translated p w) (support p w)
    hγ (fun b ↦ hg b.1) g hm' hS hcov hmss (fun _ ↦ ∅) (by simp) (by simp)
    hk le_rfl hq (fun i j hij ↦ by
      rw [translate_pair]
      by_cases hf : Far (p j - p i)
      · exact Or.inr (Or.inl ⟨hc i j hf, T.far _ hf⟩)
      · exact Or.inr (Or.inr (T.near _ (sub_ne_zero.mpr (hp.ne hij.symm)) hf)))
  simpa only [mul_zero, add_zero] using ht


section Checkerboard

variable [NeZero m]

/-- The overlap at an axial neighbour. -/
def side (m : ℕ) [NeZero m] : ℝ := corr m (axis (0 : Fin 2))

/-- The overlap at a diagonal neighbour. -/
def diagonal (m : ℕ) [NeZero m] : ℝ := corr m (axis (0 : Fin 2) + axis 1)

theorem diagonal_pos (hm : 2 ≤ m) : 0 < diagonal m := by
  let x : Box 2 m := fun _ ↦ 0
  let y : Box 2 m := fun _ ↦ ⟨1, hm⟩
  have hxy : point x + (axis 0 + axis 1) = point y := by
    funext i
    fin_cases i <;> simp [x, y, point, axis]
  unfold diagonal corr
  refine sum_pos' (fun z _ ↦ mul_nonneg (torsion_pos z).le (field_nonneg _)) ⟨x, mem_univ _, ?_⟩
  rw [hxy, field_point]
  exact mul_pos (torsion_pos _) (torsion_pos _)

theorem diagonal_le_side : diagonal m ≤ side m := by
  apply corr_le_axis
  intro h
  have he := congrFun h 0
  simp [axis] at he

/-- Relative weight of the signed second square. -/
def tilt (m : ℕ) [NeZero m] : ℝ := (side m - diagonal m) / (side m + diagonal m)

theorem tilt_nonneg : 0 ≤ tilt m := div_nonneg (sub_nonneg.mpr diagonal_le_side)
  (add_nonneg (corr_nonneg _) (corr_nonneg _))

/-- The common coefficient on all eight touching pairs. -/
def shared (m : ℕ) [NeZero m] : ℝ := (1 + tilt m) * diagonal m

theorem shared_pos (hm : 2 ≤ m) : 0 < shared m :=
  mul_pos (add_pos_of_pos_of_nonneg one_pos tilt_nonneg) (diagonal_pos hm)

private lemma shared_side (hm : 2 ≤ m) : (1 - tilt m) * side m = shared m := by
  have h := diagonal_pos hm
  have hv := h.trans_le diagonal_le_side
  rw [shared, tilt]
  field_simp
  ring

/-- The two-colouring of the square grid as a real character. -/
def checker (z : Plane) : ℝ := (-1 : ℝ) ^ (z 0 + z 1)

private lemma checker_add (x y : Plane) : checker (x + y) = checker x * checker y := by
  unfold checker
  rw [← zpow_add₀ (by norm_num)]
  simp only [Pi.add_apply]
  congr 1
  abel

private lemma checker_sq (x : Plane) : checker x ^ 2 = 1 := by
  rw [sq, checker, ← mul_zpow]
  simp

private lemma checker_le (x : Plane) : checker x ≤ 1 :=
  (le_abs_self _).trans_eq (by simp [checker, abs_zpow])

/-- Two components suffice. The first is the torsion function and the
second adds the staggered term with the necessary relative amplitude. -/
def profile (m : ℕ) [NeZero m] (b : Bool) (x : Box 2 m) : ℝ :=
  if b then torsion 2 m x else Real.sqrt (tilt m) * checker (point x) * torsion 2 m x

private lemma extend_profile (z : Plane) :
    extend (profile m false) z = Real.sqrt (tilt m) * checker z * field 2 m z := by
  rcases point_or_outside m z with ⟨x, rfl⟩ | ⟨i, hi⟩
  · rw [extend_point, field_point]; rfl
  · rw [extend_zero_of_outside _ i hi, field, extend_zero_of_outside _ i hi, mul_zero]

theorem score_profile (z : Plane) :
    score (profile m) z = (1 + tilt m * checker z) * corr m z := by
  rw [score, Fintype.sum_bool, ← sum_add_distrib, corr, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [extend_profile, checker_add, show profile m true = torsion 2 m from rfl,
    ← show field 2 m = extend (torsion 2 m) from rfl]
  have h : profile m false x *
      (Real.sqrt (tilt m) * (checker (point x) * checker z) * field 2 m (point x + z)) =
      Real.sqrt (tilt m) ^ 2 * checker (point x) ^ 2 *
        (checker z * torsion 2 m x * field 2 m (point x + z)) := by
    simp only [profile, Bool.false_eq_true, ite_false]
    ring
  rw [h, Real.sq_sqrt tilt_nonneg, checker_sq]
  ring

private lemma near_cases {z : Plane} (hz : z ≠ 0) (h : ¬ Far z) :
    z = axis 0 ∨ z = -axis 0 ∨ z = axis 1 ∨ z = -axis 1 ∨
    z = axis 0 + axis 1 ∨ z = axis 0 - axis 1 ∨
    z = -axis 0 + axis 1 ∨ z = -axis 0 - axis 1 := by
  have he (i : Fin 2) : z i = 0 ∨ z i = 1 ∨ z i = -1 := by
    have ha := abs_le.mp (show |z i| ≤ 1 from by
      have := not_le.mp (fun hx ↦ h ⟨i, hx⟩)
      omega)
    omega
  rcases he 0 with h₀ | h₀ | h₀ <;> rcases he 1 with h₁ | h₁ | h₁
  · exact (hz (by funext i; fin_cases i <;> simp [h₀, h₁])).elim
  all_goals
    simp only [funext_iff, Fin.forall_fin_two, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
      axis, h₀, h₁]
    norm_num

private lemma near_score (hm : 2 ≤ m) {z : Plane} (hz : z ≠ 0) (h : ¬ Far z) :
    score (profile m) z = shared m := by
  have hi : (0 : Fin 2) ≠ 1 := by decide
  rw [score_profile]
  have ha : (1 + tilt m * -1) * corr m (axis (0 : Fin 2)) = shared m := by
    simpa [side, sub_eq_add_neg] using shared_side hm
  have hd : (1 + tilt m * 1) * corr m (axis (0 : Fin 2) + axis 1) = shared m := by
    rw [mul_one]; rfl
  rcases near_cases hz h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try simp only [corr_neg_axis, corr_neg_sub hi, corr_add_flip hi, corr_neg_add hi,
      corr_axis_eq (1 : Fin 2) 0]
  all_goals
    conv_lhs => arg 1; norm_num [checker, axis]
    first | simpa using ha | simpa using hd


/-- The staggered pair of profiles passes all displacement conditions. -/
theorem profile_test (hm : 2 ≤ m) : Test (profile m) true (rigidity 2 m)
    ((1 + tilt m) * corr m (0 : Plane)) (shared m) := by
  refine ⟨le_rfl, ?_, fun _ hz h ↦ near_score hm hz h, ?_⟩
  · simp [score_profile, checker]
  · rintro z ⟨i, hi⟩
    rw [score_profile, shared]
    have hv := corr_far (show (0 : Fin 2) ≠ 1 by decide) hm i hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv
      (add_nonneg zero_le_one (tilt_nonneg (m := m))))
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_of_le_one_right tilt_nonneg (checker_le z))) (corr_nonneg z)

/-- Gain before normalization by the common pair coefficient. -/
def mean (m : ℕ) [NeZero m] := rigidity 2 m ^ 2 / (m : ℝ) ^ 2

theorem mean_pos : 0 < mean m := by
  have := rigidity_pos (d := 2) (n := m)
  have hm := NeZero.pos m
  unfold mean
  positivity

/-- Local spectral threshold for windows with `m` patches per edge. -/
def threshold (m : ℕ) [NeZero m] : ℝ :=
  (1 + tilt m) * (corr m (0 : Plane) - diagonal m) / mean m

/-- **Plaquette finite-size criterion.** A gap above `threshold m` on
all clipped windows yields a global nonzero spectral lower bound. -/
theorem gap (hm : 2 ≤ m) (hp : Function.Injective p)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P : ι → Module.End ℂ E) (hP : ∀ i, (P i).IsSymmetricProjection)
    (hc : ∀ i j, Far (p j - p i) → Commute (P i) (P j))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : ∀ t, ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i ∈ window p m t, P i) μ →
      μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ →
      μ = 0 ∨ ((mean m / shared m * (γ - threshold m) : ℝ) : ℂ) ≤ μ := by
  have ht := (profile_test hm).gap (by omega) rigidity_nonneg (shared_pos hm) hp P hP hc hγ hg
  have he : mean m / shared m * (γ - threshold m) =
      (γ * mean m - ((1 + tilt m) * corr m (0 : Plane) - shared m)) / shared m := by
    rw [threshold, div_mul_eq_mul_div, mul_sub, mul_div_cancel₀ _ mean_pos.ne',
      mul_comm (mean m), mul_sub, shared]
  rw [he]
  exact ht

/-- One-step mean-square loss controls the diagonal loss. -/
theorem diagonal_loss :
    corr m (0 : Plane) - diagonal m =
      rigidity 2 m / 2 - 4 * excess m (0 : Fin 2) 1 := by
  have h := corr_loss (n := m) (0 : Fin 2)
  norm_num at h
  unfold diagonal excess
  linarith only [h]


theorem mean_le_self : mean m ≤ corr m (0 : Plane) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Box 2 m ↦ (1 : ℝ)) (torsion 2 m)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, Box,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  have hm := NeZero.pos m
  rw [mean, div_le_iff₀ (by positivity), mul_comm]
  simpa only [rigidity, corr, add_zero, field_point, sq] using h

theorem tilt_le (hm : 2 ≤ m) : tilt m ≤ (m : ℝ) ^ 2 / (2 * rigidity 2 m) := by
  have hd := diagonal_pos hm
  have hs := hd.trans_le diagonal_le_side
  have hv : side m - diagonal m ≤ rigidity 2 m / 4 := by
    have hx := excess_nonneg (n := m) (show (0 : Fin 2) ≠ 1 by decide)
    have hy := corr_loss (n := m) (0 : Fin 2)
    norm_num at hy
    unfold side diagonal
    unfold excess at hx
    linarith only [hx, hy]
  have hl : corr m (0 : Plane) = side m + rigidity 2 m / 4 := by
    have hx := corr_loss (n := m) (0 : Fin 2)
    norm_num at hx
    unfold side
    linarith only [hx]
  have ht : tilt m ≤ 1 := by
    rw [tilt, div_le_iff₀ (by positivity)]
    linarith
  have hh : tilt m * (side m + diagonal m) = side m - diagonal m :=
    div_mul_cancel₀ _ (by positivity)
  have hq : tilt m * mean m ≤ rigidity 2 m / 2 := by
    refine (mul_le_mul_of_nonneg_left mean_le_self tilt_nonneg).trans ?_
    rw [hl]
    have hr := mul_le_mul_of_nonneg_right ht (rigidity_pos (d := 2) (n := m)).le
    linarith only [hh, hv, hr, mul_nonneg (tilt_nonneg (m := m)) hd.le]
  have hp := rigidity_pos (d := 2) (n := m)
  have hm' := NeZero.pos m
  rw [mean] at hq
  field_simp at hq ⊢
  linarith only [hq]

/-- A convenient upper bound expressed using only the torsional rigidity.
Its relative correction is of inverse-square order. -/
theorem threshold_le (hm : 2 ≤ m) :
    threshold m ≤ (1 + (m : ℝ) ^ 2 / (2 * rigidity 2 m)) *
      ((m : ℝ) ^ 2 / (2 * rigidity 2 m)) := by
  have hp := rigidity_pos (d := 2) (n := m)
  have hm' := NeZero.pos m
  have hx := excess_nonneg (n := m) (show (0 : Fin 2) ≠ 1 by decide)
  rw [threshold, diagonal_loss]
  have ht := add_nonneg zero_le_one (tilt_nonneg (m := m))
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) ht) mean_pos.le).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul (add_le_add le_rfl (tilt_le hm)) ?_ (div_nonneg (by positivity) mean_pos.le)
    (by positivity)
  unfold mean
  exact le_of_eq (by field_simp)

end Checkerboard

end TNLean.PEPS.Plaquette
