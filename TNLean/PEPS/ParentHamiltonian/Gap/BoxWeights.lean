/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jointly dependent box weights cannot remove the dimension cost

A limitation of the weighted Knabe criterion for nearest-neighbour systems
on higher-dimensional tori. Tan, Zhang and Liao, arXiv:2612.35848, §V ask
whether nonproduct bond weights can give a local threshold `C / ℓ²`
independent of the spatial dimension.

Here the weights of each orientation are arbitrary arrays on the open box.
Only the longitudinal difference energies and the disagreement of the
orientations at a common site enter the lower bound. The constraints on
the overlaps of disjoint pairs play no role. No statement about a general
obstruction to finite-size criteria is intended.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.BoxWeights

section Rows

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

-- Suppose each row is an initial or final part of a coordinate line, and
-- different parallel lines have no common entry. Among rows meeting a given
-- row there is at most one of each length. Count the pairs of rows meeting
-- in a given entry by charging intersections to the longer row.
private lemma overlap_count (p : X → Finset Y)
    (hp : ∀ u, Set.InjOn (fun v ↦ #(p v)) {v | (p u ∩ p v).Nonempty}) :
    ∑ y, (#(univ.filter fun x ↦ y ∈ p x)) ^ 2 ≤ ∑ x, (#(p x)) ^ 2 := by
  classical
  let t (u : X) := univ.filter fun v ↦ (p u ∩ p v).Nonempty ∧ #(p v) < #(p u)
  let g (u v : X) := if v ∈ t u then #(p v) else 0
  have hg (u) : ∑ v, g u v ≤ ∑ k ∈ range #(p u), k := by
    have hinj : Set.InjOn (fun v ↦ #(p v)) (t u : Set X) :=
      (hp u).mono fun v hv ↦ (mem_filter.mp hv).2.1
    have hsub : (t u).image (fun v ↦ #(p v)) ⊆ range #(p u) := by
      rintro k hk
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (mem_filter.mp hv).2.2
    simp only [g, sum_ite_mem, univ_inter]
    simpa only [sum_image hinj] using sum_le_sum_of_subset
      (f := fun k : ℕ ↦ k) hsub
  have hpair (u v) :
      #(p u ∩ p v) ≤ (if v = u then #(p u) else 0) + g u v + g v u := by
    by_cases h : (p u ∩ p v).Nonempty
    · have h' : (p v ∩ p u).Nonempty := by rwa [inter_comm]
      rcases lt_trichotomy #(p v) #(p u) with he | he | he
      · have ht : v ∈ t u := mem_filter.mpr ⟨mem_univ _, h, he⟩
        have hc := card_le_card (inter_subset_right (s₁ := p u) (s₂ := p v))
        simp only [g, ite_eq_left ht]
        omega
      · have hv : v = u := hp u h (by simpa using h.mono inter_subset_left) he
        subst v
        simp
        omega
      · have ht : u ∈ t v := mem_filter.mpr ⟨mem_univ _, h', he⟩
        have hc := card_le_card (inter_subset_left (s₁ := p u) (s₂ := p v))
        simp only [g, ite_eq_left ht]
        omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hc : ∑ y, (#(univ.filter fun x ↦ y ∈ p x)) ^ 2 =
      ∑ u, ∑ v, #(p u ∩ p v) := by
    simp only [card_filter, sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simp [mul_ite, ← ite_and, ← mem_inter]
  rw [hc]
  refine (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ hpair u v).trans ?_
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [sum_comm (f := fun u v ↦ g v u), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  have h := hg u
  have hs := sum_range_id_mul_two #(p u)
  rw [Nat.mul_sub, Nat.mul_one] at hs
  have hpow : #(p u) ≤ #(p u) * #(p u) := by nlinarith
  rw [sq]
  omega

private lemma rows_cauchy (p : X → Finset Y)
    (hp : ∀ u, Set.InjOn (fun v ↦ #(p v)) {v | (p u ∩ p v).Nonempty})
    (f : Y → ℝ) :
    ∑ x, ∑ y ∈ p x, f y ≤
      √(∑ x, (#(p x) : ℝ) ^ 2) * √(∑ y, f y ^ 2) := by
  let c (y) := (#(univ.filter fun x ↦ y ∈ p x) : ℝ)
  have hid : ∑ x, ∑ y ∈ p x, f y = ∑ y, c y * f y := by
    simp only [c, natCast_card_filter, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm (f := fun y x ↦ if y ∈ p x then f y else 0)]
    simp [sum_ite_mem]
  have hb : ∑ y, c y ^ 2 ≤ ∑ x, (#(p x) : ℝ) ^ 2 := by
    unfold c
    exact_mod_cast overlap_count p hp
  rw [hid]
  exact (Real.sum_mul_le_sqrt_mul_sqrt univ c f).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _))

end Rows

/-- An open box with `n` sites, hence `n-1` bonds, per axis. -/
abbrev Box (d n : ℕ) := Fin d → Fin n

variable {d n : ℕ} [NeZero n]

/-- Increase coordinate `i` by one, wrapping at the end. The edge weights
are zero at coordinate zero, so differences across this wrap are differences
against a Dirichlet boundary. -/
def shift (i : Fin d) (x : Box d n) : Box d n :=
  Function.update x i (x i + 1)

/-- The coordinate shift permutes the counting measure. -/
lemma shift_bijective (i : Fin d) :
    Function.Bijective (shift (n := n) i) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro x y h
  funext j
  have he := congrFun h j
  by_cases hj : j = i
  · subst j
    simpa [shift] using he
  · simpa [shift, hj] using he

/-- Bond weights at the heads of all bonds in the box. Coordinate zero
in the corresponding direction is padding. -/
structure Weights (d n : ℕ) [NeZero n] where
  /-- The weight may depend jointly on all coordinates. -/
  w : Fin d → Box d n → ℝ
  /-- No bond enters through the lower face. -/
  face : ∀ i x, x i = 0 → w i x = 0

omit [NeZero n] in
/-- Number of steps to a nearest zero face along a given coordinate. -/
def depth (k : Fin n) : ℕ := min k.val (n - k.val)

section Geometry

open scoped Fin.NatCast

private def atCoord (i : Fin d) (x : Box d n) (k : ℕ) : Box d n :=
  Function.update x i (k : Fin n)

private lemma shift_atCoord (i : Fin d) (x : Box d n) (k : ℕ) :
    shift i (atCoord i x k) = atCoord i x (k + 1) := by
  simp [shift, atCoord]

private lemma atCoord_inj (i : Fin d) (x : Box d n) (k l : ℕ) (hk : k < n) (hl : l < n)
    (he : atCoord i x k = atCoord i x l) : k = l := by
  have h := congrArg Fin.val (congrFun he i)
  simpa [atCoord, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] using h

omit [NeZero n] in
private def segment (k : Fin n) : Finset ℕ :=
  if k.val ≤ n - k.val then Ico 0 k.val else Ico k.val n

omit [NeZero n] in
private lemma segment_lt (k : Fin n) {l : ℕ} (hl : l ∈ segment k) : l < n := by
  unfold segment at hl
  split at hl <;> simp only [mem_Ico] at hl <;> omega

private def ray (i : Fin d) (x : Box d n) : Finset (Fin d × Box d n) :=
  (segment (x i)).image (fun k ↦ (i, atCoord i x k))

private lemma ray_inj (i : Fin d) (x : Box d n) :
    Set.InjOn (fun k ↦ (i, atCoord i x k)) (segment (x i) : Set ℕ) := by
  intro k hk l hl h
  exact atCoord_inj i x k l (segment_lt _ hk) (segment_lt _ hl) (congrArg Prod.snd h)

private lemma ray_card (i : Fin d) (x : Box d n) : #(ray i x) = depth (x i) := by
  rw [ray, card_image_of_injOn (ray_inj i x)]
  unfold segment depth
  split <;> rw [Nat.card_Ico] <;> omega

omit [NeZero n] in
private lemma same_side {k l : Fin n} {a b : ℕ}
    (ha : a ∈ segment k) (hb : b ∈ segment l) (he : a = b) :
    (k.val ≤ n - k.val ↔ l.val ≤ n - l.val) := by
  unfold segment at ha hb
  split at ha <;> split at hb <;> simp only [mem_Ico] at ha hb <;> omega

private lemma meet_ray {i j : Fin d} {x y : Box d n}
    (h : (ray i x ∩ ray j y).Nonempty) :
    i = j ∧ (∀ k, k ≠ i → x k = y k) ∧
      ((x i).val ≤ n - (x i).val ↔ (y j).val ≤ n - (y j).val) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨hx, hy⟩ := mem_inter.mp hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, hab⟩ := mem_image.mp hy
  obtain ⟨rfl, he⟩ := Prod.mk.inj hab
  have hval := congrArg Fin.val (congrFun he j)
  have he' : a = b := by
    simpa [atCoord, Nat.mod_eq_of_lt (segment_lt _ ha), Nat.mod_eq_of_lt (segment_lt _ hb)]
      using hval.symm
  refine ⟨rfl, fun k hk ↦ ?_, same_side ha hb he'⟩
  simpa [atCoord, hk] using (congrFun he k).symm

private lemma inj_meeting (axis : Box d n → Fin d) (u : Box d n) :
    Set.InjOn (fun v ↦ #(ray (axis v) v))
      {v | (ray (axis u) u ∩ ray (axis v) v).Nonempty} := by
  intro v hv w hw h
  obtain ⟨hiv, huv, hsv⟩ := meet_ray hv
  obtain ⟨hiw, huw, hsw⟩ := meet_ray hw
  simp only [ray_card, ← hiv, ← hiw] at h
  rw [← hiv] at hsv
  rw [← hiw] at hsw
  funext k
  by_cases hk : k = axis u
  · subst k
    apply Fin.ext
    unfold depth at h
    omega
  · exact (huv k hk).symm.trans (huw k hk)

/-- The discrete gradient, with one value per incident bond or boundary step. -/
def Weights.gradient (W : Weights d n) (e : Fin d × Box d n) : ℝ :=
  W.w e.1 (shift e.1 e.2) - W.w e.1 e.2

private lemma ray_telescoping (W : Weights d n) (i : Fin d) (x : Box d n) :
    |∑ y ∈ ray i x, W.gradient y| = |W.w i x| := by
  let f (k : ℕ) := W.w i (atCoord i x k)
  have h0 : f 0 = 0 := W.face i _ (by simp [atCoord])
  have hn : f n = 0 := W.face i _ (by simp [atCoord])
  have hx : f (x i).val = W.w i x := by simp [f, atCoord]
  have hg (k : ℕ) : W.gradient (i, atCoord i x k) = f (k + 1) - f k := by
    simp only [Weights.gradient, shift_atCoord, f]
  rw [ray, sum_image (ray_inj _ _)]
  simp_rw [hg]
  unfold segment
  split
  · rw [sum_Ico_sub f (Nat.zero_le _), hx, h0, sub_zero]
  · rw [sum_Ico_sub f (x i).isLt.le, hx, hn, zero_sub, abs_neg]

end Geometry

/-- Sum over the box of squared distances to the nearest zero face.
The number of points strictly deeper than `k` is `(n - 2k - 1)^d`. -/
def moment (d n : ℕ) : ℕ :=
  ∑ k ∈ range n, (2 * k + 1) * (n - (2 * k + 1)) ^ d

omit [NeZero n] in
private lemma above_count (d n k : ℕ) :
    #(univ.filter fun x : Box d n ↦ ∀ i, k < depth (x i)) = (n - (2 * k + 1)) ^ d := by
  let s := univ.filter fun a : Fin n ↦ k < depth a
  have he : s.image Fin.val = Ico (k + 1) (n - k) := by
    ext t
    simp only [s, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      unfold depth at ha
      omega
    · intro h
      exact ⟨⟨t, by omega⟩, by unfold depth; simp only; omega, rfl⟩
  have hs : #s = n - (2 * k + 1) := by
    rw [← card_image_of_injective _ Fin.val_injective, he, Nat.card_Ico]
    omega
  rw [show (univ.filter fun x : Box d n ↦ ∀ i, k < depth (x i)) =
    Fintype.piFinset (fun _ : Fin d ↦ s) by ext; simp [s]]
  simp [Fintype.card_piFinset, hs]

omit [NeZero n] in
private lemma sum_depth_sq (axis : Box d n → Fin d)
    (ha : ∀ (x : Box d n) i, depth (x (axis x)) ≤ depth (x i)) :
    ∑ x : Box d n, depth (x (axis x)) ^ 2 = moment d n := by
  have hodd (m : ℕ) : ∑ k ∈ range m, (2 * k + 1) = m ^ 2 := by
    induction m with
    | zero => simp
    | succ t ih => rw [sum_range_succ, ih]; ring
  have hx (x : Box d n) :
      depth (x (axis x)) ^ 2 =
        ∑ k ∈ range n, if ∀ i, k < depth (x i) then 2 * k + 1 else 0 := by
    rw [← hodd, ← sum_filter]
    have he : (range n).filter (fun k ↦ ∀ i, k < depth (x i)) =
        range (depth (x (axis x))) := by
      ext k
      simp only [mem_range, mem_filter]
      refine ⟨fun h ↦ h.2 (axis x), fun h ↦ ⟨?_, fun i ↦ h.trans_le (ha x i)⟩⟩
      exact h.trans_le ((min_le_left _ _).trans (x (axis x)).isLt.le)
    rw [he]
  simp_rw [hx]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter, sum_const, above_count, smul_eq_mul, mul_comm]

/-- The sum of the absolute values of the weights in any fixed direction
is controlled by their joint differences and by the shared depth moment. -/
theorem Weights.mass_le (W : Weights d n) (i : Fin d) {B : ℝ}
    (hl : ∀ j, ∑ x, W.gradient (j, x) ^ 2 ≤ 2 * B)
    (ha : ∀ j, ∑ x, (W.w i x - W.w j x) ^ 2 ≤ 2 * B) :
    ∑ x, |W.w i x| ≤
      (√(moment d n : ℝ) + √((n : ℝ) ^ d)) * √(d * (2 * B)) := by
  have hex (x : Box d n) : ∃ j, ∀ k, depth (x j) ≤ depth (x k) := by
    obtain ⟨j, _, hj⟩ := exists_min_image univ (fun j ↦ depth (x j)) ⟨i, mem_univ _⟩
    exact ⟨j, fun k ↦ hj k (mem_univ _)⟩
  choose axis haxis using hex
  have he (x) : |W.w i x| ≤
      (∑ y ∈ ray (axis x) x, |W.gradient y|) + |W.w i x - W.w (axis x) x| := by
    have h := abs_add_le (W.w (axis x) x) (W.w i x - W.w (axis x) x)
    rw [add_sub_cancel] at h
    refine h.trans (add_le_add ?_ le_rfl)
    rw [← ray_telescoping]
    exact abs_sum_le_sum_abs _ _
  refine (sum_le_sum fun x _ ↦ he x).trans ?_
  rw [sum_add_distrib, add_mul]
  apply add_le_add
  · have h := rows_cauchy _ (inj_meeting axis) (fun y ↦ |W.gradient y|)
    simp only [ray_card, sq_abs] at h
    have hsum : ∑ x : Box d n, (depth (x (axis x)) : ℝ) ^ 2 = (moment d n : ℝ) := by
      exact_mod_cast sum_depth_sq axis haxis
    rw [hsum] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    rw [Fintype.sum_prod_type]
    simpa using sum_le_sum (s := univ) (fun j _ ↦ hl j)
  · have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Box d n ↦ (1 : ℝ))
      (fun x ↦ |W.w i x - W.w (axis x) x|)
    simp only [one_mul, one_pow, sum_const, card_univ, Box, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, sq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    have hb : ∑ j, ∑ x, (W.w i x - W.w j x) ^ 2 ≤ d * (2 * B) := by
      simpa using sum_le_sum (s := univ) (fun j _ ↦ ha j)
    rw [sum_comm] at hb
    exact (sum_le_sum fun x _ ↦ single_le_sum (f := fun j ↦ (W.w i x - W.w j x) ^ 2)
      (fun j _ ↦ sq_nonneg _) (mem_univ (axis x))).trans hb

section Counting

-- Two discrete antiderivatives give a closed upper bound with the
-- leading constant of the distance moment.
private lemma power_step (x r : ℕ) :
    2 * (r + 1) * x ^ r + x ^ (r + 1) ≤ (x + 2) ^ (r + 1) := by
  induction r with
  | zero => simp [add_comm]
  | succ r ih =>
    rw [pow_succ (x + 2) (r + 1)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    simp only [pow_succ]
    exact (Nat.le_add_right _ (4 * (r + 1) * x ^ r)).trans_eq (by ring)

private lemma level_step {r : ℕ} (hr : 0 < r) (n k : ℕ) :
    2 * (r + 1) * (n - (2 * k + 1)) ^ r +
      (n + 1 - 2 * (k + 1)) ^ (r + 1) ≤ (n + 1 - 2 * k) ^ (r + 1) := by
  by_cases h : 2 * k + 1 ≤ n
  · rw [show n + 1 - 2 * (k + 1) = n - (2 * k + 1) by omega,
      show n + 1 - 2 * k = n - (2 * k + 1) + 2 by omega]
    exact power_step _ _
  · simp [show n - (2 * k + 1) = 0 by omega,
      show n + 1 - 2 * (k + 1) = 0 by omega, zero_pow hr.ne']

private lemma level_sum {r : ℕ} (hr : 0 < r) (n m : ℕ) :
    2 * (r + 1) * (∑ k ∈ range m, (n - (2 * k + 1)) ^ r) +
      (n + 1 - 2 * m) ^ (r + 1) ≤ (n + 1) ^ (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add]
    exact (le_trans (le_of_eq (add_assoc _ _ _))
      (add_le_add_right (level_step hr n m) _)).trans ih

private lemma weighted_sum (f g : ℕ → ℕ) (h : ∀ k, f k + g (k + 1) ≤ g k) (m : ℕ) :
    (∑ k ∈ range m, (2 * k + 1) * f k) + 2 * m * g m ≤
      2 * ∑ k ∈ range m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    nlinarith [Nat.mul_le_mul_left (2 * (m + 1)) (h m)]

/-- Closed bound for the nearest-face moment. -/
theorem moment_le {d : ℕ} (hd : 0 < d) (n : ℕ) :
    2 * (d + 1) * (d + 2) * moment d n ≤ (n + 3) ^ (d + 2) := by
  have h := weighted_sum (fun k ↦ 2 * (d + 1) * (n - (2 * k + 1)) ^ d)
    (fun k ↦ (n + 1 - 2 * k) ^ (d + 1)) (level_step hd n) n
  have he : 2 * (d + 1) * moment d n ≤ 2 * ∑ k ∈ range n, (n + 1 - 2 * k) ^ (d + 1) := by
    refine le_trans ?_ (le_trans (Nat.le_add_right _ _) h)
    rw [moment, mul_sum]
    exact sum_le_sum fun k _ ↦ le_of_eq (by ring)
  have hf := level_sum (Nat.succ_pos d) (n + 2) n
  simp only [Nat.succ_eq_add_one,
    show ∀ k, n + 2 - (2 * k + 1) = n + 1 - 2 * k from fun k ↦ by omega] at hf
  refine le_trans ?_ (le_trans (Nat.le_add_right _ _) hf)
  exact (le_of_eq (by ring)).trans
    ((Nat.mul_le_mul_left (d + 2) he).trans (le_of_eq (by ring)))

private lemma pow_le_linear {m r : ℕ} (h : 6 * r ≤ m) :
    (m + 3) ^ r * m ≤ m ^ r * (m + 6 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_right_comm, pow_succ]
    refine (Nat.mul_le_mul_right _ (ih (by omega))).trans ?_
    rw [mul_assoc, mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith

private lemma smooth_moment {m r : ℕ} (hr : 0 < r) (hm : 6 * (r + 2) ≤ m) :
    2 * ((r : ℝ) + 1) * (r + 2) * (√(moment r m : ℝ) + √((m : ℝ) ^ r)) ^ 2 ≤
      (m + 5 * ((r : ℝ) + 2)) ^ 2 * (m : ℝ) ^ r := by
  have hl : (m + 3) ^ (r + 2) ≤ (m + 3 * (r + 2)) ^ 2 * m ^ r := by
    apply le_of_mul_le_mul_right _ (show 0 < m by omega)
    refine (pow_le_linear hm).trans ?_
    rw [pow_add]
    calc
      _ = ((m + 6 * (r + 2)) * m) * m ^ r * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right m (Nat.mul_le_mul_right _ (by nlinarith))
  let A : ℝ := 2 * (r + 1 : ℝ) * (r + 2)
  have ha : 0 ≤ A := by unfold A; positivity
  have he : A * (moment r m : ℝ) ≤ (m + 3 * ((r : ℝ) + 2)) ^ 2 * (m : ℝ) ^ r := by
    unfold A
    exact_mod_cast (moment_le hr m).trans hl
  have hs : √A * √(moment r m : ℝ) ≤ (m + 3 * ((r : ℝ) + 2)) * √((m : ℝ) ^ r) := by
    rw [← Real.sqrt_mul ha]
    refine (Real.sqrt_le_sqrt he).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have ht : √A ≤ 2 * ((r : ℝ) + 2) := by
    apply Real.sqrt_le_iff.mpr
    unfold A
    constructor
    · positivity
    · nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hw : √A * (√(moment r m : ℝ) + √((m : ℝ) ^ r)) ≤
      (m + 5 * ((r : ℝ) + 2)) * √((m : ℝ) ^ r) := by
    rw [mul_add]
    refine (add_le_add hs (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))).trans_eq ?_
    ring
  have hh := pow_le_pow_left₀ (by positivity) hw 2
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt (by positivity)] at hh
  exact hh

end Counting

namespace Weights

/-- Translation-summed product for a bond with itself. -/
def self (W : Weights d n) (i : Fin d) : ℝ := ∑ x, W.w i x ^ 2

/-- Translation-summed product for successive collinear bonds. -/
def along (W : Weights d n) (i : Fin d) : ℝ :=
  ∑ x, W.w i x * W.w i (shift i x)

/-- Translation-summed product for two bonds entering the same site. -/
def corner (W : Weights d n) (i j : Fin d) : ℝ := ∑ x, W.w i x * W.w j x

/-- The same-bond coefficient exceeds either incident coefficient by at most `B`.
The oriented weights can be different and may have either sign. -/
structure Budget (W : Weights d n) (B : ℝ) : Prop where
  /-- Loss on a pair of consecutive bonds. -/
  line : ∀ i, W.self i - W.along i ≤ B
  /-- Loss at a common head, symmetrized over the two orientations. -/
  turn : ∀ i j, W.self i + W.self j - 2 * W.corner i j ≤ 2 * B

variable {W : Weights d n} {B : ℝ}

/-- Longitudinal difference energy of the zero-padded weights. -/
theorem gradient_sq (W : Weights d n) (i : Fin d) :
    ∑ x, W.gradient (i, x) ^ 2 = 2 * (W.self i - W.along i) := by
  have hshift : ∑ x, W.w i (shift i x) ^ 2 = W.self i :=
    Equiv.sum_comp (Equiv.ofBijective _ (shift_bijective i)) (fun x ↦ W.w i x ^ 2)
  have he (x) : W.gradient (i, x) ^ 2 =
      W.w i (shift i x) ^ 2 + W.w i x ^ 2 - 2 * (W.w i x * W.w i (shift i x)) := by
    simp only [gradient]
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hshift]
  unfold self along
  ring

private lemma diff_sq (W : Weights d n) (i j : Fin d) :
    ∑ x, (W.w i x - W.w j x) ^ 2 = W.self i + W.self j - 2 * W.corner i j := by
  have he (x) : (W.w i x - W.w j x) ^ 2 =
      W.w i x ^ 2 + W.w j x ^ 2 - 2 * (W.w i x * W.w j x) := by ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rfl

/-- Incident product losses are precisely the two squared difference energies. -/
theorem budget_iff :
    W.Budget B ↔ (∀ i, ∑ x, W.gradient (i, x) ^ 2 ≤ 2 * B) ∧
      ∀ i j, ∑ x, (W.w i x - W.w j x) ^ 2 ≤ 2 * B := by
  simp only [gradient_sq, diff_sq, mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)]
  exact ⟨fun h ↦ ⟨h.line, h.turn⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The budget is nonnegative whenever there is a bond orientation. -/
theorem Budget.nonneg (h : W.Budget B) (i : Fin d) : 0 ≤ B := by
  have he : 0 ≤ 2 * B := (sum_nonneg fun _ _ ↦ sq_nonneg _).trans ((budget_iff.mp h).1 i)
  linarith

/-- A dimension-dependent obstruction valid at every box size and for arbitrary
signed, jointly dependent weights. It applies separately to every orientation. -/
theorem Budget.mass_sq_le (h : W.Budget B) (i : Fin d) :
    (∑ x, W.w i x) ^ 2 ≤
      (√(moment d n : ℝ) + √((n : ℝ) ^ d)) ^ 2 * (d * (2 * B)) := by
  obtain ⟨hl, ha⟩ := budget_iff.mp h
  have he := (abs_sum_le_sum_abs (W.w i) univ).trans (W.mass_le i hl (ha i))
  have hb : 0 ≤ 2 * B := mul_nonneg (by norm_num) (h.nonneg i)
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hb)] at hs

variable {ℓ : ℕ}

/-- The squared sum of weights divided by the number of bonds with that
orientation. For a common sum this is `K₄` of arXiv:2612.35848, Eq. (1c). -/
def meanCoefficient (W : Weights d (ℓ + 1)) (i : Fin d) : ℝ :=
  (∑ x, W.w i x) ^ 2 / (ℓ * ((ℓ : ℝ) + 1) ^ (d - 1))

private lemma mass_normalization (hd : 2 ≤ d) (hℓ : 6 * (d + 2) ≤ ℓ + 1) :
    (ℓ + 1 + 5 * (d + 2)) ^ 2 * (ℓ + 1) ^ d ≤
      (ℓ + 6 * (d + 2)) ^ 2 * (ℓ * (ℓ + 1) ^ (d - 1)) := by
  have he : (ℓ + 1 + 5 * (d + 2)) * (ℓ + 1) ≤ (ℓ + 6 * (d + 2)) * ℓ := by
    nlinarith
  have hs := Nat.mul_le_mul
    (show ℓ + 1 + 5 * (d + 2) ≤ ℓ + 6 * (d + 2) by omega) he
  rw [show (ℓ + 1) ^ d = (ℓ + 1) * (ℓ + 1) ^ (d - 1) by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  exact (le_of_eq (by ring)).trans
    ((Nat.mul_le_mul_right ((ℓ + 1) ^ (d - 1)) hs).trans_eq (by ring))

/-- A finite form of the dimension obstruction. It is linear in the
coefficients, so it can also be summed over separate squares used in a test. -/
theorem Budget.scaled (hd : 2 ≤ d) (hℓ : 6 * (d + 2) ≤ ℓ + 1)
    {W : Weights d (ℓ + 1)} (h : W.Budget B) (i : Fin d) :
    ((d : ℝ) + 1) * (d + 2) * W.meanCoefficient i ≤
      d * ((ℓ : ℝ) + 6 * (d + 2)) ^ 2 * B := by
  have hb := h.nonneg i
  have hl : 0 < ℓ := by omega
  have hc := smooth_moment (show 0 < d by omega) hℓ
  have hn : ((ℓ : ℝ) + 1 + 5 * (d + 2)) ^ 2 * (ℓ + 1) ^ d ≤
      (ℓ + 6 * ((d : ℝ) + 2)) ^ 2 * (ℓ * ((ℓ : ℝ) + 1) ^ (d - 1)) := by
    exact_mod_cast mass_normalization hd hℓ
  push_cast at hc
  have hm := h.mass_sq_le i
  push_cast at hm
  rw [meanCoefficient, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  calc
    _ = 2 * ((d : ℝ) + 1) * (d + 2) *
        (√(moment d (ℓ + 1) : ℝ) + √(((ℓ : ℝ) + 1) ^ d)) ^ 2 * (d * B) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hc.trans hn) (show 0 ≤ (d : ℝ) * B by
      positivity)).trans_eq (by ring)

/-- The criterion compares the three types of incident pairs with `K₀`,
`K₁` and `K₃`. The resulting numerator pays the difference budget.
In fact only the smaller budget `K₀ - K₁` is needed. -/
theorem budget_of_incident {k₀ k₁ k₃ : ℝ}
    (h₀ : ∀ i, W.self i ≤ k₀) (h₁ : ∀ i, k₁ ≤ W.along i)
    (h₃ : ∀ i j, i ≠ j → k₃ ≤ W.corner i j) (h₁₃ : k₁ ≤ k₃) :
    W.Budget (k₀ - k₁) := by
  constructor
  · exact fun i ↦ sub_le_sub (h₀ i) (h₁ i)
  · intro i j
    by_cases he : i = j
    · subst j
      have hnonneg : 0 ≤ 2 * (W.self i - W.along i) := by
        rw [← gradient_sq]
        exact sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsame : W.corner i i = W.self i := by simp [corner, self, sq]
      linarith [h₀ i, h₁ i]
    · linarith [h₀ i, h₀ j, h₃ i j he]

/-- **Joint weights still cost a linear factor in dimension.** For the
coefficient comparison of Tan, Zhang and Liao, arXiv:2612.35848, Eqs. (1)–(3),
the threshold is at least `(d+1)(d+2) / (d (ℓ+6(d+2))²)`. This requires
neither a product ansatz nor any assumptions about disjoint bonds. -/
theorem threshold_lower_bound (hd : 2 ≤ d) (hℓ : 6 * (d + 2) ≤ ℓ + 1)
    (W : Weights d (ℓ + 1)) {k₀ k₁ k₃ : ℝ}
    (h₀ : ∀ i, W.self i ≤ k₀) (h₁ : ∀ i, k₁ ≤ W.along i)
    (h₃ : ∀ i j, i ≠ j → k₃ ≤ W.corner i j) (h₁₃ : k₁ ≤ k₃)
    (i : Fin d) (hm : 0 < W.meanCoefficient i) :
    ((d : ℝ) + 1) * (d + 2) / (d * ((ℓ : ℝ) + 6 * (d + 2)) ^ 2) ≤
      (k₀ + k₃ - 2 * k₁) / W.meanCoefficient i := by
  have hd' : 0 < d := by omega
  rw [div_le_div_iff₀ (by positivity) hm, mul_comm (k₀ + k₃ - 2 * k₁)]
  refine ((budget_of_incident h₀ h₁ h₃ h₁₃).scaled hd hℓ i).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

section Families

variable {ι : Type*} [Fintype ι]

private def combine (F : ι → Weights d n) (u : ι → ℝ) : Weights d n where
  w i x := ∑ a, u a * (F a).w i x
  face i x hx := by simp [fun a ↦ (F a).face i x hx]

private lemma contract_sq {X : Type*} [Fintype X] (u : ι → ℝ) (g : ι → X → ℝ) :
    ∑ x, (∑ a, u a * g a x) ^ 2 ≤ (∑ a, u a ^ 2) * ∑ a, ∑ x, g a x ^ 2 := by
  refine (sum_le_sum fun x _ ↦ sum_mul_sq_le_sq_mul_sq univ u (fun a ↦ g a x)).trans_eq ?_
  rw [← mul_sum, sum_comm (f := fun x a ↦ g a x ^ 2)]

/-- Project a vector of weights onto its vector of sums. This transfers any
linear scalar budget estimate to the sum of coefficients of several squares. -/
theorem family_transfer {L R : ℝ} (hR : 0 ≤ R)
    (F : ι → Weights d (ℓ + 1))
    (hl : ∀ i, ∑ a, ((F a).self i - (F a).along i) ≤ B)
    (hc : ∀ i j, ∑ a, ((F a).self i + (F a).self j - 2 * (F a).corner i j) ≤ 2 * B)
    (i : Fin d)
    (hs : ∀ (W : Weights d (ℓ + 1)) (b : ℝ), W.Budget b → L * W.meanCoefficient i ≤ R * b) :
    L * (∑ a, (F a).meanCoefficient i) ≤ R * B := by
  let u (a : ι) := ∑ x, (F a).w i x
  let m := ∑ a, u a ^ 2
  have hm : 0 ≤ m := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ B := by
    have h := hc i i
    simp only [← diff_sq, sub_self, sq, zero_mul, sum_const_zero] at h
    linarith
  have he : (∑ a, (F a).meanCoefficient i) =
      m / (ℓ * ((ℓ : ℝ) + 1) ^ (d - 1)) := by
    simp only [m, u, meanCoefficient, div_eq_mul_inv, sum_mul]
  rcases hm.eq_or_lt with h0 | hpos
  · rw [he, ← h0, zero_div, mul_zero]
    positivity
  have hd' : (combine F u).Budget (m * B) := by
    rw [budget_iff]
    constructor
    · intro j
      simp only [gradient, combine, ← sum_sub_distrib, ← mul_sub]
      refine (contract_sq u (fun a x ↦ (F a).gradient (j, x))).trans ?_
      simp only [gradient_sq, ← mul_sum]
      rw [mul_left_comm (2 : ℝ) m]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl j) (by norm_num)) hm
    · intro j k
      simp only [combine, ← sum_sub_distrib, ← mul_sub]
      refine (contract_sq u (fun a x ↦ (F a).w j x - (F a).w k x)).trans ?_
      simp only [diff_sq]
      rw [mul_left_comm (2 : ℝ) m]
      exact mul_le_mul_of_nonneg_left (hc j k) hm
  have hsum : ∑ x, (combine F u).w i x = m := by
    simp only [combine]
    rw [sum_comm]
    simp only [← mul_sum, m, u, sq]
  have hm' : (combine F u).meanCoefficient i = m * ∑ a, (F a).meanCoefficient i := by
    rw [he, meanCoefficient, hsum, sq, mul_div_assoc]
  have hs := hs _ _ hd'
  rw [hm', mul_left_comm _ m, mul_left_comm _ m] at hs
  exact le_of_mul_le_mul_left hs hpos

/-- **Several squares and signed coefficients.** Sum the self, longitudinal
and common-head coefficients over an arbitrary finite family before comparing
them. The same lower bound applies to this enlarged comparison. -/
theorem scaled_family (hd : 2 ≤ d) (hℓ : 6 * (d + 2) ≤ ℓ + 1)
    (F : ι → Weights d (ℓ + 1))
    (hl : ∀ i, ∑ a, ((F a).self i - (F a).along i) ≤ B)
    (hc : ∀ i j, ∑ a, ((F a).self i + (F a).self j - 2 * (F a).corner i j) ≤ 2 * B)
    (i : Fin d) :
    ((d : ℝ) + 1) * (d + 2) * (∑ a, (F a).meanCoefficient i) ≤
      d * ((ℓ : ℝ) + 6 * (d + 2)) ^ 2 * B := by
  exact family_transfer (by positivity) F hl hc i (fun _ _ h ↦ h.scaled hd hℓ i)

end Families

end Weights

end TNLean.PEPS.BoxWeights
