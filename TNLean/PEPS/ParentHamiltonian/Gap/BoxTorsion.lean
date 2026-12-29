/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoxWeights
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torsion of the box and the gap threshold

The distance estimate of `BoxWeights` gives an explicit linear obstruction
in the dimension. Solving one discrete Dirichlet problem instead gives a
sharper bound. The directional Laplacians of its solution partition the
constant function into nonnegative parts. This lets each orientation be
tested against its own discrete derivative, at small cost for changing
orientation. Compare the discussion of product trials for continuum
torsion in Tan, Zhang and Liao, arXiv:2612.35848, §V.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.BoxWeights

variable {d n : ℕ} [NeZero n]

/-- A unit step of the zero extension to the outside of the box. `true`
means forward and `false` means backward. -/
def step (i : Fin d) (b : Bool) : (Box d n → ℝ) →ₗ[ℝ] (Box d n → ℝ) where
  toFun f x := if (if b then x i + 1 else x i) = 0 then 0
    else f (Function.update x i (if b then x i + 1 else x i - 1))
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- One direction of the Dirichlet Laplacian, with diagonal two. -/
def part (i : Fin d) : (Box d n → ℝ) →ₗ[ℝ] (Box d n → ℝ) :=
  (LinearMap.id - step i true) + (LinearMap.id - step i false)

private lemma part_apply (i : Fin d) (f : Box d n → ℝ) (x : Box d n) :
    part i f x = (f x - step i true f x) + (f x - step i false f x) := rfl

/-- Positive Dirichlet Laplacian, with a zero neighbour for each missing bond. -/
def laplace : (Box d n → ℝ) →ₗ[ℝ] (Box d n → ℝ) := ∑ i, part i

private lemma laplace_apply (f : Box d n → ℝ) (x : Box d n) :
    laplace f x = ∑ i, part i f x := by
  simp [laplace, LinearMap.sum_apply]

private lemma step_comm {i j : Fin d} (h : i ≠ j) (a b : Bool) (f : Box d n → ℝ) :
    step i a (step j b f) = step j b (step i a f) := by
  funext x
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk, Function.update_of_ne h,
    Function.update_of_ne h.symm, Function.update_comm h]
  split_ifs <;> rfl

private lemma part_step_comm {i j : Fin d} (h : i ≠ j) (b : Bool) (f : Box d n → ℝ) :
    part i (step j b f) = step j b (part i f) := by
  simp only [part, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add,
    map_sub, step_comm h]

private lemma laplace_part (i : Fin d) (f : Box d n → ℝ) :
    laplace (part i f) = part i (laplace f) := by
  simp only [laplace, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : j = i
  · subst j
    rfl
  · change part j ((f - step i true f) + (f - step i false f)) =
      (part j f - step i true (part j f)) + (part j f - step i false (part j f))
    rw [map_add, map_sub, map_sub, part_step_comm h, part_step_comm h]

variable [NeZero d]

/-- The discrete maximum principle with zero exterior values. -/
theorem nonneg_of_laplace {f : Box d n → ℝ} (h : ∀ x, 0 ≤ laplace f x) (x : Box d n) :
    0 ≤ f x := by
  by_contra! hx
  obtain ⟨z, _, hz⟩ := exists_min_image univ f ⟨x, mem_univ _⟩
  have hz' := (hz x (mem_univ _)).trans_lt hx
  obtain ⟨y, hy, hmin⟩ := exists_min_image (univ.filter fun y ↦ f y = f z)
    (fun y ↦ (y 0).val) ⟨z, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have he := (mem_filter.mp hy).2
  have hlo (i : Fin d) (b : Bool) : f y ≤ step i b f y := by
    rw [he]
    simp only [step, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> first | exact hz'.le | exact hz _ (mem_univ _)
  have hp (i : Fin d) (_ : i ∈ univ) : part i f y ≤ 0 := by
    rw [part_apply]
    exact add_nonpos (sub_nonpos.mpr (hlo i true)) (sub_nonpos.mpr (hlo i false))
  have hzero := (sum_eq_zero_iff_of_nonpos hp).mp
    (le_antisymm (sum_nonpos hp) (by rw [← laplace_apply]; exact h y)) 0 (mem_univ _)
  rw [part_apply] at hzero
  have hb : step 0 false f y = f z := by linarith [hlo 0 true, hlo 0 false]
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ite_false] at hb
  split at hb
  · exact hz'.ne hb.symm
  · rename_i hne
    have hsmall := hmin _ (mem_filter.mpr ⟨mem_univ _, hb⟩)
    rw [Function.update_self, Fin.val_sub_one_of_ne_zero hne] at hsmall
    have hv : 0 < (y 0).val := Fin.pos_iff_ne_zero.mpr hne
    omega

/-- The discrete torsion function exists and is unique. -/
theorem exists_unique_torsion (d n : ℕ) [NeZero d] [NeZero n] :
    ∃! u : Box d n → ℝ, laplace u = 1 := by
  have hker (f : Box d n → ℝ) (hf : laplace f = 0) : f = 0 := by
    funext x
    have hi := nonneg_of_laplace (f := f) (by simp [hf]) x
    have hj := nonneg_of_laplace (f := -f) (by simp [hf]) x
    exact le_antisymm (neg_nonneg.mp hj) hi
  have hi : Function.Injective (laplace (d := d) (n := n)) :=
    fun x y h ↦ sub_eq_zero.mp (hker (x - y) (by rw [map_sub, h, sub_self]))
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hi (1 : Box d n → ℝ)
  exact ⟨u, hu, fun v hv ↦ hi (hv.trans hu.symm)⟩

/-- The solution of the Poisson equation with unit source. -/
def torsion (d n : ℕ) [NeZero d] [NeZero n] : Box d n → ℝ :=
  (exists_unique_torsion d n).exists.choose

/-- The torsional rigidity with unit lattice spacing. -/
def rigidity (d n : ℕ) [NeZero d] [NeZero n] : ℝ := ∑ x, torsion d n x

@[simp] theorem laplace_torsion : laplace (torsion d n) = 1 :=
  (exists_unique_torsion d n).exists.choose_spec

private lemma sum_part (x : Box d n) : ∑ i, part i (torsion d n) x = 1 := by
  rw [← laplace_apply, laplace_torsion]
  rfl

/-- The contributions to the unit source from each coordinate are nonnegative. -/
theorem part_nonneg (i : Fin d) (x : Box d n) : 0 ≤ part i (torsion d n) x := by
  apply nonneg_of_laplace
  intro y
  rw [laplace_part, laplace_torsion, part_apply]
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ite_false,
    ite_true, Pi.one_apply]
  split_ifs <;> norm_num

private lemma sum_sq_part_le :
    ∑ i, ∑ x : Box d n, part i (torsion d n) x ^ 2 ≤ (n : ℝ) ^ d := by
  have he (x : Box d n) : ∑ i, part i (torsion d n) x ^ 2 ≤ 1 := by
    refine le_trans ?_ (sum_part x).le
    refine sum_le_sum fun i _ ↦ ?_
    have ht := (single_le_sum (f := fun j ↦ part j (torsion d n) x)
      (fun j _ ↦ part_nonneg j x) (mem_univ i)).trans_eq (sum_part x)
    exact sq_le (part_nonneg i x) ht
  rw [sum_comm]
  simpa [Box, Fintype.card_fun] using sum_le_sum (s := univ) fun x _ ↦ he x

/-- Forward difference of the zero extension, including the upper boundary. -/
def difference (i : Fin d) (f : Box d n → ℝ) (x : Box d n) : ℝ :=
  f x - step i true f x

omit [NeZero d] in
private lemma step_shift (i : Fin d) (f : Box d n → ℝ) (x : Box d n) :
    step i false f (shift i x) = if x i + 1 = 0 then 0 else f x := by
  simp [step, shift, Function.update_idem]

omit [NeZero d] in
private lemma step_true (i : Fin d) (f : Box d n → ℝ) (x : Box d n) :
    step i true f x = if x i + 1 = 0 then 0 else f (shift i x) := by
  simp [step, shift]

omit [NeZero d] in
/-- Discrete Green identity, with the lower boundary contribution displayed. -/
theorem sum_part_mul (i : Fin d) (f g : Box d n → ℝ) :
    ∑ x, part i f x * g x =
      (∑ x, difference i f x * difference i g x) +
        ∑ x, if x i = 0 then f x * g x else 0 := by
  let r (x : Box d n) := (f x - step i false f x) * g x -
    if x i = 0 then f x * g x else 0
  have h (x) : r (shift i x) = - (difference i f x * step i true g x) := by
    unfold r difference
    rw [step_shift, step_true, step_true]
    have he : shift i x i = x i + 1 := Function.update_self _ _ _
    rw [he]
    split <;> ring
  have hs : ∑ x, r x = - ∑ x, difference i f x * step i true g x := by
    rw [← Equiv.sum_comp (Equiv.ofBijective _ (shift_bijective i)) r]
    exact (sum_congr rfl (fun x _ ↦ h x)).trans (sum_neg_distrib _)
  simp only [r, difference, sum_sub_distrib] at hs
  simp only [part_apply, difference, add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
  linarith

private lemma diff_energy :
    ∑ i, ∑ x, difference i (torsion d n) x ^ 2 ≤ rigidity d n := by
  calc
    _ ≤ ∑ i, ∑ x, part i (torsion d n) x * torsion d n x := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [sum_part_mul]
      simp only [sq]
      apply le_add_of_nonneg_right
      exact sum_nonneg fun x _ ↦ by split <;> first | exact le_rfl | exact mul_self_nonneg _
    _ = _ := by
      rw [sum_comm]
      simp [← sum_mul, sum_part, rigidity]

omit [NeZero d] in
private lemma pair_weights (i : Fin d) (f : Box d n → ℝ) (W : Weights d n) :
    ∑ x, part i f x * W.w i x = ∑ x, difference i f x * (-W.gradient (i, x)) := by
  rw [sum_part_mul, sum_eq_zero (f := fun x ↦ if x i = 0 then f x * W.w i x else 0)]
  · rw [add_zero]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold difference
    simp only [Weights.gradient, step_true, neg_sub]
    by_cases h : x i + 1 = 0
    · have hd : W.w i (shift i x) = 0 := W.face i _ (by simpa [shift])
      simp only [ite_eq_left h, hd]
    · simp only [ite_eq_right h]
  · intro x _
    split
    · rename_i hx
      rw [W.face i x hx, mul_zero]
    · rfl


private lemma cauchy {I X : Type*} [Fintype I] [Fintype X] (a b : I → X → ℝ)
    {s t : ℝ} (ha : ∑ i, ∑ x, a i x ^ 2 ≤ s) (hb : ∑ i, ∑ x, b i x ^ 2 ≤ t) :
    |∑ i, ∑ x, a i x * b i x| ≤ √s * √t := by
  have he := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (I × X))
    (fun k ↦ |a k.1 k.2|) (fun k ↦ |b k.1 k.2|)
  simp only [Fintype.sum_prod_type, sq_abs, ← abs_mul] at he
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _).trans (he.trans ?_)
  exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **Torsion lower bound for the difference budget.** In the box test one
may replace the sum of squared distances to a nearest face by the torsional
rigidity. This has the continuum torsion variational constant at leading order. -/
theorem Weights.Budget.torsion_bound {W : Weights d n} {B : ℝ}
    (h : W.Budget B) (i : Fin d) :
    (∑ x, W.w i x) ^ 2 ≤
      (√(rigidity d n) + √((n : ℝ) ^ d)) ^ 2 * (d * (2 * B)) := by
  let f := torsion d n
  obtain ⟨h₁, h₂⟩ := budget_iff.mp h
  have hgrad : ∑ j, ∑ x, (-W.gradient (j, x)) ^ 2 ≤ d * (2 * B) := by
    simpa using sum_le_sum (s := univ) (fun j _ ↦ h₁ j)
  have hdiff : ∑ j, ∑ x, (W.w i x - W.w j x) ^ 2 ≤ d * (2 * B) := by
    simpa using sum_le_sum (s := univ) (fun j _ ↦ h₂ i j)
  have ha := cauchy (fun j ↦ difference j f)
    (fun j x ↦ -W.gradient (j, x)) diff_energy hgrad
  have hb := cauchy (fun j ↦ part j f) (fun j x ↦ W.w i x - W.w j x)
    sum_sq_part_le hdiff
  have he : ∑ x, W.w i x =
      (∑ j, ∑ x, difference j f x * (-W.gradient (j, x))) +
      ∑ j, ∑ x, part j f x * (W.w i x - W.w j x) := by
    simp_rw [← pair_weights, mul_sub, sum_sub_distrib]
    rw [add_sub_cancel, sum_comm]
    simp [← sum_mul, f, sum_part]
  have hs := (abs_add_le _ _).trans (add_le_add ha hb)
  rw [← he, ← add_mul] at hs
  have hp : 0 ≤ d * (2 * B) := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (h.nonneg i))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hp] at hh


/-- Lower bound for the threshold multiplied by the square of the side length
in bonds. It depends on one scalar Dirichlet problem on the box. -/
def torsionBound (d ℓ : ℕ) [NeZero d] : ℝ :=
  (ℓ : ℝ) ^ 3 * ((ℓ : ℝ) + 1) ^ (d - 1) /
    (2 * d * (√(rigidity d (ℓ + 1)) + √(((ℓ : ℝ) + 1) ^ d)) ^ 2)

theorem rigidity_nonneg : 0 ≤ rigidity d n := by
  apply sum_nonneg
  intro x _
  exact nonneg_of_laplace (by simp) x

/-- The torsion test for arbitrary sums of real squares, allowing signed
and orientation-dependent weights. -/
theorem Weights.torsion_bound_family {ι : Type*} [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (F : ι → Weights d (ℓ + 1)) {B : ℝ}
    (hl : ∀ i, ∑ a, ((F a).self i - (F a).along i) ≤ B)
    (hc : ∀ i j, ∑ a, ((F a).self i + (F a).self j - 2 * (F a).corner i j) ≤ 2 * B)
    (i : Fin d) (hm : 0 < ∑ a, (F a).meanCoefficient i) :
    torsionBound d ℓ ≤ (ℓ : ℝ) ^ 2 * B / (∑ a, (F a).meanCoefficient i) := by
  have hd : 0 < d := NeZero.pos _
  rw [torsionBound, div_le_div_iff₀ (by positivity) hm, mul_comm ((ℓ : ℝ) ^ 2 * B),
    ← mul_assoc]
  refine family_transfer (by positivity) F hl hc i ?_
  intro W b h
  have hs := h.torsion_bound i
  push_cast at hs
  have he : 0 < ((ℓ : ℝ) + 1) ^ (d - 1) := by positivity
  have hz : (ℓ : ℝ) ^ 3 * ((ℓ : ℝ) + 1) ^ (d - 1) * W.meanCoefficient i =
      (ℓ : ℝ) ^ 2 * (∑ x, W.w i x) ^ 2 := by
    rw [meanCoefficient, ← mul_div_assoc, div_eq_iff (by positivity)]
    ring
  rw [hz]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg (ℓ : ℝ))).trans_eq (by ring)

end TNLean.PEPS.BoxWeights
