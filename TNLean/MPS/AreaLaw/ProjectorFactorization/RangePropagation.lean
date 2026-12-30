/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.BoundaryRecursion
public import TNLean.MPS.AreaLaw.ProjectorFactorization.IntervalCount
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lieb–Robinson estimates at any spatial scale

Project results for Hastings, arXiv:0705.2024v4, eq. `lrb` and the localization
in lines 816–828. The only energy parameter in propagation is the sum of the
norms straddling a bond. The decay exponent can be tuned to the interaction
range. The price for a general initial support is linear in its number of connected components.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- The positive-order terms of the exponential series are individually
bounded by `exp(x-1)`. Equality is attained at `x = 1`, order one. -/
theorem pow_div_factorial_le_exp_sub_one {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ (n + 1) / (n + 1).factorial ≤ Real.exp (x - 1) := by
  induction n generalizing x with
  | zero => simpa using Real.add_one_le_exp (x - 1)
  | succ n ih =>
    let f (s : ℝ) := s ^ (n + 2) / (n + 2).factorial
    let g (s : ℝ) := s ^ (n + 1) / (n + 1).factorial
    have hd (s : ℝ) : HasDerivAt f (g s) s := by
      convert (hasDerivAt_pow (n + 2) s).div_const (↑(n + 2).factorial : ℝ) using 1
      unfold g
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul, show n + 2 - 1 = n + 1 by omega]
      push_cast
      field_simp
      ring
    have he (s : ℝ) : HasDerivAt (fun y ↦ Real.exp (y - 1)) (Real.exp (s - 1)) s := by
      simpa using ((hasDerivAt_id' s).sub_const 1).exp
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (a := 0) (b := x) (f' := g) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).hasDerivWithinAt) (B := fun y ↦ Real.exp (y - 1))
      (by simpa [f] using (Real.exp_pos (0 - 1)).le) he (fun s hs ↦ by
        have hs' := hs.1
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g s by unfold g; positivity)]
        exact ih hs') (Set.right_mem_Icc.mpr hx)
    exact (le_abs_self (f x)).trans (by rwa [Real.norm_eq_abs] at h)

/-- Exponential form with numerical prefactor three. The exponent per step
`u` is arbitrary, and the desired distance penalty is at most `(n+1)u`. -/
theorem propagationWeight_le_exp {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (n : ℕ)
    {u d : ℝ} (hd : d ≤ (n + 1 : ℝ) * u) :
    8 * propagationWeight b t (n + 1) ≤ 3 * Real.exp (2 * b * Real.exp u * |t| - d) := by
  let x := 2 * b * Real.exp u * |t|
  have hx : 0 ≤ x := by unfold x; positivity
  have he : propagationWeight b t (n + 1) * Real.exp ((n + 1 : ℝ) * u) =
      x ^ (n + 1) / (n + 1).factorial := by
    rw [← Nat.cast_succ, Real.exp_natCast_mul]
    unfold propagationWeight x
    rw [div_mul_eq_mul_div, ← mul_pow, mul_right_comm (2 * b)]
  have hw := pow_div_factorial_le_exp_sub_one hx n
  rw [← he] at hw
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ 8 * (propagationWeight b t (n + 1) * Real.exp ((n + 1 : ℝ) * u)) := by
      rw [mul_assoc]
      have := propagationWeight_nonneg hb t (n + 1)
      gcongr
    _ ≤ 8 * Real.exp (x - 1) := by gcongr
    _ ≤ 3 * Real.exp x := by
      rw [Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _),
        mul_right_comm 3]
      gcongr
      linarith [Real.exp_one_gt_d9]

/-- Unit of length for propagation. At zero interaction range take one site. -/
def rangeStep (R : ℕ) := max 1 R

theorem one_le_rangeStep (R : ℕ) : 1 ≤ rangeStep R := le_max_left _ _

theorem le_rangeStep (R : ℕ) : R ≤ rangeStep R := le_max_right _ _

namespace ChainInteraction

variable {L q R : ℕ} {b : ℝ} {h : ChainInteraction L q R}

local notation "Op" => Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ
local notation "acts" => supportedOperators (fun _ : Fin L ↦ Fin q)
local notation "thicken" => graphNeighborhood (SimpleGraph.pathGraph L)

variable (hh : ∀ X, (h.term X).IsHermitian) (hb : h.HasCutBound b)

include hh hb

/-- Factorial truncation on the neighbourhood of a general support. Each
component costs two boundaries, and a split term has two possible directions. -/
theorem HasCutBound.norm_sub_neighborhood {S : Finset (Fin L)} {A : Op}
    (hA : A ∈ acts S) (p n : ℕ) (hn : n * R ≤ p) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
      heisenbergEvolution (h.inside (thicken S p)) t A‖ ≤
      4 * intervalCount S * ‖A‖ * propagationWeight b t (n + 1) := by
  obtain ⟨I, hi, hu⟩ := intervalCount_spec (thicken S p)
  have hn' := hi.trans (intervalCount_neighborhood_le S p)
  have hs : ∑ X ∈ crossingTerms (fun X : ChainSupport L R ↦ X.val) (thicken S p), ‖h.term X‖ ≤
      2 * intervalCount S * b := by
    have := hb.nonneg
    refine (hb.union_le I Prod.fst Prod.snd hu).trans ?_
    gcongr
  have ha : A ∈ acts (thicken S p) := supportedOperators_mono subset_graphNeighborhood hA
  refine (h.norm_sub_inside_succ hh ha hb.nonneg (by positivity : 0 ≤ 2 * ‖A‖) hs n
    (fun X hX s ↦ ?_) t).trans_eq (by ring)
  obtain ⟨y, hy, hy'⟩ := (mem_crossingTerms.mp hX).2
  refine HasCutBound.norm_commutator_term hh hb n hA X hy (fun x hx ↦ ?_) s
  refine lt_of_le_of_lt hn (lt_of_not_ge fun he ↦ hy' ?_)
  exact mem_graphNeighborhood.mpr ⟨x, hx, by
    simpa only [SimpleGraph.pathGraph_edist, ENat.natCast_le_natCast] using he⟩

/-- Factorial propagation for arbitrary, possibly interleaved supports. -/
theorem HasCutBound.norm_commutator_steps {S Y : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y) (n : ℕ)
    (hd : ∀ x ∈ S, ∀ y ∈ Y, n * R < Nat.dist x.val y.val) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      8 * intervalCount S * ‖A‖ * ‖B‖ * propagationWeight b t (n + 1) := by
  have ha : A ∈ acts (thicken S (n * R)) := supportedOperators_mono subset_graphNeighborhood hA
  have hs : Disjoint (thicken S (n * R)) Y := by
    refine disjoint_left.mpr fun y hy hy' ↦ ?_
    obtain ⟨x, hx, he⟩ := mem_graphNeighborhood.mp hy
    simp only [SimpleGraph.pathGraph_edist, ENat.natCast_le_natCast] at he
    exact (hd x hx y hy').not_ge he
  refine (h.norm_commutator_le_sub_inside ha hB hs t).trans ?_
  exact (mul_le_mul_of_nonneg_left (HasCutBound.norm_sub_neighborhood hh hb hA _ n le_rfl t)
    (by positivity : 0 ≤ 2 * ‖B‖)).trans_eq (by ring)


omit hh hb in
private theorem scale_step {p : ℕ} {μ d : ℝ} (hμ : 0 ≤ μ) (hd : d ≤ (p : ℝ) + 1) :
    μ * d ≤ (↑(p / rangeStep R) + 1 : ℝ) * (μ * rangeStep R) := by
  have hr : 0 < rangeStep R := one_le_rangeStep R
  have hn : (p : ℝ) + 1 ≤ (↑(p / rangeStep R) + 1 : ℝ) * rangeStep R := by
    have : p + 1 ≤ (p / rangeStep R + 1) * rangeStep R := by
      rw [Nat.succ_mul]
      exact Nat.lt_div_mul_add hr
    exact_mod_cast this
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hd.trans hn) hμ

omit hh hb in
private theorem steps_fit (R p : ℕ) : p / rangeStep R * R ≤ p :=
  (Nat.mul_le_mul_left _ (le_rangeStep R)).trans (Nat.div_mul_le_self _ _)

/-- The tunable finite-support Lieb–Robinson bound. For any inverse length `μ`,
the time rate is `2 b exp(μ max(1,R))`. Physical time and all fields may be
arbitrarily large. -/
theorem HasCutBound.norm_commutator_exp {S Y : Finset (Fin L)} {A B : Op}
    (hA : A ∈ acts S) (hB : B ∈ acts Y) {μ : ℝ} (hμ : 0 ≤ μ)
    (d : ℕ) (hd : ∀ x ∈ S, ∀ y ∈ Y, d ≤ Nat.dist x.val y.val) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A * B - B * heisenbergEvolution h.hamiltonian t A‖ ≤
      3 * intervalCount S * ‖A‖ * ‖B‖ *
        Real.exp (2 * b * Real.exp (μ * rangeStep R) * |t| - μ * d) := by
  by_cases he : d = 0 ∧ S.Nonempty
  · have hs : 1 ≤ (intervalCount S : ℝ) := by exact_mod_cast intervalCount_pos he.2
    refine (norm_commutator_le _ _).trans ?_
    have := hb.nonneg
    rw [norm_heisenbergEvolution (LocalInteraction.isHermitian_hamiltonian hh), he.1,
      Nat.cast_zero, mul_zero, sub_zero, mul_right_comm 2]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity)))
    have h₁ : 2 ≤ 3 * (intervalCount S : ℝ) := by linarith
    gcongr
  let p := d - 1
  have hs : ∀ x ∈ S, ∀ y ∈ Y, p / rangeStep R * R < Nat.dist x.val y.val := by
    intro x hx y hy
    have := hd x hx y hy
    have h₀ : d ≠ 0 := fun h ↦ he ⟨h, x, hx⟩
    exact lt_of_le_of_lt (steps_fit R p) (by unfold p; omega)
  have hdp : (d : ℝ) ≤ p + 1 := by exact_mod_cast (show d ≤ p + 1 by unfold p; omega)
  have hw := propagationWeight_le_exp hb.nonneg t _ (scale_step (R := R) hμ hdp)
  refine (HasCutBound.norm_commutator_steps hh hb hA hB _ hs t).trans ?_
  convert mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (intervalCount S : ℝ) * ‖A‖ * ‖B‖)
    using 1 <;> ring

/-- Localization by conditional expectation with the same linear support
prefactor and rate as the commutator estimate. No sum over outside sites. -/
theorem HasCutBound.norm_sub_regionExpectation_exp {S : Finset (Fin L)} {A : Op}
    (hA : A ∈ acts S) {μ : ℝ} (hμ : 0 ≤ μ) (ℓ t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
        regionExpectation (thicken S ⌊ℓ⌋₊) (heisenbergEvolution h.hamiltonian t A)‖ ≤
      3 * intervalCount S * ‖A‖ *
        Real.exp (2 * b * Real.exp (μ * rangeStep R) * |t| - μ * ℓ) := by
  let p := ⌊ℓ⌋₊
  have ha : A ∈ acts (thicken S p) := supportedOperators_mono subset_graphNeighborhood hA
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _ (h.inside_supported ha t)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (HasCutBound.norm_sub_neighborhood hh hb hA p _ (steps_fit R p) t) zero_le_two).trans ?_
  have hw := propagationWeight_le_exp hb.nonneg t _
    (scale_step (R := R) hμ (Nat.lt_floor_add_one ℓ).le)
  convert mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (intervalCount S : ℝ) * ‖A‖)
    using 1 <;> (try unfold p) <;> ring

end ChainInteraction
end ManyBody
