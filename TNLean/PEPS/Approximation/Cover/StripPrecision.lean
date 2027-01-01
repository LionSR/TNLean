/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.TorusFiltering
public import QICLean.Analysis.Real.FactorialCutoff

/-!
# Choosing the precision of the alternating filters

The circuit depth depends on the target defect, independently of the
torus. At fixed depth, interaction range and time budget, the sufficient
clearance for a prescribed propagation error grows only logarithmically
in the number of sites.
-/

@[expose] public section

open ManyBody Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {n h l d m r : ℕ} {b δ ε T : ℝ}

private theorem strip_cost (hb : 0 ≤ b) (hT : 0 ≤ T) (hε : 0 < ε)
    (hd : Real.factorialCutoff (2 * l * b * T) (2 * ((n * h : ℕ) * b) * T) ε ≤ d + 1) :
    2 * ((n * h : ℕ) * b) * (2 * l * b) ^ (d + 1) * T ^ (d + 2) /
      (d + 2).factorial ≤ ε := by
  refine le_trans ?_ (Real.mul_pow_div_factorial_le_of_cutoff
    (by positivity) (by positivity) hε hd)
  rw [mul_pow, ← mul_div_assoc, pow_succ T (d + 1)]
  have he : (d + 1).factorial ≤ (d + 2).factorial :=
    Nat.factorial_le (by omega)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Nat.cast_le.mpr he)).trans_eq (by ring)

/-- Divide the allowed error equally among propagation, loss of
norm, and the three low-energy evolutions. -/
theorem stripDefect_le (hb : 0 ≤ b) (hT : 0 ≤ T) (hε : 0 < ε)
    (hr : 72 ≤ r * ε ^ 2)
    (hδ : 162 * T * (m * δ) ≤ ε ^ 2)
    (hd : Real.factorialCutoff (2 * l * b * T) (2 * ((n * h : ℕ) * b) * T)
      (ε / 3) ≤ d + 1) :
    stripDefect n h l d m r b δ T ≤ ε := by
  have hr' : 0 < (r : ℝ) := by
    by_contra! he
    linarith [mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg ε)]
  have h₁ : Real.sqrt (2 / r) ≤ ε / 6 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, (div_le_iff₀ hr').mpr (by linarith)⟩
  have h₂ : Real.sqrt (2 * T * (m * δ)) ≤ ε / 9 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  unfold stripDefect
  linarith [strip_cost hb hT (by positivity) hd]

/-- The generators are the actual sums of terms on the given subsets. -/
def StableUpTo {V ι : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {S : ι → Finset V} (Φ : Interaction X S) (T ε : ℝ)
    (v : EuclideanSpace ℂ (Config X)) : Prop :=
  ∀ (W : Finset ι) (t : ℝ), |t| ≤ T →
    ‖toEuclideanLin (hermitianUnitaryPath (Φ.partialHamiltonian W) t) v - v‖ ≤ ε

variable [Fact (1 < n)] [Fact (1 < h)] [NeZero m]
    {ι : Type*} [Fintype ι] {S : ι → Finset (TorusVertex n h)}
    {x : ι → TorusVertex n h}
    {X : TorusVertex n h → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Φ : Interaction X S} {u v : EuclideanSpace ℂ (Config X)} {a : ℕ} {s : ℝ≥0}

/-- One common stopping time gives error at most ε simultaneously for
the two vectors, all partial Hamiltonians and every time up to T. -/
theorem torus_pair_at_precision (hx : ∀ i, x i ∈ S i)
    (hb : TermBounds (torusGraph n h) Φ a l b)
    (hn : 20 * m * ((d + 1) * a) ≤ n)
    (hT : 0 ≤ T) (hε : 0 < ε)
    (hr : 72 ≤ r * ε ^ 2) (hδ : 0 < δ)
    (hm : 162 * T * (m * δ) ≤ ε ^ 2) (hs : 1 ≤ (s : ℝ) * δ ^ 2)
    (hd : Real.factorialCutoff (2 * l * b * T) (2 * ((n * h : ℕ) * b) * T)
      (ε / 3) ≤ d + 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    let f := torusSweep Φ x m s
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      StableUpTo Φ T ε (f^[j] u) ∧ StableUpTo Φ T ε (f^[j] v) := by
  have hr' : 0 < r := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hr
    norm_num at hr
  obtain ⟨j, hj, hj', hu', hv'⟩ := exists_stable_torus_pair hx hb hn hδ hs hu hv hr'
  have he := stripDefect_le hb.pos hT hε hr hm hd
  exact ⟨j, hj, hj', fun W t ht ↦ (hu' W T t ht).trans he, fun W t ht ↦ (hv' W T t ht).trans he⟩

end TNLean.PEPS.TorusCover
