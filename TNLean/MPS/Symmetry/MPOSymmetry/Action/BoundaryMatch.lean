/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargedThreshold

/-!
# One broken match has a uniform cost

The same symmetric bond projection can be tested in two representations
of a local extension. A vector satisfying every match has identical site
projections at neighboring sites. A good tail in each representation then
fixes the vector at every site. If the two local readings can be implemented
by a common symmetric operator on such a site, irreducibility forces the
two representations to agree.

When the readings differ, every local preparation costs at least one
bond penalty in units of its squared norm. The proof uses a finite set of
bonds depending on the preparation. No finite chain gap is assumed.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace

namespace MPOTensor.BoundaryMatch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem pythagoras (q : H →L[ℂ] H) (fix : ∀ x, q (q x) = q x)
    (symm : ∀ x y, ⟪q x, y⟫_ℂ = ⟪x, q y⟫_ℂ) (v : H) :
    ‖v‖ ^ 2 = ‖v - q v‖ ^ 2 + ‖q v‖ ^ 2 := by
  have ortho : ⟪v - q v, q v⟫_ℂ = 0 := by
    rw [inner_sub_left, symm v (q v), fix, sub_self]
  simpa only [sub_add_cancel, sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ortho

/-- A vector fixed outside a finite set pays at least one unit in
squared projection deficits if no simultaneous fixed vector exists. -/
theorem one_le_sum {ι : Type*} (q : ι → H →L[ℂ] H)
    (fix : ∀ i x, q i (q i x) = q i x)
    (symm : ∀ i x y, ⟪q i x, y⟫_ℂ = ⟪x, q i y⟫_ℂ)
    (comm : ∀ i j x, q i (q j x) = q j (q i x))
    (none : ∀ v, (∀ i, q i v = v) → v = 0)
    (s : Finset ι) (v : H) (finite : ∀ i ∉ s, q i v = v) :
    ‖v‖ ^ 2 ≤ ∑ i ∈ s, ‖v - q i v‖ ^ 2 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have zero := none v fun i ↦ finite i (by simp)
    simp [zero]
  | @insert i s hi ih =>
    have rest : ∀ j ∉ s, q j (q i v) = q i v := by
      intro j hj
      by_cases h : j = i
      · exact h.symm ▸ fix i v
      · rw [comm, finite j (by simp [h, hj])]
    have contract : ∀ j, ‖q i v - q j (q i v)‖ ^ 2 ≤ ‖v - q j v‖ ^ 2 := by
      intro j
      rw [comm j i, ← map_sub]
      exact le_of_le_of_eq (le_add_of_nonneg_left (sq_nonneg _))
        (pythagoras _ (fix i) (symm i) _).symm
    rw [Finset.sum_insert hi, pythagoras _ (fix i) (symm i) v]
    exact add_le_add le_rfl ((ih _ rest).trans (Finset.sum_le_sum fun j _ ↦ contract j))

variable {q : ℤ → H →L[ℂ] H}

/-- At a perfect match the two neighboring site readings coincide.
A single tail along which they converge to the identity suffices. -/
theorem propagate {p : ℤ → H →L[ℂ] H} (s : ℕ → ℤ)
    (tail : ∀ v, Tendsto (fun n ↦ p (s n) v) atTop (𝓝 v))
    (step : ∀ i v, p i (q i v) = p (i + 1) (q i v))
    (v : H) (good : ∀ i, q i v = v) : ∀ i, p i v = v := by
  have same (i) : p i v = p (i + 1) v := by simpa only [good] using step i v
  have eq (i : ℤ) : p i v = p 0 v :=
    Int.induction_on i rfl (fun n ih ↦ (same n).symm.trans ih)
      (fun n ih ↦ (same (-(n : ℤ) - 1)).trans (by simpa using ih))
  have cont : Tendsto (fun n ↦ p (s n) v) atTop (𝓝 (p 0 v)) := by
    rw [show (fun n ↦ p (s n) v) = fun _ ↦ p 0 v from funext fun n ↦ eq (s n)]
    exact tendsto_const_nhds
  exact fun i ↦ (eq i).trans (tendsto_nhds_unique cont (tail v))

/-- If two readings, including a preceding common preparation, can
be recovered at an allowed site by the same operator, a nonzero
perfectly matched vector forces equality. The two good tails need not
be the same. -/
theorem agree {τ : Type*} (A : τ → H →L[ℂ] H)
    (cyclic : ∀ v, v ≠ 0 → DenseRange fun a ↦ A a v)
    {L R : H →L[ℂ] H} {p r : ℤ → H →L[ℂ] H} {s t : ℕ → ℤ}
    (left : ∀ v, Tendsto (fun n ↦ p (s n) v) atTop (𝓝 v))
    (right : ∀ v, Tendsto (fun n ↦ r (t n) v) atTop (𝓝 v))
    (stepL : ∀ i v, p i (q i v) = p (i + 1) (q i v))
    (stepR : ∀ i v, r i (q i v) = r (i + 1) (q i v))
    (read : ∀ a, ∃ (j : ℤ) (C : H →L[ℂ] H), ∀ x,
      L (A a (p j x)) = C (p j x) ∧ R (A a (r j x)) = C (r j x))
    {v : H} (nz : v ≠ 0) (good : ∀ i, q i v = v) : L = R := by
  have hp := propagate s left stepL v good
  have hr := propagate t right stepR v good
  apply ContinuousLinearMap.ext
  intro w
  refine (cyclic v nz).induction_on w (isClosed_eq L.continuous R.continuous) fun a ↦ ?_
  obtain ⟨j, C, h⟩ := read a
  simpa only [hp, hr] using show L (A a (p j v)) = R (A a (r j v)) by
    rw [(h v).1, (h v).2, hp, hr]

/-- If some extended observable distinguishes the two readings, the
charged spectrum starts at least at the bond penalty. A finite set of
bonds may be chosen separately for each trial vector. -/
theorem threshold {τ : Type*} (A : τ → H →L[ℂ] H)
    (cyclic : ∀ v, v ≠ 0 → DenseRange fun a ↦ A a v)
    {L R : H →L[ℂ] H} {p r : ℤ → H →L[ℂ] H} {s t : ℕ → ℤ}
    (left : ∀ v, Tendsto (fun n ↦ p (s n) v) atTop (𝓝 v))
    (right : ∀ v, Tendsto (fun n ↦ r (t n) v) atTop (𝓝 v))
    (stepL : ∀ i v, p i (q i v) = p (i + 1) (q i v))
    (stepR : ∀ i v, r i (q i v) = r (i + 1) (q i v))
    (read : ∀ a, ∃ (j : ℤ) (C : H →L[ℂ] H), ∀ x,
      L (A a (p j x)) = C (p j x) ∧ R (A a (r j x)) = C (r j x))
    (distinguish : L ≠ R)
    (fix : ∀ i x, q i (q i x) = q i x)
    (symm : ∀ i x y, ⟪q i x, y⟫_ℂ = ⟪x, q i y⟫_ℂ)
    (comm : ∀ i j x, q i (q j x) = q j (q i x))
    {P : H → H → Prop} {J : ℝ} (nn : 0 ≤ J)
    (trial : ∀ v w, P v w → ∃ F : Finset ℤ, (∀ i ∉ F, q i v = v) ∧
      J * ∑ i ∈ F, ‖v - q i v‖ ^ 2 ≤ (⟪w, v⟫_ℂ).re) :
    HasEnergyThreshold P 0 J := by
  have none (v : H) (good : ∀ i, q i v = v) : v = 0 := by
    by_contra nz
    exact distinguish (agree A cyclic left right stepL stepR read nz good)
  intro v w h
  obtain ⟨F, support, le⟩ := trial v w h
  have bound := one_le_sum q fix symm comm none F v support
  simpa using (mul_le_mul_of_nonneg_left bound nn).trans le

end MPOTensor.BoundaryMatch
