/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryPencilDegree

/-!
# The boundary curve ignores the configuration of distinct lines

Under Plancherel weights, a given line is inactive with probability `1/p`.
All lines are inactive with probability `1/p²` when they span the plane.
The only other possibility is that exactly one line is inactive. This
determines the expectation of any function of the degree.

## References

* Brooksbank, Maglione and Wilson, arXiv:1508.03033 (pairs of alternating forms).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.RegularBoundary.Pencil

variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]
    {w : ι → K × K}

open scoped Classical in
private theorem mass_plane :
    ∑ l : IrrepLabel (Extension w), (if kills l (plane w) then (l.dim : ℝ) ^ 2 else 0) =
      (Fintype.card (Extension w) : ℝ) / (Fintype.card K * (Fintype.card K : ℝ)) := by
  rw [eq_div_iff (by positivity), mul_comm, ← Nat.cast_mul, ← Fintype.card_prod]
  exact_mod_cast central_mass (plane w) (plane_add w) (plane_zero w) (central w)

private theorem mass_lines (hw : Distinct w) :
    ∑ l : IrrepLabel (Extension w), (l.dim : ℝ) ^ 2 * (inactive l).card =
      Fintype.card ι * ((Fintype.card (Extension w) : ℝ) / Fintype.card K) := by
  classical
  have he (i : ι) :
      ∑ l : IrrepLabel (Extension w), (if kills l (line w i) then (l.dim : ℝ) ^ 2 else 0) =
        (Fintype.card (Extension w) : ℝ) / Fintype.card K := by
    rw [eq_div_iff (by positivity), mul_comm]
    have hi (a : K) : line w i a = 1 ↔ a = 0 := by
      rw [line, plane_zero, smul_eq_zero, or_iff_left (hw.1 i)]
    exact_mod_cast central_mass (line w i) (fun x y => by rw [line, add_smul, plane_add]; rfl)
      hi (fun a => central w _)
  simp only [inactive, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp_rw [he]
  simp

/-- An explicit finite formula for every Plancherel expectation, before division
by the group order. It only uses the cardinalities, not the chosen directions. -/
theorem sum_degrees (hw : Distinct w) (f : ℕ → ℝ) :
    let p := Fintype.card K
    let k := Fintype.card ι
    let q := (p : ℝ) * p * ((p : ℝ) ^ k) ^ 2
    let a := f (p ^ k)
    let b := f (p ^ (k - 1)) - a
    ∑ l : IrrepLabel (Extension w), (l.dim : ℝ) ^ 2 * f l.dim =
      q * a + (k * (q / p)) * b + (q / (p * (p : ℝ))) * (f 1 - a - k * b) := by
  classical
  intro p k q a b
  have hq : (Fintype.card (Extension w) : ℝ) = q := by
    rw [Heisenberg.card, Fintype.card_prod, Fintype.card_fun]
    simp [q, p, k]
  have he (l : IrrepLabel (Extension w)) :
      (l.dim : ℝ) ^ 2 * f l.dim =
        (l.dim : ℝ) ^ 2 * a + ((l.dim : ℝ) ^ 2 * (inactive l).card) * b +
        (if kills l (plane w) then (l.dim : ℝ) ^ 2 else 0) * (f 1 - a - k * b) := by
    by_cases h : kills l (plane w)
    · rw [ite_eq_left h, pencil_degree l, inactive_univ l h, card_univ, Nat.sub_self, pow_zero]
      unfold k
      ring
    rw [ite_eq_right h, pencil_degree l]
    rcases (inactive l).eq_empty_or_nonempty with h₀ | h₁
    · simp [h₀, a, p, k]
    · rw [inactive_card l hw h h₁]
      unfold b
      change (↑(p ^ (k - 1)) : ℝ) ^ 2 * f (p ^ (k - 1)) = _
      simp only [p, k, Nat.cast_one]
      ring
  have hs : ∑ l : IrrepLabel (Extension w), (l.dim : ℝ) ^ 2 =
      Fintype.card (Extension w) := by exact_mod_cast IrrepLabel.sum_dim_sq (Extension w)
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hs, mass_lines hw, mass_plane, hq]

variable [DecidableEq K] {w' : ι → K × K}

/-- Changing the distinct directions preserves the entire curve at fixed field and index set. -/
theorem same_negativity (hw : Distinct w) (hw' : Distinct w') {a b n : ℕ}
    (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (cut (Extension w) e)) =
      negativity (noisy v (cut (Extension w') e)) := by
  let f (d : ℕ) := contribution (Fintype.card (Extension w)) d v / (d : ℝ) ^ 2
  have hh := (sum_degrees hw f).trans (sum_degrees hw' f).symm
  have he (d : ℕ) (hd : 0 < d) :
      (d : ℝ) ^ 2 * f d = contribution (Fintype.card (Extension w)) d v := by
    unfold f
    field_simp
  have hc : Fintype.card (Extension w') = Fintype.card (Extension w) := by
    rw [Heisenberg.card, Heisenberg.card]
  rw [negativity_noisy_cut e hv hv', negativity_noisy_cut e hv hv', hc]
  simpa only [he _ (IrrepLabel.dim_pos _)] using hh

end TNLean.PEPS.RegularBoundary.Pencil
