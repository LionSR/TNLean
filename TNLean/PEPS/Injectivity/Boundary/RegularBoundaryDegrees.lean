/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryNegativity

/-!
# Recovering the irrep degrees without differentiating the curve

At a fixed order `q`, sample the curve at the thresholds of the *next*
integers. At `(d+1)/(q+d+1)` no degree greater than `d` contributes, while
the coefficient of degree `d ≥ 2` is strictly positive. Triangular elimination
recovers all nonlinear multiplicities. The dimension identity gives the rest.

## References

* Li et al., arXiv:2406.08567, Appendix C (ideal singlet partial transpose).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.RegularBoundary

variable {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]

/-- Number of inequivalent complex irreps of a given degree. -/
def degreeCount (G : Type*) [Group G] [Fintype G] (d : ℕ) :=
  (univ.filter fun k : IrrepLabel G => k.dim = d).card

private theorem sum_degrees (f : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ k : IrrepLabel G, k.dim ∉ s → f k.dim = 0) :
    ∑ k : IrrepLabel G, f k.dim = ∑ d ∈ s, (degreeCount G d : ℝ) * f d := by
  have he (d : ℕ) : (degreeCount G d : ℝ) * f d =
      ∑ k : IrrepLabel G, if k.dim = d then f d else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_ite_eq]
  split <;> simp_all

private theorem degree_indicator {q d i : ℕ} (hq : 0 < q) (hi : 0 < i) :
    contribution q i ((d + 1 : ℝ) / (q + (d + 1 : ℝ))) = 0 ↔ i ≤ 1 ∨ d < i := by
  rw [contribution_eq_zero_iff hq hi]
  by_cases h : 1 < i
  · simp only [h, true_implies, not_le.mpr h, false_or]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : d < i ↔ (d : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_iff).symm
    rw [he]
    conv_rhs => rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < q by positivity)]
    constructor <;> intro hh <;> linarith
  · simp [h, le_of_not_gt h]

private theorem recover_nonlinear (hq : Fintype.card G = Fintype.card H)
    (h : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      ∑ k : IrrepLabel G, contribution (Fintype.card G) k.dim v =
        ∑ k : IrrepLabel H, contribution (Fintype.card H) k.dim v)
    (d : ℕ) (hd : 1 < d) : degreeCount G d = degreeCount H d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    let q := Fintype.card G
    have hq' : 0 < q := Fintype.card_pos
    let v := (d + 1 : ℝ) / (q + (d + 1 : ℝ))
    have hv : 0 ≤ v := by unfold v; positivity
    have hv' : v ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    let f := fun i => contribution q i v
    have hz (i : ℕ) (hi : 0 < i) : f i = 0 ↔ i ≤ 1 ∨ d < i := degree_indicator hq' hi
    have hn : f d ≠ 0 := by rw [Ne, hz d (by omega)]; omega
    have he := h v hv hv'
    rw [← hq] at he
    change ∑ k : IrrepLabel G, f k.dim = ∑ k : IrrepLabel H, f k.dim at he
    rw [sum_degrees f (range (d + 1)) (fun k hk =>
        (hz k.dim k.dim_pos).mpr (.inr (by simp at hk; omega))),
      sum_degrees (G := H) f (range (d + 1)) (fun k hk =>
        (hz k.dim k.dim_pos).mpr (.inr (by simp at hk; omega))),
      sum_range_succ, sum_range_succ] at he
    have hs : ∑ i ∈ range d, (degreeCount G i : ℝ) * f i =
        ∑ i ∈ range d, (degreeCount H i : ℝ) * f i := by
      refine sum_congr rfl fun i hi => ?_
      by_cases hi' : 1 < i
      · rw [ih i (mem_range.mp hi) hi']
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> simp [f, contribution]
    rw [hs] at he
    exact_mod_cast mul_right_cancel₀ hn (add_left_cancel he)

private theorem recover_linear (hq : Fintype.card G = Fintype.card H)
    (h : ∀ d : ℕ, 1 < d → degreeCount G d = degreeCount H d) :
    degreeCount G 1 = degreeCount H 1 := by
  let s := insert 1 ((univ.image (IrrepLabel.dim (G := G))) ∪
    (univ.image (IrrepLabel.dim (G := H))))
  let f := fun i : ℕ => (i : ℝ) ^ 2
  have hs : ∑ k : IrrepLabel G, f k.dim = ∑ k : IrrepLabel H, f k.dim := by
    unfold f
    exact_mod_cast (IrrepLabel.sum_dim_sq G).trans (hq.trans (IrrepLabel.sum_dim_sq H).symm)
  rw [sum_degrees f s (fun k hk => (hk (mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem _ (mem_univ k))))).elim),
      sum_degrees (G := H) f s (fun k hk => (hk (mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem _ (mem_univ k))))).elim)] at hs
  have hs' := sub_eq_zero.mpr hs
  rw [← sum_sub_distrib, sum_eq_single 1] at hs'
  · simpa [f, sub_eq_zero] using hs'
  · intro i _ hi
    by_cases h0 : i = 0
    · simp [h0, f]
    · rw [h i (by omega), sub_self]
  · simp [s]

/-- At fixed order the entire curve determines the degrees with multiplicities.
Even the two cuts and their boundary lengths may be chosen independently. -/
theorem degreeCount_of_negativity [DecidableEq G] [DecidableEq H]
    {a b n a' b' n' : ℕ} (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))
    (e' : Fin (n' + 1) ≃ Fin (a' + 1) ⊕ Fin (b' + 1))
    (hq : Fintype.card G = Fintype.card H)
    (h : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      negativity (noisy v (cut G e)) = negativity (noisy v (cut H e'))) :
    ∀ d, degreeCount G d = degreeCount H d := by
  have he := recover_nonlinear hq (fun v hv hv' => by
    simpa only [negativity_noisy_cut _ hv hv'] using h v hv hv')
  intro d
  by_cases hd : 1 < d
  · exact he d hd
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · simp [degreeCount, fun k : IrrepLabel G => k.dim_pos.ne',
      fun k : IrrepLabel H => k.dim_pos.ne']
  · exact recover_linear hq he

end TNLean.PEPS.RegularBoundary
