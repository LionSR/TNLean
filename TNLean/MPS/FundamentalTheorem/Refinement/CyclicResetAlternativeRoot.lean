/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.RootRankCounterexample
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible
import QICLean.Kraus.Wielandt.KrausIterateChoi
import QICLean.Channel.KrausMap.KrausMap

/-!
# A bounded alternative root of the cyclic-reset square

The cyclic-reset square has a ten-operator channel root, exceeding its own
nine-letter alphabet. Replacing the reset between the two two-dimensional
sectors by a unitary gives a seven-operator channel root of the same square.
Consequently its nine-letter tensor is two-refinable.

This resolves the alternative-root calculation in
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. It does not establish
bounded-root selection for arbitrary singular transfer maps in the converse
of arXiv:1708.00029, Theorem 4.1, lines 812--818.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor.CyclicResetCounterexample

/-- Replace the reset from the first two-dimensional sector to the second
by the unitary carrying coordinates \(1,2\) to \(3,4\). -/
noncomputable def alternativeRoot : MPSTensor 7 7 :=
  ![Complex.invSqrtTwo • Matrix.single 1 0 1,
    Complex.invSqrtTwo • Matrix.single 2 0 1,
    Matrix.single 3 1 1 + Matrix.single 4 2 1,
    Matrix.single 5 3 1, Matrix.single 5 4 1,
    Matrix.single 6 5 1, Matrix.single 0 6 1]

private theorem alternativeRoot_map_eq (X : Matrix (Fin 7) (Fin 7) ℂ) :
    Kraus.mapLM alternativeRoot X =
      Matrix.single 1 1 ((2 : ℂ)⁻¹ * X 0 0) + Matrix.single 2 2 ((2 : ℂ)⁻¹ * X 0 0) +
        (Matrix.single 3 3 (X 1 1) + Matrix.single 3 4 (X 1 2) + Matrix.single 4 3 (X 2 1) +
          Matrix.single 4 4 (X 2 2)) + Matrix.single 5 5 (X 3 3) + Matrix.single 5 5 (X 4 4) +
        Matrix.single 6 6 (X 5 5) + Matrix.single 0 0 (X 6 6) := by
  have h (x : ℂ) : Complex.invSqrtTwo * x * Complex.invSqrt 2 = 2⁻¹ * x := by
    rw [mul_right_comm]; exact congrArg (· * x) Complex.invSqrtTwo_mul_self
  simp [Fin.sum_univ_seven, alternativeRoot, Matrix.conjTranspose_single, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_single, h]
  abel

private theorem alternativeRoot_map_apply (X : Matrix (Fin 7) (Fin 7) ℂ)
    (a b : Fin 7) :
    (Kraus.mapLM alternativeRoot X) a b =
      if a = b then
        ![X 6 6, (2 : ℂ)⁻¹ * X 0 0, (2 : ℂ)⁻¹ * X 0 0,
          X 1 1, X 2 2, X 3 3 + X 4 4, X 5 5] a
      else if a = 3 ∧ b = 4 then X 1 2
      else if a = 4 ∧ b = 3 then X 2 1 else 0 := by
  rw [alternativeRoot_map_eq]
  simp only [Matrix.add_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases a <;> simp
  · have hdiag (k : Fin 7) : ¬(k = a ∧ k = b) := fun h ↦ hab (h.1.symm.trans h.2)
    simp only [hab, hdiag, ite_false, add_zero, zero_add]
    by_cases h34 : a = 3 ∧ b = 4
    · obtain ⟨rfl, rfl⟩ := h34
      simp
    · simp only [h34, ite_false, zero_add, eq_comm]

/-- The seven-letter alternative root is trace preserving. -/
theorem alternativeRoot_isTP : Kraus.IsTP alternativeRoot := by
  have h : Matrix.single 0 0 (2⁻¹ : ℂ) + Matrix.single 0 0 2⁻¹ +
      (Matrix.single 1 1 1 + Matrix.single 2 2 1) + Matrix.single 3 3 1 + Matrix.single 4 4 1 +
      Matrix.single 5 5 1 + Matrix.single 6 6 1 = (1 : Matrix (Fin 7) (Fin 7) ℂ) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      fin_cases a <;> norm_num
    · have hdiag (k : Fin 7) : ¬(k = a ∧ k = b) := fun h ↦ hab (h.1.symm.trans h.2)
      simp only [hdiag, ite_false, add_zero, Matrix.one_apply_ne hab]
  refine Eq.trans ?_ h
  simp [Fin.sum_univ_seven, alternativeRoot, Matrix.conjTranspose_single, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_single, Complex.invSqrtTwo_mul_self]

/-- The alternative seven-letter tensor defines a quantum channel. -/
theorem alternativeRoot_isChannel : IsChannel (Kraus.mapLM alternativeRoot) :=
  Kraus.isChannel_mapLM alternativeRoot alternativeRoot_isTP

/-- The alternative root has exactly seven independent Kraus operators. -/
theorem choiRank_alternativeRoot : Channel.choiRank (Kraus.mapLM alternativeRoot) = 7 := by
  rw [Channel.choiRank_mapLM_eq_finrank_span]
  have hli : LinearIndependent ℂ alternativeRoot := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let r : Fin 7 → Fin 7 := ![1, 2, 3, 5, 5, 6, 0]
    let c : Fin 7 → Fin 7 := ![0, 0, 1, 3, 4, 5, 6]
    have h := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℂ => M (r i) (c i)) hg
    fin_cases i <;>
      simpa [r, c, alternativeRoot, Fin.sum_univ_succ,
        Matrix.single_apply, Complex.invSqrtTwo_ne_zero] using h
  simpa using finrank_span_eq_card hli

/-- Replacing the middle reset by a unitary leaves the square unchanged.
The preceding reset prepares the normalized identity, and the following
reset takes the trace. Source context: arXiv:1708.00029, Theorem 4.1 converse. -/
theorem transferMap_square_eq_alternativeRoot_pow :
    Kraus.mapLM square = (Kraus.mapLM alternativeRoot) ^ 2 := by
  apply LinearMap.ext
  intro X
  rw [pow_two]
  change Kraus.mapLM square X =
    Kraus.mapLM alternativeRoot (Kraus.mapLM alternativeRoot X)
  ext a b
  rw [square_map_apply, alternativeRoot_map_apply]
  by_cases hab : a = b
  · subst b
    simp only [↓reduceIte]
    simp_rw [alternativeRoot_map_apply X]
    fin_cases a <;>
      norm_num [sector, outputWeight, Fin.sum_univ_succ,
        Complex.invSqrtTwo_mul_self]
  · simp [hab, alternativeRoot_map_apply]

/-- The nine-letter cyclic-reset square is two-refinable, despite having
a supplied channel root of Kraus rank ten. A different root of Kraus rank
seven fits its physical alphabet. Source context: arXiv:1708.00029,
Theorem 4.1 converse; this is a singular-target example, not the general
root-selection assertion. -/
theorem square_isPRefinable : IsPRefinable square 2 := by
  apply isPRefinable_of_channel_root_hasKrausRankLE square (by norm_num)
    (Kraus.mapLM alternativeRoot) transferMap_square_eq_alternativeRoot_pow
  exact ⟨7, by norm_num, alternativeRoot, by intro X; simp⟩

end MPSTensor.CyclicResetCounterexample
