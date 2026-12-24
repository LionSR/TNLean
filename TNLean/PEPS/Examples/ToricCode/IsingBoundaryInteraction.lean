/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import QICLean.ManyBody.Sites.BinarySpinParity

/-!
# The four-spin term from an eliminated Ising spin

For the two-cell string-tension toric-code cut, summing over its common virtual
spin contributes a log-cosh energy on four exterior neighbors. Its signed sum
against the product of the four spins is strictly negative for every nonzero
coupling. Thus no sum of functions on proper subsets can produce this energy.
-/

@[expose] public section

namespace TNLean.PEPS

open Finset ManyBody

/-- Summing over one common spin of four equal-coupling Ising bonds gives this
energy up to the additive normalization log 2. -/
noncomputable def fourSpinLogCosh (a : ℝ) (s : Fin 4 → Bool) : ℝ :=
  Real.log (Real.cosh (a * ∑ i, isingSpinSign (s i)))

private def fourSpinsEquiv : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun s := ![s.1, s.2.1, s.2.2.1, s.2.2.2]
  invFun s := (s 0, s 1, s 2, s 3)
  left_inv _ := rfl
  right_inv s := by funext i; fin_cases i <;> rfl

private theorem fourSpinsEquiv_apply (s : Bool × Bool × Bool × Bool) :
    fourSpinsEquiv s = ![s.1, s.2.1, s.2.2.1, s.2.2.2] := rfl

/-- The unnormalized four-spin coefficient of the eliminated-spin interaction. -/
theorem spinParitySum_fourSpinLogCosh (a : ℝ) :
    spinParitySum (fourSpinLogCosh a) =
      2 * (Real.log (Real.cosh (4 * a)) - 4 * Real.log (Real.cosh (2 * a))) := by
  unfold spinParitySum
  rw [← Equiv.sum_comp fourSpinsEquiv (fun s => (∏ i, isingSpinSign (s i)) * fourSpinLogCosh a s)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fourSpinsEquiv_apply, Fin.prod_univ_four,
    Fin.sum_univ_four, fourSpinLogCosh]
  norm_num [isingSpinSign]
  ring_nf

/-- The normalized two-spin coefficient of a single four-neighbor factor.
Two consecutive factors meet an interior column of a height-one strip. -/
theorem pair_coefficient_fourSpinLogCosh (a : ℝ) :
    (∑ s : Fin 4 → Bool, isingSpinSign (s 0) * isingSpinSign (s 1) *
      fourSpinLogCosh a s) / 16 = Real.log (Real.cosh (4 * a)) / 8 := by
  rw [← Equiv.sum_comp fourSpinsEquiv (fun s =>
    isingSpinSign (s 0) * isingSpinSign (s 1) * fourSpinLogCosh a s)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fourSpinsEquiv_apply,
    fourSpinLogCosh, Fin.sum_univ_four]
  norm_num [isingSpinSign]
  ring_nf

/-- A nonzero real Ising coupling always creates a strictly negative four-spin
coefficient in the log weight of its four neighbors. -/
theorem spinParitySum_fourSpinLogCosh_neg {a : ℝ} (ha : a ≠ 0) :
    spinParitySum (fourSpinLogCosh a) < 0 := by
  have hc : 1 < Real.cosh (2 * a) := Real.one_lt_cosh.mpr (mul_ne_zero (by norm_num) ha)
  have hsq : 1 < Real.cosh (2 * a) ^ 2 := by nlinarith
  have h4 : Real.cosh (4 * a) < Real.cosh (2 * a) ^ 4 := by
    rw [show 4 * a = 2 * (2 * a) by ring, Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (2 * a), sq_pos_of_pos (sub_pos.mpr hsq)]
  have hlog := Real.log_lt_log (Real.cosh_pos _) h4
  rw [Real.log_pow] at hlog
  rw [spinParitySum_fourSpinLogCosh]
  push_cast at hlog
  linarith

/-- A one-leg sign reversal in the second log-cosh removes the four-spin
coefficient and gives an explicit sum of pair terms on the remaining signs. -/
theorem fourSpinLogCosh_add_flip_first (a : ℝ) (s : Fin 4 → Bool) :
    fourSpinLogCosh a s + fourSpinLogCosh a (Function.update s 0 (!s 0)) =
      Real.log (Real.cosh (2 * a)) + Real.log (Real.cosh (4 * a)) / 4 *
        (1 + isingSpinSign (s 1) * isingSpinSign (s 2) +
          isingSpinSign (s 1) * isingSpinSign (s 3) +
          isingSpinSign (s 2) * isingSpinSign (s 3)) := by
  obtain ⟨⟨b, c, d, e⟩, rfl⟩ := fourSpinsEquiv.surjective s
  cases b <;> cases c <;> cases d <;> cases e <;>
    norm_num [fourSpinLogCosh, Fin.sum_univ_four, fourSpinsEquiv_apply,
      Function.update, isingSpinSign] <;> ring_nf

/-- The exact two-cell boundary weight at fixed left and right signs, summed
over the single shared Ising spin. The four remaining spins are the two
vertical neighbors of each cell in left-to-right order. -/
noncomputable def twoCellIsingWeight (a l r : ℝ) (s : Fin 4 → Bool) : ℝ :=
  ∑ x : Bool, Real.exp (a * (l * (isingSpinSign (s 0) + isingSpinSign (s 1)) +
    r * (isingSpinSign (s 2) + isingSpinSign (s 3))) +
    isingSpinSign x * (a * ∑ i, isingSpinSign (s i)))

/-- The common virtual spin contributes the four-neighbor log-cosh term;
the end signs enter linearly. -/
theorem log_twoCellIsingWeight (a l r : ℝ) (s : Fin 4 → Bool) :
    Real.log (twoCellIsingWeight a l r s) =
      a * (l * (isingSpinSign (s 0) + isingSpinSign (s 1)) +
        r * (isingSpinSign (s 2) + isingSpinSign (s 3))) +
        Real.log 2 + fourSpinLogCosh a s := by
  let E := a * (l * (isingSpinSign (s 0) + isingSpinSign (s 1)) +
    r * (isingSpinSign (s 2) + isingSpinSign (s 3)))
  let h := a * ∑ i, isingSpinSign (s i)
  have hw : twoCellIsingWeight a l r s = Real.exp E * (2 * Real.cosh h) := by
    simp only [twoCellIsingWeight, Fintype.sum_bool, isingSpinSign, Bool.false_eq_true, ↓reduceIte,
      neg_one_mul, one_mul, Real.exp_add, Real.cosh_eq, E, h]
    ring
  rw [hw, Real.log_mul (Real.exp_ne_zero _) (mul_ne_zero (by norm_num) (Real.cosh_pos _).ne'),
    Real.log_exp, Real.log_mul (by norm_num) (Real.cosh_pos _).ne']
  dsimp [E, h, fourSpinLogCosh]
  ring

/-- The top coefficient of the two-cell log weight is independent of the two end signs. -/
theorem spinParitySum_log_twoCellIsingWeight (a l r : ℝ) :
    spinParitySum (fun s => Real.log (twoCellIsingWeight a l r s)) =
      spinParitySum (fourSpinLogCosh a) := by
  let f (i : Fin 4) (s : Fin 4 → Bool) :=
    a * (if i < 2 then l else r) * isingSpinSign (s i) + Real.log 2 / 4
  have hlocal (i : Fin 4) : DependsOn (f i) {i} := by
    intro x y hxy
    simp only [f, hxy i rfl]
  have hproper (i : Fin 4) : ∃ j, j ∉ ({i} : Set (Fin 4)) := by
    fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  have hz := spinParitySum_sum_eq_zero_of_dependsOn univ f (fun i => {i})
    (fun i _ => hlocal i) (fun i _ => hproper i)
  have hweight (s : Fin 4 → Bool) :
      Real.log (twoCellIsingWeight a l r s) = (∑ i, f i s) + fourSpinLogCosh a s := by
    rw [log_twoCellIsingWeight, Fin.sum_univ_four]
    norm_num [f]
    ring
  simp only [hweight, spinParitySum, mul_add, sum_add_distrib] at hz ⊢
  linarith

/-- No sum of proper-support energies on the four central neighbors gives the
two-cell supported log weight, for any fixed values of the end signs. -/
theorem log_twoCellIsingWeight_ne_sum_of_dependsOn {a : ℝ} (ha : a ≠ 0) (l r : ℝ)
    {κ : Type*} (terms : Finset κ) (f : κ → (Fin 4 → Bool) → ℝ) (support : κ → Set (Fin 4))
    (hlocal : ∀ j ∈ terms, DependsOn (f j) (support j))
    (hproper : ∀ j ∈ terms, ∃ i, i ∉ support j) :
    (fun s => Real.log (twoCellIsingWeight a l r s)) ≠ fun s => ∑ j ∈ terms, f j s := by
  intro h
  have hz := spinParitySum_sum_eq_zero_of_dependsOn terms f support hlocal hproper
  rw [← h, spinParitySum_log_twoCellIsingWeight] at hz
  exact (spinParitySum_fourSpinLogCosh_neg ha).ne hz

/-- On the six-leg cut, no Hamiltonian sum in which every term misses a
central spin can have the two-cell log weight as its even-orbit expectation,
even up to an additive scalar and with arbitrary fixed end spins. -/
theorem evenOrbitExpectation_ne_twoCellLogWeight {a : ℝ} (ha : a ≠ 0)
    (ends : Bool → Bool) (c : ℝ) {κ : Type*} (T : Finset κ)
    (D : κ → Finset (Fin 4 ⊕ Bool))
    (A : κ → Matrix (Fin 4 ⊕ Bool → Bool) (Fin 4 ⊕ Bool → Bool) ℂ)
    (hA : ∀ j ∈ T, A j ∈ ManyBody.supportedOperators (fun _ : Fin 4 ⊕ Bool => Bool) (D j))
    (hmiss : ∀ j ∈ T, ∃ i : Fin 4, Sum.inl i ∉ D j) :
    (fun s => evenOrbitExpectation (∑ j ∈ T, A j) (Sum.elim s ends)) ≠
      fun s => Real.log (twoCellIsingWeight a (isingSpinSign (ends false))
        (isingSpinSign (ends true)) s) + c := by
  let f (j : κ) (s : Fin 4 → Bool) := evenOrbitExpectation (A j) (Sum.elim s ends)
  let S (j : κ) := {i : Fin 4 | Sum.inl i ∈ D j}
  have hlocal (j : κ) (hj : j ∈ T) : DependsOn (f j) (S j) := by
    obtain ⟨i, hi⟩ := hmiss j hj
    intro x y hxy
    apply dependsOn_evenOrbitExpectation (hA j hj) hi
    intro v hv
    cases v with
    | inl i => exact hxy i hv
    | inr _ => rfl
  have hz := spinParitySum_sum_eq_zero_of_dependsOn T f S hlocal hmiss
  have hc : spinParitySum (fun _ : Fin 4 → Bool => c) = 0 :=
    spinParitySum_eq_zero_of_dependsOn (dependsOn_const c) (Set.notMem_empty (0 : Fin 4))
  intro heq
  have H := congrArg spinParitySum heq
  simp only [evenOrbitExpectation_sum] at H
  change spinParitySum (fun s => ∑ j ∈ T, f j s) = _ at H
  rw [hz] at H
  have hadd (g : (Fin 4 → Bool) → ℝ) :
      spinParitySum (fun s => g s + c) =
        spinParitySum g + spinParitySum (fun _ : Fin 4 → Bool => c) := by
    simp [spinParitySum, mul_add, sum_add_distrib]
  rw [hadd, hc, add_zero, spinParitySum_log_twoCellIsingWeight] at H
  exact (spinParitySum_fourSpinLogCosh_neg ha).ne H.symm

/-- In particular, terms on at most three of the six legs cannot realize
the even-sector logarithm. This includes arbitrary two-site quantum interactions. -/
theorem evenOrbitExpectation_ne_twoCellLogWeight_of_card_le_three {a : ℝ} (ha : a ≠ 0)
    (ends : Bool → Bool) (c : ℝ) {κ : Type*} (T : Finset κ)
    (D : κ → Finset (Fin 4 ⊕ Bool))
    (A : κ → Matrix (Fin 4 ⊕ Bool → Bool) (Fin 4 ⊕ Bool → Bool) ℂ)
    (hA : ∀ j ∈ T, A j ∈ ManyBody.supportedOperators (fun _ : Fin 4 ⊕ Bool => Bool) (D j))
    (hcard : ∀ j ∈ T, (D j).card ≤ 3) :
    (fun s => evenOrbitExpectation (∑ j ∈ T, A j) (Sum.elim s ends)) ≠
      fun s => Real.log (twoCellIsingWeight a (isingSpinSign (ends false))
        (isingSpinSign (ends true)) s) + c := by
  apply evenOrbitExpectation_ne_twoCellLogWeight ha ends c T D A hA
  intro j hj
  by_contra! hall
  have hsub : univ.image (Sum.inl : Fin 4 → Fin 4 ⊕ Bool) ⊆ D j := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hall i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Sum.inl_injective] at hle
  have hc := hcard j hj
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

end TNLean.PEPS
