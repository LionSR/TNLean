/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.InteractionWeights
public import QICLean.ManyBody.Dynamics.TruncatedEvolution
import QICLean.ManyBody.Dynamics.CommutatorRecursion

/-!
# Removing the terms split by a region, with time-dependent errors

The interaction-picture derivative from QICLean is integrated against a monomial
majorant. This retains the factorial in repeated applications of Duhamel's formula.
The comparison Hamiltonian keeps the dynamics on *both* sides of the cut.
Project results for the Lieb–Robinson step of Hastings, arXiv:0705.2024v4,
eq. `lrb`, lines 96–112.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

private theorem norm_sub_of_hasDerivAt_le_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {c : ℝ} (n : ℕ)
    (hd : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ s, ‖f' s‖ ≤ c * |s| ^ n) (t : ℝ) :
    ‖f t - f 0‖ ≤ c * |t| ^ (n + 1) / (n + 1) := by
  let g (x : ℝ) := f (t * x) - f 0
  let B (x : ℝ) := c * |t| ^ (n + 1) * x ^ (n + 1) / (n + 1)
  have hg (x : ℝ) : HasDerivAt g (t • f' (t * x)) x := by
    have htx : HasDerivAt (fun y ↦ t * y) t x := by
      simpa using (hasDerivAt_id' x).const_mul t
    exact ((hd _).scomp x htx).sub_const _
  have hB (x : ℝ) : HasDerivAt B (c * |t| ^ (n + 1) * x ^ n) x := by
    convert (((hasDerivAt_pow (n + 1) x).const_mul
      (c * |t| ^ (n + 1))).div_const (n + 1 : ℝ)) using 1
    push_cast
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := 1) (f' := fun x ↦ t • f' (t * x))
    (fun x _ ↦ (hg x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg x).hasDerivWithinAt) (B := B) (by simp [B, g]) hB
    (fun x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg t)).trans_eq ?_
      rw [abs_mul, abs_of_nonneg hx.1, mul_pow, pow_succ]
      ring) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g, B] using h

section Evolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Passing to the relative evolution preserves the error exactly. -/
theorem norm_relative_heisenberg_sub_zero {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (K A : Matrix ι ι ℂ) (t : ℝ) :
    ‖heisenbergEvolution H (-t) (heisenbergEvolution K t A) -
        heisenbergEvolution H (-0) (heisenbergEvolution K 0 A)‖ =
      ‖heisenbergEvolution K t A - heisenbergEvolution H t A‖ := by
  have hinv : heisenbergEvolution H (-t) (heisenbergEvolution H t A) = A := by
    have hu : Matrix.hermitianUnitaryPath H (-t) * Matrix.hermitianUnitaryPath H t = 1 := by
      rw [← Matrix.hermitianUnitaryPath_add, neg_add_cancel, Matrix.hermitianUnitaryPath_zero]
    simp only [heisenbergEvolution, neg_neg, mul_assoc]
    rw [← mul_assoc (Matrix.hermitianUnitaryPath H (-t)), hu, one_mul, mul_one]
  have hsub (A B : Matrix ι ι ℂ) : heisenbergEvolution H (-t) (A - B) =
      heisenbergEvolution H (-t) A - heisenbergEvolution H (-t) B := by
    simp only [heisenbergEvolution, mul_sub, sub_mul]
  have hz (G : Matrix ι ι ℂ) : heisenbergEvolution G 0 A = A := by
    simp [heisenbergEvolution]
  rw [neg_zero, hz, hz, ← norm_heisenbergEvolution hH (-t)
    (heisenbergEvolution K t A - heisenbergEvolution H t A), hsub, hinv]

/-- A monomial commutator estimate gains one time power and the integration
factor `1/(n+1)`. This holds for either sign of the time. -/
theorem norm_heisenbergEvolution_sub_le_of_pow {H K : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (A : Matrix ι ι ℂ) (n : ℕ) (c : ℝ)
    (hb : ∀ s, ‖(K - H) * heisenbergEvolution K s A -
        heisenbergEvolution K s A * (K - H)‖ ≤ c * |s| ^ n) (t : ℝ) :
    ‖heisenbergEvolution K t A - heisenbergEvolution H t A‖ ≤
      c * |t| ^ (n + 1) / (n + 1) := by
  have he := norm_sub_of_hasDerivAt_le_pow (c := c) n
    (hasDerivAt_relative_heisenberg H K A) (fun s ↦ by
      rw [norm_heisenbergEvolution hH, norm_smul, Complex.norm_I, one_mul]
      exact hb s) t
  rwa [norm_relative_heisenberg_sub_zero hH K A t] at he

/-- Swap source and target in a dynamical commutator by reversing time. -/
theorem norm_heisenberg_commutator_swap {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (t : ℝ) (A B : Matrix ι ι ℂ) :
    ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ =
      ‖heisenbergEvolution H (-t) B * A - A * heisenbergEvolution H (-t) B‖ := by
  rw [norm_sub_rev (_ * A)]
  simpa only [heisenbergEvolution_def, neg_neg] using norm_exp_commutator_eq (Complex.I • H)
    (hH.isSelfAdjoint.I_smul_mem_skewAdjoint (K := ℂ)) A B t

end Evolution

/-- The `n`-step propagation weight for cut strength `b`. -/
noncomputable def propagationWeight (b t : ℝ) (n : ℕ) := (2 * b * |t|) ^ n / n.factorial

/-- Propagation weights are nonnegative. -/
theorem propagationWeight_nonneg {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (n : ℕ) :
    0 ≤ propagationWeight b t n := by unfold propagationWeight; positivity

/-- The zeroth weight gives the trivial norm estimate. -/
@[simp] theorem propagationWeight_zero (b t : ℝ) : propagationWeight b t 0 = 1 := by
  simp [propagationWeight]

/-- Direction reversal costs nothing in a propagation estimate. -/
@[simp] theorem propagationWeight_neg (b t : ℝ) (n : ℕ) :
    propagationWeight b (-t) n = propagationWeight b t n := by
  simp [propagationWeight]

namespace ChainInteraction

variable {L q R : ℕ} {b : ℝ}

local notation "Op" => Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ
local notation "splitAt" => crossingTerms (fun X : ChainSupport L R ↦ X.val)

/-- The Hamiltonian formed by the terms entirely inside a region. -/
noncomputable def inside (h : ChainInteraction L q R) (D : Finset (Fin L)) : Op :=
  h.partialHamiltonian (univ.filter fun X ↦ X.val ⊆ D)

/-- Removing just the split terms decouples the two regions. -/
theorem sub_inside_add_compl (h : ChainInteraction L q R) (D : Finset (Fin L)) :
    h.hamiltonian - (h.inside D + h.inside Dᶜ) =
      ∑ X ∈ splitAt D, h.term X := by
  classical
  simp only [inside, LocalInteraction.hamiltonian, LocalInteraction.partialHamiltonian,
    crossingTerms, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun X _ ↦ ?_
  by_cases h₁ : X.val ⊆ D
  · have hn : ¬X.val ⊆ Dᶜ := by
      obtain ⟨x, hx⟩ := X.property.1
      exact fun he ↦ mem_compl.mp (he hx) (h₁ hx)
    have he : ¬∃ x ∈ X.val, x ∉ D := fun ⟨_, hx, hn⟩ ↦ hn (h₁ hx)
    simp [h₁, hn, he]
  obtain ⟨x, hx, hn⟩ := not_subset.mp h₁
  by_cases h₂ : X.val ⊆ Dᶜ
  · have he : ¬∃ y ∈ X.val, y ∈ D := fun ⟨_, hy, h⟩ ↦ mem_compl.mp (h₂ hy) h
    simp [h₁, h₂, he]
  obtain ⟨y, hy, hm⟩ := not_subset.mp h₂
  have he : (∃ y ∈ X.val, y ∈ D) ∧ (∃ x ∈ X.val, x ∉ D) :=
    ⟨⟨y, hy, by simpa using hm⟩, x, hx, hn⟩
  simp only [h₁, h₂, he, true_and, ite_false, ite_true, add_zero, sub_zero]

/-- The truncated time evolution stays in the region. -/
theorem inside_supported (h : ChainInteraction L q R) {D : Finset (Fin L)}
    {A : Op} (hA : A ∈ supportedOperators (fun _ ↦ Fin q) D) (t : ℝ) :
    heisenbergEvolution (h.inside D) t A ∈ supportedOperators (fun _ ↦ Fin q) D := by
  have hD : h.inside D ∈ supportedOperators (fun _ ↦ Fin q) D :=
    h.partialHamiltonian_mem_supportedOperators fun _ hx ↦ (mem_filter.mp hx).2
  exact mul_mem (mul_mem (hermitianUnitaryPath_mem_supportedOperators hD t) hA)
    (hermitianUnitaryPath_mem_supportedOperators hD (-t))


/-- Discarding terms preserves Hermiticity. -/
theorem isHermitian_inside (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) (S : Finset (Fin L)) : (h.inside S).IsHermitian :=
  LocalInteraction.isHermitian_partialHamiltonian (fun X _ ↦ hh X)

/-- Once the split terms have been removed, a supported observable is
insensitive to the dynamics on the other side. -/
theorem heisenbergEvolution_inside_add_compl (h : ChainInteraction L q R)
    {D : Finset (Fin L)} {A : Op} (hA : A ∈ supportedOperators (fun _ ↦ Fin q) D) (t : ℝ) :
    heisenbergEvolution (h.inside D + h.inside Dᶜ) t A =
      heisenbergEvolution (h.inside D) t A := by
  have hpart (S : Finset (Fin L)) :
      h.inside S ∈ supportedOperators (fun _ ↦ Fin q) S :=
    h.partialHamiltonian_mem_supportedOperators fun _ hx ↦ (mem_filter.mp hx).2
  exact heisenbergEvolution_add_of_commute
      (commute_of_mem_supportedOperators_of_disjoint (hpart _) (hpart _) disjoint_compl_right)
      (commute_of_mem_supportedOperators_of_disjoint (hpart _) hA disjoint_compl_left) _

/-- Recursion for truncating a chain. A total split weight `m b` and
`n`-step estimates for the split terms give an `(n+1)`-step estimate. -/
theorem norm_sub_inside_succ (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) {D : Finset (Fin L)} {A : Op}
    (hA : A ∈ supportedOperators (fun _ ↦ Fin q) D) {m c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : ∑ X ∈ splitAt D, ‖h.term X‖ ≤ m * b)
    (n : ℕ) (hi : ∀ X ∈ splitAt D, ∀ s : ℝ,
      ‖heisenbergEvolution h.hamiltonian s A * h.term X -
          h.term X * heisenbergEvolution h.hamiltonian s A‖ ≤
        2 * ‖h.term X‖ * c * propagationWeight b s n) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A - heisenbergEvolution (h.inside D) t A‖ ≤
      m * c * propagationWeight b t (n + 1) := by
  rw [← h.heisenbergEvolution_inside_add_compl hA t]
  refine (norm_heisenbergEvolution_sub_le_of_pow
    ((h.isHermitian_inside hh D).add (h.isHermitian_inside hh Dᶜ)) A n
    (2 * (m * b) * c * ((2 * b) ^ n / n.factorial)) ?_ t).trans_eq ?_
  · intro s
    rw [h.sub_inside_add_compl, norm_sub_rev, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (fun X hx ↦ hi X hx s)).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs zero_le_two) hc) (propagationWeight_nonneg hb _ _)).trans_eq ?_
    unfold propagationWeight
    rw [mul_pow]
    ring
  · simp only [propagationWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ, mul_pow, div_mul_eq_div_div]
    ring

end ChainInteraction
end ManyBody
