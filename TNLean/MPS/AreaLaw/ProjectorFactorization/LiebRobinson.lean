/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.LemmaOneConstant

/-!
# The Lieb–Robinson cone in Hastings' factorization

With `ρ = max(1,R)` and `v₀ = ρ g`, every pair satisfying
`g/v + 1/ξ_C ≤ 1/ρ` gives a cone. In particular the pair `(2v₀,8ρ)`
for Lemma 1 is admissible. The prefactor counts the intervals of the
first support, including when either observable is scalar.

**Local fix (length convention):** we use `exp(-d/ξ_C)` on `|t| ≤ d/v`.
See `docs/paper-gaps/hastings07_lemma1_decay_length.tex`.

Source: Hastings, arXiv:0705.2024v4, eq. `lrb` and the definition of `ξ`,
lines 96–112 and 139–142. The quantitative constants are project results.
-/

@[expose] public section

open ManyBody (ChainInteraction intervalCount rangeStep)
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

variable {L q R : ℕ} {J : ℝ} (h : ChainInteraction L q R)
    (hh : ∀ X, (h.term X).IsHermitian) (hb : h.HasRangeBudget J)

include hh hb

/-- The numerical Lieb–Robinson estimate for two arbitrary finite supports
on a chain. Only the cut component of the budget enters the estimate. -/
theorem _root_.ManyBody.ChainInteraction.norm_heisenberg_commutator_le_numeric
    (X Y : Finset (Fin L)) {A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A X)
    (hB : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B Y)
    (d : ℕ) (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ Nat.dist x.val y.val) (t : ℝ) :
    ‖ManyBody.heisenbergEvolution h.hamiltonian t A * B -
        B * ManyBody.heisenbergEvolution h.hamiltonian t A‖ ≤
      3 * intervalCount X * ‖A‖ * ‖B‖ *
        Real.exp (chainTimeRate R J * |t| - d / rangeStep R) := by
  have he := ManyBody.ChainInteraction.HasCutBound.norm_commutator_exp
    hh hb.cut hA hB (inv_nonneg.mpr (rangeStep_pos R).le) d hd t
  rw [← div_eq_inv_mul (d : ℝ)] at he
  have hr := cut_rate_le R J
  exact he.trans (by gcongr)

/-- The full speed versus length tradeoff at inverse length `1/ρ`.
Hastings, arXiv:0705.2024v4, eq. `lrb`, lines 96–112. -/
theorem _root_.ManyBody.ChainInteraction.norm_commutator_le_of_cone
    {v ξC : ℝ} (hcone : chainTimeRate R J / v + 1 / ξC ≤ 1 / rangeStep R)
    (X Y : Finset (Fin L)) {A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A X)
    (hB : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B Y)
    (d : ℕ) (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ Nat.dist x.val y.val)
    (t : ℝ) (ht : |t| ≤ d / v) :
    ‖ManyBody.heisenbergEvolution h.hamiltonian t A * B -
        B * ManyBody.heisenbergEvolution h.hamiltonian t A‖ ≤
      3 * intervalCount X * ‖A‖ * ‖B‖ * Real.exp (-(d / ξC)) := by
  refine (h.norm_heisenberg_commutator_le_numeric hh hb X Y hA hB d hd t).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hg := mul_le_mul_of_nonneg_left ht (chainTimeRate_nonneg R J)
  have hdv := mul_le_mul_of_nonneg_left hcone (Nat.cast_nonneg d)
  simp only [div_eq_mul_inv] at hg hdv ⊢
  linarith only [hg, hdv]

/-- A convenient rectangular region of admissible cone parameters.
The interaction velocity is homogeneous, with no additive offset. -/
theorem _root_.ManyBody.ChainInteraction.norm_heisenberg_commutator_le_hastings
    {v ξC : ℝ} (hv : 2 * chainLRVelocity R J ≤ v) (hξC : 2 * rangeStep R ≤ ξC)
    (X Y : Finset (Fin L)) {A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A X)
    (hB : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B Y)
    (d : ℕ) (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ Nat.dist x.val y.val)
    (t : ℝ) (ht : |t| ≤ d / v) :
    ‖ManyBody.heisenbergEvolution h.hamiltonian t A * B -
        B * ManyBody.heisenbergEvolution h.hamiltonian t A‖ ≤
      3 * intervalCount X * ‖A‖ * ‖B‖ * Real.exp (-(d / ξC)) := by
  apply h.norm_commutator_le_of_cone hh hb _ X Y hA hB d hd t ht
  have hr := rangeStep_pos R
  have hg := chainTimeRate_nonneg R J
  unfold chainLRVelocity at hv
  have ht' : chainTimeRate R J / v ≤ 1 / (2 * rangeStep R) := by
    rcases hg.eq_or_lt with he|he
    · rw [← he, zero_div]; positivity
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hv) (by positivity)]
    linarith only [hv]
  have hl := div_le_div_of_nonneg_left zero_le_one (by positivity) hξC
  exact (add_le_add ht' hl).trans_eq (by ring)

/-- Expressing the velocity in gap units gives the same cone.
Hastings, arXiv:0705.2024v4, eq. `lrb`, lines 96–112. -/
theorem _root_.ManyBody.ChainInteraction.norm_heisenberg_commutator_le_hastings_rescaled
    {Δ κ : ℝ} (hΔ : 0 < Δ) (hκ : 2 ≤ κ)
    (X Y : Finset (Fin L)) {A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A X)
    (hB : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B Y)
    (d : ℕ) (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ Nat.dist x.val y.val)
    (t : ℝ) (ht : |t| ≤ d / (κ * Δ * chainLRVelocity R (J / Δ))) :
    ‖ManyBody.heisenbergEvolution h.hamiltonian t A * B -
        B * ManyBody.heisenbergEvolution h.hamiltonian t A‖ ≤
      3 * intervalCount X * ‖A‖ * ‖B‖ * Real.exp (-(d / (2 * rangeStep R))) := by
  rw [chainLRVelocity_div R J hΔ, mul_assoc κ, mul_div_cancel₀ _ hΔ.ne'] at ht
  exact h.norm_heisenberg_commutator_le_hastings hh hb
    (mul_le_mul_of_nonneg_right hκ (chainLRVelocity_nonneg R J)) le_rfl X Y hA hB d hd t ht

end TNLean.MPS.AreaLaw
