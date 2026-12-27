/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.CriticalModels
public import TNLean.PEPS.Examples.HiddenSpin.Preparation

/-!
# A fixed-error depth bound from two Ising block magnetizations

Two macroscopic blocks at positive separation in the continuum give a linear depth bound
for preparing the critical PEPS. The two classical moment estimates enter separately as
finite inequalities. The proof uses the symmetry of the zero-field measure to center the
clipped observables exactly. See `docs/new-results/hidden-spin-peps.md` for the estimates.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix QuantumCircuit
open ManyBody.Ferromagnet.SpinModel (isingSpin)
open scoped ComplexOrder

namespace TNLean.PEPS.HiddenSpin

variable {n : ℕ}

/-- The block magnetization in units of `n^(15/8)`. -/
def magnetization (A : Finset (TorusVertex n n)) (s : TorusVertex n n → Fin 2) : ℝ :=
  (∑ v ∈ A, isingSpin (s v)) / (n : ℝ) ^ (15 / 8 : ℝ)

/-- The rescaled spin sum is supported on its block. -/
lemma magnetization_dependsOn (A : Finset (TorusVertex n n)) :
    DependsOn (magnetization A) A := by
  intro s t h
  exact congrArg (· / (n : ℝ) ^ (15 / 8 : ℝ))
    (Finset.sum_congr rfl fun v hv ↦ congrArg isingSpin (h v hv))

variable [NeZero n] [Fact (2 < n)]

private lemma magnetization_centered (A : Finset (TorusVertex n n)) (t : ℝ) :
    (∑ s, isingWeight (torusGraph n n) (√2 - 1) s * clip t (magnetization A s)) = 0 :=
  ising_odd _ _ _ (fun x ↦ clip t (x / (n : ℝ) ^ (15 / 8 : ℝ))) fun x ↦ by
    rw [neg_div, clip_neg]

variable {X : TorusVertex n n → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ρ : (v : TorusVertex n n) → Matrix (X v) (X v) ℂ} {ε κ M : ℝ} {D T : ℕ}

/-- **Fixed-error preparation bound.** For blocks farther apart than `D`, the classical
second and fourth moment bounds below rule out all depths `2T ≤ D` at full trace-norm error
`2 M ε (3 + ε) < κ²`. The channels have nearest-neighbour gates, product input, ancillas
and discarding, without classical feedforward. -/
theorem lt_twice_depth_criticalIsing (A B : Finset (TorusVertex n n))
    (hsep : IsGraphSeparated (torusGraph n n) A B D)
    (hk : 0 < κ) (hM : 0 < M)
    (hcross : κ * (∑ s, isingWeight (torusGraph n n) (√2 - 1) s) ≤
      ∑ s, isingWeight (torusGraph n n) (√2 - 1) s * (magnetization A s * magnetization B s))
    (hfour : (∑ s, isingWeight (torusGraph n n) (√2 - 1) s *
      (magnetization A s ^ 4 + magnetization B s ^ 4)) ≤
      M * ∑ s, isingWeight (torusGraph n n) (√2 - 1) s)
    (hp : ∀ v, (ρ v).PosSemidef) (htr : ∀ v, (ρ v).trace = 1)
    (hε : 0 ≤ ε) (herr : 2 * M * (ε * (3 + ε)) < κ ^ 2)
    (hc : IsApproxConversion (Geometry.graph (torusGraph n n)) T ε (piKronecker ρ)
      (density (torusLetters n 2) (siteWeight _ (isingFactor criticalR)))) :
    D < 2 * T := by
  by_contra! h
  have hd : IsGraphSeparated (torusGraph n n) A B (2 * T) := fun i hi j hj ↦
    lt_of_le_of_lt (by exact_mod_cast h) (hsep i hi j hj)
  let t := √(M / κ)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have h2 : t ^ 2 = M / κ := Real.sq_sqrt (by positivity)
  have h4 : t ^ 4 = (M / κ) ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]
  have hb : 2 * t ^ 2 * κ ≤ M + 2 * t ^ 4 * (ε * (3 + ε)) := by
    refine fourth_moment_bound_of_preparation (torusLetters n 2) (critical_siteWeight_pos _)
      hd ht (magnetization_dependsOn A) (magnetization_dependsOn B) ?_ ?_ ?_ ?_ hp htr hε hc
    · simpa only [hiddenWeight_ising, criticalR_sq] using magnetization_centered A t
    · simpa only [hiddenWeight_ising, criticalR_sq] using magnetization_centered B t
    · simpa only [hiddenWeight_ising, criticalR_sq] using hcross
    · simpa only [hiddenWeight_ising, criticalR_sq] using hfour
  rw [h2, h4] at hb
  field_simp at hb
  nlinarith only [hb, herr]

end TNLean.PEPS.HiddenSpin
