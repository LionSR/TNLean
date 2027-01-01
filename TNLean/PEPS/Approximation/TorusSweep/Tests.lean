/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Order
public import TNLean.PEPS.Approximation.TorusSweep.Reverse

/-!
# Data for one direction of the comparison

Only local effects and bounds on the two input vectors need
to be provided. The schedule, the two factors and the filtered
vector are all constructed in the proof.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusSweep

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {A : ι → Matrix (Config X) (Config X) ℂ} {J U : Finset V}
  {x y z u : EuclideanSpace ℂ (Config X)}
  {P O M : Matrix (Config X) (Config X) ℂ} {l : List ι}
  {S T : Finset ι} {d t : ℕ} {η ε δ γ β r μ : ℝ}

open TorusCover ManyBody.GlobalMarkov

/-- A pair with small energy on overlapping coordinate bands.
The right vector is normalized for reading local marginals. -/
structure BandTests (A : ι → Matrix (Config X) (Config X) ℂ) (S T : Finset ι)
    (d t : ℕ) (η : ℝ) (x y : EuclideanSpace ℂ (Config X)) : Prop where
  nonneg : ∀ i, 0 ≤ A i
  le_one : ∀ i, A i ≤ 1
  degree : Degree (actions A) d
  rounds_pos : 0 < t
  bands : ∃ (f : ι → ℕ) (g b : ℕ),
    RangeBound (actions A) f g ∧ Bands f b (2 * t * (d + 1) * g) S T
  bra : ‖x‖ ≤ 1
  ket : ‖y‖ = 1
  left : budget (actions A) S x ≤ η
  right : budget (actions A) T y ≤ η

/-- Uniform energy estimate on a subunit output. -/
noncomputable def energyBound (d t : ℕ) := ((d : ℝ) + 1) ^ 2 / t

/-- Displacement of either of the two localized factors. -/
noncomputable def displacement (t : ℕ) (η : ℝ) := Real.sqrt (2 * t * η)

variable [Fintype ι]

theorem BandTests.filter (h : BandTests A S T d t η x y) :
    ∃ z, Bridge (actions A) S x y z (energyBound d t) (displacement t η) := by
  obtain ⟨f, g, b, hr, hb⟩ := h.bands
  exact bridge (effects_of_matrices h.nonneg h.le_one) h.degree hr h.rounds_pos
    hb h.bra h.ket.le h.left h.right

/-- The bottom of the spectrum is bounded by the filter energy
divided by the surviving weight. -/
theorem BandTests.variational (h : BandTests A S T d t η x y)
    (hr : 0 < r) (hz : r + 2 * displacement t η ≤ ‖⟪x, y⟫_ℂ‖)
    (hl : (μ : ℂ) • 1 ≤ ∑ i, A i) :
    μ ≤ energyBound d t / r ^ 2 := by
  obtain ⟨_, hw⟩ := h.filter
  exact hw.variational h.bra hr hz (by unfold energyBound; positivity) (lower_bound hl)

/-- A transition out of the low-energy sector is small, even if
only one vector is orthogonal to it. -/
theorem BandTests.orthogonal (h : BandTests A S T d t η x y)
    (hc : Controls (actions A) (toEuclideanCLM (𝕜 := ℂ) P) γ β) (hg : 0 < γ)
    (ho : ∀ v, ⟪x, toEuclideanLin P v⟫_ℂ = 0) :
    ‖⟪x, y⟫_ℂ‖ ≤ 2 * displacement t η + Real.sqrt ((energyBound d t + β) / γ) := by
  obtain ⟨z, hw⟩ := h.filter
  exact hw.orthogonal hc hg h.bra (ho z)

end TNLean.PEPS.TorusSweep
