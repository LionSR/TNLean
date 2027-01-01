/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Tests

/-!
# Two complementary pairs and one unknown energy shift

A reverse comparison of lower energies and a forward comparison
of marginals allow distinct alphabets, volumes, degrees and
spectators. The same scalar shift enters with opposite signs.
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

variable [Fintype ι] {V' ι' : Type*} [Fintype V'] [DecidableEq V'] [Fintype ι']
  {X' : V' → Type*} [∀ v, Fintype (X' v)] [∀ v, DecidableEq (X' v)]
  {B : ι' → Matrix (Config X') (Config X') ℂ} {S' T' : Finset ι'}
  {x' y' : EuclideanSpace ℂ (Config X')} {d' t' : ℕ} {η' r' e κ α : ℝ}

/-- The reverse comparison pays for the possible downward shift
of the forward spectrum. -/
noncomputable def shiftBound (d' t' : ℕ) (κ α β r' : ℝ) :=
  β + κ * (α + energyBound d' t' / r' ^ 2)

theorem BandTests.reverse (h' : BandTests B S' T' d' t' η' x' y')
    (hr' : 0 < r') (hz' : r' + 2 * displacement t' η' ≤ ‖⟪x', y'⟫_ℂ‖)
    (hk : 0 < κ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hrv : ((-e / κ - α : ℝ) : ℂ) • 1 ≤ ∑ i, B i)
    (hp : IsStarProjection P)
    (hfw : (γ : ℂ) • (1 - P) ≤ (∑ i, A i) + ((β - e : ℝ) : ℂ) • 1) :
    Controls (actions A) (toEuclideanCLM (𝕜 := ℂ) P) γ (shiftBound d' t' κ α β r') := by
  obtain ⟨_, hw⟩ := h'.filter
  exact hw.controls h'.bra hr' hz' (by unfold energyBound; positivity)
    hk hα hβ (lower_bound hrv) (sector_bound hp hfw)

/-- **Two-direction comparison in full trace norm.** A fixed
surviving amplitude in both experiments suffices. The forward
sector can have arbitrary multiplicity on the spectator registers. -/
theorem BandTests.pair (h : BandTests A S T d t η x y)
    (h' : BandTests B S' T' d' t' η' x' y')
    (hr' : 0 < r') (hz' : r' + 2 * displacement t' η' ≤ ‖⟪x', y'⟫_ℂ‖)
    (hk : 0 < κ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hrv : ((-e / κ - α : ℝ) : ℂ) • 1 ≤ ∑ i, B i)
    (hg : 0 < γ) (hp : IsStarProjection P)
    (hfw : (γ : ℂ) • (1 - P) ≤ (∑ i, A i) + ((β - e : ℝ) : ℂ) • 1)
    (hu : RepresentsOn J P u 0) (hj : Disjoint J U)
    (hs : ∀ i ∈ S, A i ∈ supportedOperators X U)
    (hr : 0 < r) (hz : r + 2 * displacement t η +
      Real.sqrt ((energyBound d t + shiftBound d' t' κ α β r') / γ) ≤ ‖⟪x, y⟫_ℂ‖) :
    traceNorm (regionState u J - regionState y J) ≤
      (4 * (Real.sqrt ((energyBound d t + shiftBound d' t' κ α β r') / γ) +
        displacement t η) + Real.sqrt (2 * regionMutualInformation y J U)) / r ^ 2 := by
  have hc := h'.reverse hr' hz' hk hα hβ hrv hp hfw
  obtain ⟨_, hw⟩ := h.filter
  exact (hw.agrees h.nonneg h.le_one hs h.bra h.ket hc hg hp hu hj hr hz).trace_norm

end TNLean.PEPS.TorusSweep
