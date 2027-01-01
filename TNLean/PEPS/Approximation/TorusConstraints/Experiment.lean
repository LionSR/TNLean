/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Bands
public import TNLean.PEPS.Approximation.TorusConstraints.Placed
public import TNLean.PEPS.Approximation.TorusSweep.Pair

/-!
# A geometric comparison between two square sizes

An experiment records two pure vectors on a possibly larger register.
One matches the source around a seam, the other away from it.
The overlap is kept separate from the local accuracy.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

variable {hs : k ≤ n} {Ω : Ket (Site n) q}

open SpectralFilter
open scoped MatrixOrder ComplexOrder

open Function TorusSeams TorusCover TorusSweep

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {g : TorusVertex m n ↪ W} {z : Ket W q} {b t : ℕ}
  {hk : 0 < k} {hn : side k d ≤ n} {hm : side k d ≤ m} {μ η : ℝ}

variable {N : ℕ} [NeZero N] {hN : side k d ≤ N} {hL : k ≤ N}
  {i : Site N ↪ W} {j : Site n ↪ V} {u : Ket (Site N) q}
  {x y : Ket W q} {x' y' : Ket V q} {S T : Finset (Site N)} {S' T' : Finset (Site n)}
  {κ r r' : ℝ}

/-- Conditions entirely in terms of labelled marginals, norms and
separations. No probe, gate or operator lower bound is an input. -/
structure Charts (hn : side k d ≤ n) (hN : side k d ≤ N) (i : Site N ↪ W)
    (S T : Finset (Site N)) (t : ℕ) (Ω : Ket (Site n) q) (x y : Ket W q) (μ : ℝ) : Prop where
  bra : ‖x‖ ≤ 1
  ket : ‖y‖ = 1
  bands : ∃ (f : Site N → ℕ) (b : ℕ), Slow f ∧
    Bands f b (2 * t * (degree k d + 1) * width k d) S T
  left : Matched hn hN hN i S Ω x μ
  right : Matched hn hN hN i T Ω y μ

theorem Charts.experiment (hc : Charts hn hN i S T t Ω x y μ)
    (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (ht : 0 < t) :
    BandTests (readTest i hN hN h Δ J (density hs h Ω)) S T
      (degree k d) t (allowance N N Δ J ε μ) x y := by
  obtain ⟨_, _, hf, hb⟩ := hc.bands
  exact matched_bands ha hh hJ hΔ hg hε hμ hc.bra hc.ket ht hf hb hc.left hc.right

/-- Displacement for one side of length `n`. -/
noncomputable def disturbance (n t : ℕ) (Δ J ε μ : ℝ) :=
  displacement t (allowance n n Δ J ε μ)

/-- Upper bound on the orthogonal component on the larger square
after applying the two spectral comparisons. -/
noncomputable def leakage (k d n N t : ℕ) (κ Δ J ε r' : ℝ) :=
  Real.sqrt ((energyBound (degree k d) t +
    shiftBound (degree k d) t κ (cost (n ^ 2) Δ J ε) (cost (N ^ 2) Δ J ε) r') / gap Δ J)

/-- A surviving reverse overlap upgrades the forward experiment to
a quantitative sector estimate, without any energy-density premise. -/
theorem Charts.controls (hc : Charts hN hn j S' T' t u x' y' μ)
    (ha : Accurate hk hn h Δ ε) (ha' : Accurate hk hN h Δ ε)
    (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J) (hΔ : 0 < Δ)
    (hg : Ground hs h Δ Ω) (hg' : Ground hL h Δ u)
    (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (ht : 0 < t)
    (hκ : 0 < κ) (hsize : (N : ℝ) ^ 2 = κ * (n : ℝ) ^ 2)
    (hr' : 0 < r') (hz' : r' + 2 * disturbance n t Δ J ε μ ≤ ‖⟪x', y'⟫_ℂ‖)
    (i : Site N ↪ W) :
    Controls (actions (readTest i hN hN h Δ J (density hs h Ω)))
      (toEuclideanCLM (𝕜 := ℂ) (TorusPreparation.test i u))
      (gap Δ J) (shiftBound (degree k d) t κ (cost (n ^ 2) Δ J ε) (cost (N ^ 2) Δ J ε) r') := by
  have hr := ha.placed_reverse (J := J) (e := density hL h u) hh hΔ hg j
  rw [exchange_shift hκ hsize] at hr
  exact (hc.experiment ha' hh hJ hΔ hg' hε hμ ht).reverse hr' hz' hκ
    (cost_nonneg _ _ _ hε) (cost_nonneg _ _ _ hε) hr (physical_projection i hg'.1)
    (ha'.placed_forward hh hΔ hg' i)

end TNLean.PEPS.TorusConstraints
