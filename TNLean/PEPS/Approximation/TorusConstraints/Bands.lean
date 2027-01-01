/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Schedule

/-!
# From local agreement to the two sweep budgets

A bra and a ket can agree with the reference on different parts of
the torus. The hypothesis records the actual patch marginals. The
probes, the degree bound and both energy budgets are consequences.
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

variable {l : ℕ} [NeZero l] {hl : side k d ≤ l} {x y : Ket W q}
  {f : TorusVertex m l → ℕ} {S T : Finset (TorusVertex m l)}
  {i : TorusVertex m l ↪ W}

/-- Every specified patch is matched by some patch of the source.
The anchor is allowed to vary with the patch. -/
def Matched (hn : side k d ≤ n) (hm : side k d ≤ m) (hl : side k d ≤ l)
    (i : TorusVertex m l ↪ W) (S : Finset (TorusVertex m l))
    (Ω : Ket (Site n) q) (x : Ket W q) (μ : ℝ) : Prop :=
  ∀ a ∈ S, ∃ z, Matches (patch hn hn z) ((patch hm hl a).trans i) Ω x μ

/-- Energy of a whole volume estimated from a bound per anchor. -/
noncomputable def allowance (m l : ℕ) (Δ J ε μ : ℝ) :=
  (m : ℝ) * l * (ε / positiveNormalization 1 Δ J + μ)

theorem matched_budget (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (hS : Matched hn hm hl i S Ω x μ) :
    budget (actions (readTest i hm hl h Δ J (density hs h Ω))) S x ≤ allowance m l Δ J ε μ := by
  rw [budget_eq_sum]
  refine le_trans (b := ∑ _a ∈ S, (ε / positiveNormalization 1 Δ J + μ)) ?_ ?_
  · refine Finset.sum_le_sum fun a haS ↦ ?_
    obtain ⟨z, hz⟩ := hS a haS
    apply Complex.re_le_norm _ |>.trans
    rw [actions, readTest_eq]
    exact ha.matching hh hJ hΔ hg hz
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hn' := positiveNormalization_pos 1 Δ J
    exact mul_le_mul_of_nonneg_right (by
      have hc := Finset.card_le_univ S
      simp only [TorusVertex, Fintype.card_prod, ZMod.card] at hc
      exact_mod_cast hc) (by positivity)

/-- The matrix experiment required by the discrete sweep from local
marginal hypotheses, with no assumptions on its probe energies. -/
theorem matched_bands (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (ht : 0 < t) (hf : Slow f)
    (hb : Bands f b (2 * t * (degree k d + 1) * width k d) S T)
    (hS : Matched hn hm hl i S Ω x μ) (hT : Matched hn hm hl i T Ω y μ) :
    BandTests (readTest i hm hl h Δ J (density hs h Ω)) S T
      (degree k d) t (allowance m l Δ J ε μ) x y :=
  ⟨read_nonneg, read_le_one hΔ hh hJ (density_bound hg hJ), read_degree, ht,
    ⟨f, width k d, b, read_range hf, hb⟩, hx, hy,
    matched_budget ha hh hJ hΔ hg hε hμ hS, matched_budget ha hh hJ hΔ hg hε hμ hT⟩

/-- Entire rectangular samples constructed by the strip argument
can be used with any subset of anchors. -/
theorem strips_matched (hz : Strips n m b g Ω z μ) (hsz : side k d + 8 * b ≤ min m n)
    (A : Finset (TorusVertex m n)) : Matched hn hm hn g A Ω z μ :=
  fun a _ ↦ ⟨_, strip_patch hz hsz a⟩

end TNLean.PEPS.TorusConstraints
