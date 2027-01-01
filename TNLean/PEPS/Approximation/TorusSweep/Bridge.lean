/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Element

/-!
# A low-energy witness from complementary local estimates

No spectral comparison is assumed here. The two vectors may have
large energy in different places. A bounded degree schedule produces
a third vector of small total energy and preserves the specified
matrix element. It is close to a product on just one of the bands.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

variable [Fintype ι]

variable {S T : Finset ι} {η : ℝ}

variable {z : E} {ε δ : ℝ}

/-- A low-energy vector reached from two complementary tests. The
last field gives a local description that survives conditioning. -/
structure Bridge (a : ι → E →L[ℂ] E) (S : Finset ι) (x y z : E) (ε δ : ℝ) : Prop where
  norm : ‖z‖ ≤ 1
  energy : budget a Finset.univ z ≤ ε
  element : ‖⟪x, z⟫_ℂ - ⟪x, y⟫_ℂ‖ ≤ 2 * δ
  localize : ∃ p : List ι, (∀ i ∈ p, i ∈ S) ∧ ‖z - pass a p y‖ ≤ δ

/-- **Two-band filter.** The degree controls both the energy of
the output and how much separation is needed. -/
theorem bridge (ha : Effects a) (hd : Degree a d) (hr : RangeBound a f g)
    (ht : 0 < t) (hb : Bands f b (2 * t * (d + 1) * g) S T)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : budget a S x ≤ η) (he' : budget a T y ≤ η) :
    ∃ z, Bridge a S x y z (((d : ℝ) + 1) ^ 2 / t) (Real.sqrt (2 * t * η)) := by
  obtain ⟨L, h, hl, hw⟩ := hd.layers
  rw [← hw] at hb
  obtain ⟨h₁, h₂⟩ := filtered_element h hl ha hr hb hx hy he he'
  refine ⟨_, ?_, h.output ha hd ht hy, h₁, h₂⟩
  rw [← pass_schedule]
  exact (ha.pass_apply_le _ _).trans hy

/-- Overlap gives a lower bound on the norm of the unnormalized
witness. Only the bra needs a norm bound here. -/
theorem Bridge.overlap (h : Bridge a S x y z ε δ) (hx : ‖x‖ ≤ 1) :
    ‖⟪x, y⟫_ℂ‖ ≤ ‖z‖ + 2 * δ := by
  have he := h.element
  exact (norm_le_norm_add_norm_sub ⟪x, z⟫_ℂ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)) he)

/-- Exclude any proposed positive lower bound on the entire
spectrum that exceeds the error divided by the surviving weight. -/
theorem Bridge.variational (h : Bridge a S x y z ε δ) (hx : ‖x‖ ≤ 1)
    {r μ : ℝ} (hr : 0 < r) (hz : r + 2 * δ ≤ ‖⟪x, y⟫_ℂ‖)
    (hn : 0 ≤ ε) (hl : ∀ v, μ * ‖v‖ ^ 2 ≤ budget a Finset.univ v) :
    μ ≤ ε / r ^ 2 := by
  obtain hm | hm := le_total μ 0
  · exact hm.trans (by positivity)
  have hu : r ≤ ‖z‖ := by linarith [h.overlap hx]
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hu 2) hm).trans
    ((hl z).trans h.energy)

end TNLean.PEPS.TorusSweep
