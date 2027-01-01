/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.SpectralComparison

/-!
# Cutting down excludes a lower competing level

For an enlargement by k, put a = k² and e = E(kn) − a E(n).
The centered generator in the reverse comparison, on the smaller
square, has spectrum bounded below by −e/a. Locating *any* point of
that spectrum within d/a of zero bounds e from below. A gap of 2d
on the larger square then isolates its ground contribution.
-/

@[expose] public section

open Matrix Complex
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace TNLean.PEPS.TorusCover

variable {n m ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype ι] [Fintype κ]
    {G : Matrix n n ℂ} {M : ι → Matrix n n ℂ} {Q R : EuclideanSpace ℂ n}
    {H : Matrix m m ℂ} {N : κ → Matrix m m ℂ} {U V : EuclideanSpace ℂ m}
    {T T' δ δ' a d e : ℝ} {s s' : ℝ≥0}

/-- The reverse direction requires no spectral isolation. -/
theorem Witness.no_drop (h : Witness H N U V T' δ') (ha : 0 < a) (hd : 0 ≤ d)
    (hl : ∀ x ∈ spectrum ℝ H, -e ≤ a * x)
    (hz : windowError (Fintype.card κ) T' δ' s' + response s' (d / a) < ‖⟪U, V⟫_ℂ‖) :
    -d < e := by
  obtain ⟨x, hx, he⟩ := h.spectrum_near s' (div_nonneg hd ha.le) hz
  have h₁ := (lt_div_iff₀ ha).mp ((le_abs_self x).trans_lt he)
  linarith [hl x hx]

theorem Witness.isolation_of_reverse (h : Witness H N U V T' δ')
    (ha : 0 < a) (hd : 0 ≤ d) (hl : ∀ x ∈ spectrum ℝ H, -e ≤ a * x)
    (hz : windowError (Fintype.card κ) T' δ' s' + response s' (d / a) < ‖⟪U, V⟫_ℂ‖)
    (hg : ∀ x ∈ spectrum ℝ G, x = e ∨ e + 2 * d ≤ x) :
    ∀ x ∈ spectrum ℝ G, x = e ∨ d ≤ x := by
  have hb := h.no_drop ha hd hl hz
  exact fun x hx ↦ (hg x hx).imp_right fun _ ↦ by linarith

/-- Joint energy and observable estimate. Only the forward witness
needs a centered test. The two witnesses need not share a Hilbert
space, spectators, number of terms, variance or time budget. -/
theorem Witness.comparison (h : Witness G M Q R T δ) (hr : Witness H N U V T' δ')
    (ha : 0 < a) (hd : 0 ≤ d) (hl : ∀ x ∈ spectrum ℝ H, -e ≤ a * x)
    (hz' : windowError (Fintype.card κ) T' δ' s' + response s' (d / a) < ‖⟪U, V⟫_ℂ‖)
    (hg : ∀ x ∈ spectrum ℝ G, x = e ∨ e + 2 * d ≤ x)
    (hz : isolationError (Fintype.card ι) T δ d s ≤ ‖⟪Q, R⟫_ℂ‖)
    {A : Matrix n n ℂ} {x : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : (1 - spectralProjectionGE G d) * A * (1 - spectralProjectionGE G d) =
      x • (1 - spectralProjectionGE G d))
    (ht : ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (A * G.hermitianUnitaryPath t) R‖ ≤ ε) :
    let b := isolationError (Fintype.card ι) T δ d s
    (‖⟪Q, R⟫_ℂ‖ - b) * (s : ℝ) * e ^ 2 ≤ 4 * b ∧
    ‖x‖ * (‖⟪Q, R⟫_ℂ‖ - b) ≤
      ε + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * ‖A‖ + ‖A‖ * response s d := by
  have hi := hr.isolation_of_reverse ha hd hl hz' hg
  exact ⟨h.energy_bound s hd hi hz, h.test_bound s hd hi hε hc ht⟩

end TNLean.PEPS.TorusCover
