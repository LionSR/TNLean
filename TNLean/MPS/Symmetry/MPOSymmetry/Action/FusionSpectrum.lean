/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.FusionChannel

/-!
# Adding spectral energies in a fusion channel

A local preparation has an energy derivative. The real approximate point
spectrum is defined by small relative residual on these preparations.
It agrees with the spectrum of a self-adjoint operator if the preparations
give an operator core.

A product rule and positive fusion weight imply addition of spectral
energies in a specified output channel. Consequently arbitrarily small
positive neutral energies fill the entire positive half-line starting
from each spectral point of any sector that can absorb a neutral input.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace MPOTensor

variable {X Y Z G H K : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Real energies with arbitrarily small relative residual on local vectors.
The preparation map `j` can have a kernel. -/
def localSpectrum (j : X →ₗ[ℂ] G) (d : X →ₗ[ℂ] X) : Set ℝ :=
  {a | ∀ ε : ℝ, 0 < ε → ∃ x, ‖j (d x - (a : ℂ) • x)‖ < ε * ‖j x‖}

theorem isClosed_localSpectrum (j : X →ₗ[ℂ] G) (d : X →ₗ[ℂ] X) :
    IsClosed (localSpectrum j d) := by
  apply isClosed_of_closure_subset
  intro a ha ε hε
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp ha (ε / 2) (half_pos hε)
  obtain ⟨x, hx⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨x, ?_⟩
  rw [map_sub, map_smul, ← sub_add_sub_cancel (j (d x)) ((b : ℂ) • j x) ((a : ℂ) • j x),
    ← sub_smul, ← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
  rw [map_sub, map_smul] at hx
  linarith only [hx, mul_le_mul_of_nonneg_right hab.le (norm_nonneg (j x))]

/-- Closing a fusion channel against an arbitrary fixed spectator measures
the norm of each output in the large-separation limit. -/
theorem FusionChannel.norm_tendsto {τ : Type*} [CompleteSpace G]
    (D : FusionChannel τ X G H) {c : ℝ} (hc : 0 ≤ c) (hw : D.weight = c ^ 2) (x : X) :
    Tendsto (fun n ↦ ‖D.output n x‖) atTop (𝓝 (c * ‖D.input x‖)) := by
  have h : Tendsto (fun n ↦ ‖D.output n x‖ ^ 2) atTop (𝓝 ((c * ‖D.input x‖) ^ 2)) := by
    simpa [hw, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, mul_pow] using
      (D.inner_tendsto x x).re
  simpa only [Real.sqrt_sq (mul_nonneg hc (norm_nonneg _)), Real.sqrt_sq (norm_nonneg _)]
    using h.sqrt

/-- Two local preparations which are separately approximate eigenvectors
produce an approximate eigenvector at the sum energy in every tested
channel of positive weight. -/
theorem add_mem_localSpectrum {τ : Type*} [CompleteSpace G]
    {u : X →ₗ[ℂ] G} {v : Y →ₗ[ℂ] H} {w : Z →ₗ[ℂ] K}
    {d : X →ₗ[ℂ] X} {f : Y →ₗ[ℂ] Y} {k : Z →ₗ[ℂ] Z}
    (T : ℕ → X →ₗ[ℂ] Y →ₗ[ℂ] Z)
    (rule : ∀ n x y, k (T n x y) = T n (d x) y + T n x (f y))
    {c : ℝ} (hc : 0 < c)
    (test : ∀ y, ∃ D : FusionChannel τ X G K, D.input = u ∧
      (∀ n x, D.output n x = w (T n x y)) ∧ D.weight = (c * ‖v y‖) ^ 2)
    {a b : ℝ} (ha : a ∈ localSpectrum u d) (hb : b ∈ localSpectrum v f) :
    a + b ∈ localSpectrum w k := by
  have ht (x y) : Tendsto (fun n ↦ ‖w (T n x y)‖) atTop (𝓝 (c * ‖v y‖ * ‖u x‖)) := by
    obtain ⟨D, hD, hT, hw⟩ := test y
    simpa only [hD, hT] using D.norm_tendsto (mul_nonneg hc.le (norm_nonneg _)) hw x
  intro ε hε
  obtain ⟨x, hx⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨y, hy⟩ := hb (ε / 2) (half_pos hε)
  let x' := d x - (a : ℂ) • x
  let y' := f y - (b : ℂ) • y
  have ux : 0 < ‖u x‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hx) (half_pos hε).le
  have vy : 0 < ‖v y‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hy) (half_pos hε).le
  have hlt : c * ‖v y‖ * ‖u x'‖ + c * ‖v y'‖ * ‖u x‖ < ε * (c * ‖v y‖ * ‖u x‖) := by
    dsimp only [x', y']
    linarith only [mul_lt_mul_of_pos_left hx (mul_pos hc vy),
      mul_lt_mul_of_pos_left hy (mul_pos hc ux)]
  obtain ⟨n, hn⟩ :=
    (((ht x' y).add (ht x y')).eventually_lt ((ht x y).const_mul ε) hlt).exists
  refine ⟨T n x y, ?_⟩
  have hres : k (T n x y) - ((a + b : ℝ) : ℂ) • T n x y = T n x' y + T n x y' := by
    simp only [rule, x', y', Complex.ofReal_add, add_smul, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply]
    abel
  rw [hres, map_add]
  exact (norm_add_le _ _).trans_lt hn

/-- Once arbitrarily small positive energies can be added, a sector
contains every energy above any one of its points. -/
theorem ici_subset_localSpectrum {v : Y →ₗ[ℂ] H} {f : Y →ₗ[ℂ] Y}
    {neutral : Set ℝ}
    (small : ∀ ε : ℝ, 0 < ε → ∃ t ∈ neutral, 0 < t ∧ t < ε)
    (add : ∀ a ∈ neutral, ∀ b ∈ localSpectrum v f, a + b ∈ localSpectrum v f)
    {b : ℝ} (hb : b ∈ localSpectrum v f) :
    Set.Ici b ⊆ localSpectrum v f := by
  intro a ha
  rw [← (isClosed_localSpectrum v f).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, ht, hp, he⟩ := small ε hε
  have hm (n : ℕ) : (n : ℝ) * t + b ∈ localSpectrum v f := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * t) t, add_assoc]
      exact add _ ht _ ih
  let n := ⌊(a - b) / t⌋₊
  have h₁ : (n : ℝ) * t ≤ a - b :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hp.le))
  have h₂ : a - b < ((n : ℝ) + 1) * t :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨_, hm n, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith only [h₁])]
  linarith only [h₂, he]

end MPOTensor
