/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.IsingComparison
public import TNLean.PEPS.AreaLaw.Ferromagnet.Generator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed

/-!
# Limits of the classical Ising cylinder

A slice consists of its diagonal Boltzmann weights and one vertical transfer
factor per site. Multiplying around the time circle and taking a normalized
diagonal gives its one-slice law. An additive energy shift cancels from this law.
Choose the ground energy as shift so that the unnormalized kernels themselves
have a finite, nonzero limit. No uniformity in the volume is required.
-/

@[expose] public section

open Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator

noncomputable section

namespace ManyBody.Ferromagnet

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- The normalized diagonal of a transfer kernel. -/
def sliceLaw {Ω : Type} [Fintype Ω] (K : Matrix Ω Ω ℂ) (x : Ω) :=
  K.trace.re⁻¹ * (K x x).re

private theorem continuousAt_sliceLaw {Ω : Type} [Fintype Ω] {K : Matrix Ω Ω ℂ}
    (hk : K.trace.re ≠ 0) : ContinuousAt sliceLaw K := by
  apply continuousAt_pi.mpr
  intro i
  unfold sliceLaw
  exact ((Complex.continuous_re.comp continuous_id.matrix_trace).continuousAt.inv₀ hk).mul
    (Complex.continuous_re.comp (continuous_id.matrix_elem i i)).continuousAt

namespace SpinModel

variable (M : SpinModel (fun _ : V ↦ 2) I)

/-- Vertical bond weight for a single spin in the time discretization. -/
def vertical (x y : V → Fin 2) (i : V) (τ : ℝ) : ℝ :=
  if x i = y i then Real.cosh (τ * M.rate i 0) else Real.sinh (τ * M.rate i 0)

/-- Classical transfer matrix for a single time step. The parameter `E`
adds a configuration-independent energy shift. -/
def slice (E τ : ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Matrix.of fun x y ↦ ((Real.exp (τ *
    (E + (∑ k, M.pair k x) - ∑ i, M.potential i (x i))) *
    ∏ i, M.vertical x y i τ : ℝ) : ℂ)

/-- One time marginal in the periodic cylinder with `N` slices. -/
def cylinder (E τ : ℝ) (N : ℕ) := sliceLaw (M.slice E τ ^ N)

/-- Born probabilities of the normalized projection onto the lowest eigenspace. -/
def groundLaw := sliceLaw (groundProjection M.interaction.hamiltonian)

omit [Fintype I] [DecidableEq V] [Fintype V] in
private theorem vertical_zero (x y : V → Fin 2) (i : V) :
    M.vertical x y i 0 = if x i = y i then 1 else 0 := by simp [vertical]

omit [Fintype I] in
private theorem vertical_deriv (x y : V → Fin 2) :
    HasDerivAt (fun τ ↦ ((∏ i, M.vertical x y i τ : ℝ) : ℂ)) (∑ i, M.flip i x y) 0 := by
  let r := fun i ↦ (Transition.adjacent (M.rate i) (M.nonneg i)).rate (x i) (y i)
  have hr (i : V) (_ : i ∈ univ) : HasDerivAt (M.vertical x y i) (r i) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).mul_const (M.rate i 0)
    unfold r vertical
    by_cases he : x i = y i
    · simpa [he, Transition.diag] using h.cosh
    · have ha : x i = 0 ∧ y i = 1 ∨ x i = 1 ∧ y i = 0 := by omega
      rcases ha with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        simpa [Transition.adjacent, hx, hy] using h.sinh
  convert (HasDerivAt.fun_finsetProd hr).ofReal_comp using 1
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : (splitSite (fun _ : V ↦ 2) i x).2 = (splitSite (fun _ : V ↦ 2) i y).2 ↔
      ∀ j, j ≠ i → x j = y j :=
    ⟨fun h j hj ↦ congrFun h ⟨j, hj⟩, fun h ↦ funext fun j ↦ h _ j.property⟩
  rw [flip, onSite_entry (n := fun _ : V ↦ 2) (i := i) _ x y]
  simp only [vertical_zero, prod_boole, mem_erase, mem_univ, and_true, he, smul_eq_mul]
  split <;> simp [r]

private theorem slice_deriv (E : ℝ) :
    HasDerivAt (M.slice E) (-(M.interaction.hamiltonian - E • 1)) 0 ∧ M.slice E 0 = 1 := by
  have h0 (x y : V → Fin 2) : ∏ i, M.vertical x y i 0 = if x = y then 1 else 0 := by
    simp only [vertical_zero, Fintype.prod_boole, funext_iff]
  refine ⟨?_, Matrix.ext fun x y ↦ by simp [slice, h0, Matrix.one_apply, apply_ite]⟩
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro y
  let D := E + (∑ k, M.pair k x) - ∑ i, M.potential i (x i)
  have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const D).exp.ofReal_comp
  have hh := hd.mul (M.vertical_deriv x y)
  have he : (-(M.interaction.hamiltonian - E • 1)) x y =
      ((D * (if x = y then 1 else 0) : ℝ) : ℂ) + ∑ i, M.flip i x y := by
    rw [LocalInteraction.hamiltonian, Fintype.sum_sum_type]
    by_cases h : x = y
    · subst y
      simp [D, interaction, Matrix.sum_apply, sum_sub_distrib]
      ring
    · simp [D, interaction, Matrix.sum_apply, h]
  have h0' : ∏ i, (M.vertical x y i 0 : ℂ) = ((if x = y then 1 else 0 : ℝ) : ℂ) :=
    by rw [← Complex.ofReal_prod, h0]
  have hlim := hh.tendsto_slope_zero
  simp only [Matrix.smul_apply, Matrix.sub_apply, slice, Pi.mul_def, of_apply,
    Complex.ofReal_mul, Complex.ofReal_prod, h0'] at hlim ⊢
  rw [he]
  by_cases h : x = y <;> simpa [D, h] using! hlim

private def shifted (β : ℝ) :=
  exp (-(β • (M.interaction.hamiltonian - sInf (spectrum ℝ M.interaction.hamiltonian) • 1)))

private theorem limit_steps (β : ℝ) :
    Tendsto (fun N : ℕ ↦ M.slice (sInf (spectrum ℝ M.interaction.hamiltonian))
      (1 / (N : ℝ) * β) ^ N) atTop (𝓝 (M.shifted β)) := by
  let H := M.interaction.hamiltonian
  let e := sInf (spectrum ℝ H)
  obtain ⟨hd, h0⟩ := M.slice_deriv e
  have hh := hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).mul_const β) (by simp)
  have hder : HasDerivAt (fun t : ℝ ↦ M.slice e (t * β)) (-(β • (H - e • 1))) 0 := by
    simpa [Function.comp_def, H, ← smul_neg, neg_sub] using! hh
  exact tendsto_pow_exp_of_hasDerivAt (by simpa using h0) hder

/-- A finite-cylinder inequality survives the two limits in their physical
order. Each side may be a different continuous statistic of a different
model. -/
theorem compare_ground {J : Type} [Fintype J] (R : SpinModel (fun _ : V ↦ 2) J)
    (f g : ((V → Fin 2) → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ E E' τ : ℝ, 0 < τ → ∀ N : ℕ, 3 ≤ N →
      f (M.cylinder E τ N) ≤ g (R.cylinder E' τ N)) :
    f M.groundLaw ≤ g R.groundLaw := by
  have hM := LocalInteraction.isHermitian_hamiltonian M.hermitian
  have hR := LocalInteraction.isHermitian_hamiltonian R.hermitian
  have htM : Tendsto M.shifted atTop (𝓝 (groundProjection M.interaction.hamiltonian)) :=
    hM.tendsto_exp_neg_smul
  have htR : Tendsto R.shifted atTop (𝓝 (groundProjection R.interaction.hamiltonian)) :=
    hR.tendsto_exp_neg_smul
  apply le_of_tendsto_of_tendsto
    ((hf.tendsto _).comp
      ((continuousAt_sliceLaw hM.re_trace_groundProjection_pos.ne').tendsto.comp htM))
    ((hg.tendsto _).comp
      ((continuousAt_sliceLaw hR.re_trace_groundProjection_pos.ne').tendsto.comp htR))
  have hnM := ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp htM
  have hnR := ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp htR
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hnM.eventually (lt_mem_nhds hM.re_trace_groundProjection_pos),
    hnR.eventually (lt_mem_nhds hR.re_trace_groundProjection_pos)] with β hβ ha hb
  change 0 < (M.shifted β).trace.re at ha
  change 0 < (R.shifted β).trace.re at hb
  apply le_of_tendsto_of_tendsto
    ((hf.tendsto _).comp ((continuousAt_sliceLaw ha.ne').tendsto.comp (M.limit_steps β)))
    ((hg.tendsto _).comp ((continuousAt_sliceLaw hb.ne').tendsto.comp (R.limit_steps β)))
  filter_upwards [eventually_ge_atTop 3] with N hN
  have : 0 < N := by omega
  exact h _ _ _ (by positivity) N hN

/-- The normalized diagonal of a simple ground projection is its Born law. -/
theorem groundLaw_eq {E : ℝ} {ψ : EuclideanSpace ℂ (V → Fin 2)} (hψ : ‖ψ‖ = 1)
    (hE : IsLeast (spectrum ℝ M.interaction.hamiltonian) E)
    (hl : groundSpace M.interaction.hamiltonian E = Submodule.span ℂ {ψ}) :
    M.groundLaw = born ψ := by
  have hH := LocalInteraction.isHermitian_hamiltonian M.hermitian
  have hg := minimum_gap_zero hH hE hψ hl
  have hd (x) : (groundProjection M.interaction.hamiltonian x x).re = born ψ x := by
    rw [hg.groundProjection_eq_vecMulVec hH le_rfl hψ hl,
      M.isTransverseFerromagnet.outer_eq hH hg le_rfl hψ hl, vecMulVec_apply, Pi.star_apply]
    simp [born, ← Complex.ofReal_mul, sq]
  have ht : (groundProjection M.interaction.hamiltonian).trace.re = 1 := by
    simpa only [trace, diag_apply, Complex.re_sum, hd] using born_sum hψ
  funext x
  simp [groundLaw, sliceLaw, ht, hd]

end SpinModel

end ManyBody.Ferromagnet
