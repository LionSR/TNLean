/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.FilteredTerms
public import TNLean.PEPS.Approximation.Cover.SectorTransfer
public import QICLean.Analysis.TraceNorm.RectangularTraceNorm
public import QICLean.ManyBody.Sites.RegionState

/-!
# A finite two-sided comparison in full trace norm

The reverse witness only locates a spectral point. The forward witness
then estimates every local test against one and the same ground
marginal. The formulation permits an arbitrary multiplicity coming
from spectators outside the physical square.
-/

@[expose] public section

open ManyBody Matrix Complex
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {J : Finset V}
    {Ω p Q R : EuclideanSpace ℂ (Config X)}
    {G O P : Matrix (Config X) (Config X) ℂ} {μ : ℝ}

theorem AgreesOn.trace_norm (h : AgreesOn J Ω p μ) :
    traceNorm (regionState Ω J - regionState p J) ≤ μ := by
  refine traceNorm_le_of_forall_contraction _ _ fun U hU ↦ ?_
  have hb := h _ (place_mem_supportedOperators U) ((norm_place_le U).trans hU)
  rw [conjTranspose_sub, (regionState_isHermitian J Ω).eq, (regionState_isHermitian J p).eq,
    Matrix.sub_mul, trace_sub]
  rwa [amplitude_apply, amplitude_apply, inner_place, inner_place] at hb

/-- Center the observable on the old marginal without moving its support. -/
noncomputable def centered (p : EuclideanSpace ℂ (Config X))
    (O : Matrix (Config X) (Config X) ℂ) :=
  O - amplitude p p O • (1 : Matrix (Config X) (Config X) ℂ)

theorem norm_centered (hp : ‖p‖ ≤ 1) (hO : ‖O‖ ≤ 1) : ‖centered p O‖ ≤ 2 := by
  have h₁ := (norm_amplitude_le hp hp O).trans hO
  have h₂ : ‖(1 : Matrix (Config X) (Config X) ℂ)‖ ≤ 1 :=
    CStarRing.norm_le_one_of_mem_unitary (one_mem _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  exact (add_le_add hO (mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one)).trans (by norm_num)

theorem RepresentsOn.centered (hc : RepresentsOn J P Ω 0) (hP : IsStarProjection P)
    (p : EuclideanSpace ℂ (Config X)) (hO : O ∈ supportedOperators X J) (hn : ‖O‖ ≤ 1) :
    P * TorusCover.centered p O * P = (amplitude Ω Ω O - amplitude p p O) • P := by
  have h := sub_eq_zero.mp (norm_le_zero_iff.mp (hc O hO hn))
  rw [TorusCover.centered, Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, hP.isIdempotentElem.eq, sub_smul]

variable {m ι κ : Type*} [Fintype m] [DecidableEq m] [Fintype ι] [Fintype κ]
    {M : ι → Matrix (Config X) (Config X) ℂ}
    {H : Matrix m m ℂ} {N : κ → Matrix m m ℂ} {U W : EuclideanSpace ℂ m}
    {T T' δ δ' a d e ε : ℝ} {s s' : ℝ≥0}

/-- Energy and marginal estimates for two complementary pairs of
seams. The hypothesis on the local test is a bound on the action of
its Gaussian average on R. -/
theorem Witness.marginal_comparison
    (h : Witness G M Q R T δ) (hr : Witness H N U W T' δ')
    (ha : 0 < a) (hd : 0 ≤ d) (hl : ∀ x ∈ spectrum ℝ H, -e ≤ a * x)
    (hz' : windowError (Fintype.card κ) T' δ' s' + response s' (d / a) < ‖⟪U, W⟫_ℂ‖)
    (hg : ∀ x ∈ spectrum ℝ G, x = e ∨ e + 2 * d ≤ x)
    (hz : isolationError (Fintype.card ι) T δ d s < ‖⟪Q, R⟫_ℂ‖)
    (hp : ‖p‖ ≤ 1) (hc : RepresentsOn J (1 - spectralProjectionGE G d) Ω 0)
    (hε : 0 ≤ ε) (q Δ : ℝ)
    (ht : ∀ O ∈ supportedOperators X J, ‖O‖ ≤ 1 → ∀ t : ℝ, |t| ≤ T →
      ‖toEuclideanLin (heisenbergEvolution G t
        (gaussianFilteredTerm q Δ G (centered p O))) R‖ ≤ ε) :
    let b := isolationError (Fintype.card ι) T δ d s
    let z := ‖⟪Q, R⟫_ℂ‖ - b
    z * (s : ℝ) * e ^ 2 ≤ 4 * b ∧
    traceNorm (regionState Ω J - regionState p J) ≤
      (ε + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * 2 + 2 * response s d) / z := by
  have hi := hr.isolation_of_reverse ha hd hl hz' hg
  have hP := (h.hermitian.isStarProjection_spectralProjectionGE d).one_sub
  refine ⟨h.energy_bound s hd hi hz.le, AgreesOn.trace_norm ?_⟩
  intro O hO hn
  rw [le_div_iff₀ (sub_pos.mpr hz)]
  refine (h.filtered_test s hd hi hε q Δ (hc.centered hP p hO hn) (ht O hO hn)).trans ?_
  have hb := norm_centered hp hn
  have := (response_pos s d).le
  gcongr

end TNLean.PEPS.TorusCover
