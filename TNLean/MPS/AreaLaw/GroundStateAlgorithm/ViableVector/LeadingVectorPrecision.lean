/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.SpanEncodings
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.LeadingResidual
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ViableLeadingBounds
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.RationalOutput
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ViableVector.CompressedSolutions
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound
import QICLean.Spectral.Filter.DensityPowerIteration
import QICLean.Spectral.LowEnergy.DominantEigenvector
import QICLean.Analysis.Isometry.IsometricDomainExtension
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Spectral.Eigenvalue.DominantEigenvectorUniqueness
import QICLean.Analysis.Isometry.FramePerturbation

/-!
# Precision bounds and coordinate-start power iteration for compressed leading vectors

Trace-norm accuracy of a compressed density and norm or residual accuracy of its
leading vector determine explicit physical energy and ground-state overlap bounds.
Normalized coordinate-start powers of an approximate compressed density supply
a viable physical vector at an explicit polynomial iteration count.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, equation `eq:conv`,
lines 472–478, Lemmas `l:leading` and `l:within`, lines 493–515, and Claim `c:2`,
lines 520–527.

**Scope restriction (physical viability applications):** The size-trimming viability
conclusions for physical chains assume `0 < L` and `2 ≤ q`, as recorded in
`docs/paper-gaps/lvv13_nontrivial_chain.tex`, and use the library's
uniform cut bound rather than the sharper AKLV dependence; see
`docs/paper-gaps/lvv13_constant_bond.tex`. Taking the union over actual bond dimensions
avoids extending a bond isometry beyond the dimension of the right physical space.
The boundary nets use the corrected matrix-space exponent recorded in
https://sirui-lu.com/QICLean/paper-gaps/lvv13_trace_norm_net.pdf.
-/

@[expose] public section

open Matrix BoundarySDP
open scoped InnerProductSpace ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace ChainInteraction interval interval_mono)

namespace ManyBody.ChainInteraction

open TNLean.MPS.AreaLaw

/-- The density precision `ε` and compressed-vector precision `ζ` share the unused LVV
margin.  Under `24 L ε + 4 L ζ ≤ Δ / 2028`, the numerical physical vector retains the
original energy, overlap, normalization, and left-support conclusions. -/
theorem nearby_glued_vector_viable_of_density_and_vector_precision
    {L q k m : ℕ} [NeZero q] (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
    (hL : 0 < L) (hq : 2 ≤ q) {E₀ Δ ε ζ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {S : Set (LeftBlockVector L q k)}
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (u u' : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m))
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hu'P : (cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u' =
      WithLp.ofLp u')
    (hE : (⟪gluedVector W u,
        toEuclideanLin h.hamiltonian (gluedVector W u)⟫_ℂ).re ≤
        E₀ + 14 * (Δ / 169) + 24 * L * ε)
    (ha : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, gluedVector W u⟫_ℂ‖)
    (hdist : ‖u' - u‖ ≤ ζ)
    (hprecision : 24 * L * ε + 4 * L * ζ ≤ Δ / 2028) :
    let v' := gluedVector W u'
    ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
      (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖ := by
  have hΔ4 : Δ ≤ 4 := by
    simpa only [mul_one] using h.gap_le_four_mul_of_range_one hh hhJ hL hq hΩ hgap hspan
  have hζ0 : 0 ≤ ζ := (norm_nonneg (u' - u)).trans hdist
  have hΔL : Δ * ζ ≤ 4 * L * ζ := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith only [hΔ4, hL1, hζ0]
  have hmargin : Δ / 2028 = Δ / 12 - 14 * (Δ / 169) := by ring
  have hEreserve : (⟪gluedVector W u,
        toEuclideanLin h.hamiltonian (gluedVector W u)⟫_ℂ).re ≤ E₀ + Δ / 12 - 4 * L * ζ := by
    rw [hmargin] at hprecision
    linarith only [hE, hprecision]
  have hareserve : 1 - 1 / 12 + ζ ≤ ‖⟪Γ, gluedVector W u⟫_ℂ‖ := by
    rw [hmargin] at hprecision
    have hscaled : 24 * L * ε + Δ * ζ ≤ Δ / 12 - 14 * (Δ / 169) :=
      by linarith only [hΔL, hprecision]
    apply ha.trans'
    field_simp [ne_of_gt hΔ]
    linarith only [hscaled, hΔ]
  exact h.nearby_glued_vector_viable_bounds hhJ hΩ W hW u u' hu hu' hu'P
    hEreserve hareserve hdist

/-- A normalized numerical vector may be supplied by an eigensolver through its
residual rather than through an a priori distance to the exact leading vector.  At
the LVV spectral separation `μ ≥ 23 / 24`, residual at most `11 ζ / 24` gives the
same physical viability conclusion. -/
theorem nearby_glued_vector_viable_of_density_and_vector_residual
    {L q k m : ℕ} [NeZero q] (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
    (hL : 0 < L) (hq : 2 ≤ q) {E₀ Δ ε ζ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {S : Set (LeftBlockVector L q k)}
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    {ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (u u' : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m))
    {μ : ℝ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (huρ : ρ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u)
    (hμ : 23 / 24 ≤ μ)
    (hu'P : (cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u' =
      WithLp.ofLp u')
    (hE : (⟪gluedVector W u,
        toEuclideanLin h.hamiltonian (gluedVector W u)⟫_ℂ).re ≤
        E₀ + 14 * (Δ / 169) + 24 * L * ε)
    (ha : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, gluedVector W u⟫_ℂ‖)
    (hres : ‖toEuclideanLin ρ u' - (μ : ℂ) • u'‖ ≤ (11 / 24) * ζ)
    (hprecision : 24 * L * ε + 4 * L * ζ ≤ Δ / 2028) :
    let v' := gluedVector W u'
    ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
      (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖ := by
  have hζ : 0 ≤ ζ := by
    have hscaled : 0 ≤ (11 / 24) * ζ := (norm_nonneg _).trans hres
    nlinarith only [hscaled]
  obtain ⟨θ, hθ⟩ := Matrix.PosSemidef.exists_phase_distance_le_of_residual_le
    hρ hρtr hu hu' huρ hμ hζ hres
  let c := Complex.exp (θ * Complex.I)
  have hc : ‖c‖ = 1 := by
    dsimp only [c]
    rw [Complex.norm_exp]
    norm_num
  have hcu : ‖c • u‖ = 1 := by rw [norm_smul, hc, hu, one_mul]
  have hinv := gluedVector_phase_invariants W u θ h.hamiltonian Γ
  have hEθ : (⟪gluedVector W (c • u),
        toEuclideanLin h.hamiltonian (gluedVector W (c • u))⟫_ℂ).re ≤
        E₀ + 14 * (Δ / 169) + 24 * L * ε := by
    rw [show c = Complex.exp (θ * Complex.I) from rfl, hinv.1]
    exact hE
  have haθ : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, gluedVector W (c • u)⟫_ℂ‖ := by
    rw [show c = Complex.exp (θ * Complex.I) from rfl, hinv.2]
    exact ha
  exact h.nearby_glued_vector_viable_of_density_and_vector_precision hh hhJ hL hq hΔ hΩ hgap hspan
    W hW (c • u) u' hcu hu' hu'P hEθ haθ hθ hprecision

end ManyBody.ChainInteraction

namespace TNLean.MPS.AreaLaw

/-- Splitting the unused LVV margin equally between the density approximation and the
compressed leading-vector approximation gives explicit independent precision targets.
Thus it suffices to solve the compressed density problem to trace-norm error
`Δ / (97344 L)` and the compressed vector problem to Hilbert-space error
`Δ / (16224 L)`. -/
theorem density_and_vector_precision_of_separate_bounds {L : ℕ} (hL : 0 < L)
    {Δ ε ζ : ℝ} (hε : ε ≤ Δ / (97344 * L)) (hζ : ζ ≤ Δ / (16224 * L)) :
    24 * L * ε + 4 * L * ζ ≤ Δ / 2028 := by
  have hLreal : 0 < (L : ℝ) := by exact_mod_cast hL
  have hεscaled : 24 * L * ε ≤ Δ / 4056 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4056)).2
    have hε' := (le_div_iff₀ (mul_pos (by norm_num) hLreal)).1 hε
    linarith only [hε']
  have hζscaled : 4 * L * ζ ≤ Δ / 4056 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4056)).2
    have hζ' := (le_div_iff₀ (mul_pos (by norm_num) hLreal)).1 hζ
    linarith only [hζ']
  linarith only [hεscaled, hζscaled]

/-- The same density precision leaves exactly half of the unused LVV overlap margin for
rationalizing the support columns.  With rationalization parameter `ξ = 1 / 8112`, the
exact leading-vector error and the additional `2ξ` remain within the target `1 / 12`.
This is the budget needed by the rational column construction following LVV13,
`algo53.tex`, lines 493--527. -/
theorem density_and_rationalization_overlap_budget {L : ℕ} (hL : 0 < L)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : ε ≤ Δ / (97344 * L)) :
    (14 * (Δ / 169) + 24 * L * ε) / Δ + 2 * (1 / 8112) ≤ 1 / 12 := by
  have hLreal : 0 < (L : ℝ) := by exact_mod_cast hL
  have hεscaled : 24 * L * ε ≤ Δ / 4056 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4056)).2
    have hε' := (le_div_iff₀ (mul_pos (by norm_num) hLreal)).1 hε
    linarith only [hε']
  have hratio : (24 * L * ε) / Δ ≤ 1 / 4056 := by
    apply (div_le_iff₀ hΔ).2
    nlinarith only [hεscaled]
  rw [add_div]
  have hbase : (14 * (Δ / 169)) / Δ = 14 / 169 := by
    field_simp [ne_of_gt hΔ]
  rw [hbase]
  norm_num at hratio ⊢
  linarith only [hratio]

/-- An exact leading vector in compressed coordinates, together with the standard LVV
density precision, yields compact rational MPS data that is directly `1/12`-viable.
The rationalization share is fixed to `ξ = 1/8112`; its mesh is chosen after the
mesh-independent support-coordinate radius.  This connects the leading-vector theorem
to the rational output representation of LVV13, `algo53.tex`, lines 493--527. -/
theorem exists_rationalSpanViableMPSData_of_leadingCoordinates
    {L q k : ℕ} [NeZero q] (hL : 0 < L) {Δ ε : ℝ} (hΔ : 0 < Δ)
    (hε : ε ≤ Δ / (97344 * L))
    (S : Finset (LeftBlockVector L q k)) {m n b Hv : ℕ}
    (hS : ∀ u : S, RationalLeftOpenMPSRepresentationOfHeight Hv b u.val)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ : ‖Γ‖ = 1)
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = cutSpanProjection (S : Set (LeftBlockVector L q k)) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))
    (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1)
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (hunit : ‖gluedVector W (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z))‖ = 1)
    (hoverlap : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤
      ‖⟪Γ, gluedVector W (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z))⟫_ℂ‖) :
    ∃ R : ℝ, 0 ≤ R ∧
      let A := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := (1 / 8112 : ℝ) / (1 + A)
      ∃ c : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (c j a s)) ∧
        Nonempty (RationalSpanViableMPSDataOfHeight
          (rationalBoundedMatrixGridHeight R mesh) Hv Γ (n * m) b
          (1 / 12) S (spanColumnFamily S m c)) := by
  let u := WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)
  have hu : ‖physicalRightApply W (gluingLeftCoordinates L q k m u)‖ = 1 := by
    rw [physicalRightApply_gluingLeftCoordinates]
    exact hunit
  have ha : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤
      ‖⟪physicalRightApply W (gluingLeftCoordinates L q k m u), Γ⟫_ℂ‖ := by
    rw [physicalRightApply_gluingLeftCoordinates, norm_inner_symm]
    exact hoverlap
  exact exists_rationalSpanViableMPSData_of_mulVec_atTarget S hS hΓ
    (by norm_num : (0 : ℝ) < 1 / 8112) (by norm_num : (1 : ℝ) / 8112 < 1)
    (density_and_rationalization_overlap_budget hL hΔ hε) Z hZ hZZ z hz W hW hu ha

end TNLean.MPS.AreaLaw

namespace ManyBody.ChainInteraction

open TNLean.MPS.AreaLaw

section PowerIteration

variable {L q k : ℕ} [NeZero q] (h : ChainInteraction L q 1)
  (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
  (hL : 0 < L) (hq : 2 ≤ q) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
  (HL B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
  (hsplit : h.hamiltonian = HL + B)
  (hHL : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) HL (interval L 0 k))
  (hBS : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B (interval L 0 (k - 1))ᶜ)
  (hBn : ‖B‖ ≤ 2 * L) {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
  (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
  (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
  {m n : ℕ} (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
  (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ) {w : EuclideanSpace ℂ (Fin L → Fin q)}
  (hwx : WithLp.ofLp w ∘ (gluingCut L q k).symm =
    ((1 : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x)
  (hwE : (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2))
  (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
  (hX : traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤ ((Δ / 169) ^ 2) / (2 * L))
  (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ) (hZ : Zᴴ * Z = 1)
  (x₀ : Fin n) (τ σ : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ}
  (hτtrace : τ.trace = 1) (hσpsd : σ.PosSemidef)
  (hclose : traceNorm (σ - τ) ≤ ε)
  (hτenergy : (τ * (Zᴴ *
    (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z)).trace.re ≤
      (vecMulVec x (star x) *
        (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re)
  (hτboundary : traceNorm (compressedBoundaryLM Z τ - X) ≤
    ((Δ / 169) ^ 2) / (2 * L))

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan hW hwx hwE hX hZ x₀
  hτtrace hσpsd hclose hτenergy hτboundary

/-- A positive approximate solution of the compressed boundary program yields a physical
LVV viable vector.  If the compressed trace-norm error is `ε`, normalization and expansion
produce objective error `2 ‖Zᴴ H_L Z‖ ε` and additional boundary error `2 ε`.
The displayed precision condition places their combined contribution inside the exact
`Δ / 2028` margin of the viable-vector estimate. -/
theorem exists_leading_vector_of_approximate_compressed_boundary_solution
    {S : Set (LeftBlockVector L q k)}
    (hZZ : Z * Zᴴ = cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
    (hprecision : 24 * L * ε ≤ Δ / 2028) :
    ∃ (σ₀ : Matrix (Fin n) (Fin n) ℂ)
      (ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
        ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
      (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m))
      (z₀ : EuclideanSpace ℂ (Fin n)) (μ : ℝ),
      σ₀.PosSemidef ∧ σ₀.trace = 1 ∧ ρ = Z * σ₀ * Zᴴ ∧
      ‖z₀‖ = 1 ∧ σ₀ *ᵥ WithLp.ofLp z₀ = (μ : ℂ) • WithLp.ofLp z₀ ∧
      WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z₀) = u ∧
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ ∧
      traceNorm (partialTraceFirst ρ - X) ≤
        ((Δ / 169) ^ 2) / (2 * L) + 2 * ε ∧
      ‖u‖ = 1 ∧ ρ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u ∧
      (∀ (ν : ℝ) (z : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)),
        z ≠ 0 → ρ *ᵥ WithLp.ofLp z = (ν : ℂ) • WithLp.ofLp z → ν ≤ μ) ∧
      let P := cutSpanProjection S
      let v : EuclideanSpace ℂ (Fin L → Fin q) := gluedVector W u
      1 / 2 < μ ∧ (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u = WithLp.ofLp u ∧
        ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
        (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
        1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ ∧
        (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤
          E₀ + 14 * (Δ / 169) + 24 * L * ε ∧
        1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, v⟫_ℂ‖ ∧
        1 - (7 * (Δ / 169) + 12 * L * ε) / Δ ≤ μ ∧
        23 / 24 ≤ μ := by
  classical
  obtain ⟨σ₀, hσ₀, hσ₀trace, hσ₀energy, hσ₀boundary⟩ :=
    exists_normalizedPositiveMatrix_approximate_program x₀ Z hZ τ σ _ X _ _ ε
      hτtrace hσpsd hclose hτenergy hτboundary
  have hε : 0 ≤ ε := (traceNorm_nonneg _).trans hclose
  have hK := mul_le_mul_of_nonneg_right ((l2_opNorm_isometricCompression_le Z hZ _).trans
    (h.leftObjective_norm_bounds (k := k) (m := m) hhJ HL B hsplit hHL hBn).2) hε
  have hB := mul_le_mul_of_nonneg_right hBn hε
  obtain ⟨u, z, μ, hρtrace, hρP, hu, huρ, hmax, hz, hzσ, hZz, hμ, huP, hv, hvS, hvE, hvo,
      hvE', hvo', hμ'⟩ :=
    h.exists_leading_coordinates_of_compressed_boundary_solution_with_slack hh hhJ hL hq hΔ
      HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ hZZ σ₀ hσ₀ hσ₀trace
      hσ₀energy hσ₀boundary (by linarith only [hK, hB, hprecision])
  have hbase := two_mul_deficit_add_boundary_le hL hΔ
    (by simpa only [mul_one] using h.gap_le_four_mul_of_range_one hh hhJ hL hq hΩ hgap hspan) hBn
  refine ⟨σ₀, _, u, z, μ, hσ₀, hσ₀trace, rfl, hz, hzσ, hZz, hσ₀.mul_mul_conjTranspose_same Z,
    hρtrace, hρP, ?_, hu, huρ, hmax, hμ, huP, hv, hvS, hvE, hvo, ?_,
    (sub_le_sub_left (div_le_div_of_nonneg_right ?_ hΔ.le) _).trans hvo',
    (sub_le_sub_left (div_le_div_of_nonneg_right ?_ hΔ.le) _).trans hμ', ?_⟩
  · rwa [isometricDensityExpansion_boundary_distance Z _ σ₀ rfl X]
  · linarith only [hvE', hbase, hK, hB]
  · linarith only [hbase, hK, hB]
  · linarith only [hbase, hK, hB]
  · refine le_trans ?_ hμ'
    rw [le_sub_comm, div_le_iff₀ hΔ]
    linarith only [hbase, hK, hB, hprecision]

/-- Finite-precision form of the LVV leading-vector step.  A positive
compressed density approximation at trace-norm precision `Δ / (97344 L)` determines
an exact dominant eigenpair, including its normalized compressed-coordinate vector
and isometric reconstruction.  Every normalized numerical vector for the resulting
compressed density whose residual is at most `11 Δ / (389376 L)` then gives a physical
viable vector with the original LVV energy and overlap bounds.  Isometric expansion
preserves its norm and residual and places it in the retained support.  The theorem also
constructs such a vector by the normalized coordinate-start power method at the explicit
polynomial iteration count `ceil (n / (11 Δ / (778752 L))²)`. -/
theorem exists_viable_vector_of_approximate_density_and_eigenresidual
    {S : Set (LeftBlockVector L q k)}
    (hZZ : Z * Zᴴ = cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
    (hε : ε ≤ Δ / (97344 * L)) :
    ∃ (σ₀ : Matrix (Fin n) (Fin n) ℂ)
      (ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
        ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
      (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m))
      (z₀ : EuclideanSpace ℂ (Fin n)) (μ : ℝ),
      σ₀.PosSemidef ∧ σ₀.trace = 1 ∧ ρ = Z * σ₀ * Zᴴ ∧
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ‖u‖ = 1 ∧
      ρ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u ∧ 23 / 24 ≤ μ ∧
      ‖z₀‖ = 1 ∧ σ₀ *ᵥ WithLp.ofLp z₀ = (μ : ℂ) • WithLp.ofLp z₀ ∧
      WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z₀) = u ∧
      let v₀ := gluedVector W (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z₀))
      ‖v₀‖ = 1 ∧
      1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, v₀⟫_ℂ‖ ∧
      (∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 →
        ‖toEuclideanLin σ₀ z - (μ : ℂ) • z‖ ≤ 11 * Δ / (389376 * L) →
        let u' := WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)
        let v' := gluedVector W u'
        ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
          (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
          1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖) ∧
      let η := 11 * Δ / (778752 * L)
      let t := ⌈(n : ℝ) / η ^ 2⌉₊
      ∃ i : Fin n,
        let e := EuclideanSpace.basisFun (Fin n) ℂ i
        let K := ((μ : ℂ)⁻¹ • σ₀) ^ t
        toEuclideanLin K e ≠ 0 ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
          let z := c • (‖toEuclideanLin K e‖⁻¹ : ℂ) • toEuclideanLin K e
          let u' := WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)
          let v' := gluedVector W u'
          ‖z‖ = 1 ∧ ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
            (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
            1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖ := by
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hcombined := density_and_vector_precision_of_separate_bounds (Δ := Δ) hL hε le_rfl
  obtain ⟨σ₀, ρ, u, z₀, μ, hσ₀, hσ₀tr, hρexpand, hz₀, hz₀eig, hZz₀, hρ, hρtr, -, -, hu, huρ, -,
      -, -, hv, -, -, -, hE, ha, -, hμ⟩ :=
    h.exists_leading_vector_of_approximate_compressed_boundary_solution hh hhJ hL hq hΔ
      HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ x₀ τ σ
      hτtrace hσpsd hclose hτenergy hτboundary hZZ
      ((le_add_of_nonneg_right (by positivity)).trans hcombined)
  let P : EuclideanSpace ℂ (Fin n) → Prop := fun z ↦
    let v' := gluedVector W (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z))
    ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
      (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧ 1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖
  have hcert : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 →
      ‖toEuclideanLin σ₀ z - (μ : ℂ) • z‖ ≤ 11 * Δ / (389376 * L) → P z := by
    intro z hz hres
    refine h.nearby_glued_vector_viable_of_density_and_vector_residual hh hhJ hL hq hΔ hΩ hgap hspan
      W hW hρ hρtr u _ hu ((Matrix.norm_toLp_mulVec_of_isometry Z hZ z).trans hz) huρ hμ ?_ hE ha
      (residual_precision_of_lvv_vector_tolerance hL (le_of_eq_of_le
        (isometricDensityExpansion_eigenresidual_norm Z hZ ρ σ₀ hρexpand z (μ : ℂ)) hres)) hcombined
    rw [← hZZ]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hZ, Matrix.mul_one]
  exact ⟨σ₀, ρ, u, z₀, μ, hσ₀, hσ₀tr, hρexpand, hρ, hρtr, hu, huρ, hμ, hz₀, hz₀eig, hZz₀,
    by rwa [hZz₀], by rwa [hZz₀], hcert,
    Matrix.PosSemidef.exists_basisVector_scaled_power_of_residual_certificate x₀.pos hσ₀ hσ₀tr
      hz₀ hz₀eig hμ (by positivity) P
      fun z hz hres ↦ hcert z hz (hres.trans_eq (by field_simp; ring))⟩

/-- Rational-output form of the finite-precision LVV leading-vector step.
From an approximate compressed density at the standard trace-norm precision, it extracts
the exact compressed leading coordinates and returns a compact rational MPS family that
is directly `1/12`-viable.  Its coefficient height retains the mesh-independent support
coordinate radius, whose polynomial control is the remaining runtime issue. -/
theorem exists_rationalViableMPSData_of_approximate_density
    (S : Finset (LeftBlockVector L q k)) {b Hv : ℕ}
    (hS : ∀ u : S, RationalLeftOpenMPSRepresentationOfHeight Hv b u.val)
    (hZZ : Z * Zᴴ = cutSpanProjection (S : Set (LeftBlockVector L q k)) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))
    (hε : ε ≤ Δ / (97344 * L)) :
    ∃ R : ℝ, 0 ≤ R ∧
      let A := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := (1 / 8112 : ℝ) / (1 + A)
      ∃ c : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (c j a s)) ∧
        Nonempty (RationalSpanViableMPSDataOfHeight
          (rationalBoundedMatrixGridHeight R mesh) Hv Γ (n * m) b
          (1 / 12) S (spanColumnFamily S m c)) := by
  obtain ⟨σ₀, ρ, u, z₀, μ, hσ₀, hσ₀tr, hρexpand, hρ, hρtr, hu, huρ, hμ,
      hz₀, hz₀eig, hZz₀, hv₀unit, hv₀overlap, hcertificate, hpower⟩ :=
    h.exists_viable_vector_of_approximate_density_and_eigenresidual hh hhJ hL hq hΔ
      HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ x₀ τ σ
      hτtrace hσpsd hclose hτenergy hτboundary hZZ hε
  exact exists_rationalSpanViableMPSData_of_leadingCoordinates hL hΔ hε S hS hΩ
    Z hZ hZZ z₀ hz₀ W hW hv₀unit hv₀overlap

end PowerIteration

end ManyBody.ChainInteraction
