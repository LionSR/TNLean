/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.BoundarySDP.ApproximateCertificates
public import QICLean.Channel.BoundarySDP.Basic
public import QICLean.Channel.BoundarySDP.CanonicalSearch
public import QICLean.Channel.BoundarySDP.CertificateRounding
public import QICLean.Channel.BoundarySDP.CertificateSearch
public import QICLean.Channel.BoundarySDP.ErrorBudgets
public import QICLean.Channel.BoundarySDP.GramMeshes
public import QICLean.Channel.BoundarySDP.InputEncoding
public import QICLean.Channel.BoundarySDP.RationalCertificateTests
public import QICLean.Channel.BoundarySDP.RationalCoordinates
public import QICLean.Channel.BoundarySDP.RationalMatrixCodes
public import QICLean.Channel.BoundarySDP.RationalMatrixHeights
public import QICLean.Channel.BoundarySDP.RationalMatrixMeshes
public import QICLean.Channel.BoundarySDP.SearchCompleteness
public import QICLean.Channel.BoundarySDP.SearchCost
public import QICLean.Channel.BoundarySDP.SearchSoundness
public import QICLean.Channel.BoundarySDP.SemidefiniteRepair
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.LeadingResidual
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ViableLeadingBounds
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.RationalOutput
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ViableVector.CompressedSolutions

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

section LeadingVectorPrecision

variable {L q k : ℕ} [NeZero q] (h : ChainInteraction L q 1)
  (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
  (hL : 0 < L) (hq : 2 ≤ q) {E₀ Δ : ℝ} (hΔ : 0 < Δ)

include hh hhJ hL hq hΔ in
/-- A positive approximate solution of the compressed boundary program yields a physical
LVV viable vector.  If the compressed trace-norm error is `ε`, normalization and expansion
produce objective error `2 ‖Zᴴ H_L Z‖ ε` and additional boundary error `2 ε`.
The displayed precision condition places their combined contribution inside the exact
`Δ / 2028` margin of the viable-vector estimate. -/
theorem exists_leading_vector_of_approximate_compressed_boundary_solution
    (HL B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hsplit : h.hamiltonian = HL + B)
    (hHL : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) HL (interval L 0 k))
    (hBS : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B (interval L 0 (k - 1))ᶜ)
    (hBn : ‖B‖ ≤ 2 * L) {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ}) {S : Set (LeftBlockVector L q k)}
    {m n : ℕ} (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    {w : EuclideanSpace ℂ (Fin L → Fin q)}
    (hwx : WithLp.ofLp w ∘ (gluingCut L q k).symm =
      ((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x)
    (hwE : (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2))
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
    (hX : traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤
      ((Δ / 169) ^ 2) / (2 * L))
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
    (x₀ : Fin n) (τ σ : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ}
    (hτtrace : τ.trace = 1) (hσpsd : σ.PosSemidef)
    (hclose : traceNorm (σ - τ) ≤ ε)
    (hτenergy : (τ * (Zᴴ *
      (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z)).trace.re ≤
        (vecMulVec x (star x) *
          (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re)
    (hτboundary : traceNorm (compressedBoundaryLM Z τ - X) ≤
      ((Δ / 169) ^ 2) / (2 * L))
    (hprecision : 24 * L * ε ≤ Δ / 2028) :
    ∃ (ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
        ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
      (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) (μ : ℝ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (reindex
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ ∧
      traceNorm (partialTraceFirst ρ - X) ≤
        ((Δ / 169) ^ 2) / (2 * L) + 2 * ε ∧
      ‖u‖ = 1 ∧ ρ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u ∧
      (∀ (ν : ℝ) (z : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)),
        z ≠ 0 → ρ *ᵥ WithLp.ofLp z = (ν : ℂ) • WithLp.ofLp z → ν ≤ μ) ∧
      let P := reindex
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (spanProjection S)
      let v : EuclideanSpace ℂ (Fin L → Fin q) := WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘ gluingCut L q k)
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
  let Hleft := leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let K := Zᴴ * Hleft * Z
  let E := (vecMulVec x (star x) * Hleft).trace.re
  let η := ((Δ / 169) ^ 2) / (2 * L)
  obtain ⟨σ₀, hσ₀psd, hσ₀trace, hσ₀energy, hσ₀boundary⟩ :=
    exists_normalizedPositiveMatrix_approximate_program x₀ Z hZ τ σ K X E η ε
      hτtrace hσpsd hclose hτenergy hτboundary
  let ρ := Z * σ₀ * Zᴴ
  have hρpsd : ρ.PosSemidef := hσ₀psd.mul_mul_conjTranspose_same Z
  have htransport := isometricDensityExpansion_trace_and_energy Z hZ ρ σ₀ rfl Hleft
  have hρtrace : ρ.trace = 1 := htransport.1.symm.trans hσ₀trace
  have hρP : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ := by
    rw [← hZZ]
    change (Z * Zᴴ) * (Z * σ₀ * Zᴴ) = Z * σ₀ * Zᴴ
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Z Zᴴ (Z * σ₀),
      ← Matrix.mul_assoc Zᴴ Z σ₀, hZ, Matrix.one_mul]
  have hρboundary : traceNorm (partialTraceFirst ρ - X) ≤ η + 2 * ε := by
    rw [isometricDensityExpansion_boundary_distance Z ρ σ₀ rfl X]
    exact hσ₀boundary
  have hρenergy : (ρ * Hleft).trace.re ≤ E + 2 * ‖K‖ * ε := by
    rw [htransport.2]
    exact hσ₀energy
  obtain ⟨u, μ, hu, huρ, -, hmax⟩ := hρpsd.exists_unit_eigenvector_max_eigenvalue hρtrace
  have hnum : 2 * (2 * ‖K‖ * ε + ‖B‖ * (2 * ε)) ≤ 24 * L * ε := by
    have hKn : ‖K‖ ≤ ‖Hleft‖ := l2_opNorm_isometricCompression_le Z hZ Hleft
    have hε0 : 0 ≤ ε := (traceNorm_nonneg _).trans hclose
    have hHleft : ‖Hleft‖ ≤ 4 * L :=
      (h.leftObjective_norm_bounds hhJ HL B hsplit hHL hBn).2
    have hsum : ‖Hleft‖ + ‖B‖ ≤ 6 * L := by linarith only [hHleft, hBn]
    calc
      2 * (2 * ‖K‖ * ε + ‖B‖ * (2 * ε)) = 4 * (‖K‖ + ‖B‖) * ε := by ring
      _ ≤ 4 * (‖Hleft‖ + ‖B‖) * ε :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hKn le_rfl) (by norm_num)) hε0
      _ ≤ 24 * L * ε := by
        have hscaled : 4 * (‖Hleft‖ + ‖B‖) ≤ 24 * L := by linarith only [hsum]
        exact mul_le_mul_of_nonneg_right hscaled hε0
  have herr : 2 * (2 * ‖K‖ * ε + ‖B‖ * (2 * ε)) ≤ Δ / 2028 :=
    hnum.trans hprecision
  have hbounds := h.leading_bounds_of_approximate_boundary_solution hh hhJ hL hq hΔ
    HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX herr hρpsd hρtrace hρP
    hρboundary hρenergy u μ hu huρ hmax
  have hbase : 2 * (6 * (Δ / 169) + ‖B‖ *
      (2 * (((Δ / 169) ^ 2) / (2 * L)))) ≤ 14 * (Δ / 169) := by
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hΔ4 : Δ ≤ 4 := by
      simpa only [mul_one] using h.gap_le_four_mul_of_range_one hh hhJ hL hq hΩ hgap hspan
    have hcr : 2 * (Δ / 169) ^ 2 ≤ Δ / 169 := by
      linarith only [mul_nonneg hΔ.le (sub_nonneg.mpr hΔ4), hΔ]
    have hBτ : ‖B‖ * (2 * (((Δ / 169) ^ 2) / (2 * L))) ≤
        2 * (Δ / 169) ^ 2 := by
      calc
        ‖B‖ * (2 * (((Δ / 169) ^ 2) / (2 * L))) ≤
            (2 * L) * (2 * (((Δ / 169) ^ 2) / (2 * L))) :=
          mul_le_mul_of_nonneg_right hBn (by positivity)
        _ = 2 * (Δ / 169) ^ 2 := by field_simp [hL0]
    linarith only [hBτ, hcr]
  have htotal : 2 * (6 * (Δ / 169) + 2 * ‖K‖ * ε + ‖B‖ *
      (2 * (((Δ / 169) ^ 2) / (2 * L)) + 2 * ε)) ≤
      14 * (Δ / 169) + 24 * L * ε := by
    calc
      2 * (6 * (Δ / 169) + 2 * ‖K‖ * ε + ‖B‖ *
          (2 * (((Δ / 169) ^ 2) / (2 * L)) + 2 * ε)) =
          2 * (6 * (Δ / 169) + ‖B‖ *
            (2 * (((Δ / 169) ^ 2) / (2 * L)))) +
            2 * (2 * ‖K‖ * ε + ‖B‖ * (2 * ε)) := by ring
      _ ≤ 14 * (Δ / 169) + 24 * L * ε := add_le_add hbase hnum
  refine ⟨ρ, u, μ, hρpsd, hρtrace, hρP, hρboundary, hu, huρ, hmax, ?_⟩
  dsimp only
  refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2.1,
    hbounds.2.2.2.2.1, hbounds.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · have hsharp := hbounds.2.2.2.2.2.2.1
    calc
      _ ≤ E₀ + 2 * (6 * (Δ / 169) + 2 * ‖K‖ * ε + ‖B‖ *
          (2 * (((Δ / 169) ^ 2) / (2 * L)) + 2 * ε)) := hsharp
      _ ≤ E₀ + (14 * (Δ / 169) + 24 * L * ε) := add_le_add le_rfl htotal
      _ = E₀ + 14 * (Δ / 169) + 24 * L * ε := by ring
  · have hsharp := hbounds.2.2.2.2.2.2.2.1
    have := div_le_div_of_nonneg_right htotal hΔ.le
    linarith only [hsharp, this]
  · have hsharp := hbounds.2.2.2.2.2.2.2.2
    have hhalf : 6 * (Δ / 169) + 2 * ‖K‖ * ε + ‖B‖ *
        (2 * (((Δ / 169) ^ 2) / (2 * L)) + 2 * ε) ≤
        7 * (Δ / 169) + 12 * L * ε := by
      linarith only [htotal]
    have := div_le_div_of_nonneg_right hhalf hΔ.le
    linarith only [hsharp, this]
  · have hsharp := hbounds.2.2.2.2.2.2.2.2
    have hdeficit : 6 * (Δ / 169) + 2 * ‖K‖ * ε + ‖B‖ *
        (2 * (((Δ / 169) ^ 2) / (2 * L)) + 2 * ε) ≤ Δ / 24 := by
      linarith only [htotal, hprecision]
    have hratio := div_le_div_of_nonneg_right hdeficit hΔ.le
    have heq : (Δ / 24) / Δ = (1 : ℝ) / 24 := by
      field_simp [ne_of_gt hΔ]
    rw [heq] at hratio
    linarith only [hsharp, hratio]

end LeadingVectorPrecision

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
    (hu'P : (reindex
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u' =
      WithLp.ofLp u')
    (hE : (⟪WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
            gluingCut L q k),
        toEuclideanLin h.hamiltonian (WithLp.toLp 2
          ((((1 : Matrix (CutLeft L q k × CutSite L q k)
            (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
              gluingCut L q k))⟫_ℂ).re ≤
        E₀ + 14 * (Δ / 169) + 24 * L * ε)
    (ha : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
          gluingCut L q k)⟫_ℂ‖)
    (hdist : ‖u' - u‖ ≤ ζ)
    (hprecision : 24 * L * ε + 4 * L * ζ ≤ Δ / 2028) :
    let v' := WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u') ∘
          gluingCut L q k)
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
  have hEreserve : (⟪WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
            gluingCut L q k),
        toEuclideanLin h.hamiltonian (WithLp.toLp 2
          ((((1 : Matrix (CutLeft L q k × CutSite L q k)
            (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
              gluingCut L q k))⟫_ℂ).re ≤ E₀ + Δ / 12 - 4 * L * ζ := by
    rw [hmargin] at hprecision
    linarith only [hE, hprecision]
  have hareserve : 1 - 1 / 12 + ζ ≤ ‖⟪Γ, WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
          gluingCut L q k)⟫_ℂ‖ := by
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
    (hu'P : (reindex
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u' =
      WithLp.ofLp u')
    (hE : (⟪WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
            gluingCut L q k),
        toEuclideanLin h.hamiltonian (WithLp.toLp 2
          ((((1 : Matrix (CutLeft L q k × CutSite L q k)
            (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
              gluingCut L q k))⟫_ℂ).re ≤
        E₀ + 14 * (Δ / 169) + 24 * L * ε)
    (ha : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘
          gluingCut L q k)⟫_ℂ‖)
    (hres : ‖toEuclideanLin ρ u' - (μ : ℂ) • u'‖ ≤ (11 / 24) * ζ)
    (hprecision : 24 * L * ε + 4 * L * ζ ≤ Δ / 2028) :
    let v' := WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u') ∘
          gluingCut L q k)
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
  have hEθ : (⟪WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp (c • u)) ∘
            gluingCut L q k),
        toEuclideanLin h.hamiltonian (WithLp.toLp 2
          ((((1 : Matrix (CutLeft L q k × CutSite L q k)
            (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp (c • u)) ∘
              gluingCut L q k))⟫_ℂ).re ≤
        E₀ + 14 * (Δ / 169) + 24 * L * ε := by
    rw [show c = Complex.exp (θ * Complex.I) from rfl, hinv.1]
    exact hE
  have haθ : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp (c • u)) ∘
          gluingCut L q k)⟫_ℂ‖ := by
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
    (hZZ : Z * Zᴴ = (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k)))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))
    (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1)
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (hunit : ‖WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ
          WithLp.ofLp (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z))) ∘ gluingCut L q k)‖ = 1)
    (hoverlap : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤
      ‖⟪Γ, WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ
            WithLp.ofLp (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z))) ∘
              gluingCut L q k)⟫_ℂ‖) :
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

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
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
    {m n : ℕ} (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    {w : EuclideanSpace ℂ (Fin L → Fin q)}
    (hwx : WithLp.ofLp w ∘ (gluingCut L q k).symm =
      ((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x)
    (hwE : (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2))
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
    (hX : traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤
      ((Δ / 169) ^ 2) / (2 * L))
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
    (x₀ : Fin n) (τ σ : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ}
    (hτtrace : τ.trace = 1) (hσpsd : σ.PosSemidef)
    (hclose : traceNorm (σ - τ) ≤ ε)
    (hτenergy : (τ * (Zᴴ *
      (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z)).trace.re ≤
        (vecMulVec x (star x) *
          (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re)
    (hτboundary : traceNorm (compressedBoundaryLM Z τ - X) ≤
      ((Δ / 169) ^ 2) / (2 * L))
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
      let v₀ := WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ
            WithLp.ofLp (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z₀))) ∘ gluingCut L q k)
      ‖v₀‖ = 1 ∧
      1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤ ‖⟪Γ, v₀⟫_ℂ‖ ∧
      (∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 →
        ‖toEuclideanLin σ₀ z - (μ : ℂ) • z‖ ≤ 11 * Δ / (389376 * L) →
        let u' := WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)
        let v' := WithLp.toLp 2
          ((((1 : Matrix (CutLeft L q k × CutSite L q k)
            (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u') ∘
              gluingCut L q k)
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
          let v' := WithLp.toLp 2
            ((((1 : Matrix (CutLeft L q k × CutSite L q k)
              (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u') ∘
                gluingCut L q k)
          ‖z‖ = 1 ∧ ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
            (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
            1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖ := by
  let ζ := Δ / (16224 * L)
  have hζ : ζ ≤ Δ / (16224 * L) := le_rfl
  have hcombined : 24 * L * ε + 4 * L * ζ ≤ Δ / 2028 :=
    density_and_vector_precision_of_separate_bounds hL hε hζ
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hζ0 : 0 ≤ ζ := (div_pos hΔ (mul_pos (by norm_num) hLreal)).le
  have hdensity : 24 * L * ε ≤ Δ / 2028 := by
    calc
      24 * L * ε ≤ 24 * L * ε + 4 * L * ζ :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hLreal.le) hζ0)
      _ ≤ Δ / 2028 := hcombined
  obtain ⟨ρ, u, μ, hρ, hρtr, hρP, -, hu, huρ, -, hbounds⟩ :=
    h.exists_leading_vector_of_approximate_compressed_boundary_solution hh hhJ hL hq hΔ
      HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ hZZ x₀ τ σ
      hτtrace hσpsd hclose hτenergy hτboundary hdensity
  dsimp only at hbounds
  rcases hbounds with ⟨-, huP, hvunit, -, -, -, hE, ha, -, hμ⟩
  let σ₀ := Zᴴ * ρ * Z
  have hσ₀ : σ₀.PosSemidef := hρ.conjTranspose_mul_mul_same Z
  have hρQ : (Z * Zᴴ) * ρ = ρ := by rw [hZZ]; exact hρP
  have hρright : ρ * (Z * Zᴴ) = ρ := by
    have hh := congrArg Matrix.conjTranspose hρQ
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.isHermitian.eq] using hh
  have hρexpand : ρ = Z * σ₀ * Zᴴ := by
    calc
      ρ = (Z * Zᴴ) * ρ * (Z * Zᴴ) := by rw [hρQ, hρright]
      _ = Z * σ₀ * Zᴴ := by simp only [σ₀, Matrix.mul_assoc]
  have hσ₀tr : σ₀.trace = 1 := by
    have ht := isometricDensityExpansion_trace_and_energy Z hZ ρ σ₀ hρexpand
      (1 : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
        ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
    exact ht.1.trans hρtr
  let z₀ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Zᴴ *ᵥ WithLp.ofLp u)
  have hcoords := isometricDensityExpansion_eigenvector_coordinates
    Z hZ ρ σ₀ hρexpand u (μ : ℂ) (by rw [hZZ]; exact huP) huρ
  have hz₀ : ‖z₀‖ = 1 := hcoords.1.trans hu
  have hZz₀ : WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z₀) = u := hcoords.2.1
  have hz₀eig : σ₀ *ᵥ WithLp.ofLp z₀ = (μ : ℂ) • WithLp.ofLp z₀ := hcoords.2.2
  have hv₀unit : ‖WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ
          WithLp.ofLp (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z₀))) ∘ gluingCut L q k)‖ = 1 := by
    rw [hZz₀]
    exact hvunit
  have hv₀overlap : 1 - (14 * (Δ / 169) + 24 * L * ε) / Δ ≤
      ‖⟪Γ, WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ
            WithLp.ofLp (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z₀))) ∘
              gluingCut L q k)⟫_ℂ‖ := by
    rw [hZz₀]
    exact ha
  have hcertificate : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 →
      ‖toEuclideanLin σ₀ z - (μ : ℂ) • z‖ ≤ 11 * Δ / (389376 * L) →
      let u' := WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)
      let v' := WithLp.toLp 2
        ((((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u') ∘
            gluingCut L q k)
      ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
        (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
        1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖ := by
    intro z hz hres
    let u' : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m) :=
      WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)
    have hu' : ‖u'‖ = 1 := by
      rw [show ‖u'‖ = ‖z‖ from Matrix.norm_toLp_mulVec_of_isometry Z hZ z, hz]
    have hu'P : (reindex
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u' =
          WithLp.ofLp u' := by
      rw [← hZZ]
      change (Z * Zᴴ) *ᵥ (Z *ᵥ WithLp.ofLp z) = Z *ᵥ WithLp.ofLp z
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hZ, Matrix.mul_one]
    have hresambient : ‖toEuclideanLin ρ u' - (μ : ℂ) • u'‖ ≤
        11 * Δ / (389376 * L) := by
      rw [show ‖toEuclideanLin ρ u' - (μ : ℂ) • u'‖ =
        ‖WithLp.toLp 2
          (ρ *ᵥ (Z *ᵥ WithLp.ofLp z) - (μ : ℂ) • (Z *ᵥ WithLp.ofLp z))‖ from rfl,
        isometricDensityExpansion_eigenresidual_norm Z hZ ρ σ₀ hρexpand z (μ : ℂ)]
      exact hres
    have hres' : ‖toEuclideanLin ρ u' - (μ : ℂ) • u'‖ ≤ (11 / 24) * ζ :=
      residual_precision_of_lvv_vector_tolerance hL hresambient
    exact h.nearby_glued_vector_viable_of_density_and_vector_residual hh hhJ hL hq hΔ hΩ hgap hspan
      W hW hρ hρtr u u' hu hu' huρ hμ hu'P hE ha hres' hcombined
  refine ⟨σ₀, ρ, u, z₀, μ, hσ₀, hσ₀tr, hρexpand, hρ, hρtr, hu, huρ, hμ,
    hz₀, hz₀eig, hZz₀, hv₀unit, hv₀overlap, hcertificate, ?_⟩
  let η := 11 * Δ / (778752 * L)
  have hη : 0 < η := by
    exact div_pos (mul_pos (by norm_num) hΔ) (mul_pos (by norm_num) hLreal)
  let P : EuclideanSpace ℂ (Fin n) → Prop := fun z ↦
    let u' := WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)
    let v' := WithLp.toLp 2
      ((((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u') ∘
          gluingCut L q k)
    ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
      (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖
  have hcert : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 →
      ‖toEuclideanLin σ₀ z - (μ : ℂ) • z‖ ≤ 2 * η → P z := by
    intro z hz hres
    apply hcertificate z hz
    calc
      _ ≤ 2 * η := hres
      _ = 11 * Δ / (389376 * L) := by
        dsimp only [η]
        field_simp [ne_of_gt hLreal]
        ring
  simpa only [η, P] using
    (Matrix.PosSemidef.exists_basisVector_scaled_power_of_residual_certificate
      (by have := x₀.isLt; omega : 0 < n) hσ₀ hσ₀tr hz₀ hz₀eig hμ hη P hcert)

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
/-- Rational-output form of the finite-precision LVV leading-vector step.
From an approximate compressed density at the standard trace-norm precision, it extracts
the exact compressed leading coordinates and returns a compact rational MPS family that
is directly `1/12`-viable.  Its coefficient height retains the mesh-independent support
coordinate radius, whose polynomial control is the remaining runtime issue. -/
theorem exists_rationalViableMPSData_of_approximate_density
    (S : Finset (LeftBlockVector L q k)) {b Hv : ℕ}
    (hS : ∀ u : S, RationalLeftOpenMPSRepresentationOfHeight Hv b u.val)
    {m n : ℕ} (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    {w : EuclideanSpace ℂ (Fin L → Fin q)}
    (hwx : WithLp.ofLp w ∘ (gluingCut L q k).symm =
      ((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x)
    (hwE : (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2))
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
    (hX : traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤
      ((Δ / 169) ^ 2) / (2 * L))
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))
    (x₀ : Fin n) (τ σ : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ}
    (hτtrace : τ.trace = 1) (hσpsd : σ.PosSemidef)
    (hclose : traceNorm (σ - τ) ≤ ε)
    (hτenergy : (τ * (Zᴴ *
      (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z)).trace.re ≤
        (vecMulVec x (star x) *
          (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re)
    (hτboundary : traceNorm (compressedBoundaryLM Z τ - X) ≤
      ((Δ / 169) ^ 2) / (2 * L))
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
      HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ hZZ x₀ τ σ
      hτtrace hσpsd hclose hτenergy hτboundary hε
  exact exists_rationalSpanViableMPSData_of_leadingCoordinates hL hΔ hε S hS hΩ
    Z hZ hZZ z₀ hz₀ W hW hv₀unit hv₀overlap

end PowerIteration

end ManyBody.ChainInteraction
