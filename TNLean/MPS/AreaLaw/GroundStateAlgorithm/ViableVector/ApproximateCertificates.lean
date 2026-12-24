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
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundarySDP.ErrorBudgets
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.FiniteBoundarySelection
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ViableVector.CompressedSolutions

/-!
# Approximate semidefinite certificates and uniform coordinate soundness

Approximate positivity, trace, and boundary constraints are repaired at explicit cost.
The resulting density determines viable vectors and rational matrix product families, and
rational approximations of the fixed coordinate, objective, and boundary matrices transfer
checked certificates to physical viable vectors. Support coordinates admit a zero-error
certificate whenever the exact boundary problem has a feasible witness.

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

section ApproximateCertificates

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
/-- The error-budget theorem with an additional auxiliary-trace allowance.  A
certificate with trace budget `η + eη` incurs the extra boundary error `eη`; this is the
form needed for certificates obtained by finite rational search, and at `eη = 0` recovers
the zero-slack certificate budget. -/
theorem exists_viable_vector_of_approx_sdp_error_budget_with_trace_slack
    {S : Set (LeftBlockVector L q k)}
    {m n : ℕ} [Nonempty (Fin n)] [Nonempty (CutSite L q k × Fin m)]
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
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
    {κ ε εb δ eK eη : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
      (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X
      (((Δ / 169) ^ 2) / (2 * L) + eη)
      ((vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re + eK) κ ε εb δ A P N)
    (heη : 0 ≤ eη)
    (hbudget : 2 * ((4 * L * (κ + 2 * n * ε) + eK) +
      2 * L * ((eη + 2 * Fintype.card (CutSite L q k × Fin m) * εb + δ) +
        (κ + 2 * n * ε))) ≤ Δ / 2028) :
    ∃ v : EuclideanSpace ℂ (Fin L → Fin q),
      ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
      (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  classical
  let Hleft := leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let K := Zᴴ * Hleft * Z
  let η := ((Δ / 169) ^ 2) / (2 * L)
  let repair := κ + 2 * n * ε
  let boundaryError := eη + 2 * Fintype.card (CutSite L q k × Fin m) * εb + δ + repair
  obtain ⟨σ, hσ, hσtrace, _hclose, hσboundary, hσenergy⟩ := hcert.exists_density hZ
  have hrepair0 : 0 ≤ repair := by
    dsimp only [repair]
    have hκ0 : 0 ≤ κ := (abs_nonneg _).trans hcert.htrace
    exact add_nonneg hκ0 (mul_nonneg (by positivity) hcert.hε)
  have hboundaryError0 : 0 ≤ boundaryError := by
    dsimp only [boundaryError]
    have hδ0 : 0 ≤ δ := (traceNorm_nonneg _).trans hcert.hresidual
    exact add_nonneg
      (add_nonneg (add_nonneg heη (mul_nonneg (by positivity) hcert.hεb)) hδ0)
      hrepair0
  have hHleft : ‖Hleft‖ ≤ 4 * L :=
    (h.leftObjective_norm_bounds hhJ HL B hsplit hHL hBn).2
  have hKn : ‖K‖ ≤ 4 * L :=
    (l2_opNorm_isometricCompression_le Z hZ Hleft).trans hHleft
  have hnum : 2 * ((eK + ‖K‖ * repair) + ‖B‖ * boundaryError) ≤
      2 * ((eK + 4 * L * repair) + 2 * L * boundaryError) := by
    gcongr
  have herr : 2 * ((eK + ‖K‖ * repair) + ‖B‖ * boundaryError) ≤ Δ / 2028 :=
    hnum.trans (by
      convert hbudget using 1
      simp only [repair, boundaryError]
      ring)
  apply h.exists_viable_vector_of_compressed_boundary_solution_with_slack hh hhJ hL hq hΔ
    HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ hZZ σ hσ hσtrace
    (ξ := eK + ‖K‖ * repair) (δ := boundaryError)
  · simpa only [K, Hleft, repair, add_assoc] using hσenergy
  · simpa only [η, boundaryError, repair, add_assoc] using hσboundary
  · exact herr

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
/-- A repaired approximate semidefinite certificate produces rational span-combination
coefficients whose column family is directly `(1 / 12)`-viable once the sharp
leading-vector deficit and the rationalization reserve fit the target.
The statement includes the auxiliary trace slack used by the executable rational search.
It is the certificate-level rational-output step of LVV13, `algo53.tex`, lines 493--527. -/
theorem exists_rationalSpanColumnFamily_of_approx_sdp_error_budget_with_trace_slack
    (S : Finset (LeftBlockVector L q k))
    {m n : ℕ} [Nonempty (Fin n)] [Nonempty (CutSite L q k × Fin m)]
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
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
    {κ ε εb δ eK eη ξrat : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
      (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X
      (((Δ / 169) ^ 2) / (2 * L) + eη)
      ((vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re + eK) κ ε εb δ A P N)
    (hleading : let repair := κ + 2 * n * ε
      let boundaryError := eη + 2 * Fintype.card (CutSite L q k × Fin m) * εb + δ + repair
      let K := Zᴴ * (leftCutOperator k HL ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
      2 * ((eK + ‖K‖ * repair) + ‖B‖ * boundaryError) ≤ Δ / 2028)
    (hξrat : 0 < ξrat) (hξrat1 : ξrat < 1)
    (hrational : let repair := κ + 2 * n * ε
      let boundaryError := eη + 2 * Fintype.card (CutSite L q k × Fin m) * εb + δ + repair
      let K := Zᴴ * (leftCutOperator k HL ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
      2 * (6 * (Δ / 169) + (eK + ‖K‖ * repair) + ‖B‖ *
        (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ + 2 * ξrat ≤ 1 / 12) :
    ∃ R : ℝ, 0 ≤ R ∧
      let A₀ := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := ξrat / (1 + A₀)
      ∃ c : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (c j a s)) ∧
        IsViable Γ (1 / 12) (spanColumnFamily S m c : Set (LeftBlockVector L q k)) := by
  classical
  let Hleft := leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let K := Zᴴ * Hleft * Z
  let η := ((Δ / 169) ^ 2) / (2 * L)
  let repair := κ + 2 * n * ε
  let boundaryError := eη + 2 * Fintype.card (CutSite L q k × Fin m) * εb + δ + repair
  obtain ⟨σ, hσ, hσtrace, _hclose, hσboundary, hσenergy⟩ := hcert.exists_density hZ
  apply h.exists_rationalSpanColumnFamily_of_compressed_boundary_solution_with_slack hh hhJ
    hL hq hΔ HL B hsplit hHL hBS hBn hΩ hgap hspan S W hW x hwx hwE X hX Z hZ hZZ
    σ hσ hσtrace (hξrat := hξrat) (hξrat1 := hξrat1)
    (ξ := eK + ‖K‖ * repair) (δ := boundaryError)
  · simpa only [K, Hleft, repair, add_assoc] using hσenergy
  · simpa only [η, boundaryError, repair, add_assoc] using hσboundary
  · simpa only [K, Hleft, repair, boundaryError] using hleading
  · simpa only [K, Hleft, repair, boundaryError] using hrational

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
/-- A certificate checked entirely against rational approximations of the coordinate
map, compressed objective, and boundary center transfers to the exact physical data and
produces the LVV viable vector.  The hypotheses use the canonical fixed-data meshes and
the explicit coordinate-map trace allowance. -/
theorem exists_viable_vector_of_rational_fixed_data_sdp_certificate
    {S : Set (LeftBlockVector L q k)}
    {m n : ℕ} [Nonempty (Fin n)] [Nonempty (CutSite L q k × Fin m)]
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    {w : EuclideanSpace ℂ (Fin L → Fin q)}
    (hwx : WithLp.ofLp w ∘ (gluingCut L q k).symm =
      ((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x)
    (hwE : (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2))
    (X QX : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
    (hX : traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤
      ((Δ / 169) ^ 2) / (2 * L))
    (Z QZ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
    (QK : Matrix (Fin n) (Fin n) ℂ)
    {κ ε εb δ θZ θK θX : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy QZ QK QX
      (((Δ / 169) ^ 2) / (2 * L))
      ((vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) κ ε εb δ A P N)
    (hZclose : ∀ i j, ‖(Z - QZ) i j‖ ≤ θZ)
    (hKclose : ∀ i j,
      ‖((Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) - QK)
        i j‖ ≤ θK)
    (hXclose : ∀ i j, ‖(X - QX) i j‖ ≤ θX)
    (hθZ : 0 ≤ θZ)
    (hκbound : κ ≤ Δ / (129792 * L))
    (hεbound : 2 * n * ε ≤ Δ / (129792 * L))
    (hεbbound : 2 * Fintype.card (CutSite L q k × Fin m) * εb ≤
      Δ / (129792 * L))
    (hδbound : δ ≤ Δ / (129792 * L))
    (hθKbound : θK ≤ rationalObjectiveApproximationTarget n
      (approxSDPDensityEntryBound n κ ε) Δ)
    (hθXbound : θX ≤ rationalBoundaryCenterApproximationTarget L
      (Fintype.card (CutSite L q k × Fin m)) Δ)
    (hθZbound : (Fintype.card (CutSite L q k × Fin m) : ℝ) ^ 2 *
      (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ *
        approxSDPDensityEntryBound n κ ε * (2 + θZ)) ≤ Δ / (64896 * L)) :
    ∃ v : EuclideanSpace ℂ (Fin L → Fin q),
      ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
      (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  let C := approxSDPDensityEntryBound n κ ε
  let eK := (n : ℝ) ^ 2 * C * θK
  let eX := (Fintype.card (CutSite L q k × Fin m) : ℝ) ^ 2 * θX
  let ω := (Fintype.card (CutSite L q k × Fin m) : ℝ) ^ 2 *
    (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))
  have hfixed := hcert.of_fixed_data_approximation hKclose hXclose
  have hexact := hfixed.of_coordinate_approximation hZ hθZ hZclose
  have hbudget : 2 * ((4 * L * (κ + 2 * n * ε) + eK) +
      2 * L * ((((2 * Fintype.card (CutSite L q k × Fin m) * εb + δ) + eX) + ω) +
        (κ + 2 * n * ε))) ≤ Δ / 2028 := by
    have hC : 0 ≤ approxSDPDensityEntryBound n κ ε := by
      unfold approxSDPDensityEntryBound
      exact add_nonneg
        (mul_nonneg (Nat.cast_nonneg n) (gramCertificateBound_pos _).le) hcert.hε
    apply fullyApproxSDP_errors_fit_lvv_margin_of_fixed_data_meshes hL hΔ.le
      hC hκbound hεbound hεbbound hδbound hθKbound hθXbound
    simpa only [ω, C] using hθZbound
  apply h.exists_viable_vector_of_approx_sdp_error_budget_with_trace_slack hh hhJ hL hq hΔ
    HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ hZZ (eη := 0)
    (by simpa only [add_zero] using hexact) le_rfl
  simpa only [C, eK, eX, ω, zero_add, add_assoc] using hbudget

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
/-- A fully approximate feasible compressed SDP certificate, expressed by the unified
feasibility predicate and the a priori support-size tolerances, yields the physical LVV
viable vector. -/
theorem exists_viable_vector_of_uniform_approx_sdp_feasible
    (S : Finset (LeftBlockVector L q k))
    {m n : ℕ} [Nonempty (Fin n)] [Nonempty (CutSite L q k × Fin m)]
    (hn : n ≤ S.card * m)
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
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
    {κ ε εb δ : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
      (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X
      (((Δ / 169) ^ 2) / (2 * L))
      ((vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) κ ε εb δ A P N)
    (hκbound : κ ≤ Δ / (64896 * L))
    (hεbound : ε ≤ Δ / ((129792 : ℝ) * L * (S.card * m)))
    (hεbbound : εb ≤ Δ / ((129792 : ℝ) * L * (q * m)))
    (hδbound : δ ≤ Δ / (64896 * L)) :
    ∃ v : EuclideanSpace ℂ (Fin L → Fin q),
      ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule (S : Set (LeftBlockVector L q k)) ∧
      (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  classical
  have hnpos : 0 < n := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_pos_iff.mpr (show Nonempty (Fin n) from inferInstance))
  let r := Fintype.card (CutSite L q k × Fin m)
  have hrpos : 0 < r := Fintype.card_pos_iff.mpr inferInstance
  have hr : r ≤ q * m := by
    simpa only [r, Fintype.card_prod, Fintype.card_fin] using
      Nat.mul_le_mul (card_cutSite_le (L := L) (k := k) (by omega : 1 ≤ q))
        (Nat.le_refl m)
  obtain ⟨hεrealized, hεbrealized⟩ := fullyApproxSDP_scaled_errors_of_order_bounds
    hL hnpos hrpos hn hr hcert.hε hcert.hεb
    (by simpa only [Nat.cast_mul] using hεbound)
    (by simpa only [Nat.cast_mul] using hεbbound)
  have hbudget := fullyApproxSDP_errors_fit_lvv_margin hL hκbound hεrealized hεbrealized hδbound
  apply h.exists_viable_vector_of_approx_sdp_error_budget_with_trace_slack hh hhJ hL hq hΔ
    HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ hZZ (eK := 0) (eη := 0)
    (by simpa only [add_zero] using hcert) le_rfl
  simpa only [r, add_zero, zero_add] using hbudget

end ApproximateCertificates

end ManyBody.ChainInteraction

namespace TNLean.MPS.AreaLaw

/-- A normalized vector in the retained support also supplies an exact feasible point
in its compressed boundary coordinates.  Thus the coordinate system used by the
finite-precision soundness theorem is not merely sound: its zero-error feasible set is
nonempty. -/
theorem exists_boundary_coordinates_with_zero_error_sdp_certificate
    {L q k : ℕ} [NeZero q] (HL : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (S : Finset (LeftBlockVector L q k)) {m : ℕ}
    [Nonempty (CutSite L q k × Fin m)]
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    (hxnorm : ‖WithLp.toLp 2 x‖ = 1)
    (hxP : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x = x)
    {X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hXHermitian : X.IsHermitian) {η : ℝ}
    (hX : traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤ η) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n))
      (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
      (A : Matrix (Fin n) (Fin n) ℂ)
      (P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ),
      0 < n ∧ n ≤ S.card * m ∧ Zᴴ * Z = 1 ∧
      Z * Zᴴ = reindex
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ) ∧
      IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
        (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X η
        ((vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) 0 0 0 0 A P N := by
  classical
  obtain ⟨n, Z, A, hnpos, hn, hZ, hZZ, hA, hAtrace, hρexpand⟩ :=
    exists_boundarySupportedVectorDensityCompression S m x hxnorm hxP
  have hnonempty : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by
    simpa only [Fintype.card_fin] using hnpos)
  let _ : Nonempty (Fin n) := hnonempty
  let ρ := vecMulVec x (star x)
  let K := Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
  let E := (ρ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re
  have hboundary : traceNorm (compressedBoundaryLM Z A - X) ≤ η := by
    rw [← isometricDensityExpansion_boundary_distance Z ρ A (by
      simpa only [ρ] using hρexpand) X]
    simpa only [ρ] using hX
  have henergy : (A * K).trace.re ≤ E := by
    have ht := isometricDensityExpansion_trace_and_energy Z hZ ρ A (by
      simpa only [ρ] using hρexpand)
      (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
    exact le_of_eq (by simpa only [K, E] using congrArg Complex.re ht.2.symm)
  obtain ⟨P, N, hcert⟩ :=
    exists_allSpectralApproxCompressedBoundarySDPFeasibleAtEnergy_zero
      Z K X hXHermitian hA hAtrace hboundary henergy
  exact ⟨n, hnonempty, Z, A, P, N, hnpos, hn, hZ, hZZ,
    by simpa only [K, E, ρ] using hcert⟩

end TNLean.MPS.AreaLaw

namespace ManyBody.ChainInteraction

open TNLean.MPS.AreaLaw

/-- A normalized supported glued vector determines positive-dimensional compressed
coordinates containing an exact zero-error SDP certificate and in which every uniformly
accurate certificate is physically sound.  Thus the numerical solver need only return
matrices in the nonempty coordinate problem constructed here; it does not need to supply
or certify the support isometry itself. -/
theorem exists_boundary_coordinates_with_uniform_approx_sdp_soundness
    {L q k : ℕ} [NeZero q] (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ 1) (hL : 0 < L) (hq : 2 ≤ q)
    {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (HL B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hsplit : h.hamiltonian = HL + B)
    (hHL : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) HL (interval L 0 k))
    (hBS : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B (interval L 0 (k - 1))ᶜ)
    (hBn : ‖B‖ ≤ 2 * L) {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
    (S : Finset (LeftBlockVector L q k))
    {m : ℕ} [Nonempty (CutSite L q k × Fin m)]
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    (hxnorm : ‖WithLp.toLp 2 x‖ = 1)
    (hxP : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x = x)
    {w : EuclideanSpace ℂ (Fin L → Fin q)}
    (hwx : WithLp.ofLp w ∘ (gluingCut L q k).symm =
      ((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x)
    (hwE : (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2))
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
    (hXHermitian : X.IsHermitian)
    (hX : traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤
      ((Δ / 169) ^ 2) / (2 * L)) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n))
      (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
      (A₀ : Matrix (Fin n) (Fin n) ℂ)
      (P₀ N₀ : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ),
      0 < n ∧ n ≤ S.card * m ∧ Zᴴ * Z = 1 ∧
      Z * Zᴴ = reindex
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
            (interval_mono (le_refl 0) (Nat.sub_le k 1)))
        (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ) ∧
      IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
        (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X
        (((Δ / 169) ^ 2) / (2 * L))
        ((vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) 0 0 0 0 A₀ P₀ N₀ ∧
      ∀ {κ ε εb δ : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
        {P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ},
        IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
          (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X
          (((Δ / 169) ^ 2) / (2 * L))
          ((vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
            (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) κ ε εb δ A P N →
        κ ≤ Δ / (64896 * L) →
        ε ≤ Δ / ((129792 : ℝ) * L * (S.card * m)) →
        εb ≤ Δ / ((129792 : ℝ) * L * (q * m)) →
        δ ≤ Δ / (64896 * L) →
        ∃ v : EuclideanSpace ℂ (Fin L → Fin q),
          ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule (S : Set (LeftBlockVector L q k)) ∧
          (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
          1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  obtain ⟨n, hnonempty, Z, A₀, P₀, N₀, hnpos, hn, hZ, hZZ, hzero⟩ :=
    exists_boundary_coordinates_with_zero_error_sdp_certificate HL S x hxnorm hxP hXHermitian hX
  let _ : Nonempty (Fin n) := hnonempty
  refine ⟨n, hnonempty, Z, A₀, P₀, N₀, hnpos, hn, hZ, hZZ, hzero, ?_⟩
  intro κ ε εb δ A P N hcert hκbound hεbound hεbbound hδbound
  exact h.exists_viable_vector_of_uniform_approx_sdp_feasible hh hhJ hL hq hΔ
    HL B hsplit hHL hBS hBn hΩ hgap hspan S hn W hW x hwx hwE X hX Z hZ hZZ
    hcert hκbound hεbound hεbbound hδbound

end ManyBody.ChainInteraction
