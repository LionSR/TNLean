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
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ViableVector.ApproximateCertificates

/-!
# Viability from finite rational certificate search

A returned rational certificate gives a viable physical vector when its approximation
errors fit the available spectral margin. Canonical approximation thresholds leave a
specified overlap reserve for rationalizing the selected columns, producing rational
viable matrix product data, while explicit coordinate-map encodings incur an ambient
exponential bit-size lower bound.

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

namespace TNLean.MPS.AreaLaw

/-- The canonical approximate-certificate thresholds leave enough of the sharp LVV
overlap margin to rationalize the selected columns with parameter `1 / 16224`.
For normalized range-one chains the required gap bound `Δ ≤ 4` follows from the
Hamiltonian norm estimate. -/
theorem canonical_search_rationalization_overlap_budget
    {L n r : ℕ} (hL : 0 < L) {Δ κ ε εb δ eη eK : ℝ}
    (hΔ : 0 < Δ) (hΔ₄ : Δ ≤ 4)
    (hκ : κ ≤ Δ / (129792 * L))
    (hε : 2 * n * ε ≤ Δ / (129792 * L))
    (hεb : 2 * r * εb ≤ Δ / (129792 * L))
    (hδ : δ ≤ Δ / (259584 * L))
    (heη : eη ≤ Δ / (259584 * L))
    (heK : eK ≤ Δ / 16224) :
    let repair := κ + 2 * n * ε
    let boundaryError := eη + 2 * r * εb + δ + repair
    2 * (6 * (Δ / 169) + (4 * L * repair + eK) +
      2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ +
        2 * (1 / 16224) ≤ 1 / 12 := by
  let repair := κ + 2 * n * ε
  let boundaryError := eη + 2 * r * εb + δ + repair
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hcr : 2 * (Δ / 169) ^ 2 ≤ Δ / 169 := by
    linarith only [mul_nonneg hΔ.le (sub_nonneg.mpr hΔ₄), hΔ]
  have hbase : 2 * (6 * (Δ / 169) +
      2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)))) ≤ 14 * (Δ / 169) := by
    have heq : 2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L))) =
        2 * (Δ / 169) ^ 2 := by field_simp [hL0]
    rw [heq]
    linarith only [hcr]
  have herr := fullyApproxSDP_errors_with_trace_energy_slack_fit_rationalization_margin
    hL hκ hε hεb hδ heη heK
  have htotal : 2 * (6 * (Δ / 169) + (4 * L * repair + eK) +
      2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) ≤
      14 * (Δ / 169) + Δ / 2704 := by
    calc
      2 * (6 * (Δ / 169) + (4 * L * repair + eK) +
          2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) =
          2 * (6 * (Δ / 169) +
            2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)))) +
          2 * ((4 * L * repair + eK) + 2 * L * boundaryError) := by ring
      _ ≤ 14 * (Δ / 169) + Δ / 2704 := add_le_add hbase (by
        simpa only [repair, boundaryError, add_assoc] using herr)
  have hleft : (2 * (6 * (Δ / 169) + (4 * L * repair + eK) +
      2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError))) / Δ ≤
      (14 * (Δ / 169) + Δ / 2704) / Δ :=
    div_le_div_of_nonneg_right htotal hΔ.le
  have hright : (14 * (Δ / 169) + Δ / 2704) / Δ +
      2 * (1 / 16224) = 1 / 12 := by
    field_simp [ne_of_gt hΔ]
    ring
  calc
    2 * (6 * (Δ / 169) + (4 * L * repair + eK) +
        2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ +
        2 * (1 / 16224) ≤
        (14 * (Δ / 169) + Δ / 2704) / Δ + 2 * (1 / 16224) :=
      add_le_add_left hleft _
    _ = 1 / 12 := hright

/-- Combined LVV margin and rationalization overlap estimates for the canonical
rational-search thresholds, connecting the energy and boundary rounding tolerances
to the `Δ / 2028` error margin and the `1 / 12` viability budget. -/
private theorem canonical_rational_search_lvv_margin
    {L n : ℕ} [Nonempty (Fin n)] {Δ : ℝ} (hL : 0 < L) (hΔ : 0 < Δ)
    {η E κ ε εb δ ρ : ℚ} {θZ θK θX : ℝ} {K : Matrix (Fin n) (Fin n) ℂ}
    (cLeft r : ℕ) (eBase : ℝ)
    (hρ : 0 < ρ) (hε : 0 ≤ (ε : ℝ)) (hδ : 0 ≤ (δ : ℝ))
    (hθZ : 0 < θZ) (hθX : 0 < θX)
    (hκfit : (((κ + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (hεfit : 2 * n * (((ε + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (hεbfit : 2 * r * (((εb + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (heηfit : (((η + ρ : ℚ) : ℝ)) - ((Δ / 169) ^ 2) / (2 * L) ≤ Δ / (259584 * L))
    (heKfit : let C := approxSDPDensityEntryBound n (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
      max ((E : ℝ) + ‖K‖ * (ρ : ℝ) + (n : ℝ) ^ 2 * C * θK) 0 + (ρ : ℝ) - eBase +
        (n : ℝ) ^ 2 * C * θK ≤ Δ / 16224)
    (hδfit : let C := approxSDPDensityEntryBound n (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
      (r : ℝ) ^ 2 * ((δ : ℝ) + 3 * (ρ : ℝ) + (((r : ℝ) ^ 2 + 1) * θX) +
        ((r : ℝ) ^ 2 + 1) * (cLeft * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))) ≤
        Δ / (259584 * L)) :
    let Et := rationalApproxDataEnergyThreshold n E κ ε ρ K θK
    let Dt := rationalApproxDataBoundaryThreshold cLeft n r δ κ ε ρ θZ θX
    let C := approxSDPDensityEntryBound n (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
    let repair := (((κ + ρ : ℚ) : ℝ)) + 2 * n * (((ε + ρ : ℚ) : ℝ))
    let eK := (Et : ℝ) - eBase + (n : ℝ) ^ 2 * C * θK
    let dErr := ((((r : ℚ) ^ 2 * Dt : ℚ) : ℝ)) + (r : ℝ) ^ 2 * θX +
      (r : ℝ) ^ 2 * (cLeft * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))
    let bErr := (((η + ρ : ℚ) : ℝ)) - ((Δ / 169) ^ 2) / (2 * L) +
      2 * r * (((εb + ρ : ℚ) : ℝ)) + dErr + repair
    2 * (4 * (L : ℝ) * repair + eK + 2 * (L : ℝ) * bErr) ≤ Δ / 2028 ∧
    (Δ ≤ 4 →
      2 * (6 * (Δ / 169) + (4 * (L : ℝ) * repair + eK) +
        2 * (L : ℝ) * (2 * (((Δ / 169) ^ 2) / (2 * L)) + bErr)) / Δ +
          2 * (1 / 16224) ≤ 1 / 12) := by
  have heKfit' := (rationalApproxDataEnergyThreshold_sub_add_error_le_max n E κ ε ρ K θK eBase
    (by exact_mod_cast hρ)).trans heKfit
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  have hρreal : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  have hεplus : 0 ≤ (((ε + ρ : ℚ) : ℝ)) := by norm_num only [Rat.cast_add]; positivity
  have hCpos : 0 < approxSDPDensityEntryBound n
      (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ)) :=
    approxSDPDensityEntryBound_pos hn hεplus
  have hboundaryNonneg : 0 ≤ (δ : ℝ) + 2 * (ρ : ℝ) + (r : ℝ) ^ 2 * θX +
      (r : ℝ) ^ 2 * (cLeft * (n : ℝ) ^ 2 * θZ *
        approxSDPDensityEntryBound n (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ)) * (2 + θZ)) := by
    positivity
  have hδfit' := (rationalApproxDataBoundaryTotalError_le cLeft n r δ κ ε ρ θZ θX
    (by exact_mod_cast hρ) hboundaryNonneg).trans hδfit
  exact ⟨fullyApproxSDP_errors_with_trace_energy_slack_fit_lvv_margin
      hL hΔ.le hκfit hεfit hεbfit hδfit' heηfit heKfit',
    fun hΔ₄ ↦ canonical_search_rationalization_overlap_budget
      hL hΔ hΔ₄ hκfit hεfit hεbfit hδfit' heηfit heKfit'⟩

end TNLean.MPS.AreaLaw

namespace ManyBody.ChainInteraction

open TNLean.MPS.AreaLaw

section RationalSearch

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
/-- A code returned by the executable rational search yields the physical LVV viable
vector once its exact-data error budget fits the available margin.  The differences
between the rational trace and energy thresholds and their physical targets are charged
as `eη` and `eK`. -/
theorem exists_viable_vector_of_rational_search_result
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
    (gridη gridκ gridε gridεb gridω : ℚ)
    (QZ : RationalRectMatrixCode
      ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n))
    (QK : RationalRectMatrixCode (Fin n) (Fin n))
    (QX : RationalRectMatrixCode
      (CutSite L q k × Fin m) (CutSite L q k × Fin m))
    (εA₀ εb₀ η E κ ε εb δ ζ ζA ζP ζN : ℚ)
    {c : RationalCertificateCode (CutSite L q k × Fin m) n}
    (hfind : searchRationalCertificateCodeGridOfTolerances
      gridη gridκ gridε gridεb gridω QZ QK QX
      εA₀ εb₀ η E κ ε εb δ ζ ζA ζP ζN = some c)
    {θZ θK θX : ℝ} (hθZ : 0 ≤ θZ)
    (hZclose : ∀ i j, ‖(Z - QZ.decode) i j‖ ≤ θZ)
    (hKclose : ∀ i j,
      ‖((Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) -
        QK.decode) i j‖ ≤ θK)
    (hXclose : ∀ i j, ‖(X - QX.decode) i j‖ ≤ θX)
    (heη : 0 ≤ (η : ℝ) - ((Δ / 169) ^ 2) / (2 * L))
    (hbudget : let r := Fintype.card (CutSite L q k × Fin m)
      let C := approxSDPDensityEntryBound n (κ : ℝ) (ε : ℝ)
      let eη := (η : ℝ) - ((Δ / 169) ^ 2) / (2 * L)
      let eK := (E : ℝ) -
        (vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re + (n : ℝ) ^ 2 * C * θK
      let δ' := (δ : ℝ) + (r : ℝ) ^ 2 * θX +
        (r : ℝ) ^ 2 *
          (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))
      2 * ((4 * L * ((κ : ℝ) + 2 * n * (ε : ℝ)) + eK) +
        2 * L * ((eη + 2 * r * (εb : ℝ) + δ') +
          ((κ : ℝ) + 2 * n * (ε : ℝ)))) ≤ Δ / 2028) :
    ∃ v : EuclideanSpace ℂ (Fin L → Fin q),
      ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
      (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  let K := Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
  let Ephys := (vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
    (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re
  let r := Fintype.card (CutSite L q k × Fin m)
  let C := approxSDPDensityEntryBound n (κ : ℝ) (ε : ℝ)
  let eη := (η : ℝ) - ((Δ / 169) ^ 2) / (2 * L)
  let eK := (E : ℝ) - Ephys + (n : ℝ) ^ 2 * C * θK
  let δ' := (δ : ℝ) + (r : ℝ) ^ 2 * θX +
    (r : ℝ) ^ 2 *
      (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))
  have hexact := searchRationalCertificateCodeGridOfTolerances_exact_data_sdp_sound
    gridη gridκ gridε gridεb gridω QZ QK QX
    εA₀ εb₀ η E κ ε εb δ ζ ζA ζP ζN hfind Z K X hZ hθZ
    hZclose (by simpa only [K] using hKclose) hXclose
  have hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z K X
      (((Δ / 169) ^ 2) / (2 * L) + eη) (Ephys + eK)
      (κ : ℝ) (ε : ℝ) (εb : ℝ) δ'
      c.1.decode c.2.1.decode c.2.2.1.decode := by
    convert hexact using 1 <;> dsimp [eη, eK, Ephys, δ', r, C] <;> ring
  apply h.exists_viable_vector_of_approx_sdp_error_budget_with_trace_slack hh hhJ
    hL hq hΔ HL B hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX Z hZ hZZ hcert
  · exact heη
  · simpa only [eη, eK, Ephys, δ', r, C, K] using hbudget

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
/-- A code returned by the executable rational certificate search directly produces
rational span-combination coefficients whose column family is `(1 / 12)`-viable.
Besides the ordinary repaired-certificate margin, the sharp overlap budget reserves
`2 * ξrat` for rationalizing the physical left columns.
This is the executable rational-output step of LVV13, `algo53.tex`, lines 493--527. -/
theorem exists_rationalSpanColumnFamily_of_rational_search_result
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
    (gridη gridκ gridε gridεb gridω : ℚ)
    (QZ : RationalRectMatrixCode
      ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n))
    (QK : RationalRectMatrixCode (Fin n) (Fin n))
    (QX : RationalRectMatrixCode
      (CutSite L q k × Fin m) (CutSite L q k × Fin m))
    (εA₀ εb₀ η E κ ε εb δ ζ ζA ζP ζN : ℚ)
    {c : RationalCertificateCode (CutSite L q k × Fin m) n}
    (hfind : searchRationalCertificateCodeGridOfTolerances
      gridη gridκ gridε gridεb gridω QZ QK QX
      εA₀ εb₀ η E κ ε εb δ ζ ζA ζP ζN = some c)
    {θZ θK θX ξrat : ℝ} (hθZ : 0 ≤ θZ)
    (hZclose : ∀ i j, ‖(Z - QZ.decode) i j‖ ≤ θZ)
    (hKclose : ∀ i j,
      ‖((Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) -
        QK.decode) i j‖ ≤ θK)
    (hXclose : ∀ i j, ‖(X - QX.decode) i j‖ ≤ θX)
    (heη : 0 ≤ (η : ℝ) - ((Δ / 169) ^ 2) / (2 * L))
    (hleading : let r := Fintype.card (CutSite L q k × Fin m)
      let C := approxSDPDensityEntryBound n (κ : ℝ) (ε : ℝ)
      let eη := (η : ℝ) - ((Δ / 169) ^ 2) / (2 * L)
      let eK := (E : ℝ) -
        (vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re + (n : ℝ) ^ 2 * C * θK
      let δ' := (δ : ℝ) + (r : ℝ) ^ 2 * θX +
        (r : ℝ) ^ 2 *
          (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))
      2 * ((4 * L * ((κ : ℝ) + 2 * n * (ε : ℝ)) + eK) +
        2 * L * ((eη + 2 * r * (εb : ℝ) + δ') +
          ((κ : ℝ) + 2 * n * (ε : ℝ)))) ≤ Δ / 2028)
    (hξrat : 0 < ξrat) (hξrat1 : ξrat < 1)
    (hrational : let r := Fintype.card (CutSite L q k × Fin m)
      let C := approxSDPDensityEntryBound n (κ : ℝ) (ε : ℝ)
      let eη := (η : ℝ) - ((Δ / 169) ^ 2) / (2 * L)
      let eK := (E : ℝ) -
        (vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re + (n : ℝ) ^ 2 * C * θK
      let δ' := (δ : ℝ) + (r : ℝ) ^ 2 * θX +
        (r : ℝ) ^ 2 *
          (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))
      let repair := (κ : ℝ) + 2 * n * (ε : ℝ)
      let boundaryError := eη + 2 * r * (εb : ℝ) + δ' + repair
      2 * (6 * (Δ / 169) + (eK + 4 * L * repair) +
        2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ +
          2 * ξrat ≤ 1 / 12) :
    ∃ R : ℝ, 0 ≤ R ∧
      let A₀ := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := ξrat / (1 + A₀)
      ∃ coeff : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (coeff j a s)) ∧
        IsViable Γ (1 / 12) (spanColumnFamily S m coeff : Set (LeftBlockVector L q k)) := by
  let Hleft := leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let K := Zᴴ * Hleft * Z
  let Ephys := (vecMulVec x (star x) * Hleft).trace.re
  let r := Fintype.card (CutSite L q k × Fin m)
  let C := approxSDPDensityEntryBound n (κ : ℝ) (ε : ℝ)
  let eη := (η : ℝ) - ((Δ / 169) ^ 2) / (2 * L)
  let eK := (E : ℝ) - Ephys + (n : ℝ) ^ 2 * C * θK
  let δ' := (δ : ℝ) + (r : ℝ) ^ 2 * θX +
    (r : ℝ) ^ 2 *
      (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))
  let repair := (κ : ℝ) + 2 * n * (ε : ℝ)
  let boundaryError := eη + 2 * r * (εb : ℝ) + δ' + repair
  have hexact := searchRationalCertificateCodeGridOfTolerances_exact_data_sdp_sound
    gridη gridκ gridε gridεb gridω QZ QK QX
    εA₀ εb₀ η E κ ε εb δ ζ ζA ζP ζN hfind Z K X hZ hθZ
    hZclose (by simpa only [K, Hleft] using hKclose) hXclose
  have hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z K X
      (((Δ / 169) ^ 2) / (2 * L) + eη) (Ephys + eK)
      (κ : ℝ) (ε : ℝ) (εb : ℝ) δ'
      c.1.decode c.2.1.decode c.2.2.1.decode := by
    convert hexact using 1 <;> dsimp [eη, eK, Ephys, Hleft, δ', r, C] <;> ring
  have hrepair0 : 0 ≤ repair := by
    dsimp only [repair]
    exact add_nonneg ((abs_nonneg _).trans hcert.htrace)
      (mul_nonneg (by positivity) hcert.hε)
  have hboundaryError0 : 0 ≤ boundaryError := by
    dsimp only [boundaryError]
    exact add_nonneg
      (add_nonneg
        (add_nonneg heη (mul_nonneg (by positivity) hcert.hεb))
        ((traceNorm_nonneg _).trans hcert.hresidual))
      hrepair0
  have hHleft : ‖Hleft‖ ≤ 4 * L :=
    (h.leftObjective_norm_bounds hhJ HL B hsplit hHL hBn).2
  have hKn : ‖K‖ ≤ 4 * L :=
    (l2_opNorm_isometricCompression_le Z hZ Hleft).trans hHleft
  have hleadingExact :
      2 * ((eK + ‖K‖ * repair) + ‖B‖ * boundaryError) ≤ Δ / 2028 := by
    calc
      2 * ((eK + ‖K‖ * repair) + ‖B‖ * boundaryError) ≤
          2 * ((eK + 4 * L * repair) + 2 * L * boundaryError) := by gcongr
      _ ≤ Δ / 2028 := by
        convert hleading using 1
        simp only [eη, eK, Ephys, Hleft, δ', r, C, repair, boundaryError]
        ring
  have hrationalExact :
      2 * (6 * (Δ / 169) + (eK + ‖K‖ * repair) + ‖B‖ *
        (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ +
          2 * ξrat ≤ 1 / 12 := by
    have hinner : 6 * (Δ / 169) + (eK + ‖K‖ * repair) + ‖B‖ *
        (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError) ≤
        6 * (Δ / 169) + (eK + 4 * L * repair) +
          2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError) := by
      gcongr
    have hscaled := div_le_div_of_nonneg_right hinner hΔ.le
    have hrational' :
        2 * (6 * (Δ / 169) + (eK + 4 * L * repair) +
          2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ +
            2 * ξrat ≤ 1 / 12 := by
      simpa only [eη, eK, Ephys, Hleft, δ', r, C, repair, boundaryError] using hrational
    calc
      2 * (6 * (Δ / 169) + (eK + ‖K‖ * repair) + ‖B‖ *
          (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ + 2 * ξrat =
          2 * ((6 * (Δ / 169) + (eK + ‖K‖ * repair) + ‖B‖ *
            (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ) +
              2 * ξrat := by ring
      _ ≤ 2 * ((6 * (Δ / 169) + (eK + 4 * L * repair) +
          2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ) +
            2 * ξrat := by
              exact add_le_add_left
                (mul_le_mul_of_nonneg_left hscaled (by norm_num : (0 : ℝ) ≤ 2))
                (2 * ξrat)
      _ = 2 * (6 * (Δ / 169) + (eK + 4 * L * repair) +
          2 * L * (2 * (((Δ / 169) ^ 2) / (2 * L)) + boundaryError)) / Δ +
            2 * ξrat := by ring
      _ ≤ 1 / 12 := hrational'
  apply h.exists_rationalSpanColumnFamily_of_approx_sdp_error_budget_with_trace_slack hh hhJ
    hL hq hΔ HL B hsplit hHL hBS hBn hΩ hgap hspan S W hW x hwx hwE X hX Z hZ hZZ
    hcert hleadingExact hξrat hξrat1
  simpa only [K, Hleft, repair, boundaryError] using hrationalExact

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
/-- Exact feasible compressed data, bounded fixed matrices, and positive rationalization
meshes determine an executable rational search whose returned code produces the physical
LVV viable vector.  The objective and boundary thresholds are chosen canonically, and
the conclusion retains the selected rational codes, their height and approximation
bounds, the returned certificate, exact search equation, decoded exact-data feasibility
certificate, the comparison between actual and canonical operand lengths, and the
resulting comparison between actual and canonical schoolbook costs, together with the
direct explicit bit-cost bound and canonical compressed-input bit-size bound for the
selected codes. -/
theorem exists_viable_vector_of_canonical_rational_search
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
    (hXphysical : traceNorm
      (partialTraceFirst (vecMulVec x (star x)) - X) ≤ ((Δ / 169) ^ 2) / (2 * L))
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
    {η E κ ε εb δ ρ : ℚ} {RK RX θZ θK θX : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
      (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X
      (η : ℝ) (E : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (δ : ℝ) A P N)
    (hρ : 0 < ρ) (hRK : 0 ≤ RK) (hRX : 0 ≤ RX)
    (hθZ : 0 < θZ) (hθK : 0 < θK) (hθX : 0 < θX)
    (hK : ∀ i j,
      ‖(Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) i j‖ ≤ RK)
    (hX : ∀ i j, ‖X i j‖ ≤ RX)
    (heη : 0 ≤ (((η + ρ : ℚ) : ℝ)) - ((Δ / 169) ^ 2) / (2 * L))
    (hκfit : (((κ + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (hεfit : 2 * n * (((ε + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (hεbfit : 2 * Fintype.card (CutSite L q k × Fin m) *
      (((εb + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (heηfit : (((η + ρ : ℚ) : ℝ)) - ((Δ / 169) ^ 2) / (2 * L) ≤
      Δ / (259584 * L))
    (heKfit : let K := Zᴴ *
        (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
      let C := approxSDPDensityEntryBound n
        (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
      max ((E : ℝ) + ‖K‖ * (ρ : ℝ) + (n : ℝ) ^ 2 * C * θK) 0 + (ρ : ℝ) -
        (vecMulVec x (star x) *
          (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re +
        (n : ℝ) ^ 2 * C * θK ≤ Δ / 16224)
    (hδfit : let r := Fintype.card (CutSite L q k × Fin m)
      let C := approxSDPDensityEntryBound n
        (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
      (r : ℝ) ^ 2 * ((δ : ℝ) + 3 * (ρ : ℝ) + (((r : ℝ) ^ 2 + 1) * θX) +
        ((r : ℝ) ^ 2 + 1) *
          (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))) ≤
        Δ / (259584 * L)) :
    let r := Fintype.card (CutSite L q k × Fin m)
    let K := Zᴴ * (leftCutOperator k HL ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
    let Et := rationalApproxDataEnergyThreshold n E κ ε ρ K θK
    let Dt := rationalApproxDataBoundaryThreshold
      (Fintype.card (CutLeft L q k)) n r δ κ ε ρ θZ θX
    let θA := rationalUniformCertificateRoundingMesh n ρ
    let θb := rationalUniformCertificateRoundingMesh r ρ
    let inputBitSizeBound := compressedSDPInputBitSizeBound
      (Fintype.card (CutLeft L q k)) n r
      (rationalCompressedSDPApproximationCodeHeight RK RX θZ θK θX ε εb)
    let bitLength := rationalCertificateOperandBitLength
      (Fintype.card (CutLeft L q k)) (CutSite L q k × Fin m) n
      (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ)
      (rationalCompressedSDPApproximationCodeHeight RK RX θZ θK θX ε εb)
      ε εb (η + ρ) Et (κ + ρ) (ε + ρ) (εb + ρ)
      ((r : ℚ) ^ 2 * Dt) Dt (2 * θA) (2 * θb) (2 * θb)
    let costBound := uniformCertificateSearchCardBound (CutSite L q k × Fin m)
        n (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ) *
      ((n ^ 2 + 3 * r ^ 2 + 3) +
        (2 * n ^ 3 + 2 * r ^ 3 +
          (Fintype.card (CutLeft L q k) * r) * n ^ 2 +
            (Fintype.card (CutLeft L q k) * r) ^ 2 * n)) *
        rationalSchoolbookOperationCost bitLength
    uniformCertificateSearchSchoolbookBitCost
        (Fintype.card (CutLeft L q k)) (CutSite L q k × Fin m)
        n (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ) bitLength ≤
      costBound ∧
    ∃ QZ : RationalRectMatrixCode
        ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n),
      ∃ QK : RationalRectMatrixCode (Fin n) (Fin n),
        ∃ QX : RationalRectMatrixCode
            (CutSite L q k × Fin m) (CutSite L q k × Fin m),
          let actualBitLength := rationalCertificateOperandBitLength
            (Fintype.card (CutLeft L q k)) (CutSite L q k × Fin m) n
            (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ)
            (rationalCompressedSDPInputCodeHeight QZ QK QX ε εb)
            ε εb (η + ρ) Et (κ + ρ) (ε + ρ) (εb + ρ)
            ((r : ℚ) ^ 2 * Dt) Dt (2 * θA) (2 * θb) (2 * θb)
          ∃ c : RationalCertificateCode (CutSite L q k × Fin m) n,
            actualBitLength ≤ bitLength ∧
            uniformCertificateSearchSchoolbookBitCost
                (Fintype.card (CutLeft L q k)) (CutSite L q k × Fin m)
                n (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ) actualBitLength ≤
              uniformCertificateSearchSchoolbookBitCost
                (Fintype.card (CutLeft L q k)) (CutSite L q k × Fin m)
                n (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ) bitLength ∧
            uniformCertificateSearchSchoolbookBitCost
                (Fintype.card (CutLeft L q k)) (CutSite L q k × Fin m)
                n (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ) actualBitLength ≤
              costBound ∧
            compressedSDPInputBitSizeBound (Fintype.card (CutLeft L q k)) n r
                (rationalCompressedSDPInputCodeHeight QZ QK QX ε εb) ≤
              inputBitSizeBound ∧
            rationalCompressedSDPInputCodeHeight QZ QK QX ε εb ≤
                rationalCompressedSDPApproximationCodeHeight
                  RK RX θZ θK θX ε εb ∧
            (∀ i j, ‖(Z - QZ.decode) i j‖ ≤ θZ) ∧
            (∀ i j, ‖(K - QK.decode) i j‖ ≤ θK) ∧
            (∀ i j, ‖(X - QX.decode) i j‖ ≤ θX) ∧
            searchRationalCertificateCodeGridOfTolerances η κ ε εb ρ
              QZ QK QX ε εb (η + ρ) Et (κ + ρ) (ε + ρ) (εb + ρ)
              ((r : ℚ) ^ 2 * Dt) Dt (2 * θA) (2 * θb) (2 * θb) = some c ∧
            IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z K X
              (((η + ρ : ℚ) : ℝ))
              ((Et : ℝ) + (n : ℝ) ^ 2 *
                approxSDPDensityEntryBound n (((κ + ρ : ℚ) : ℝ))
                  (((ε + ρ : ℚ) : ℝ)) * θK)
              (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
              (((εb + ρ : ℚ) : ℝ))
              (((((r : ℚ) ^ 2 * Dt : ℚ) : ℝ)) + (r : ℝ) ^ 2 * θX +
                (r : ℝ) ^ 2 * (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 *
                  θZ * approxSDPDensityEntryBound n
                    (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ)) * (2 + θZ)))
              c.1.decode c.2.1.decode c.2.2.1.decode ∧
            ∃ v : EuclideanSpace ℂ (Fin L → Fin q),
              ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
              (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
              1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  let r := Fintype.card (CutSite L q k × Fin m)
  let K := Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
  let Et := rationalApproxDataEnergyThreshold n E κ ε ρ K θK
  let Dt := rationalApproxDataBoundaryThreshold
    (Fintype.card (CutLeft L q k)) n r δ κ ε ρ θZ θX
  let θA2 := 2 * rationalUniformCertificateRoundingMesh n ρ
  let θb2 := 2 * rationalUniformCertificateRoundingMesh r ρ
  obtain ⟨QZ, QK, QX, c, hheight, hZclose, hKclose, hXclose, hfind, hcost⟩ :=
    hcert.exists_fixed_data_codes_and_search_result_canonical_thresholds
      hZ hρ hRK hRX hθZ hθK hθX (by simpa only [K] using hK) hX
  have hbudget := (canonical_rational_search_lvv_margin (K := K) (η := η) (E := E) (κ := κ)
    (ε := ε) (εb := εb) (δ := δ) (ρ := ρ) (θZ := θZ) (θK := θK) (θX := θX)
    hL hΔ (Fintype.card (CutLeft L q k)) r
    (vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re
    hρ hcert.hε ((traceNorm_nonneg _).trans hcert.hresidual) hθZ hθX
    hκfit hεfit hεbfit heηfit (by simpa only [K] using heKfit) (by simpa only [r] using hδfit)).left
  have hexact := searchRationalCertificateCodeGridOfTolerances_exact_data_sdp_sound
    η κ ε εb ρ QZ QK QX ε εb (η + ρ) Et (κ + ρ) (ε + ρ) (εb + ρ)
    ((r : ℚ) ^ 2 * Dt) Dt θA2 θb2 θb2 hfind Z K X hZ hθZ.le
    hZclose (by simpa only [K] using hKclose) hXclose
  have hbitLength := rationalCertificateOperandBitLength_mono_height
    (Fintype.card (CutLeft L q k)) (CutSite L q k × Fin m) n
    (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ)
    ε εb (η + ρ) Et (κ + ρ) (ε + ρ) (εb + ρ)
    ((r : ℚ) ^ 2 * Dt) Dt θA2 θb2 θb2 hheight
  have hactualCost := uniformCertificateSearchSchoolbookBitCost_mono_operand
    (Fintype.card (CutLeft L q k)) (CutSite L q k × Fin m) n
    (η : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (ρ : ℝ) hbitLength
  have hactualBound := hactualCost.trans hcost
  have hinputSize := compressedSDPInputBitSizeBound_mono_height
    (Fintype.card (CutLeft L q k)) n r hheight
  refine ⟨?_, QZ, QK, QX, c, ?_, ?_, ?_, ?_, hheight, hZclose, ?_, hXclose, ?_, ?_, ?_⟩
  · simpa only [r, K, Et, Dt] using hcost
  · simpa only [r, K, Et, Dt, θA2, θb2] using hbitLength
  · simpa only [r, K, Et, Dt, θA2, θb2] using hactualCost
  · simpa only [r, K, Et, Dt, θA2, θb2] using hactualBound
  · simpa only [r] using hinputSize
  · simpa only [K] using hKclose
  · simpa only [r, K, Et, Dt, θA2, θb2] using hfind
  · simpa only [r, K, Et, Dt, θA2, θb2] using hexact
  apply h.exists_viable_vector_of_rational_search_result hh hhJ hL hq hΔ HL B hsplit
    hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hXphysical Z hZ hZZ
    η κ ε εb ρ QZ QK QX ε εb (η + ρ) Et (κ + ρ) (ε + ρ) (εb + ρ)
    ((r : ℚ) ^ 2 * Dt) Dt θA2 θb2 θb2 hfind hθZ.le hZclose
    (by simpa only [K] using hKclose) hXclose heη
  simpa only [r, K, Et, Dt] using hbudget

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
/-- The canonical executable rational search directly returns rational span-combination
coefficients whose column family is `(1 / 12)`-viable, with rationalization share
`1 / 16224`.  This is the data-independent rational-output form of LVV13, `algo53.tex`,
lines 493--527. -/
theorem exists_rationalSpanColumnFamily_of_canonical_rational_search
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
    (hXphysical : traceNorm
      (partialTraceFirst (vecMulVec x (star x)) - X) ≤ ((Δ / 169) ^ 2) / (2 * L))
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))
    {η E κ ε εb δ ρ : ℚ} {RK RX θZ θK θX : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
      (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X
      (η : ℝ) (E : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (δ : ℝ) A P N)
    (hρ : 0 < ρ) (hRK : 0 ≤ RK) (hRX : 0 ≤ RX)
    (hθZ : 0 < θZ) (hθK : 0 < θK) (hθX : 0 < θX)
    (hK : ∀ i j,
      ‖(Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) i j‖ ≤ RK)
    (hX : ∀ i j, ‖X i j‖ ≤ RX)
    (heη : 0 ≤ (((η + ρ : ℚ) : ℝ)) - ((Δ / 169) ^ 2) / (2 * L))
    (hκfit : (((κ + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (hεfit : 2 * n * (((ε + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (hεbfit : 2 * Fintype.card (CutSite L q k × Fin m) *
      (((εb + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (heηfit : (((η + ρ : ℚ) : ℝ)) - ((Δ / 169) ^ 2) / (2 * L) ≤
      Δ / (259584 * L))
    (heKfit : let K := Zᴴ *
        (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
      let C := approxSDPDensityEntryBound n
        (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
      max ((E : ℝ) + ‖K‖ * (ρ : ℝ) + (n : ℝ) ^ 2 * C * θK) 0 + (ρ : ℝ) -
        (vecMulVec x (star x) *
          (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re +
        (n : ℝ) ^ 2 * C * θK ≤ Δ / 16224)
    (hδfit : let r := Fintype.card (CutSite L q k × Fin m)
      let C := approxSDPDensityEntryBound n
        (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
      (r : ℝ) ^ 2 * ((δ : ℝ) + 3 * (ρ : ℝ) + (((r : ℝ) ^ 2 + 1) * θX) +
        ((r : ℝ) ^ 2 + 1) *
          (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))) ≤
        Δ / (259584 * L)) :
    ∃ R : ℝ, 0 ≤ R ∧
      let A₀ := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := (1 / 16224 : ℝ) / (1 + A₀)
      ∃ coeff : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (coeff j a s)) ∧
        IsViable Γ (1 / 12) (spanColumnFamily S m coeff : Set (LeftBlockVector L q k)) := by
  let r := Fintype.card (CutSite L q k × Fin m)
  let K := Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
  let Et := rationalApproxDataEnergyThreshold n E κ ε ρ K θK
  let Dt := rationalApproxDataBoundaryThreshold
    (Fintype.card (CutLeft L q k)) n r δ κ ε ρ θZ θX
  obtain ⟨QZ, QK, QX, c, -, hZclose, hKclose, hXclose, hfind, -⟩ :=
    hcert.exists_fixed_data_codes_and_search_result_canonical_thresholds
      hZ hρ hRK hRX hθZ hθK hθX (by simpa only [K] using hK) hX
  obtain ⟨hleading, hrational⟩ := canonical_rational_search_lvv_margin (K := K) (η := η) (E := E)
    (κ := κ) (ε := ε) (εb := εb) (δ := δ) (ρ := ρ) (θZ := θZ) (θK := θK) (θX := θX)
    hL hΔ (Fintype.card (CutLeft L q k)) r
    (vecMulVec x (star x) * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re
    hρ hcert.hε ((traceNorm_nonneg _).trans hcert.hresidual) hθZ hθX
    hκfit hεfit hεbfit heηfit (by simpa only [K] using heKfit) (by simpa only [r] using hδfit)
  have hΔ₄ : Δ ≤ 4 := by
    simpa only [mul_one] using h.gap_le_four_mul_of_range_one hh hhJ hL hq hΩ hgap hspan
  have hrational := hrational hΔ₄
  apply h.exists_rationalSpanColumnFamily_of_rational_search_result hh hhJ hL hq hΔ
    HL B hsplit hHL hBS hBn hΩ hgap hspan S W hW x hwx hwE X hXphysical Z hZ hZZ
    η κ ε εb ρ QZ QK QX ε εb (η + ρ) Et (κ + ρ) (ε + ρ) (εb + ρ)
    ((r : ℚ) ^ 2 * Dt) Dt
    (2 * rationalUniformCertificateRoundingMesh n ρ)
    (2 * rationalUniformCertificateRoundingMesh r ρ)
    (2 * rationalUniformCertificateRoundingMesh r ρ) hfind hθZ.le hZclose
    (by simpa only [K] using hKclose) hXclose heη
    (by simpa only [r, K, Et, Dt] using hleading)
    (by norm_num : (0 : ℝ) < 1 / 16224) (by norm_num : (1 : ℝ) / 16224 < 1)
  convert hrational using 1
  simp only [r, K, Et, Dt]
  ring_nf

include hh hhJ hL hq hΔ hsplit hHL hBS hBn hΩ hgap hspan in
/-- The canonical executable rational search transports the compact coordinate-rational
invariant from one LVV cut to the next, with the canonical rationalization share
`1 / 16224`.  This is the successive-iteration form of LVV13, `algo53.tex`,
lines 493--527. -/
theorem exists_rationalCoordinateData_of_canonical_rational_search
    (S : Finset (LeftBlockVector L q k)) {s₀ b Hv : ℕ} {δin : ℝ}
    (D : RationalCoordinateViableMPSDataOfHeight Hv Γ s₀ b δin S)
    {m n : ℕ} [Nonempty (Fin n)] [Nonempty (CutSite L q k × Fin m)]
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    {w : EuclideanSpace ℂ (Fin L → Fin q)}
    (hwx : WithLp.ofLp w ∘ (gluingCut L q k).symm =
      ((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x)
    (hwE : (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2))
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
    (hXphysical : traceNorm
      (partialTraceFirst (vecMulVec x (star x)) - X) ≤ ((Δ / 169) ^ 2) / (2 * L))
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ))
    {η E κ ε εb δ ρ : ℚ} {RK RX θZ θK θX : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hcert : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy Z
      (Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) X
      (η : ℝ) (E : ℝ) (κ : ℝ) (ε : ℝ) (εb : ℝ) (δ : ℝ) A P N)
    (hρ : 0 < ρ) (hRK : 0 ≤ RK) (hRX : 0 ≤ RX)
    (hθZ : 0 < θZ) (hθK : 0 < θK) (hθX : 0 < θX)
    (hK : ∀ i j,
      ‖(Zᴴ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z) i j‖ ≤ RK)
    (hX : ∀ i j, ‖X i j‖ ≤ RX)
    (heη : 0 ≤ (((η + ρ : ℚ) : ℝ)) - ((Δ / 169) ^ 2) / (2 * L))
    (hκfit : (((κ + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (hεfit : 2 * n * (((ε + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (hεbfit : 2 * Fintype.card (CutSite L q k × Fin m) *
      (((εb + ρ : ℚ) : ℝ)) ≤ Δ / (129792 * L))
    (heηfit : (((η + ρ : ℚ) : ℝ)) - ((Δ / 169) ^ 2) / (2 * L) ≤
      Δ / (259584 * L))
    (heKfit : let K := Zᴴ *
        (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Z
      let C := approxSDPDensityEntryBound n
        (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
      max ((E : ℝ) + ‖K‖ * (ρ : ℝ) + (n : ℝ) ^ 2 * C * θK) 0 + (ρ : ℝ) -
        (vecMulVec x (star x) *
          (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re +
        (n : ℝ) ^ 2 * C * θK ≤ Δ / 16224)
    (hδfit : let r := Fintype.card (CutSite L q k × Fin m)
      let C := approxSDPDensityEntryBound n
        (((κ + ρ : ℚ) : ℝ)) (((ε + ρ : ℚ) : ℝ))
      (r : ℝ) ^ 2 * ((δ : ℝ) + 3 * (ρ : ℝ) + (((r : ℝ) ^ 2 + 1) * θX) +
        ((r : ℝ) ^ 2 + 1) *
          (Fintype.card (CutLeft L q k) * (n : ℝ) ^ 2 * θZ * C * (2 + θZ))) ≤
        Δ / (259584 * L)) :
    ∃ R : ℝ, 0 ≤ R ∧
      let A₀ := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := (1 / 16224 : ℝ) / (1 + A₀)
      ∃ coeff : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (coeff j a s)) ∧
        Nonempty (RationalCoordinateViableMPSDataOfHeight
          (RationalSpanFamilyEncodingOfHeight.linearCombinationCoordinateHeight
            (rationalBoundedMatrixGridHeight R mesh) Hv S.card)
          Γ (n * m) (S.card * max 1 b) (1 / 12)
          (spanColumnFamily S m coeff)) := by
  obtain ⟨R, hR, coeff, hc, hviable⟩ :=
    h.exists_rationalSpanColumnFamily_of_canonical_rational_search hh hhJ hL hq hΔ
      HL B hsplit hHL hBS hBn hΩ hgap hspan S W hW x hwx hwE X hXphysical Z hZ hZZ
      hcert hρ hRK hRX hθZ hθK hθX hK hX heη hκfit hεfit hεbfit heηfit heKfit hδfit
  exact ⟨R, hR, coeff, hc,
    ⟨(rationalSpanFamilyEncodingOfCoefficients S m coeff hc).coordinateViableMPSData
      D (spanColumnFamily_card_le S m coeff) hviable⟩⟩

end RationalSearch

end ManyBody.ChainInteraction

namespace TNLean.MPS.AreaLaw

/-- For the physical cut coordinates, the explicit coordinate map contributes two
rational scalars for each of its `q ^ |interval L 0 (k - 1)| * r * n` complex entries.
Thus the ambient factor in the encoding obstruction is the full left-block Hilbert-space
dimension, rather than the compressed order `n`. -/
theorem cutLeft_coordinateMapRationalCoordinateCount_le_compressedSDPInputBitSizeBound
    (L q k n r H : ℕ) :
    2 * (((q ^ min L (k - 1)) * r) * n) ≤
      compressedSDPInputBitSizeBound (Fintype.card (CutLeft L q k)) n r H := by
  rw [card_cutLeft]
  exact coordinateMapRationalCoordinateCount_le_compressedSDPInputBitSizeBound _ _ _ _

/-- At the last cut of a chain with local dimension at least two, the explicit
coordinate-map encoding bound already contains a factor `2 ^ (L - 1)`. -/
theorem twoPow_mul_le_cutLeft_compressedSDPInputBitSizeBound
    (L q n r H : ℕ) (hq : 2 ≤ q) :
    2 * (((2 ^ (L - 1)) * r) * n) ≤
      compressedSDPInputBitSizeBound (Fintype.card (CutLeft L q L)) n r H := by
  calc
    2 * (((2 ^ (L - 1)) * r) * n) ≤ 2 * (((q ^ (L - 1)) * r) * n) := by
      gcongr
    _ = 2 * (((q ^ min L (L - 1)) * r) * n) := by
      rw [min_eq_right (Nat.sub_le L 1)]
    _ ≤ compressedSDPInputBitSizeBound (Fintype.card (CutLeft L q L)) n r H :=
      cutLeft_coordinateMapRationalCoordinateCount_le_compressedSDPInputBitSizeBound
        L q L n r H

/-- For positive compressed and boundary orders, the explicit last-cut input has bit-size
at least `2 ^ L`.  This is the direct exponential obstruction for the ambient-coordinate
encoding used by the rational search. -/
theorem twoPow_le_cutLeft_compressedSDPInputBitSizeBound
    (L q n r H : ℕ) (hL : 0 < L) (hq : 2 ≤ q) (hn : 0 < n) (hr : 0 < r) :
    2 ^ L ≤ compressedSDPInputBitSizeBound (Fintype.card (CutLeft L q L)) n r H := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  calc
    2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; omega
    _ ≤ 2 * (((2 ^ L) * r) * n) := by
      calc
        2 * 2 ^ L = (2 * 2 ^ L) * 1 := by omega
        _ ≤ (2 * 2 ^ L) * (r * n) :=
          Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hr.ne' hn.ne'))
        _ = 2 * (((2 ^ L) * r) * n) := by ring
    _ ≤ compressedSDPInputBitSizeBound
        (Fintype.card (CutLeft (L + 1) q (L + 1))) n r H :=
      twoPow_mul_le_cutLeft_compressedSDPInputBitSizeBound (L + 1) q n r H hq

end TNLean.MPS.AreaLaw
