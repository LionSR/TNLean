/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.Gluing
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ConstantRankCut
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ViableLeadingVector
import QICLean.Channel.Gluing.BoundaryDensitySelection
import QICLean.Spectral.Eigenvalue.DominantEigenvectorUniqueness
import QICLean.Spectral.LowEnergy.HierarchyLevels
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound
import QICLean.ManyBody.Hamiltonian.Chain.RangeOne
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Every minimizing boundary state and its top eigenvector

Fix a supported decomposition of the Hamiltonian before choosing the ground vector.
Viability then supplies witness data for which the energy and overlap bounds hold for every
feasible global minimizer of the left energy and every unit eigenvector associated with its
largest eigenvalue. Such a minimizer exists for every boundary point within the tolerance.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, equation `eq:conv`,
lines 472–476, Lemma `l:leading`, lines 493–505, and Lemma `l:within`, lines 509–515.

**Scope restriction (nontrivial chains and bond bound):** The theorem assumes `0 < L` and
`2 ≤ q` and uses the library bound `constantCutBond q 1 1 Δ c`, rather than the quantitative
AKLV bound; see `docs/paper-gaps/lvv13_nontrivial_chain.tex` and
`docs/paper-gaps/lvv13_constant_bond.tex`. Boundary points are quantified on the actual bond
space. No finite-net cardinality assertion is made; see
`docs/paper-gaps/lvv13_leading_net_point.tex`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder Kronecker Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace ChainInteraction interval interval_mono)

namespace TNLean.MPS.AreaLaw

variable {L q k : ℕ}

/-- For a range-one chain Hamiltonian, perturbing a unit witness by distance at most `ζ`
costs at most `4 L ζ` in energy and `ζ` in ground-state overlap. -/
theorem _root_.ManyBody.ChainInteraction.nearby_unit_vector_energy_and_overlap_bounds
    {L q : ℕ} (h : ChainInteraction L q 1) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
    {Γ v v' : EuclideanSpace ℂ (Fin L → Fin q)} {E a ζ : ℝ}
    (hΓ : ‖Γ‖ = 1) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    (hE : (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E)
    (ha : a ≤ ‖⟪Γ, v⟫_ℂ‖) (hdist : ‖v' - v‖ ≤ ζ) :
    (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E + 4 * L * ζ ∧
      a - ζ ≤ ‖⟪Γ, v'⟫_ℂ‖ := by
  obtain ⟨henergy, hoverlap⟩ :=
    Matrix.nearby_unit_vector_energy_and_overlap_bounds
      h.hamiltonian hΓ hv hv' hE ha hdist
  refine ⟨henergy.trans ?_, hoverlap⟩
  have hop : ‖h.hamiltonian‖ ≤ 2 * L := by
    simpa only [mul_one] using h.norm_hamiltonian_le_of_range_one hhJ
  have hζ : 0 ≤ ζ := (norm_nonneg (v' - v)).trans hdist
  nlinarith only [hop, hζ]

/-- Applying the right-bond isometry and returning from cut coordinates preserves the
distance between two compressed vectors exactly. -/
theorem norm_glued_vectors_sub_eq {L q k m : ℕ}
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (u u' : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) :
    ‖gluedVector W u' - gluedVector W u‖ = ‖u' - u‖ := by
  rw [← norm_gluedVector hW (u' - u)]
  congr 1
  apply WithLp.ofLp_injective 2
  ext i
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Function.comp_apply, Matrix.mulVec_sub]

/-- The energy expectation and the absolute overlap of a glued vector are invariant
under a phase change of its compressed representative. -/
theorem gluedVector_phase_invariants {L q k m : ℕ}
    (W : Matrix (CutRight L q k) (Fin m) ℂ)
    (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m))
    (θ : ℝ) (H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (Γ : EuclideanSpace ℂ (Fin L → Fin q)) :
    let c := Complex.exp (θ * Complex.I)
    let v := gluedVector W u
    let vθ := gluedVector W (c • u)
    (⟪vθ, toEuclideanLin H vθ⟫_ℂ).re = (⟪v, toEuclideanLin H v⟫_ℂ).re ∧
      ‖⟪Γ, vθ⟫_ℂ‖ = ‖⟪Γ, v⟫_ℂ‖ := by
  dsimp only
  rw [gluedVector_smul]
  have hc : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    norm_num
  constructor
  · simp only [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    have hunit : Complex.exp ((θ : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      simpa only [hc, one_pow, Complex.ofReal_one] using
        Complex.mul_conj' (Complex.exp ((θ : ℂ) * Complex.I))
    rw [hunit, one_mul]
  · simp only [inner_smul_right, norm_mul, hc, one_mul]

/-- A nearby compressed unit vector fixed by the left support projection gives a physical
left-supported unit vector.  Its distance from the exact physical witness is the original
compressed distance, so its range-one energy and ground-state overlap incur only the
corresponding perturbation losses. -/
theorem _root_.ManyBody.ChainInteraction.nearby_glued_vector_bounds
    {L q k m : ℕ} (h : ChainInteraction L q 1) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ : ‖Γ‖ = 1)
    {S : Set (LeftBlockVector L q k)}
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (u u' : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m))
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hu'P : (cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u' =
      WithLp.ofLp u')
    {E a ζ : ℝ}
    (hE : (⟪gluedVector W u,
        toEuclideanLin h.hamiltonian (gluedVector W u)⟫_ℂ).re ≤ E)
    (ha : a ≤ ‖⟪Γ, gluedVector W u⟫_ℂ‖)
    (hdist : ‖u' - u‖ ≤ ζ) :
    let v' := gluedVector W u'
    ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
      (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E + 4 * L * ζ ∧
      a - ζ ≤ ‖⟪Γ, v'⟫_ℂ‖ := by
  have hv' := (norm_gluedVector hW u').trans hu'
  exact ⟨hv', gluedVector_mem_leftSupportSubmodule W hu'P,
    h.nearby_unit_vector_energy_and_overlap_bounds hhJ hΓ ((norm_gluedVector hW u).trans hu) hv'
      hE ha ((norm_glued_vectors_sub_eq W hW u u').trans_le hdist)⟩

/-- With the perturbation losses reserved in advance, a nearby compressed numerical vector
has the original LVV viability bounds `Δ / 12` and `1 / 12`. -/
theorem _root_.ManyBody.ChainInteraction.nearby_glued_vector_viable_bounds
    {L q k m : ℕ} (h : ChainInteraction L q 1) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
    {E₀ Δ ζ : ℝ} {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ : ‖Γ‖ = 1)
    {S : Set (LeftBlockVector L q k)}
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (u u' : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m))
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hu'P : (cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u' =
      WithLp.ofLp u')
    (hE : (⟪gluedVector W u,
        toEuclideanLin h.hamiltonian (gluedVector W u)⟫_ℂ).re ≤ E₀ + Δ / 12 - 4 * L * ζ)
    (ha : 1 - 1 / 12 + ζ ≤ ‖⟪Γ, gluedVector W u⟫_ℂ‖)
    (hdist : ‖u' - u‖ ≤ ζ) :
    let v' := gluedVector W u'
    ‖v'‖ = 1 ∧ v' ∈ leftSupportSubmodule S ∧
      (⟪v', toEuclideanLin h.hamiltonian v'⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v'⟫_ℂ‖ := by
  obtain ⟨hv', hv'S, henergy, hoverlap⟩ := h.nearby_glued_vector_bounds hhJ
    hΓ W hW u u' hu hu' hu'P hE ha hdist
  refine ⟨hv', hv'S, ?_, ?_⟩
  · linarith only [henergy]
  · linarith only [hoverlap]

/-- At boundary tolerance `(Δ / 169)² / (2 L)`, the energy deficit of the witness and twice the
boundary error, weighted by an operator norm `b ≤ 2 L`, amount to at most `14 (Δ / 169)`.  This is
the numerical part of LVV13, `algo53.tex`, Lemma `l:leading`, lines 493–505. -/
theorem two_mul_deficit_add_boundary_le {L : ℕ} (hL : 0 < L) {Δ b : ℝ} (hΔ : 0 < Δ) (hΔ₄ : Δ ≤ 4)
    (hb : b ≤ 2 * L) :
    2 * (6 * (Δ / 169) + b * (2 * (((Δ / 169) ^ 2) / (2 * L)))) ≤ 14 * (Δ / 169) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hbτ : b * (2 * (((Δ / 169) ^ 2) / (2 * L))) ≤ 2 * (Δ / 169) ^ 2 :=
    (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (by field_simp)
  linarith only [hbτ, mul_nonneg hΔ.le (sub_nonneg.mpr hΔ₄), hΔ]

/-- A numerically feasible boundary density gives the same LVV viable-vector bounds provided
the combined objective and boundary errors fit in the unused constant margin.  Here `ξ` is
the additive left-energy error and `δ` is the enlargement of the boundary tolerance.  The
condition `2 * (ξ + ‖B‖ * δ) ≤ Δ / 2028` is exactly the margin between
`14 * (Δ / 169)` and `Δ / 12`. -/
theorem _root_.ManyBody.ChainInteraction.leading_bounds_of_approximate_boundary_solution [NeZero q]
    (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
        (hL : 0 < L) (hq : 2 ≤ q)
    {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (HL B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hsplit : h.hamiltonian = HL + B)
    (hHL : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) HL (interval L 0 k))
    (hBS : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B (interval L 0 (k - 1))ᶜ)
    (hBn : ‖B‖ ≤ 2 * L) {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ}) {S : Set (LeftBlockVector L q k)}
    {m : ℕ} (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    {w : EuclideanSpace ℂ (Fin L → Fin q)} (hwx : WithLp.ofLp w ∘ (gluingCut L q k).symm =
      ((1 : Matrix (CutLeft L q k × CutSite L q k)
        (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x)
    (hwE : (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2))
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
    (hX : traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤
      ((Δ / 169) ^ 2) / (2 * L))
    {δ ξ : ℝ} (herr : 2 * (ξ + ‖B‖ * δ) ≤ Δ / 2028)
    {σ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    (hσP : (cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * σ = σ)
    (hσX : traceNorm (partialTraceFirst σ - X) ≤
      ((Δ / 169) ^ 2) / (2 * L) + δ)
    (hopt : (σ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re ≤
      (vecMulVec x (star x) *
        (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re + ξ)
    (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) (μ : ℝ)
    (hu : ‖u‖ = 1) (huσ : σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u)
    (hmax : ∀ (ν : ℝ) (z : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)),
      z ≠ 0 → σ *ᵥ WithLp.ofLp z = (ν : ℂ) • WithLp.ofLp z → ν ≤ μ) :
    let P := cutSpanProjection S
    let v : EuclideanSpace ℂ (Fin L → Fin q) := gluedVector W u
    1 / 2 < μ ∧ (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u = WithLp.ofLp u ∧
      ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
      (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
      1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ ∧
      (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ +
        2 * (6 * (Δ / 169) + ξ + ‖B‖ *
          (2 * (((Δ / 169) ^ 2) / (2 * L)) + δ)) ∧
      1 - 2 * (6 * (Δ / 169) + ξ + ‖B‖ *
          (2 * (((Δ / 169) ^ 2) / (2 * L)) + δ)) / Δ ≤ ‖⟪Γ, v⟫_ℂ‖ ∧
      1 - (6 * (Δ / 169) + ξ + ‖B‖ *
          (2 * (((Δ / 169) ^ 2) / (2 * L)) + δ)) / Δ ≤ μ := by
  classical
  let c : ℝ := (Δ / 169) ^ 2
  let η := c / (2 * L)
  let P := cutSpanProjection S
  let ρx := vecMulVec x (star x)
  change traceNorm (partialTraceFirst ρx - X) ≤ η at hX
  change traceNorm (partialTraceFirst σ - X) ≤ η + δ at hσX
  change (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * σ = σ at hσP
  have hτ : traceNorm (partialTraceFirst σ - partialTraceFirst ρx) ≤
      2 * η + δ := by
    calc
      traceNorm (partialTraceFirst σ - partialTraceFirst ρx) =
          traceNorm ((partialTraceFirst σ - X) +
            (X - partialTraceFirst ρx)) := by rw [sub_add_sub_cancel]
      _ ≤ traceNorm (partialTraceFirst σ - X) +
          traceNorm (X - partialTraceFirst ρx) := traceNorm_add_le _ _
      _ ≤ 2 * η + δ := by
        rw [traceNorm_sub_comm X]; linarith only [hσX, hX]
  have hΔ4 : Δ ≤ 4 := by
    simpa only [mul_one] using h.gap_le_four_mul_of_range_one hh hhJ hL hq hΩ hgap hspan
  have hsqrt : √c = Δ / 169 := Real.sqrt_sq (div_nonneg hΔ.le (by norm_num))
  have hbase : 2 * (6 * √c + ‖B‖ * (2 * η)) ≤ 14 * √c := by
    simpa only [hsqrt] using two_mul_deficit_add_boundary_le hL hΔ hΔ4 hBn
  have htotal : 2 * (6 * √c + ξ + ‖B‖ * (2 * η + δ)) ≤ Δ / 12 := by
    calc
      2 * (6 * √c + ξ + ‖B‖ * (2 * η + δ)) =
          2 * (6 * √c + ‖B‖ * (2 * η)) + 2 * (ξ + ‖B‖ * δ) := by ring
      _ ≤ 14 * √c + Δ / 2028 := add_le_add hbase herr
      _ = Δ / 12 := by rw [hsqrt]; ring
  have h4 : 4 * (6 * √c + ξ + ‖B‖ * (2 * η + δ)) < Δ := by
    linarith only [htotal, hΔ]
  have hHC : (HL + B).IsHermitian := by rw [← hsplit]; exact
      (ManyBody.Interaction.isHermitian_hamiltonian hh)
  have hgapC : IsGapped (HL + B) E₀ Δ := by rw [← hsplit]; exact hgap
  have hspanC : groundSpace (HL + B) E₀ = Submodule.span ℂ {Γ} := by
    rw [← hsplit]; exact hspan
  have hwE' : (⟪w, toEuclideanLin (HL + B) w⟫_ℂ).re ≤ E₀ + 6 * √c := by
    rw [← hsplit]
    exact hwE
  obtain ⟨u₀, ν, hu₀, hu₀σ, hν, -, -⟩ :=
    exists_leading_eigenvector_chain_with_objective_slack
      (L := L) (q := q) (k := k) (e := 6 * √c) (τ := 2 * η + δ) (ξ := ξ)
      hHL hBS disjoint_compl_left hΔ hHC hΩ hgapC hspanC W hW x hwx hwE' hσ htr hopt hτ h4
  have hu₀0 : u₀ ≠ 0 := by
    intro hz
    simp only [hz, norm_zero, zero_ne_one] at hu₀
  have hμ : 1 / 2 < μ := hν.trans_le (hmax ν u₀ hu₀0 hu₀σ)
  have hμquant := maxEigenvalue_lower_bound_chain_with_objective_slack
    hHL hBS disjoint_compl_left hΔ hHC hΩ hgapC hspanC W hW x hwx hwE' hσ htr hopt hτ hmax
  obtain ⟨huE, huov⟩ :=
    leading_eigenvector_bounds_chain_with_objective_slack
      (L := L) (q := q) (k := k) (e := 6 * √c) (τ := 2 * η + δ) (ξ := ξ)
      hHL hBS disjoint_compl_left hΔ hHC hΩ hgapC hspanC W hW x hwx hwE' hσ htr hopt hτ h4
      u μ hu huσ hμ
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [hμ])
  have hQu : (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u =
      WithLp.ofLp u := by
    apply smul_right_injective _ hμ0
    simpa only [← mulVec_mulVec, huσ, mulVec_smul] using
      congrArg (fun A ↦ A *ᵥ WithLp.ofLp u) hσP
  refine ⟨hμ, hQu, (norm_gluedVector hW u).trans hu,
    gluedVector_mem_leftSupportSubmodule W hQu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hsplit] at huE
    exact huE.trans (add_le_add le_rfl htotal)
  · have hover : 2 * (6 * √c + ξ + ‖B‖ * (2 * η + δ)) / Δ ≤ 1 / 12 :=
      (div_le_iff₀ hΔ).2 (by linarith only [htotal])
    linarith only [huov, hover]
  · rw [← hsplit] at huE
    simpa only [hsqrt, c, η] using huE
  · simpa only [hsqrt, c, η] using huov
  · simpa only [hsqrt, c, η] using hμquant

/-- Viability supplies cut data valid for every feasible global minimizer and every unit top
eigenvector. Auxiliary library-bond form of LVV13, `algo53.tex`, equation `eq:conv`,
lines 472–476, Lemma `l:leading`, lines 493–505, and Lemma `l:within`, lines 509–515. -/
theorem _root_.ManyBody.ChainInteraction.exists_uniform_leading_bounds_of_isViable
    (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
        (hpos : ∀ X, (h.term X).PosSemidef)
    (hL : 0 < L) (hq : 2 ≤ q) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (HL B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hsplit : h.hamiltonian = HL + B)
    (hHL : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) HL (interval L 0 k))
    (hBS : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B (interval L 0 (k - 1))ᶜ)
    (hBn : ‖B‖ ≤ 2 * L)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {S : Set (LeftBlockVector L q k)}
    (hviable : IsViable Γ (((Δ / 169) ^ 2) / L) S) :
    let : NeZero q := ⟨by omega⟩
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    let P := cutSpanProjection S
    ∃ (w : EuclideanSpace ℂ (Fin L → Fin q)) (m : ℕ)
      (W : Matrix (CutRight L q k) (Fin m) ℂ)
      (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ),
      ‖w‖ = 1 ∧ w ∈ leftSupportSubmodule S ∧
      (ManyBody.cutMatrix (interval L 0 k) w).rank ≤ D ∧
      (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √c ∧
      Wᴴ * W = 1 ∧ m ≤ D ∧
      WithLp.ofLp w ∘ (gluingCut L q k).symm =
        ((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x ∧
      ‖WithLp.toLp 2 x‖ = 1 ∧ (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x = x ∧
      ∀ X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ,
        traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤ c / (2 * L) →
        ∀ σ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
            ((CutLeft L q k × CutSite L q k) × Fin m) ℂ,
          σ.PosSemidef → σ.trace = 1 →
          (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * σ = σ →
          traceNorm (partialTraceFirst σ - X) ≤ c / (2 * L) →
          (∀ ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
              ((CutLeft L q k × CutSite L q k) × Fin m) ℂ,
            ρ.PosSemidef → ρ.trace = 1 →
            (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ →
            traceNorm (partialTraceFirst ρ - X) ≤ c / (2 * L) →
            (σ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re ≤
              (ρ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) →
          ∀ (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) (μ : ℝ),
            ‖u‖ = 1 → σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u →
            (∀ (ν : ℝ) (z : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)),
              z ≠ 0 → σ *ᵥ WithLp.ofLp z = (ν : ℂ) • WithLp.ofLp z → ν ≤ μ) →
            let v : EuclideanSpace ℂ (Fin L → Fin q) := gluedVector W u
            1 / 2 < μ ∧
            (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u = WithLp.ofLp u ∧
            ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
            (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
            1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  classical
  let : NeZero q := ⟨by omega⟩
  obtain ⟨w, m, W, x, hw, hwS, hwD, hwE, hW, hmD, hwx, hxP⟩ :=
    h.exists_trimmed_witness_of_isViable hh hhJ hpos hL hq hΔ hΩ hgap hspan hviable
  have hwglue : gluedVector W (WithLp.toLp 2 x) = w :=
    WithLp.ofLp_injective 2 <| (congrArg (· ∘ gluingCut L q k) hwx).symm.trans <| by
      ext i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hxnorm : ‖WithLp.toLp 2 x‖ = 1 := by rw [← norm_gluedVector hW, hwglue, hw]
  refine ⟨w, m, W, x, hw, hwS, hwD, hwE, hW, hmD, hwx, hxnorm, hxP, ?_⟩
  intro X hX σ hσ htr hσP hσX hmin u μ hu huσ hmax
  have hρxt : (vecMulVec x (star x)).trace = 1 := by
    simpa [hxnorm] using trace_vecMulVec_self_star (WithLp.toLp 2 x)
  have hopt := hmin _ (posSemidef_vecMulVec_self_star x) hρxt (by rw [mul_vecMulVec, hxP]) hX
  obtain ⟨hμ, hQu, hv, hvS, hE, hov, -⟩ :=
    h.leading_bounds_of_approximate_boundary_solution (δ := 0) (ξ := 0) hh hhJ hL hq hΔ HL B
      hsplit hHL hBS hBn hΩ hgap hspan W hW x hwx hwE X hX (by linarith only [hΔ]) hσ htr hσP
      (by rwa [add_zero]) (by rwa [add_zero]) u μ hu huσ hmax
  exact ⟨hμ, hQu, hv, hvS, hE, hov⟩

/-- A viable set supplies the feasible witness, a minimizing boundary state, and a dominant
low-energy vector. This is the library-bond form of LVV13, `algo53.tex`, equation `eq:conv`,
lines 472–476, and Lemma `l:leading`, lines 493–505. The boundary point is chosen after the
witness's actual bond space; no optimizer or witness energy bound is assumed. -/
theorem _root_.ManyBody.ChainInteraction.exists_boundary_minimizer_leading_vector_of_isViable
    [NeZero q]
    (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
        (hpos : ∀ X, (h.term X).PosSemidef)
    (hL : 0 < L) (hq : 2 ≤ q) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {S : Set (LeftBlockVector L q k)}
    (hviable : IsViable Γ (((Δ / 169) ^ 2) / L) S) :
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    let P := cutSpanProjection S
    ∃ (HL B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (w : EuclideanSpace ℂ (Fin L → Fin q)) (m : ℕ)
      (W : Matrix (CutRight L q k) (Fin m) ℂ)
      (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ),
      h.hamiltonian = HL + B ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) HL (interval L 0 k) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B (interval L 0 (k - 1))ᶜ ∧
      ‖B‖ ≤ 2 * L ∧ ‖w‖ = 1 ∧ w ∈ leftSupportSubmodule S ∧
      (ManyBody.cutMatrix (interval L 0 k) w).rank ≤ D ∧
      (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √c ∧
      Wᴴ * W = 1 ∧ m ≤ D ∧
      WithLp.ofLp w ∘ (gluingCut L q k).symm =
        ((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x ∧
      ‖WithLp.toLp 2 x‖ = 1 ∧ (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x = x ∧
      ∀ X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ,
        traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤ c / (2 * L) →
        ∃ (σ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
            ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
          (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) (μ : ℝ),
          let v : EuclideanSpace ℂ (Fin L → Fin q) := gluedVector W u
          σ.PosSemidef ∧ σ.trace = 1 ∧
          (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * σ = σ ∧
          traceNorm (partialTraceFirst σ - X) ≤ c / (2 * L) ∧
          (∀ ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
              ((CutLeft L q k × CutSite L q k) × Fin m) ℂ,
            ρ.PosSemidef → ρ.trace = 1 →
            (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ →
            traceNorm (partialTraceFirst ρ - X) ≤ c / (2 * L) →
            (σ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re ≤
              (ρ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) ∧
          ‖u‖ = 1 ∧ σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u ∧ 1 / 2 < μ ∧
          (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u = WithLp.ofLp u ∧
          ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
          (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
          1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  classical
  obtain ⟨HL, B, hsplit, hHL, hBS, hBn⟩ := h.exists_gluing_decomposition_of_range_one hhJ k
  obtain ⟨w, m, W, x, hw, hwS, hwD, hwE, hW, hmD, hwx, hxnorm, hxP, hbounds⟩ :=
    h.exists_uniform_leading_bounds_of_isViable hh hhJ hpos hL hq hΔ HL B hsplit hHL hBS hBn
      hΩ hgap hspan hviable
  refine ⟨HL, B, w, m, W, x, hsplit, hHL, hBS, hBn, hw, hwS, hwD, hwE, hW, hmD, hwx, hxnorm,
    hxP, fun X hX ↦ ?_⟩
  obtain ⟨σ, hσ, htr, hσP, hσX, hmin, -, -⟩ :=
    Matrix.exists_boundary_density_minimizer _ (leftCutOperator k HL) X _
      (WithLp.toLp 2 x) hxnorm hxP hX
  obtain ⟨u, μ, hu, huσ, -, hmax⟩ := hσ.exists_unit_eigenvector_max_eigenvalue htr
  exact ⟨σ, u, μ, hσ, htr, hσP, hσX, hmin, hu, huσ,
    hbounds X hX σ hσ htr hσP hσX hmin u μ hu huσ hmax⟩

end TNLean.MPS.AreaLaw
