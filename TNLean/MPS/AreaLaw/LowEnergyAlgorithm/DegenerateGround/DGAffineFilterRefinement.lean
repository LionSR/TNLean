/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.AffineFilterTrimConvergence
public import QICLean.Spectral.Eigenvalue.RitzCompression
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalGroundReference
import QICLean.Spectral.LowEnergy.RitzGroundSpaceCloseness
import QICLean.Spectral.LowEnergy.Coordinates
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Analysis.Projection.ProjectedPositiveEnergy

/-!
# Step 3 affine filter-and-trim refinement and subpolynomial reference bounds for gapped chains

This module develops the Step 3 root-refinement and reference-bond layer shared by both the
degenerate-ground-space (`t:alg1`) and unique frustration-free (`t:unique`) CSLib query programs
of ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1643), Theorem 6.1 (`t:alg1`), and
Theorem 6.2 (`t:unique`):

- `dgReferenceLogBound`, `dgReferenceBond`, and `exists_dg_isOpenMPS_reference_subspace_of_gap`:
  deterministic open-MPS ground-space reference subspace and bond bound `r² ⌊exp E_ref⌋₊` under a
  spectral gap `γ > 0`, covering flat spectra without requiring an excited eigenvalue witness.
- `dgStep3TargetCloseness`, `dgAffineRefinementRefBond`, `dgAffineRefinementTrimRadius`,
  `dgAffineRefinementOutputBond`, and `exists_dg_affine_filter_trim_ritz_output`: instantiates
  `isCloseTo_fullIntervalFilterTrimIterate_affine` at `c₀ = 0`, `c₁ = γ / 2`, `etaLD = γ`, and
  `A = affineFilterScale L γ = 2 (L + γ + 1)` (giving zero in-band amplification `M_amp = 1` and
  no `‖H‖ = 0` singularity), returning simultaneous mutual `δ / 2`-closeness, energy `≤ E₀ + δ`,
  and certified open-MPS bond `Bout` for every orthonormal Ritz basis.
- `dg_reference_bond_le_rpow`: via Young's inequality on `b^{3/4} (1 + log b)`, bounds the
  reference bond factor `⌊exp E_ref⌋₊` by `C * (L + 2) ^ α` for any target exponent `α > 0`
  independent of `(q, γ)`.
- `inv_dgStep3TargetCloseness_le_poly` and `two_le_uniform_sample_size`: shared scalar parameter
  bounds for `1 / dgStep3TargetCloseness` and uniform merge-tree sample thresholds.

**Scope restriction (gap dependence):** The reference bond envelope uses the clipped gap
`min γ 1`; see `docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

@[expose] public section

open ManyBody (interval)
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section ReferenceParameters

/-- Logarithmic open-MPS reference bond envelope for a gapped ground space of dimension `r` at
accuracy `ε ∈ (0, 1]`. Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9 and `t:alg1`. -/
noncomputable def dgReferenceLogBound (K : ℝ) (L q r : ℕ) (γ ε : ℝ) : ℝ :=
  let g := min γ 1
  let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  let b := 16 + Real.log (1 / g) + Real.log (32 * (r : ℝ) * ((L : ℝ) + 1) / ε)
  K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) * (1 + Real.log b)

/-- Deterministic open-MPS reference bond `r² ⌊exp (dgReferenceLogBound K L q r γ ε)⌋₊` for a
gapped ground space of dimension `r` at accuracy `ε ∈ (0, 1]`. Supporting ALVV,
arXiv:1602.08828v2, Theorem 4.9 and `t:alg1`. -/
noncomputable def dgReferenceBond (K : ℝ) (L q r : ℕ) (γ ε : ℝ) : ℕ :=
  r ^ 2 * ⌊Real.exp (dgReferenceLogBound K L q r γ ε)⌋₊

/-- Target closeness `δ' = min(1/2, min(δ γ / 4, δ / 4) / (L + 1))` for Step 3 affine refinement
of a gapped ground space, ensuring simultaneous mutual `δ / 2`-closeness and energy excess at most
`δ` for all `γ > 0`. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1643. -/
noncomputable def dgStep3TargetCloseness (δ γ : ℝ) (L : ℕ) : ℝ :=
  min (1 / 2) (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1))

/-- Deterministic Step 3 open-MPS reference bond at per-step budget squared `ζ²`. -/
noncomputable def dgAffineRefinementRefBond (K : ℝ) (L q r : ℕ) (γ δ : ℝ) : ℕ :=
  let delta' := dgStep3TargetCloseness δ γ L
  let ζ := ldAffinePerStepBudget L γ 0 (γ / 2) delta'
  dgReferenceBond K L q r γ (ζ ^ 2)

/-- Explicit collective trimming radius `ξ_R = ζ / (Dref1 √(L + 1))` for the gapped Step 3 affine
filter-and-trim loop. -/
noncomputable def dgAffineRefinementTrimRadius (K : ℝ) (L q r : ℕ) (γ δ : ℝ) : ℝ :=
  let delta' := dgStep3TargetCloseness δ γ L
  ldAffinePerStepBudget L γ 0 (γ / 2) delta' /
    ((dgAffineRefinementRefBond K L q r γ δ : ℝ) * Real.sqrt ((L : ℝ) + 1))

/-- Deterministic certified open-MPS output bond `Bout = count * ⌈count / ξ_R²⌉₊` for the gapped
Step 3 affine filter-and-trim loop and its compressed Ritz basis. -/
noncomputable def dgAffineRefinementOutputBond (K : ℝ) (L q count r : ℕ) (γ δ : ℝ) : ℕ :=
  let xiR := dgAffineRefinementTrimRadius K L q r γ δ
  count * ⌈(count : ℝ) / xiR ^ 2⌉₊

private lemma dgReferenceLogBound_nonneg {K γ ε : ℝ} {L q r : ℕ}
    (hK : 0 < K) (hq : 1 ≤ q) (hr : 1 ≤ r) (hγ : 0 < γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ dgReferenceLogBound K L q r γ ε := by
  dsimp only [dgReferenceLogBound]
  have hg : 0 < min γ 1 := lt_min hγ zero_lt_one
  have hlogg : 0 ≤ Real.log (1 / min γ 1) :=
    Real.log_nonneg ((one_le_div hg).2 (min_le_right γ 1))
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hu : 0 ≤ 1 + Real.log (q : ℝ) + Real.log (1 / min γ 1) := by linarith only [hlogq, hlogg]
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hratio : 1 ≤ 32 * (r : ℝ) * ((L : ℝ) + 1) / ε :=
    (one_le_div hε0).2 (by nlinarith only [hrR, Nat.cast_nonneg (α := ℝ) L, hε1])
  have hb : 1 ≤ 16 + Real.log (1 / min γ 1) + Real.log (32 * (r : ℝ) * ((L : ℝ) + 1) / ε) := by
    have := Real.log_nonneg hratio
    linarith only [hlogg, this]
  have hlogb : 0 ≤ Real.log (16 + Real.log (1 / min γ 1) +
      Real.log (32 * (r : ℝ) * ((L : ℝ) + 1) / ε)) := Real.log_nonneg hb
  positivity

private lemma dgReferenceLogBound_mono_K {K1 K2 γ ε : ℝ} {L q r : ℕ}
    (hK1 : 0 < K1) (hK12 : K1 ≤ K2) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγ : 0 < γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    dgReferenceLogBound K1 L q r γ ε ≤ dgReferenceLogBound K2 L q r γ ε := by
  have hnn := dgReferenceLogBound_nonneg (L := L) hK1 hq hr hγ hε0 hε1
  have hfac : dgReferenceLogBound K2 L q r γ ε =
      (K2 / K1) * dgReferenceLogBound K1 L q r γ ε := by
    simp only [dgReferenceLogBound, ← mul_assoc, div_mul_cancel₀ K2 hK1.ne']
  rw [hfac]
  exact le_mul_of_one_le_left hnn ((one_le_div hK1).2 hK12)

end ReferenceParameters

section GroundReferenceAndRefinement

/-- **Deterministic gapped open-MPS ground-space reference subspace (including flat spectra).**
Supplies one universal `K > 0` such that for every `K' ≥ K`, `L : ℕ`, `q ≥ 1`, nearest-neighbour
interaction `0 ≤ hᵢ ≤ 1` with spectral gap `γ > 0` above `minEigenvalue`, and `ε ∈ (0, 1]`, the
deterministic bond `dgReferenceBond K' L q r γ ε ≥ 1` witnesses an `r`-dimensional reference
subspace `U` mutually `ε`-close to `G = spectralSpanLE (minEigenvalue hRaw)` whose entire span
consists of open-MPS vectors of bond at most `dgReferenceBond K' L q r γ ε`. Supporting ALVV,
arXiv:1602.08828v2, Theorem 4.9 and `t:alg1`, lines 1801–1805. -/
theorem exists_dg_isOpenMPS_reference_subspace_of_gap :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (L q : ℕ) (hq : 1 ≤ q)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (γ : ℝ), 0 < γ →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z) →
        let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw)
        let r := Module.finrank ℂ G
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let Dref := dgReferenceBond K' L q r γ ε
        1 ≤ Dref ∧
        ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
          Module.finrank ℂ U = r ∧
          Submodule.IsCloseTo ε U G ∧ Submodule.IsCloseTo ε G U ∧
          ∀ v ∈ U, IsOpenMPS L q Dref (fun x ↦ v x) := by
  obtain ⟨K, hK, href⟩ := exists_physical_ground_isOpenMPS_reference_subspace
  refine ⟨K, hK, ?_⟩
  intro K' hKK' L q hq Φ h0 h1 γ hγ config hRaw hgap G r ε hε0 hε1 Dref
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨i0, hi0⟩ := minEigenvalue_achieved hRaw
  have hmu : minEigenvalue hRaw ∈ spectrum ℝ Φ.hamiltonian :=
    hi0 ▸ hRaw.eigenvalues_mem_spectrum_real i0
  have hr : 1 ≤ r :=
    Submodule.one_le_finrank_iff.mpr (hRaw.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  obtain ⟨B, hB1, hlogB, U, hdimU, hUG, hGU, hUMPS⟩ :=
    href L q hq Φ h0 h1 (minEigenvalue hRaw) γ hγ hmu hgap ε hε0 hε1
  replace hlogB : Real.log (B : ℝ) ≤ dgReferenceLogBound K L q r γ ε := by
    unfold dgReferenceLogBound
    convert hlogB using 0
  replace hdimU : Module.finrank ℂ U = r := by convert hdimU using 0
  replace hUG : Submodule.IsCloseTo ε U G := by convert hUG using 0
  replace hGU : Submodule.IsCloseTo ε G U := by convert hGU using 0
  replace hUMPS : ∀ v ∈ U, IsOpenMPS L q (r ^ 2 * B) (fun x ↦ v x) := by
    convert hUMPS using 0
  have hlogB' : Real.log (B : ℝ) ≤ dgReferenceLogBound K' L q r γ ε :=
    hlogB.trans (dgReferenceLogBound_mono_K hK hKK' hq hr hγ hε0 hε1)
  have hB_le : B ≤ ⌊Real.exp (dgReferenceLogBound K' L q r γ ε)⌋₊ := by
    apply Nat.le_floor
    exact (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < B))).mp hlogB'
  have hDref1 : 1 ≤ Dref := Nat.mul_pos (pow_pos hr 2) (hB1.trans hB_le)
  exact ⟨hDref1, U, hdimU, hUG, hGU, fun v hv ↦
    (hUMPS v hv).mono (Nat.mul_le_mul_left (r ^ 2) hB_le)⟩

/-- Halving the gap does not change the low spectral span of a gapped Hermitian matrix. -/
private theorem spectralSpanLE_add_half_gap_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {mu γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ z ∈ spectrum ℝ H, z = mu ∨ mu + γ ≤ z) :
    Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (mu + γ / 2) =
      Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    rcases hgap _ (hH.eigenvalues_mem_spectrum_real j) with heq | hge
    · exact Submodule.subset_span ⟨j, heq.le, rfl⟩
    · exact absurd (show hH.eigenvalues j ≤ mu + γ / 2 from hj)
        (not_le.mpr (by linarith only [hge, hγ]))
  · exact Submodule.spectralSpanLE_mono_cutoff _ _ (by linarith only [hγ])

/-- Every vector of a full-interval span with trimming rank bound `count / ξ²` is an open
matrix product state of bond `count ⌈count / ξ²⌉`. -/
private theorem isOpenMPS_of_mem_nativeFullIntervalSpace_of_rankBound {L q count : ℕ}
    {xiR : ℝ} (hxiR0 : 0 < xiR)
    {R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (hRspan : IsIntervalSpanWithRankBound L q 0 L count xiR R) :
    ∀ y ∈ nativeFullIntervalSpace L q R,
      IsOpenMPS L q (count * ⌈(count : ℝ) / xiR ^ 2⌉₊) (fun z ↦ y z) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨n, hn, vectors, hspan, hranks⟩ := hRspan
  have hrank (k : Fin n) (j : ℕ) (hj : j < L - 1) :
      Matrix.schmidtRank (WithLp.ofLp
        (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) ≤
        ⌈(count : ℝ) / xiR ^ 2⌉₊ := by
    have hbound := hranks j hj k
    have hreal : (Matrix.schmidtRank (WithLp.ofLp
        (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) : ℝ) ≤
        (count : ℝ) / xiR ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hxiR0), mul_comm]; exact hbound
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  exact (isOpenMPS_fullIntervalRead_of_mem_span vectors hrank (by rw [← hspan]; exact hy)).mono
    (Nat.mul_le_mul_right _ hn)

/-- A nearest-neighbour Hamiltonian with terms `0 ≤ hᵢ ≤ 1` has norm at most `L`. -/
private theorem norm_bond_hamiltonian_le {L q : ℕ} (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) : ‖Φ.hamiltonian‖ ≤ (L : ℝ) := by
  calc ‖Φ.hamiltonian‖ = ‖∑ i : Fin (L - 1), Φ.term i‖ := rfl
    _ ≤ ∑ i : Fin (L - 1), ‖Φ.term i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (L - 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (CStarAlgebra.norm_le_one_iff_of_nonneg (Φ.term i) (h0 i)).mpr (h1 i)
    _ = ((L - 1 : ℕ) : ℝ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    _ ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1

/-- The trial energy `(‖H‖ - μ) δ' / (1 - δ')` is at most `2 min (δγ/4, δ/4)` once
`‖H‖ - μ ≤ L + 1` and `δ' ≤ min (δγ/4, δ/4) / (L + 1)`, `δ' ≤ 1/2`. -/
private theorem dg_eps_trial_le {N mu delta' δ γ : ℝ} {L : ℕ}
    (hHsub : N - mu ≤ (L : ℝ) + 1) (hd0 : 0 < delta') (hd_half : delta' ≤ 1 / 2)
    (hdelta_le_min : delta' ≤ min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)) :
    (N - mu) * delta' / (1 - delta') ≤ 2 * min (δ * γ / 4) (δ / 4) := by
  have hden_half : (1 / 2 : ℝ) ≤ 1 - delta' := by linarith only [hd_half]
  have hdelta_ratio : delta' / (1 - delta') ≤ 2 * delta' := by
    rw [div_le_iff₀ (by linarith only [hd_half])]
    nlinarith only [hd0, hden_half]
  calc (N - mu) * delta' / (1 - delta') = (N - mu) * (delta' / (1 - delta')) := by ring
    _ ≤ ((L : ℝ) + 1) * (2 * delta') :=
          mul_le_mul hHsub hdelta_ratio (div_nonneg hd0.le (by linarith only [hd_half]))
            (by positivity)
    _ ≤ ((L : ℝ) + 1) * (2 * (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1))) := by gcongr
    _ = 2 * min (δ * γ / 4) (δ / 4) := by
          have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hL1]

/-- `√((L - 1) D²) ≤ D √(L + 1)`. -/
private theorem sqrt_trim_count_le (L D : ℕ) :
    Real.sqrt (((L - 1 : ℕ) : ℝ) * (D ^ 2 : ℕ)) ≤ (D : ℝ) * Real.sqrt ((L : ℝ) + 1) := by
  have hLle : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (by omega : L - 1 ≤ L + 1)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLle) (Nat.cast_nonneg _)

/-- **Step 3 affine filter-and-trim root refinement and Ritz extraction for a gapped ground space.**
Instantiates `isCloseTo_fullIntervalFilterTrimIterate_affine` at `c₀ = 0`, `c₁ = γ / 2`,
`etaLD = γ`, and `A = affineFilterScale L γ = 2 (L + γ + 1)` (yielding `M_amp = 1` and avoiding
any `‖H‖ = 0` singularity). For every root subspace `S₀` with `dim S₀ ≤ count` that is
`3 / 200`-close to `G`, the `τ`-step iterate `R` satisfies `dim R ≤ count`, `IsCloseTo δ' R G`,
`dim G ≤ dim R`, and every orthonormal basis `ψ : Fin r → _` of the compressed Ritz subspace
consists of open-MPS vectors of bond `≤ Bout` obeying simultaneous mutual `δ / 2`-closeness to `G`
and energy `≤ minEigenvalue + δ`. ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1643),
Theorem `t:alg1`, and Theorem `t:unique`. -/
theorem exists_dg_affine_filter_trim_ritz_output :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (L q : ℕ) (hq : 1 ≤ q)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (γ : ℝ), 0 < γ →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z) →
        let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw)
        let r := Module.finrank ℂ G
        ∀ (count : ℕ) (_hcount : 1 ≤ count) (δ : ℝ), 0 < δ → δ < 1 →
        let delta' := dgStep3TargetCloseness δ γ L
        let A := affineFilterScale L γ
        let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
        let Dref1 := dgAffineRefinementRefBond K' L q r γ δ
        let xiR := dgAffineRefinementTrimRadius K' L q r γ δ
        let Bout := dgAffineRefinementOutputBond K' L q count r γ δ
        (0 < delta' ∧ delta' ≤ 1 / 2 ∧ 1 ≤ τ ∧
          ldAffineAmplificationBound L γ 0 (γ / 2) delta' = 1 ∧
          1 ≤ Dref1 ∧ 0 < xiR ∧ 1 ≤ Bout) ∧
        ∀ (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))),
          Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S₀) G →
          Module.finrank ℂ S₀ ≤ count →
          let R := fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ
          Module.finrank ℂ R ≤ count ∧
          Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) G ∧
          (∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z)) ∧
          r ≤ Module.finrank ℂ (nativeFullIntervalSpace L q R) ∧
          ∀ ψ : Fin r → EuclideanSpace ℂ (Fin L → Fin q),
            Orthonormal ℂ ψ →
            (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
              (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) r) →
            (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
            Submodule.IsCloseTo (δ / 2) G (Submodule.span ℂ (Set.range ψ)) ∧
            Submodule.IsCloseTo (δ / 2) (Submodule.span ℂ (Set.range ψ)) G ∧
            ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
              minEigenvalue hRaw + δ := by
  classical
  obtain ⟨K, hK, href⟩ := exists_dg_isOpenMPS_reference_subspace_of_gap
  refine ⟨K, hK, ?_⟩
  intro K' hKK' L q hq Φ h0 h1 γ hγ config hRaw hgap G r count hcount δ hδ hδ1
    delta' A τ Dref1 xiR Bout
  let : Nonempty (Fin L → Fin q) := config
  have hG_eq_half : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + γ / 2) = G := spectralSpanLE_add_half_gap_eq hRaw hγ hgap
  have hG_eq_zero : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + 0) = G := by rw [add_zero]
  have hd0 : 0 < delta' := lt_min (by norm_num) (div_pos (lt_min (by positivity) (by positivity))
    (by positivity))
  have hd_half : delta' ≤ 1 / 2 := min_le_left _ _
  have hd1 : delta' < 1 := lt_of_le_of_lt hd_half (by norm_num)
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hMamp : ldAffineAmplificationBound L γ 0 (γ / 2) delta' = 1 := by
    simp [ldAffineAmplificationBound]
  let ζ := ldAffinePerStepBudget L γ 0 (γ / 2) delta'
  have hζ_eq : ζ = delta' / (256 * (τ : ℝ)) := by
    dsimp only [ζ, ldAffinePerStepBudget]; rw [hMamp, mul_one]
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast (by omega : 0 < τ)
  have hζ0 : 0 < ζ := by rw [hζ_eq]; positivity
  have hζ1 : ζ < 1 := by
    rw [hζ_eq, div_lt_one (by positivity)]
    have hτR : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
    nlinarith only [hd1, hτR]
  have hζsq0 : 0 < ζ ^ 2 := sq_pos_of_pos hζ0
  have hζsq1 : ζ ^ 2 ≤ 1 := pow_le_one₀ hζ0.le hζ1.le
  obtain ⟨hDref1, Uref, _, hUG, _, hUMPS⟩ :=
    href K' hKK' L q hq Φ h0 h1 γ hγ hgap (ζ ^ 2) hζsq0 hζsq1
  replace hDref1 : 1 ≤ dgReferenceBond K' L q r γ (ζ ^ 2) := by convert hDref1 using 0
  change 1 ≤ Dref1 at hDref1
  replace hUMPS : ∀ v ∈ Uref, IsOpenMPS L q (dgReferenceBond K' L q r γ (ζ ^ 2))
      (fun x ↦ v x) := by
    convert hUMPS using 0
  change ∀ v ∈ Uref, IsOpenMPS L q Dref1 (fun x ↦ v x) at hUMPS
  have hDRpos : (0 : ℝ) < Dref1 := by exact_mod_cast hDref1
  have hxiR0 : 0 < xiR := div_pos hζ0 (mul_pos hDRpos (Real.sqrt_pos.mpr (by positivity)))
  have hBout1 : 1 ≤ Bout := Nat.mul_pos hcount (Nat.one_le_ceil_iff.mpr
    (div_pos (by exact_mod_cast (by omega : 0 < count)) (sq_pos_of_pos hxiR0)))
  refine ⟨⟨hd0, hd_half, hτ1, hMamp, hDref1, hxiR0, hBout1⟩, ?_⟩
  intro S₀ hS₀ hdim0 R
  have hbudget : xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref1 ^ 2 : ℕ)) + Real.sqrt (ζ ^ 2) ≤
      2 * ζ := by
    rw [Real.sqrt_sq hζ0.le]
    have h1 : xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref1 ^ 2 : ℕ)) ≤ ζ := by
      calc xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref1 ^ 2 : ℕ))
          ≤ xiR * ((Dref1 : ℝ) * Real.sqrt ((L : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sqrt_trim_count_le L Dref1) hxiR0.le
        _ = ζ := by
            dsimp only [xiR, dgAffineRefinementTrimRadius, ζ]
            have hDR : (Dref1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : Dref1 ≠ 0)
            have hsq : Real.sqrt ((L : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            change (ldAffinePerStepBudget L γ 0 (γ / 2) delta' /
                ((Dref1 : ℝ) * Real.sqrt ((L : ℝ) + 1))) *
              ((Dref1 : ℝ) * Real.sqrt ((L : ℝ) + 1)) = _
            field_simp [hDR, hsq]
    linarith only [h1]
  have hRclose_raw := isCloseTo_fullIntervalFilterTrimIterate_affine hq hDref1 Φ h0 h1
    (le_refl 0) (half_pos hγ) (half_lt_self hγ) hd0 hd1 hxiR0 Uref
    (by simpa only [hG_eq_half] using hUG) hUMPS hbudget S₀
    (by simpa only [hG_eq_half] using hS₀)
  have hRclose : Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) G := by
    simpa only [hG_eq_zero] using hRclose_raw
  have hRdim : Module.finrank ℂ R ≤ count :=
    (finrank_fullIntervalFilterTrimIterate_le _ xiR S₀ τ).trans hdim0
  have hRspan : IsIntervalSpanWithRankBound L q 0 L count xiR R := by
    have hτeq : τ = (τ - 1) + 1 := (Nat.sub_add_cancel hτ1).symm
    dsimp only [R]; rw [hτeq]
    exact isIntervalSpanWithRankBound_fullIntervalFilterTrimIterate_succ hxiR0 _ S₀ hdim0 (τ - 1)
  have hRMPS : ∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z) :=
    isOpenMPS_of_mem_nativeFullIntervalSpace_of_rankBound hxiR0 hRspan
  have hdim_le : r ≤ Module.finrank ℂ (nativeFullIntervalSpace L q R) := hRclose.finrank_le hd1
  obtain ⟨i0, hi0⟩ := minEigenvalue_achieved hRaw
  have hmu : minEigenvalue hRaw ∈ spectrum ℝ Φ.hamiltonian :=
    hi0 ▸ hRaw.eigenvalues_mem_spectrum_real i0
  have hlow : ∀ z ∈ spectrum ℝ Φ.hamiltonian, minEigenvalue hRaw ≤ z := fun z hz ↦
    (hgap z hz).elim (fun h ↦ h.symm.le) (fun h ↦ by linarith only [h, hγ])
  obtain ⟨hE0, _, heigL⟩ := bond_hamiltonian_eigenvalues_bounds hq Φ h0 h1
  have hHnorm_le : ‖Φ.hamiltonian‖ ≤ (L : ℝ) := norm_bond_hamiltonian_le Φ h0 h1
  have hHsub : ‖Φ.hamiltonian‖ - minEigenvalue hRaw ≤ (L : ℝ) + 1 := by
    linarith only [hHnorm_le, hE0]
  have hHsub_nn : 0 ≤ ‖Φ.hamiltonian‖ - minEigenvalue hRaw :=
    sub_nonneg.mpr ((Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem hmu))
  set eps_trial : ℝ := (‖Φ.hamiltonian‖ - minEigenvalue hRaw) * delta' / (1 - delta')
  have hdelta_le_min : delta' ≤ min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1) := min_le_right _ _
  have heps_trial_le : eps_trial ≤ 2 * min (δ * γ / 4) (δ / 4) :=
    dg_eps_trial_le hHsub hd0 hd_half hdelta_le_min
  have heps_div_γ : eps_trial / γ ≤ δ / 2 := by
    rw [div_le_iff₀ hγ]
    have h1 := heps_trial_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    linarith only [h1]
  have heps_le_δ : eps_trial ≤ δ := by
    have h1 := heps_trial_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    linarith only [h1, hδ]
  set W := nativeFullIntervalSpace L q R
  set hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw
  set Ritz := W.ritzSubspace hSym r
  obtain ⟨hRitz_le, hRitz_dim, hGRitz, hRitzG⟩ :=
    hRaw.ritzSubspace_isCloseTo_ground_of_isCloseTo W hγ hmu hgap hd0.le hd1 hRclose
  replace hRitz_le : Ritz ≤ W := by convert hRitz_le using 0
  replace hRitz_dim : Module.finrank ℂ Ritz = r := by convert hRitz_dim using 0
  have hRitz_energy : ∀ x ∈ Ritz,
      (inner ℂ x (Matrix.toEuclideanLin Φ.hamiltonian x)).re ≤
        (minEigenvalue hRaw + eps_trial) * ‖x‖ ^ 2 := by
    have hCnorm := (hRaw.norm_sub_ground_smul_one_le
      ((Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem hmu)) hlow).2
    have hCsym : (Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
        (Φ.hamiltonian - minEigenvalue hRaw • 1)).toLinearMap.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (hRaw.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])))
    with_reducible_and_instances
      obtain ⟨hVle, hVdim, hVenergy⟩ := hRclose.map_starProjection_energy_le hd0.le hd1
        (Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
          (Φ.hamiltonian - minEigenvalue hRaw • 1)) hCsym
        (hRaw.sub_ground_smul_one_eq_zero_on_spectralSpanLE hlow) hCnorm
    let V : Submodule ℂ W := (G.map W.starProjection.toLinearMap).comap W.subtype
    have hdimV : Module.finrank ℂ V = r := by
      rw [← Submodule.finrank_map_subtype_eq W V,
        (Submodule.map_comap_subtype W _).trans (inf_of_le_right hVle)]
      exact hVdim
    intro x hx
    have hx' : x ∈ W.ritzSubspace hSym (Module.finrank ℂ V) := by simpa only [hdimV] using hx
    refine W.re_inner_apply_le_of_mem_ritzSubspace hSym V (minEigenvalue hRaw + eps_trial) ?_ hx'
    intro y hy
    have hh := hVenergy (y : EuclideanSpace ℂ (Fin L → Fin q)) hy
    have hshift : Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
        (Φ.hamiltonian - minEigenvalue hRaw • 1) y =
        Φ.hamiltonian.toEuclideanLin y -
          minEigenvalue hRaw • (y : EuclideanSpace ℂ (Fin L → Fin q)) := by
      apply WithLp.ofLp_injective 2
      change (Φ.hamiltonian - minEigenvalue hRaw • 1) *ᵥ WithLp.ofLp (y : EuclideanSpace ℂ _) =
        Φ.hamiltonian *ᵥ WithLp.ofLp (y : EuclideanSpace ℂ _) -
          minEigenvalue hRaw • WithLp.ofLp (y : EuclideanSpace ℂ _)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hshift, inner_sub_left] at hh
    simp only [inner_smul_left_eq_smul, map_sub, RCLike.smul_re, inner_self_eq_norm_sq] at hh
    have hsym_eq : (inner ℂ (y : EuclideanSpace ℂ (Fin L → Fin q))
        (Φ.hamiltonian.toEuclideanLin y)).re =
        (inner ℂ (Φ.hamiltonian.toEuclideanLin y) (y : EuclideanSpace ℂ (Fin L → Fin q))).re := by
      rw [← RCLike.re_to_complex, inner_re_symm, RCLike.re_to_complex]
    rw [hsym_eq]
    change (inner ℂ (Φ.hamiltonian.toEuclideanLin (y : EuclideanSpace ℂ (Fin L → Fin q)))
      (y : EuclideanSpace ℂ (Fin L → Fin q))).re -
        minEigenvalue hRaw * ‖(y : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2 ≤
        eps_trial * ‖(y : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2 at hh
    linarith only [hh]
  refine ⟨hRdim, hRclose, hRMPS, hdim_le, fun ψ hψ hψmem ↦ ?_⟩
  have hspan_le : Submodule.span ℂ (Set.range ψ) ≤ Ritz :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hψmem i)
  have hspan_dim : Module.finrank ℂ (Submodule.span ℂ (Set.range ψ)) = r := by
    rw [finrank_span_eq_card hψ.linearIndependent, Fintype.card_fin]
  have hspan_eq : Submodule.span ℂ (Set.range ψ) = Ritz :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_dim.trans hRitz_dim.symm)
  refine ⟨fun i ↦ hRMPS (ψ i) (hRitz_le (hψmem i)), ?_, ?_, fun i ↦ ?_⟩
  · rw [hspan_eq]; exact hGRitz.of_le heps_div_γ
  · rw [hspan_eq]; exact hRitzG.of_le heps_div_γ
  · have hE := hRitz_energy (ψ i) (hψmem i)
    rw [hψ.1 i, one_pow, mul_one] at hE
    linarith only [hE, heps_le_δ]

end GroundReferenceAndRefinement

section SubpolynomialReferenceBound

private lemma rpow_one_eighth_seven_eighths_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 / 8 : ℝ) * y ^ (7 / 8 : ℝ) ≤ x + y := by
  have hm : 0 ≤ max x y := le_trans hx (le_max_left x y)
  calc x ^ (1 / 8 : ℝ) * y ^ (7 / 8 : ℝ)
      ≤ (max x y) ^ (1 / 8 : ℝ) * (max x y) ^ (7 / 8 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hx (le_max_left x y) (by norm_num))
          (Real.rpow_le_rpow hy (le_max_right x y) (by norm_num))
          (Real.rpow_nonneg hy _) (Real.rpow_nonneg hm _)
    _ = max x y := by
        by_cases h0 : max x y = 0
        · simp [h0]
        · rw [← Real.rpow_add (lt_of_le_of_ne hm (Ne.symm h0))]; norm_num
    _ ≤ x + y := max_le (by linarith only [hy]) (by linarith only [hx])

private lemma one_add_log_le_nine_rpow_one_eighth {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 9 * x ^ (1 / 8 : ℝ) := by
  have hxpos : 0 < x := by linarith only [hx]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / 8 : ℝ))
  rw [Real.log_rpow hxpos] at h1
  have h2 : (1 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith only [h1, h2]

private lemma mul_rpow_seven_eighths_le {M η x : ℝ} (hM : 0 ≤ M) (hη : 0 < η) (hx : 0 ≤ x) :
    M * x ^ (7 / 8 : ℝ) ≤ M ^ 8 / η ^ 7 + η * x := by
  have hA : 0 ≤ M ^ 8 / η ^ 7 := by positivity
  have hB : 0 ≤ η * x := mul_nonneg hη.le hx
  have hEq : (M ^ 8 / η ^ 7) ^ (1 / 8 : ℝ) * (η * x) ^ (7 / 8 : ℝ) = M * x ^ (7 / 8 : ℝ) := by
    rw [Real.div_rpow (pow_nonneg hM 8) (pow_nonneg hη.le 7),
      Real.mul_rpow hη.le hx, ← Real.rpow_natCast M 8, ← Real.rpow_mul hM,
      ← Real.rpow_natCast η 7, ← Real.rpow_mul hη.le]
    norm_num
    have hηp : η ^ (7 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
    field_simp [hηp]
  rw [← hEq]
  exact rpow_one_eighth_seven_eighths_le_add hA hB

/-- **Subpolynomial open-MPS reference bond bound with `(q, γ)`-independent exponent.**
For fixed `K > 0`, `q ≥ 1`, `γ > 0`, polynomial envelopes `r ≤ C_r (L + 2)^{p_r}` and
`1 / ε ≤ C_ε (L + 2)^{p_ε}`, and **any** target exponent `α > 0`, Young's inequality on
`b^{3/4} (1 + log b) ≤ 9 b^{7/8}` gives a constant `C > 0` (independent of `(L, r, ε)`) such that
`⌊exp (dgReferenceLogBound K L q r γ ε)⌋₊ ≤ C * (L + 2)^α` and
`dgReferenceBond K L q r γ ε ≤ (C_r² C) * (L + 2)^{2 p_r + α}`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg1` and Theorem `t:unique`. -/
theorem dg_reference_bond_le_rpow {K γ C_r C_ε α : ℝ} {q p_r p_ε : ℕ}
    (hK : 0 < K) (hq : 1 ≤ q) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCε : 1 ≤ C_ε) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L r : ℕ) (ε : ℝ), 2 ≤ L → 1 ≤ r →
        (r : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r →
        0 < ε → ε ≤ 1 → 1 / ε ≤ C_ε * ((L : ℝ) + 2) ^ p_ε →
        ((⌊Real.exp (dgReferenceLogBound K L q r γ ε)⌋₊ : ℕ) : ℝ) ≤
          C * ((L : ℝ) + 2) ^ α ∧
        (dgReferenceBond K L q r γ ε : ℝ) ≤
          (C_r ^ 2 * C) * ((L : ℝ) + 2) ^ ((2 * p_r : ℝ) + α) := by
  let g := min γ 1
  have hg : 0 < g := lt_min hγ zero_lt_one
  have hg1 : g ≤ 1 := min_le_right γ 1
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 hg1)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  let M : ℝ := 9 * K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * u)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let C_b : ℝ := 16 + Real.log (1 / g) + Real.log 32 + Real.log C_r + Real.log C_ε +
    ((p_r + p_ε + 1 : ℕ) : ℝ)
  have hCb_ge1 : 1 ≤ C_b := by
    have h1 : 0 ≤ Real.log (32 : ℝ) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log C_r := Real.log_nonneg hCr
    have h3 : 0 ≤ Real.log C_ε := Real.log_nonneg hCε
    dsimp only [C_b]; linarith only [hlogg, h1, h2, h3, Nat.cast_nonneg (α := ℝ) (p_r + p_ε + 1)]
  let η : ℝ := α / C_b
  have hη : 0 < η := div_pos hα (by linarith only [hCb_ge1])
  let C : ℝ := Real.exp (M ^ 8 / η ^ 7)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro L r ε hL hr hr_le hε0 hε1 hε_le
  let LL := Real.log ((L : ℝ) + 2)
  have hLL1 : 1 ≤ LL := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans h4)
  let b := 16 + Real.log (1 / g) + Real.log (32 * (r : ℝ) * ((L : ℝ) + 1) / ε)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hratio_ge1 : 1 ≤ 32 * (r : ℝ) * ((L : ℝ) + 1) / ε :=
    (one_le_div hε0).2 (by nlinarith only [hrR, Nat.cast_nonneg (α := ℝ) L, hε1])
  have hb_ge1 : 1 ≤ b := by
    have := Real.log_nonneg hratio_ge1
    dsimp only [b]; linarith only [hlogg, this]
  have hratio_le : 32 * (r : ℝ) * ((L : ℝ) + 1) / ε ≤
      32 * C_r * C_ε * ((L : ℝ) + 2) ^ (p_r + p_ε + 1) := by
    rw [div_eq_mul_one_div]
    have hL12 : (L : ℝ) + 1 ≤ (L : ℝ) + 2 := by linarith only []
    calc 32 * (r : ℝ) * ((L : ℝ) + 1) * (1 / ε)
        ≤ 32 * (C_r * ((L : ℝ) + 2) ^ p_r) * ((L : ℝ) + 2) * (C_ε * ((L : ℝ) + 2) ^ p_ε) := by
          gcongr
      _ = 32 * C_r * C_ε * ((L : ℝ) + 2) ^ (p_r + p_ε + 1) := by
          rw [pow_succ, pow_add]; ring
  have hb_le : b ≤ C_b * LL := by
    have hlog := Real.log_le_log (by positivity) hratio_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by linarith only [hCε]),
      Real.log_mul (by norm_num) (by linarith only [hCr]), Real.log_pow] at hlog
    have hbase0 : 0 ≤ 16 + Real.log (1 / g) + Real.log 32 + Real.log C_r + Real.log C_ε := by
      have h1 : 0 ≤ Real.log (32 : ℝ) := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log C_r := Real.log_nonneg hCr
      have h3 : 0 ≤ Real.log C_ε := Real.log_nonneg hCε
      linarith only [hlogg, h1, h2, h3]
    have hmul := mul_le_mul_of_nonneg_left hLL1 hbase0
    dsimp only [b, C_b, LL]
    linarith only [hlog, hmul]
  have hb34 : (1 : ℝ) ≤ b ^ (3 / 4 : ℝ) := Real.one_le_rpow hb_ge1 (by norm_num)
  have h1logb := one_add_log_le_nine_rpow_one_eighth hb_ge1
  have hlogBound_le : dgReferenceLogBound K L q r γ ε ≤ M ^ 8 / η ^ 7 + α * LL := by
    have h1 : dgReferenceLogBound K L q r γ ε ≤ M * b ^ (7 / 8 : ℝ) := by
      have hsum : u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u ≤
          (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * u) * b ^ (3 / 4 : ℝ) := by
        have hpos1 : 0 ≤ u ^ 3 / g := by positivity
        linarith only [hb34, hpos1, mul_nonneg (sub_nonneg.2 hb34) hpos1]
      have hpow : b ^ (3 / 4 : ℝ) * b ^ (1 / 8 : ℝ) = b ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add (by linarith only [hb_ge1])]; norm_num
      have hM_mul : ∀ (k a x y : ℝ), k * (a * x) * (9 * y) = (9 * k * a) * (x * y) := by
        intros; ring
      change K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) * (1 + Real.log b) ≤ _
      calc K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) * (1 + Real.log b)
          ≤ K * ((u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * u) * b ^ (3 / 4 : ℝ)) *
              (9 * b ^ (1 / 8 : ℝ)) := by
            have h0 : 0 ≤ 1 + Real.log b := by linarith only [Real.log_nonneg hb_ge1]
            gcongr
        _ = M * (b ^ (3 / 4 : ℝ) * b ^ (1 / 8 : ℝ)) := hM_mul K _ _ _
        _ = M * b ^ (7 / 8 : ℝ) := by rw [hpow]
    have h2 := mul_rpow_seven_eighths_le hM hη (by linarith only [hb_ge1] : 0 ≤ b)
    have h3 : η * b ≤ α * LL := by
      have hCb_ne : C_b ≠ 0 := by linarith only [hCb_ge1]
      calc η * b ≤ η * (C_b * LL) := mul_le_mul_of_nonneg_left hb_le hη.le
        _ = α * LL := by
            change (α / C_b) * (C_b * LL) = α * LL
            rw [← mul_assoc, div_mul_cancel₀ α hCb_ne]
    exact h1.trans (h2.trans (add_le_add le_rfl h3))
  have hexp_le : Real.exp (dgReferenceLogBound K L q r γ ε) ≤ C * ((L : ℝ) + 2) ^ α := by
    calc Real.exp (dgReferenceLogBound K L q r γ ε)
        ≤ Real.exp (M ^ 8 / η ^ 7 + α * LL) := Real.exp_le_exp.mpr hlogBound_le
      _ = C * Real.exp (α * Real.log ((L : ℝ) + 2)) := by
          rw [Real.exp_add]
      _ = C * ((L : ℝ) + 2) ^ α := by
          rw [mul_comm α, ← Real.rpow_def_of_pos (by positivity)]
  have hfl_le : ((⌊Real.exp (dgReferenceLogBound K L q r γ ε)⌋₊ : ℕ) : ℝ) ≤
      C * ((L : ℝ) + 2) ^ α := (Nat.floor_le (Real.exp_pos _).le).trans hexp_le
  refine ⟨hfl_le, ?_⟩
  have hcast : (dgReferenceBond K L q r γ ε : ℝ) =
      (r : ℝ) ^ 2 * ((⌊Real.exp (dgReferenceLogBound K L q r γ ε)⌋₊ : ℕ) : ℝ) := by
    dsimp only [dgReferenceBond]; push_cast; rfl
  rw [hcast]
  have hmul_alg : ∀ (a b c d : ℝ), (a * b) ^ 2 * (c * d) = (a ^ 2 * c) * (b ^ 2 * d) := by
    intros; ring
  calc (r : ℝ) ^ 2 * ((⌊Real.exp (dgReferenceLogBound K L q r γ ε)⌋₊ : ℕ) : ℝ)
      ≤ (C_r * ((L : ℝ) + 2) ^ p_r) ^ 2 * (C * ((L : ℝ) + 2) ^ α) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2) hfl_le (Nat.cast_nonneg _)
          (by positivity)
    _ = (C_r ^ 2 * C) * ((((L : ℝ) + 2) ^ p_r) ^ 2 * ((L : ℝ) + 2) ^ α) := hmul_alg _ _ _ _
    _ = (C_r ^ 2 * C) * (((L : ℝ) + 2) ^ (2 * p_r) * ((L : ℝ) + 2) ^ α) := by
        rw [← pow_mul, mul_comm p_r 2]
    _ = (C_r ^ 2 * C) * ((L : ℝ) + 2) ^ ((2 * p_r : ℝ) + α) := by
        rw [← Real.rpow_natCast ((L : ℝ) + 2) (2 * p_r), ← Real.rpow_add (by positivity)]
        push_cast; rfl

/-- Polynomial upper bound on `1 / dgStep3TargetCloseness δ γ L` under
`1 / δ ≤ C_δ * (L + 1)^{p_δ}`. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
Theorem `t:alg1`, and Theorem `t:unique`. -/
theorem inv_dgStep3TargetCloseness_le_poly {γ C_δ δ : ℝ} {L p_δ : ℕ}
    (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) (hδ0 : 0 < δ)
    (hδinv : 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ) :
    1 / dgStep3TargetCloseness δ γ L ≤
      (2 + 4 * C_δ * max (1 / γ) 1) * ((L : ℝ) + 2) ^ (p_δ + 1) := by
  let C_d : ℝ := 2 + 4 * C_δ * max (1 / γ) 1
  have hC4nn : 0 ≤ 4 * C_δ * max (1 / γ) 1 := by positivity
  have hCd1 : 1 ≤ C_d := by dsimp only [C_d]; linarith only [hC4nn]
  have hinv_delta : 1 / δ ≤ C_δ * ((L : ℝ) + 2) ^ p_δ :=
    hδinv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_δ)
      (by linarith only [hCδ]))
  have hmin_pos : 0 < min (δ * γ / 4) (δ / 4) := lt_min (by positivity) (by positivity)
  have hbranch2 : 1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)) ≤
      (4 * C_δ * max (1 / γ) 1) * ((L : ℝ) + 2) ^ (p_δ + 1) := by
    rw [one_div_div, div_eq_mul_one_div]
    have h1 : 1 / min (δ * γ / 4) (δ / 4) ≤ 4 * max (1 / γ) 1 * (1 / δ) := by
      rw [div_le_iff₀ hmin_pos]
      rcases le_total (δ * γ / 4) (δ / 4) with hle | hle
      · rw [min_eq_left hle]
        have hmax : 1 / γ ≤ max (1 / γ) 1 := le_max_left _ _
        have hmul : 4 * (1 / γ) * (1 / δ) * (δ * γ / 4) = 1 := by field_simp [hγ.ne', hδ0.ne']
        have hle2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 4))
            (by positivity : (0 : ℝ) ≤ 1 / δ)) (by positivity : (0 : ℝ) ≤ δ * γ / 4)
        linarith only [hmul, hle2]
      · rw [min_eq_right hle]
        have hmax : (1 : ℝ) ≤ max (1 / γ) 1 := le_max_right _ _
        have hmul : 4 * (1 : ℝ) * (1 / δ) * (δ / 4) = 1 := by field_simp [hδ0.ne']
        have hle2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 4))
            (by positivity : (0 : ℝ) ≤ 1 / δ)) (by positivity : (0 : ℝ) ≤ δ / 4)
        linarith only [hmul, hle2]
    have h2 : 1 / min (δ * γ / 4) (δ / 4) ≤ (4 * C_δ * max (1 / γ) 1) * ((L : ℝ) + 2) ^ p_δ :=
      h1.trans ((mul_le_mul_of_nonneg_left hinv_delta (by positivity)).trans_eq (by ring))
    have hL12 : (L : ℝ) + 1 ≤ (L : ℝ) + 2 := by linarith only
    calc ((L : ℝ) + 1) * (1 / min (δ * γ / 4) (δ / 4))
        ≤ ((L : ℝ) + 2) * ((4 * C_δ * max (1 / γ) 1) * ((L : ℝ) + 2) ^ p_δ) := by gcongr
      _ = (4 * C_δ * max (1 / γ) 1) * ((L : ℝ) + 2) ^ (p_δ + 1) := by rw [pow_succ]; ring
  have hinv_min : 1 / dgStep3TargetCloseness δ γ L =
      max 2 (1 / (min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1))) := by
    dsimp only [dgStep3TargetCloseness]
    by_cases h : (1 / 2 : ℝ) ≤ min (δ * γ / 4) (δ / 4) / ((L : ℝ) + 1)
    · rw [min_eq_left h]
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h
      rw [max_eq_left (by linarith only [this])]; norm_num
    · push Not at h
      rw [min_eq_right h.le]
      have := one_div_le_one_div_of_le (div_pos hmin_pos (by positivity)) h.le
      rw [max_eq_right (by linarith only [this])]
  have hpow1 : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ (p_δ + 1) :=
    one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) L])
  rw [hinv_min]
  refine max_le ?_ ?_
  · exact (show (2 : ℝ) ≤ C_d by dsimp only [C_d]; linarith only [hC4nn]).trans
      (le_mul_of_one_le_right (by linarith only [hCd1]) hpow1)
  · exact hbranch2.trans (mul_le_mul_of_nonneg_right (by linarith only []) (by positivity))

/-- Elementary lower bound `2 ≤ ⌈4096 r (1 + log r + log D + log (1 / β))⌉₊` for `1 ≤ D`,
`1 ≤ r`, and `0 < β ≤ 1`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:alg1` and
Theorem `t:unique`. -/
theorem two_le_uniform_sample_size {D r : ℕ} {beta : ℝ}
    (hD : 1 ≤ D) (hr : 1 ≤ r) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) :
    2 ≤ Nat.ceil (4096 * (r : ℝ) *
      (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta))) := by
  set s := Nat.ceil (4096 * (r : ℝ) *
    (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))
  have h1r : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have h2r : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have h3r : 0 ≤ Real.log (1 / beta) := Real.log_nonneg ((one_le_div hbeta).2 hbeta1)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : 1 ≤ 1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta) := by
    linarith only [h1r, h2r, h3r]
  have hceil : 4096 * (r : ℝ) *
      (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)) ≤ (s : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (2 : ℝ) ≤ s by nlinarith only [hrR, hA, hceil])

end SubpolynomialReferenceBound

end TNLean.MPS.AreaLaw.ALVV
