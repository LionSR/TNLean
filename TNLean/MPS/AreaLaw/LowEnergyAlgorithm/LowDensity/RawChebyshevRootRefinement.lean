/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLDTreeParameters
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalViability
public import QICLean.Spectral.Eigenvalue.RitzCompression
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Spectral.LowEnergy.WindowExtraction
import QICLean.Spectral.Filter.ChebyshevSpectralProjector
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityApproximation
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import QICLean.Analysis.Subspace.ViableSubspaceErrorReduction

/-!
# Whole-chain raw Chebyshev root refinement with zero generator blowup

On the full chain `[0, L)`, the exterior is empty, so no five-region clipping or tensor
decomposition is needed to refine a root subspace `S0` from `G(c₁)` to `G(c₀)` (`0 ≤ c₀ < c₁`).
Applying a single raw Chebyshev polynomial `T = p(H)` (`N = 1`) of explicit degree
`⌈(log (64 / δ) / 4) √((max c₁ L - c₀) / (c₁ - c₀))⌉` directly maps `S0` into a subspace of
dimension at most `dim S0` that is `δ / 8`-close to `G(c₀)` with zero clipping error (`ν = 0`).
Collective trimming against a bandwidth-uniform orthonormal MPS reference space then yields a
refined space `R` that is `δ`-close to `G(c₀)` with open-MPS bond dimension bounded by
`count * ⌈256 * DrefR² * (L + 1) * count / δ²⌉`, eliminating the quasi-polynomial
`Dδ^(2 aδ)` (`aδ = ⌈log₂ ⌈32 / δ'⌉⌉`) generator blowup and the short-chain `L ≤ 4 ℓδ`
fallback of clipped word refinement.

This supports ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP` (lines 789–853), Lemma `l:er`
(lines 597–622), and Theorem 6.3 (`t:alg2`, lines 1869–1878).

**Local fix (state count):** exact-margin Ritz extraction yields `dim G(c₀)` states (line 1880),
rather than the false-source full-window count `dim G(η_LD)` refuted by
`exists_chain_no_orthonormal_full_window_energy_le`. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

@[expose] public section

open ManyBody (interval)
open scoped BigOperators ComplexOrder MatrixOrder ENNReal

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section RawChebyshevDefinitions

/-- Explicit Chebyshev polynomial degree for single-operator whole-chain root refinement from
`G(c₁)` to `G(c₀)` at accuracy `delta`: `⌈(log (64 / delta) / 4) √((max c₁ L - c₀) / (c₁ - c₀))⌉`.
ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP`, lines 789–853. -/
noncomputable def rawChebyshevRootDegree (L : ℕ) (c₀ c₁ delta : ℝ) : ℕ :=
  ⌈Real.log (64 / delta) / 4 * Real.sqrt ((max c₁ (L : ℝ) - c₀) / (c₁ - c₀))⌉₊

/-- Deterministic (sample-independent) open-MPS bond dimension bound for whole-chain raw Chebyshev
root refinement with generator count `count` (no `Dδ^(2 aδ)` blowup). ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
noncomputable def rawChebyshevRefinedOutputBond (K : ℝ) (L q count rInner rG : ℕ)
    (etaLD v delta' : ℝ) : ℕ :=
  let DrefR :=
    rInner * rG * ⌊Real.exp (uniformLDBasisLogBound K L q rInner etaLD v (delta' / 48))⌋₊
  count * ⌈256 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (count : ℝ) / delta' ^ 2⌉₊

/-- Whole-chain single-operator raw Chebyshev root refinement and orthonormal open-MPS Ritz
extraction from a root subspace `S0`: applies one Chebyshev polynomial `p(H)` of explicit degree
`rawChebyshevRootDegree L c₀ c₁ delta'`, trims once against a bandwidth-uniform MPS reference space
with zero generator blowup (`dim R ≤ count`), and extracts `dim G(c₀)` pairwise orthonormal open-MPS
Ritz vectors of bond at most `rawChebyshevRefinedOutputBond` and energy at most `E₀ + Eoff + δ`.
ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP` and Theorem 6.3 (`t:alg2`), lines 789–853 and
1869–1878. -/
def HasRawChebyshevRefinedRitzOutput {L q : ℕ} (K : ℝ) (count : ℕ)
    (etaLD c₀ c₁ v Eoff δ : ℝ) {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i)
    (hq : 0 < q) (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) : Prop :=
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  let delta' := ldOutputAccuracy c₀ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
  let rInner := Module.finrank ℂ (G c₀)
  let Bref := ⌊Real.exp (uniformLDBasisLogBound K L q rInner etaLD v (delta' / 48))⌋₊
  let Bout := rawChebyshevRefinedOutputBond K L q count rInner rG etaLD v delta'
  let V := EuclideanSpace ℂ (interval L 0 L → Fin q)
  ∃ (p : Polynomial ℝ) (B : ℕ) (R : Submodule ℂ V)
    (ψ : Fin rInner → EuclideanSpace ℂ (Fin L → Fin q)),
    p.natDegree = rawChebyshevRootDegree L c₀ c₁ delta' ∧
    p.eval (minEigenvalue hRaw + c₀) = 1 ∧
    1 ≤ B ∧ B ≤ Bref ∧
    let Kfull : V →L[ℂ] V :=
      (fullIntervalEquiv L q).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Polynomial.aeval (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) Φ.hamiltonian)
          (p.map (algebraMap ℝ ℂ)) ∘L
        (fullIntervalEquiv L q).toContinuousLinearEquiv.toContinuousLinearMap
    let xiR := delta' / (16 * ((rInner * rG * B : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
    R = intervalTrimSubspace L q 0 L xiR (fun k ↦
      (stdOrthonormalBasis ℂ ↥(S0.map Kfull.toLinearMap) k : V)) ∧
    Module.finrank ℂ R ≤ count ∧
    Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) (G c₀) ∧
    (∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z)) ∧
    Orthonormal ℂ ψ ∧
    (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) rInner) ∧
    (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
    ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
      minEigenvalue hRaw + Eoff + δ

/-- Monotonicity of the energy ceiling in `HasRawChebyshevRefinedRitzOutput`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem hasRawChebyshevRefinedRitzOutput_mono_energy {L q count : ℕ}
    {K etaLD c₀ c₁ v E1 E2 δ : ℝ} {Φ : ManyBody.BondInteraction L q}
    {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 0 < q}
    {S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (h : HasRawChebyshevRefinedRitzOutput K count etaLD c₀ c₁ v E1 δ h0 hq S0) (hE : E1 ≤ E2) :
    HasRawChebyshevRefinedRitzOutput K count etaLD c₀ c₁ v E2 δ h0 hq S0 := by
  obtain ⟨p, B, R, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨p, B, R, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun i ↦ (h12 i).trans (by linarith only [hE])⟩

end RawChebyshevDefinitions

section SingleOperatorChebyshev

private theorem hamiltonian_eigenvalues₀_le_length {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    ∀ j, hRaw.eigenvalues₀ j ≤ (L : ℝ) := by
  intro hRaw j
  have hsub0 : (0 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤
      (((L - 1 : ℕ) : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) - Φ.hamiltonian := by
    have hsum : ∑ i : Fin (L - 1), ((1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) - Φ.term i) =
        (((L - 1 : ℕ) : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) - Φ.hamiltonian := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ]
      rfl
    rw [← hsum]
    exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (h1 i)
  have hpsd : ((((L - 1 : ℕ) : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) -
      Φ.hamiltonian).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hsub0
  let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw
  let u := hSymm.eigenvectorBasis finrank_euclideanSpace j
  let uf : (Fin L → Fin q) → ℂ := fun x ↦ u.ofLp x
  have hu_norm : ‖u‖ = 1 := (hSymm.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 j
  have hu_inner : star uf ⬝ᵥ uf = 1 := by
    have hdot : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hdot
  have hu_eig : Φ.hamiltonian *ᵥ uf = (hRaw.eigenvalues₀ j : ℂ) • uf := by
    have hlin : Matrix.toEuclideanLin Φ.hamiltonian u = (hRaw.eigenvalues₀ j : ℂ) • u :=
      hSymm.apply_eigenvectorBasis finrank_euclideanSpace j
    ext x
    exact congrArg (fun v : EuclideanSpace ℂ (Fin L → Fin q) ↦ v.ofLp x) hlin
  have hq := hpsd.dotProduct_mulVec_nonneg uf
  have hval : star uf ⬝ᵥ ((((L - 1 : ℕ) : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) -
      Φ.hamiltonian) *ᵥ uf = ((L - 1 : ℕ) : ℂ) - (hRaw.eigenvalues₀ j : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu_eig, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hu_inner, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [hval] at hq
  have hre : 0 ≤ (((L - 1 : ℕ) : ℂ) - (hRaw.eigenvalues₀ j : ℂ)).re :=
    (RCLike.nonneg_iff.mp hq).1
  simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re] at hre
  have hLm1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
  linarith only [hre, hLm1]

private theorem minEigenvalue_nonneg_of_terms_nonneg {L q : ℕ} (hq : 0 < q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    0 ≤ minEigenvalue hRaw := by
  intro config hRaw
  let : Nonempty (Fin L → Fin q) := config
  have hpsd : Φ.hamiltonian.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ ↦ h0 i)
  obtain ⟨j, hj⟩ := minEigenvalue_achieved hRaw
  rw [← hj]
  exact hpsd.eigenvalues_nonneg j

private theorem rawChebyshev_suppression_le {L : ℕ} {c₀ c₁ delta : ℝ}
    (hsep : c₀ < c₁) (hdelta : 0 < delta) :
    let n := rawChebyshevRootDegree L c₀ c₁ delta
    let Delta := (2 * Real.exp (-2 * (n : ℝ) *
      Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀)))) ^ 2
    Delta / (1 - (3 / 200 : ℝ)) ^ 2 ≤ delta / 8 := by
  intro n Delta
  have hgap : 0 < c₁ - c₀ := sub_pos.mpr hsep
  have hden : 0 < max c₁ (L : ℝ) - c₀ := lt_of_lt_of_le hgap (sub_le_sub_right (le_max_left _ _) c₀)
  have hrho : 0 < (c₁ - c₀) / (max c₁ (L : ℝ) - c₀) := div_pos hgap hden
  have hinv_sqrt : Real.sqrt ((max c₁ (L : ℝ) - c₀) / (c₁ - c₀)) *
      Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀)) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hden.le hgap.le),
      show (max c₁ (L : ℝ) - c₀) / (c₁ - c₀) * ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀)) = 1 by
        field_simp [hgap.ne', hden.ne'], Real.sqrt_one]
  have hn : Real.log (64 / delta) / 4 * Real.sqrt ((max c₁ (L : ℝ) - c₀) / (c₁ - c₀)) ≤ (n : ℝ) :=
    Nat.le_ceil _
  have hexp_arg : Real.log (64 / delta) ≤
      4 * (n : ℝ) * Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀)) := by
    have hmul := mul_le_mul_of_nonneg_right hn
      (show 0 ≤ 4 * Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀)) by positivity)
    calc Real.log (64 / delta)
        = Real.log (64 / delta) * 1 := (mul_one _).symm
      _ = Real.log (64 / delta) / 4 * Real.sqrt ((max c₁ (L : ℝ) - c₀) / (c₁ - c₀)) *
            (4 * Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀))) := by
          rw [← hinv_sqrt]; ring
      _ ≤ (n : ℝ) * (4 * Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀))) := hmul
      _ = 4 * (n : ℝ) * Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀)) := by ring
  have hDelta_eq : Delta = 4 * Real.exp (-4 * (n : ℝ) *
      Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀))) := by
    dsimp only [Delta]
    rw [mul_pow, ← Real.exp_natCast_mul]
    norm_num only [Nat.cast_ofNat]
    congr 2; ring
  have hDelta16 : Delta ≤ delta / 16 := by
    rw [hDelta_eq]
    have hexp : Real.exp (-4 * (n : ℝ) * Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀))) ≤
        delta / 64 := by
      calc Real.exp (-4 * (n : ℝ) * Real.sqrt ((c₁ - c₀) / (max c₁ (L : ℝ) - c₀)))
          ≤ Real.exp (-Real.log (64 / delta)) := Real.exp_le_exp.mpr (by linarith only [hexp_arg])
        _ = (Real.exp (Real.log (64 / delta)))⁻¹ := Real.exp_neg _
        _ = (64 / delta)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = delta / 64 := by field_simp
    have hmul := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [hmul]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1 - 3 / 200) ^ 2)]
  nlinarith only [hDelta16, hdelta]

/-- **Single-operator whole-chain raw Chebyshev root refinement (pre-trim).** For any positive
local dimension `q ≥ 1`, any `c₀ < c₁`, any `0 < delta`, and any whole-chain subspace `S0`
that is `3/200`-close to `G(c₁)`, there exists a real Chebyshev polynomial `p` of exact degree
`rawChebyshevRootDegree L c₀ c₁ delta` with `p(E₀ + c₀) = 1` such that `Sfilt = S0.map Kfull`
(where `Kfull` is `p(H)` in full-interval coordinates) obeys `dim Sfilt ≤ dim S0` and is
`delta / 8`-close to `G(c₀)` with zero clipping error. ALVV, arXiv:1602.08828v2, Theorem
`thm:Cheby-AGSP` (lines 789–853) and Lemma `l:er` (lines 597–622). -/
theorem rawChebyshev_single_operator_root_closeness
    {L q : ℕ} (hq : 0 < q) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {c₀ c₁ delta : ℝ} (hsep : c₀ < c₁) (hdelta : 0 < delta)
    (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))
    (hS0 : let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0)
        (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + c₁))) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let V := EuclideanSpace ℂ (interval L 0 L → Fin q)
    ∃ p : Polynomial ℝ,
      p.natDegree = rawChebyshevRootDegree L c₀ c₁ delta ∧
      p.eval (minEigenvalue hRaw + c₀) = 1 ∧
      let Kfull : V →L[ℂ] V :=
        (fullIntervalEquiv L q).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          Polynomial.aeval (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) Φ.hamiltonian)
            (p.map (algebraMap ℝ ℂ)) ∘L
          (fullIntervalEquiv L q).toContinuousLinearEquiv.toContinuousLinearMap
      Module.finrank ℂ (S0.map Kfull.toLinearMap) ≤ Module.finrank ℂ S0 ∧
        Submodule.IsCloseTo (delta / 8)
          (nativeFullIntervalSpace L q (S0.map Kfull.toLinearMap))
          (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
            (minEigenvalue hRaw + c₀)) := by
  intro config hRaw V
  let : Nonempty (Fin L → Fin q) := config
  let Hclm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) Φ.hamiltonian
  have hSymm : (Hclm : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin L → Fin q)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw
  let a : ℝ := minEigenvalue hRaw + c₀
  let b : ℝ := minEigenvalue hRaw + c₁
  let u : ℝ := minEigenvalue hRaw + max c₁ (L : ℝ)
  have hab : a < b := by dsimp only [a, b]; linarith only [hsep]
  have hbu : b ≤ u := by dsimp only [b, u]; linarith only [le_max_left c₁ (L : ℝ)]
  have hmin0 : 0 ≤ minEigenvalue hRaw := minEigenvalue_nonneg_of_terms_nonneg hq Φ h0
  have hupper : ∀ j, hSymm.eigenvalues finrank_euclideanSpace j ≤ u := fun j ↦ by
    have hL := hamiltonian_eigenvalues₀_le_length Φ h0 h1 j
    have hmax := le_max_right c₁ (L : ℝ)
    change hRaw.eigenvalues₀ j ≤ minEigenvalue hRaw + max c₁ (L : ℝ)
    linarith only [hL, hmin0, hmax]
  obtain ⟨p, hdeg, hpa, hproj⟩ := Submodule.exists_isSpectralProjector_chebyshev Hclm hSymm
    finrank_euclideanSpace (rawChebyshevRootDegree L c₀ c₁ delta) hab hbu hupper
  let K := Polynomial.aeval Hclm (p.map (algebraMap ℝ ℂ))
  let Kfull : V →L[ℂ] V :=
    (fullIntervalEquiv L q).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      K ∘L (fullIntervalEquiv L q).toContinuousLinearEquiv.toContinuousLinearMap
  have hGeq (c : ℝ) : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues c =
      Submodule.span ℂ (hSymm.eigenvectorBasis finrank_euclideanSpace ''
        {j | hSymm.eigenvalues finrank_euclideanSpace j ≤ c}) := by
    rw [hRaw.spectralSpanLE_eigenvectorBasis_eq c]
    congr 2
  have hTle : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues a ≤
      Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues b :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues hab.le
  obtain ⟨hKT, hKTo, hlow, hhigh⟩ := hproj.contract_between_cutoffs b (fun _ hj ↦ hj.le)
  rw [← hGeq a] at hKT hlow
  rw [← hGeq b] at hKTo hhigh
  have hKToLower : ∀ w ∈ (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues b)ᗮ,
      K w ∈ (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues a)ᗮ :=
    fun w hw ↦ Submodule.orthogonal_le hTle (hKTo w hw)
  have hclose_raw := hS0.map_of_nested_contract K hTle (by norm_num) (sq_nonneg _)
    hKT hKToLower hlow hhigh
  have hba : b - a = c₁ - c₀ := by dsimp only [a, b]; ring
  have hua : u - a = max c₁ (L : ℝ) - c₀ := by dsimp only [a, u]; ring
  rw [hba, hua] at hclose_raw
  have hmap : nativeFullIntervalSpace L q (S0.map Kfull.toLinearMap) =
      (nativeFullIntervalSpace L q S0).map K.toLinearMap := by
    ext y
    simp only [nativeFullIntervalSpace, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨fullIntervalEquiv L q x, ⟨x, hx, rfl⟩, ?_⟩
      simp [Kfull]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨Kfull x, ⟨x, hx, rfl⟩, ?_⟩
      simp [Kfull]
  refine ⟨p, hdeg, hpa, Submodule.finrank_map_le _ _, ?_⟩
  rw [hmap]
  exact hclose_raw.of_le (rawChebyshev_suppression_le hsep hdelta)

end SingleOperatorChebyshev

section RawChebyshevRefinementAndTreeOutput

private theorem raw_trimming_budget {L cuts D : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (hcuts : cuts ≤ L + 1) (hD : 1 ≤ D) :
    let xi := delta / (16 * (D : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xi ∧ 4 * xi * Real.sqrt ((cuts : ℝ) * (D : ℝ) ^ 2) ≤ delta / 4 := by
  intro xi
  have hcutsR : (cuts : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hcuts
  have hroot : Real.sqrt ((cuts : ℝ) * (D : ℝ) ^ 2) ≤ (D : ℝ) * Real.sqrt ((L : ℝ) + 1) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcutsR) (by positivity)
  refine ⟨by dsimp only [xi]; positivity, ?_⟩
  calc 4 * xi * Real.sqrt ((cuts : ℝ) * (D : ℝ) ^ 2)
      ≤ 4 * xi * ((D : ℝ) * Real.sqrt ((L : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = delta / 4 := by dsimp only [xi]; field_simp; ring

private theorem le_ceil_of_scaled_mul_le {r n D L : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (hD : 1 ≤ D)
    (h : δ ^ 2 / (256 * (D : ℝ) ^ 2 * ((L : ℝ) + 1)) * (r : ℝ) ≤ n) :
    r ≤ ⌈256 * (D : ℝ) ^ 2 * ((L : ℝ) + 1) * (n : ℝ) / δ ^ 2⌉₊ := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hc : (0 : ℝ) < 256 * (D : ℝ) ^ 2 * ((L : ℝ) + 1) := by positivity
  have hreal : (r : ℝ) ≤ 256 * (D : ℝ) ^ 2 * ((L : ℝ) + 1) * (n : ℝ) / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
    linarith only [h]
  exact_mod_cast hreal.trans (Nat.le_ceil _)

private theorem mul_ceil_refined_mono {count D D' L : ℕ} {δ : ℝ} (h : D ≤ D') :
    count * ⌈256 * (D : ℝ) ^ 2 * ((L : ℝ) + 1) * (count : ℝ) / δ ^ 2⌉₊ ≤
      count * ⌈256 * (D' : ℝ) ^ 2 * ((L : ℝ) + 1) * (count : ℝ) / δ ^ 2⌉₊ := by
  have hD : (D : ℝ) ≤ D' := Nat.cast_le.mpr h
  exact Nat.mul_le_mul_left count (Nat.ceil_mono (by gcongr))

/-- **Bandwidth-uniform raw Chebyshev root refinement and orthonormal Ritz extraction.** One
universal constant `K > 0`, quantified before `etaLD > 0`, supplies for every `K' ≥ K`, every
`etaLD > 0`, every positive local dimension `q ≥ 1`, every `0 ≤ c₀ < c₁ ≤ etaLD`, every `count ≥ 1`,
and every `0 < δ < 1`:
1. deterministic polynomial and logarithmic bounds on `rawChebyshevRefinedOutputBond` with
   generator count `count` (no `Dδ^(2 aδ)` quasi-polynomial blowup);
2. for every whole-chain subspace `S0` of dimension at most `count` that is `3/200`-close to
   `G(c₁)`, `HasRawChebyshevRefinedRitzOutput` returning a single-operator raw Chebyshev trim `R`
   and `dim G(c₀)` pairwise orthonormal open-MPS Ritz vectors of energy `≤ E₀ + c₀ + δ`.

ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP` (lines 789–853) and Theorem 6.3 (`t:alg2`,
lines 1869–1878). -/
theorem exists_uniform_bandwidth_raw_chebyshev_root_refinement_orthonormal_ritz_output :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (hq : 0 < q),
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → c₀ < c₁ → c₁ ≤ etaLD →
      ∀ (count : ℕ) (_hcount : 1 ≤ count) (δ : ℝ), 0 < δ → δ < 1 →
      let rG := Module.finrank ℂ (G etaLD)
      let rInner := Module.finrank ℂ (G c₀)
      let delta' := ldOutputAccuracy c₀ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
        (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
      let Eref := uniformLDBasisLogBound K' L q rInner etaLD (etaLD - c₀) (delta' / 48)
      let Bref := ⌊Real.exp Eref⌋₊
      let DrefR := rInner * rG * Bref
      let Bout := rawChebyshevRefinedOutputBond K' L q count rInner rG etaLD (etaLD - c₀) delta'
      (0 < delta' ∧ delta' < 1 ∧ 1 ≤ Bref ∧ Real.log (Bref : ℝ) ≤ Eref ∧ 1 ≤ DrefR ∧
        Real.log (DrefR : ℝ) ≤ Real.log (rInner : ℝ) + Real.log (rG : ℝ) + Eref ∧
        1 ≤ Bout ∧
        (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (count : ℝ) ^ 2 / delta' ^ 2 ∧
        Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
          Real.log ((L : ℝ) + 1) + 2 * Real.log (count : ℝ) + 2 * Real.log (1 / delta')) ∧
      ∀ (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))),
        Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0) (G c₁) →
        Module.finrank ℂ S0 ≤ count →
        HasRawChebyshevRefinedRitzOutput K' count etaLD c₀ c₁ (etaLD - c₀) c₀ δ h0 hq S0 := by
  classical
  obtain ⟨K, hK, hbasis⟩ := exists_uniform_bandwidth_low_density_orthonormal_mps_basis
  refine ⟨K, hK, ?_⟩
  intro K' hKK' etaLD hLD L q hq Φ h0 h1 config hRaw G c₀ c₁ hc₀ hsep hc₁ count hcount δ hδ _hδ1
    rG rInner delta' Eref Bref DrefR Bout
  let : Nonempty (Fin L → Fin q) := config
  have hv : 0 < etaLD - c₀ := by linarith only [hsep, hc₁]
  obtain ⟨_, hd0, hd1, _⟩ := Matrix.low_density_output_accuracy hc₀
    (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1))) hδ
  change 0 < delta' at hd0; change delta' < 1 at hd1
  have hrInner : 1 ≤ rInner :=
    Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hc₀)
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBref, hlogBref⟩ := one_le_floor_exp_and_log_le (show 0 ≤ Eref from
    uniformLDBasisLogBound_nonneg (lt_of_lt_of_le hK hKK') hLD hv hq
      (by positivity) (by linarith only [hd1]))
  have hDrefR1 : 1 ≤ DrefR := by
    simpa only [DrefR, one_mul] using Nat.mul_le_mul (Nat.mul_le_mul hrInner hrG) hBref
  obtain ⟨hBout1, hBout_poly, hBout_log⟩ :=
    refined_bond_polynomial_and_log_le (L := L) hcount hDrefR1 hd0 hd1.le
  refine ⟨⟨hd0, hd1, hBref, hlogBref, hDrefR1, log_mul_mul_le hrInner hrG hBref hlogBref,
    hBout1, hBout_poly, hBout_log⟩, fun S0 hS0 hdim0 ↦ ?_⟩
  obtain ⟨B, hB, hlogB, _phi, _hphi, hrest⟩ :=
    hbasis etaLD hLD L q (etaLD - c₀) hq hv Φ h0 h1 (delta' / 48) (by positivity)
      (by linarith only [hd1])
  obtain ⟨_, _, _, _, hVG0, hGV0, _, hMPS0, _⟩ := hrest
  obtain ⟨Uref, hVG, hGV, hMPS⟩ : ∃ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Submodule.IsCloseTo (delta' / 48) Uref (G (etaLD - (etaLD - c₀))) ∧
      Submodule.IsCloseTo (delta' / 48) (G (etaLD - (etaLD - c₀))) Uref ∧
      ∀ y ∈ Uref, IsOpenMPS L q
        (Module.finrank ℂ (G (etaLD - (etaLD - c₀))) * rG * B) (fun z ↦ y z) :=
    by with_reducible exact ⟨_, hVG0, hGV0, hMPS0⟩
  have hveq : etaLD - (etaLD - c₀) = c₀ := by ring
  rw [hveq] at hlogB hVG hGV hMPS
  have hB_le : B ≤ Bref := le_floor_exp_of_log_le hB (hlogB.trans (uniformLDBasisLogBound_mono
    hK hKK' hLD hv le_rfl hq (by with_reducible exact le_rfl)
    (by positivity) (by linarith only [hd1])))
  obtain ⟨p, hdeg, hpa, hfilt_dim, hfilt_close⟩ :=
    rawChebyshev_single_operator_root_closeness hq Φ h0 h1 hsep hd0 S0 hS0
  let V := EuclideanSpace ℂ (interval L 0 L → Fin q)
  let Kfull : V →L[ℂ] V :=
    (fullIntervalEquiv L q).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Polynomial.aeval (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) Φ.hamiltonian)
        (p.map (algebraMap ℝ ℂ)) ∘L
      (fullIntervalEquiv L q).toContinuousLinearEquiv.toContinuousLinearMap
  let Sfilt : Submodule ℂ V := S0.map Kfull.toLinearMap
  let Dref : ℕ := rInner * rG * B
  have hDref : 1 ≤ Dref := by
    simpa only [Dref, one_mul] using Nat.mul_le_mul (Nat.mul_le_mul hrInner hrG) hB
  let xiR : ℝ := delta' / (16 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
  obtain ⟨hxi, hbudget⟩ := raw_trimming_budget (L := L) (cuts := L - 0 - 1) hd0 (by omega) hDref
  let R : Submodule ℂ V := intervalTrimSubspace L q 0 L xiR (fun k ↦
    (stdOrthonormalBasis ℂ ↥Sfilt k : V))
  have hRviable : Submodule.IsViable delta' R
      ((G c₀).map (Entropy.regionTensorCoordinates q (interval L 0 L)).toLinearEquiv.toLinearMap) :=
    (isViable_intervalTrimSubspace_of_reference hDref (by positivity : (0 : ℝ) ≤ delta' / 48)
      (by positivity : (0 : ℝ) ≤ delta' / 8) hxi hGV hVG
      (fun y hy ↦ by simpa only [Dref, Nat.mul_assoc] using hMPS y hy)
      (stdOrthonormalBasis ℂ Sfilt)
      ((isViable_fullInterval_iff_isCloseTo Sfilt (G c₀)).mpr hfilt_close)).of_le
      (by linarith only [hbudget, hd0])
  have hRclose : Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) (G c₀) :=
    (isViable_fullInterval_iff_isCloseTo R (G c₀)).mp hRviable
  have hSfilt_le : Module.finrank ℂ Sfilt ≤ count := hfilt_dim.trans hdim0
  have hRdim : Module.finrank ℂ R ≤ count :=
    (finrank_intervalTrimSubspace_le L q 0 L xiR _).trans hSfilt_le
  have hRspan : IsIntervalSpanWithRankBound L q 0 L count xiR R :=
    isIntervalSpanWithRankBound_intervalTrimSubspace hxi (stdOrthonormalBasis ℂ Sfilt) hSfilt_le
  have hRnMPS : ∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn, vectors, hspan, hranks⟩ := hRspan
    have hxi2 : xiR ^ 2 = delta' ^ 2 / (256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1)) := by
      dsimp only [xiR]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hrank (k : Fin n) (j : ℕ) (hj : j < L - 1) :
        Matrix.schmidtRank (WithLp.ofLp
          (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) ≤
          ⌈256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) * (count : ℝ) / delta' ^ 2⌉₊ := by
      have hbound := hranks j hj k; rw [hxi2] at hbound
      exact le_ceil_of_scaled_mul_le hd0.ne' hDref hbound
    have hbond : count * ⌈256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) * (count : ℝ) / delta' ^ 2⌉₊ ≤
        Bout :=
      mul_ceil_refined_mono (Nat.mul_le_mul_left (rInner * rG) hB_le)
    exact ((isOpenMPS_fullIntervalRead_of_mem_span vectors hrank (by rw [← hspan]; exact hy)).mono
      (Nat.mul_le_mul_right _ hn)).mono hbond
  obtain ⟨ψ, hψ, hψmem, hψE⟩ :=
    Matrix.exists_orthonormal_ritz_energy_le hRaw hc₀ hδ (nativeFullIntervalSpace L q R) hRclose
  have hψMPS := fun j ↦ hRnMPS (ψ j)
    (Submodule.ritzSubspace_le _ _ _ (by with_reducible exact hψmem j))
  unfold HasRawChebyshevRefinedRitzOutput
  with_reducible
    exact ⟨p, B, R, ψ, hdeg, hpa, hB, hB_le, rfl, hRdim, hRclose, hRnMPS, hψ, hψmem,
      hψMPS, hψE⟩

end RawChebyshevRefinementAndTreeOutput

end TNLean.MPS.AreaLaw.ALVV
