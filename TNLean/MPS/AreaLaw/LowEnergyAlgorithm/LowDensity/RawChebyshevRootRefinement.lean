/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLDTreeOutput
import QICLean.Spectral.Filter.ChebyshevSpectralProjector
import QICLean.Analysis.Subspace.ViableSubspaceErrorReduction

/-!
# Whole-chain raw Chebyshev root refinement with zero generator blowup

On the full chain `[0, L)`, the exterior is empty, so no five-region clipping or tensor
decomposition is needed to refine a root subspace `S0` from `G(c₁)` to `G(c₀)` (`0 ≤ c₀ < c₁`).
Applying a single raw Chebyshev polynomial `K = p(H)` (`N = 1`) of explicit degree
`⌈(log (64 / δ) / 4) √((max c₁ L - c₀) / (c₁ - c₀))⌉` directly maps `S0` into a subspace of
dimension at most `dim S0` that is `δ / 8`-close to `G(c₀)` with zero clipping error (`ν = 0`).
Collective trimming against a bandwidth-uniform orthonormal MPS reference space then yields a
refined space `R` that is `δ`-close to `G(c₀)` with open-MPS bond dimension bounded by
`count * ⌈256 * DrefR² * (L + 1) * count / δ²⌉` — eliminating the quasi-polynomial `Dδ^(2 aδ)`
generator blowup and the short-chain `L ≤ 4 ℓδ` fallback of clipped word refinement.

Composing this single-operator refinement with the bandwidth-uniform `D s²`-bounded printed-node
merge tree (`exists_uniform_bandwidth_ld_printed_node_tree_output`) yields, for one universal pair
`(A, K)` chosen before `etaLD > 0`, a Borel event `Good` of probability `> 1 - 1 / L` (at
`β = 1 / L²`, `L ≥ 2`) on which every sample produces `dim G(etaLD - μ)` orthonormal open-MPS Ritz
vectors of energy at most `E₀ + (etaLD - μ) + δ` under the exact-margin condition `0 < μ ≤ etaLD`
(and likewise for the source buffer `w = μ / (3 log L)` under `μ (⌈log₂ L⌉ + 1) ≤ etaLD · log L`),
with refinement generator count equal to the printed node envelope `M₀ = D s²`.

This supports ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP` (lines 789–853), Lemma `l:er`
(lines 597–622), and Theorem 6.3 (`t:alg2`, lines 1869–1878).

**Local fix (state count and sampling):** as in `UniformBandwidthLDTreeOutput`, exact-margin Ritz
extraction yields `dim G(etaLD - μ)` states (line 1880), rather than the false-source full-window
count `dim G(etaLD)` refuted by `exists_chain_no_orthonormal_full_window_energy_le`; `β` and `s`
parametrize sampling, with `β = 1 / L²` giving probability `> 1 - 1 / L`.

**Scope restriction (modified tree and running time):** the tree retains full leaves (`≤ 4 ℓ`),
one final collective trim per long node, `q ≥ 2` in the merge tree (while standalone raw Chebyshev
root refinement holds for every positive local dimension `q ≥ 1`), and asserts no running-time
bound or identification with the printed `Generate` procedure. The extra buffer level, fixed
bandwidth dependence, clipping error, short-chain refinement fallback, and `Dδ^(2 aδ)` generator
blowup are all eliminated here. See `docs/paper-gaps/alvv16_low_energy_family_scope.tex` and
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace ENNReal
open scoped Matrix.Norms.L2Operator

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

private theorem hasRawChebyshevRefinedRitzOutput_mono_energy {L q count : ℕ}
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

private theorem spectralSpanLE_ne_bot_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    Submodule.spectralSpanLE hA.eigenvectorBasis hA.eigenvalues (minEigenvalue hA + c) ≠ ⊥ := by
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
  exact hA.spectralSpanLE_ne_bot_of_mem_spectrum
    (by simpa only [hi] using hA.eigenvalues_mem_spectrum_real i) (by linarith only [hc])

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
    rw [mul_pow, ← Real.exp_nat_mul]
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
        {j | hSymm.eigenvalues finrank_euclideanSpace j ≤ c}) :=
    hRaw.spectralSpanLE_eigenvectorBasis_eq c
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
    simp only [nativeFullIntervalSpace, Submodule.mem_map, LinearEquiv.coe_coe,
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

private theorem one_le_floor_exp_and_log_le {E : ℝ} (hE : 0 ≤ E) :
    1 ≤ ⌊Real.exp E⌋₊ ∧ Real.log (⌊Real.exp E⌋₊ : ℝ) ≤ E := by
  have hf : 1 ≤ ⌊Real.exp E⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp hE)
  exact ⟨hf, (Real.log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le hf)
    (Nat.floor_le (Real.exp_nonneg E))).trans_eq (Real.log_exp E)⟩

private theorem le_floor_exp_of_log_le {B : ℕ} {E : ℝ} (hB : 1 ≤ B)
    (hlog : Real.log (B : ℝ) ≤ E) : B ≤ ⌊Real.exp E⌋₊ :=
  Nat.le_floor ((Real.exp_log (by exact_mod_cast Nat.zero_lt_one.trans_le hB)).symm.trans_le
    (Real.exp_le_exp.mpr hlog))

private theorem log_mul_mul_le {a b c : ℕ} {E : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hE : Real.log (c : ℝ) ≤ E) :
    Real.log ((a * b * c : ℕ) : ℝ) ≤ Real.log (a : ℝ) + Real.log (b : ℝ) + E := by
  have h1 : (0 : ℝ) < a := by exact_mod_cast Nat.zero_lt_one.trans_le ha
  have h2 : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_one.trans_le hb
  have h3 : (0 : ℝ) < c := by exact_mod_cast Nat.zero_lt_one.trans_le hc
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) h3.ne', Real.log_mul h1.ne' h2.ne']
  linarith only [hE]

private theorem uniformLDBasisLogBound_nonneg_pos {K etaLD v eps : ℝ} {L q rInner : ℕ}
    (hK : 0 < K) (hLD : 0 < etaLD) (hv : 0 < v) (hq : 0 < q) (heps0 : 0 < eps)
    (heps1 : eps ≤ 1) : 0 ≤ uniformLDBasisLogBound K L q rInner etaLD v eps := by
  set g : ℝ := min (min v (etaLD / 2) / 6) 1
  set u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  set a : ℝ := 16 + Real.log (1 / g) +
    Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  change 0 ≤ K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
    (1 + Real.log a)
  have hg : 0 < g := lt_min (div_pos (lt_min hv (by positivity)) (by norm_num)) (by norm_num)
  have hinv : 1 ≤ 1 / g :=
    (le_div_iff₀ hg).mpr (by simpa only [one_mul] using (min_le_right _ 1 : g ≤ 1))
  have harg : 1 ≤ 1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps := by
    rw [one_le_div heps0]
    nlinarith only [heps1, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) rInner]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  have hu : 0 ≤ u := by
    dsimp only [u]; linarith [Real.log_nonneg hqR, Real.log_nonneg hinv, hlogeta]
  have ha : 1 ≤ a := by
    dsimp only [a]; linarith [Real.log_nonneg hinv, Real.log_nonneg harg, hlogeta]
  have _ := Real.log_nonneg ha
  have _ := Real.rpow_nonneg (show 0 ≤ 1 / g by positivity) (1 / 4)
  have _ := Real.rpow_nonneg (show 0 ≤ a by linarith only [ha]) (3 / 4)
  positivity

private theorem uniformLDBasisLogBound_mono_K {K1 K2 etaLD v eps : ℝ} {L q rInner : ℕ}
    (hK1 : 0 < K1) (hK12 : K1 ≤ K2) (hLD : 0 < etaLD) (hv : 0 < v) (hq : 0 < q)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    uniformLDBasisLogBound K1 L q rInner etaLD v eps ≤
      uniformLDBasisLogBound K2 L q rInner etaLD v eps := by
  have h0 := uniformLDBasisLogBound_nonneg_pos (L := L) (q := q) (rInner := rInner)
    hK1 hLD hv hq heps0 heps1
  unfold uniformLDBasisLogBound at h0 ⊢
  dsimp only at h0 ⊢
  rw [mul_assoc K1] at h0 ⊢
  rw [mul_assoc K2]
  exact mul_le_mul_of_nonneg_right hK12 (nonneg_of_mul_nonneg_right h0 hK1)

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
    uniformLDBasisLogBound_nonneg_pos (lt_of_lt_of_le hK hKK') hLD hv hq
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
    ⟨_, hVG0, hGV0, hMPS0⟩
  have hveq : etaLD - (etaLD - c₀) = c₀ := by ring
  rw [hveq] at hlogB hVG hGV hMPS
  have hB_le : B ≤ Bref := le_floor_exp_of_log_le hB (hlogB.trans (uniformLDBasisLogBound_mono_K
    hK hKK' hLD hv hq (by positivity) (by linarith only [hd1])))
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
      have hc : (0 : ℝ) < 256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) := by positivity
      have hreal : (Matrix.schmidtRank (WithLp.ofLp
          (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) : ℝ) ≤
          256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) * (count : ℝ) / delta' ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hbound hc.le
        calc _ = (256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1)) *
              (delta' ^ 2 / (256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1)) *
                (Matrix.schmidtRank (WithLp.ofLp
                  (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) : ℝ)) := by
              field_simp
          _ ≤ _ := hmul
      exact_mod_cast hreal.trans (Nat.le_ceil _)
    have hDle : (Dref : ℝ) ≤ (DrefR : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (rInner * rG) hB_le
    have hbond : count * ⌈256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) * (count : ℝ) / delta' ^ 2⌉₊ ≤
        Bout := Nat.mul_le_mul_left count (Nat.ceil_mono (by gcongr))
    exact ((isOpenMPS_fullIntervalRead_of_mem_span vectors hrank (by rw [← hspan]; exact hy)).mono
      (Nat.mul_le_mul_right _ hn)).mono hbond
  obtain ⟨ψ, hψ, hψmem, hψE⟩ :=
    Matrix.exists_orthonormal_ritz_energy_le hRaw hc₀ hδ (nativeFullIntervalSpace L q R) hRclose
  exact ⟨p, B, R, ψ, hdeg, hpa, hB, hB_le, rfl, hRdim, hRclose, hRnMPS, hψ, hψmem,
    fun j ↦ hRnMPS (ψ j) (Submodule.ritzSubspace_le _ _ _ (hψmem j)), hψE⟩

/-- **Bandwidth-uniform `D s²`-bounded merge tree with single-operator raw Chebyshev root
refinement.** Under the sharp tree depth condition `3 w ⌈log₂ L⌉ ≤ etaLD` and ANY target cutoff
`0 ≤ c₀ < etaLD - 3 w ⌈log₂ L⌉`, one universal pair `(A, K)` quantified before `etaLD > 0` yields
`HasUniformLDPrintedNodeTree` whose Borel event `Good` (`μ(Good) ≥ 1 - (L - 1) β`) supplies
sample-independent refined bond bounds at generator count `M₀ = D s²` (no `Dδ^(2 aδ)` blowup) and
per-sample `HasRawChebyshevRefinedRitzOutput` returning `dim G(c₀)` orthonormal open-MPS Ritz
vectors of energy `≤ E₀ + c₀ + δ`. ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines
1869–1878. -/
theorem exists_uniform_bandwidth_ld_printed_node_tree_raw_chebyshev_output :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD →
      ∀ (c₀ : ℝ), 0 ≤ c₀ → c₀ < etaLD - 3 * w * (Nat.clog 2 L : ℝ) →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let eta := etaLD - 3 * w * Nat.clog 2 L
      HasUniformLDPrintedNodeTree A K m etaLD w Φ h0 hq
        (fun _ _ _ _ M0 Good S0 ↦
          ∀ δ : ℝ, 0 < δ → δ < 1 →
          let rInner := Module.finrank ℂ (G c₀)
          let delta' := ldOutputAccuracy c₀ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (n := Fin L → Fin q) (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
          let DrefR := rInner * rG *
            ⌊Real.exp (uniformLDBasisLogBound K L q rInner etaLD (etaLD - c₀) (delta' / 48))⌋₊
          let Bout :=
            rawChebyshevRefinedOutputBond K L q M0 rInner rG etaLD (etaLD - c₀) delta'
          (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M0 : ℝ) ^ 2 / delta' ^ 2 ∧
          Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
            Real.log ((L : ℝ) + 1) + 2 * Real.log (M0 : ℝ) + 2 * Real.log (1 / delta') ∧
          ∀ U ∈ Good,
            Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q (S0 U)) (G eta) ∧
            HasRawChebyshevRefinedRitzOutput K M0 etaLD c₀ eta (etaLD - c₀) c₀ δ h0
              (by omega) (S0 U)) := by
  obtain ⟨A, Ktree, hA100, hKtree, htree, _⟩ := exists_uniform_bandwidth_ld_printed_node_tree_output
  obtain ⟨Kref, hKref, href⟩ :=
    exists_uniform_bandwidth_raw_chebyshev_root_refinement_orthonormal_ritz_output
  let K : ℝ := max Ktree Kref
  refine ⟨A, K, hA100, lt_of_lt_of_le hKtree (le_max_left _ _), ?_⟩
  intro etaLD hLD L q m w hq hqm hw hdepth c₀ hc₀ hc₀lt Φ h0 h1 config hRaw G rG eta
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    htree K (le_max_left _ _) etaLD hLD L q m w hq hqm hw hdepth Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, _⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun δ hδ hδ1 ↦ ?_⟩
  have hM0_pos : 1 ≤ ((4 * m) * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) +
      Real.log (1 / min w 1) + Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊ ^ 2) ^
      (44 * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) + Real.log (1 / min w 1) +
        Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊) *
      Nat.ceil (4096 * (rG : ℝ) * (1 + Real.log (rG : ℝ) +
        Real.log ((((4 * m) * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) +
          Real.log (1 / min w 1) + Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊ ^ 2) ^
          (44 * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) + Real.log (1 / min w 1) +
            Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊) : ℕ) : ℝ) +
        Real.log (1 / beta))) ^ 2 := by
    have hD1 : 1 ≤ ((4 * m) * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) +
        Real.log (1 / min w 1) + Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊ ^ 2) ^
        (44 * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) + Real.log (1 / min w 1) +
          Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊) :=
      Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (pow_pos (by omega) 2))
    have hrG1 : 1 ≤ rG :=
      Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
    have hs1 : 1 ≤ Nat.ceil (4096 * (rG : ℝ) * (1 + Real.log (rG : ℝ) +
        Real.log ((((4 * m) * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) +
          Real.log (1 / min w 1) + Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊ ^ 2) ^
          (44 * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) + Real.log (1 / min w 1) +
            Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊) : ℕ) : ℝ) +
        Real.log (1 / beta))) := by
      have h1 : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG1)
      have h2 : 0 ≤ Real.log ((((4 * m) * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) +
          Real.log (1 / min w 1) + Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊ ^ 2) ^
          (44 * ⌈A * (1 + Real.log ((4 * m : ℕ) : ℝ) + Real.log (1 / min w 1) +
            Real.log (1 + etaLD)) ^ 2 / min w 1 + etaLD⌉₊) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hD1)
      have h3 : 0 ≤ Real.log (1 / beta) := Real.log_nonneg ((one_le_div h0b).2 h1b.le)
      have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG1
      exact Nat.one_le_ceil_iff.mpr (by nlinarith only [h1, h2, h3, hrGR])
    exact Nat.mul_pos hD1 (pow_pos hs1 2)
  have hetaLe : eta ≤ etaLD := by
    dsimp only [eta]; nlinarith only [hw, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L)]
  obtain ⟨hBounds, hritz⟩ := href K (le_max_right _ _) etaLD hLD L q (by omega) Φ h0 h1
    c₀ eta hc₀ hc₀lt hetaLe _ hM0_pos δ hδ hδ1
  refine ⟨hBounds.2.2.2.2.2.2.2.1, hBounds.2.2.2.2.2.2.2.2, fun U hU ↦ ?_⟩
  have hS0close := (isViable_fullInterval_iff_isCloseTo _ (G eta)).mp
    (by simpa only [Nat.sub_zero] using hU.1)
  exact ⟨hS0close, hritz _ hS0close ((hfin U 0 L (Nat.zero_le L) le_rfl).trans hcountLe)⟩

/-- **High-probability (`> 1 - 1 / L`) bandwidth-uniform `D s²`-bounded tree with raw Chebyshev
root refinement (exact margin `0 < μ ≤ etaLD`).** With `w = μ / (3 (⌈log₂ L⌉ + 1))` and
`β = 1 / L²` (`L ≥ 2`), one universal pair `(A, K)` before `etaLD > 0` gives a Borel event `Good`
of probability `> 1 - 1 / L` on which every sample produces `dim G(etaLD - μ)` orthonormal open-MPS
Ritz vectors of energy `≤ E₀ + (etaLD - μ) + δ` via single-operator raw Chebyshev refinement with
generator count `M₀ = D s²` (zero clipping error, no `Dδ^(2 aδ)` blowup). ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_printed_node_tree_raw_chebyshev_high_prob :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ → μ ≤ etaLD →
      let w : ℝ := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      let eta := etaLD - 3 * w * Nat.clog 2 L
      HasUniformLDPrintedNodeTree A K m etaLD w Φ h0 hq
        (fun _ beta _ _ M0 Good S0 ↦
          beta = 1 / (L : ℝ) ^ 2 →
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
              intervalSamplingMeasure L q Good ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              ∀ U ∈ Good,
                HasRawChebyshevRefinedRitzOutput K M0 etaLD (etaLD - μ) eta μ (etaLD - μ) δ
                  h0 (by omega) (S0 U)) := by
  obtain ⟨A, K, hA100, hK, hout⟩ :=
    exists_uniform_bandwidth_ld_printed_node_tree_raw_chebyshev_output
  refine ⟨A, K, hA100, hK, ?_⟩
  intro etaLD hLD L q m μ hL hq hqm hμ hμLD w Φ h0 h1 eta
  have hK1 : (0 : ℝ) < (Nat.clog 2 L : ℝ) + 1 := by positivity
  have hw : 0 < w := by dsimp only [w]; positivity
  have hw_eq : 3 * w * ((Nat.clog 2 L : ℝ) + 1) = μ := by dsimp only [w]; field_simp [hK1.ne']
  have hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD := by nlinarith only [hw_eq, hμLD, hw]
  have hc₀lt : etaLD - μ < eta := by dsimp only [eta]; linarith only [hw_eq, hw]
  have hv_eq : etaLD - (etaLD - μ) = μ := by ring
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hout etaLD hLD L q m w hq hqm hw hdepth (etaLD - μ) (by linarith only [hμLD]) hc₀lt Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun hbeq ↦ ?_⟩
  subst hbeq
  obtain ⟨hComplLt, hSuccGe, hSuccLt, hRealLt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  refine ⟨hComplLt, hSuccGe, hSuccLt, hRealLt, fun δ hδ hδ1 U hU ↦ ?_⟩
  have h := ((hOut δ hδ hδ1).2.2 U hU).2
  rwa [hv_eq] at h

/-- **High-probability (`> 1 - 1 / L`) bandwidth-uniform `D s²`-bounded tree with raw Chebyshev
root refinement (source buffer `w = μ / (3 log L)`).** Under `μ (⌈log₂ L⌉ + 1) ≤ etaLD · log L`
and `β = 1 / L²` (`L ≥ 2`), every sample in `Good` (`μ.real Good > 1 - 1 / L`) yields `dim G(x)`
orthonormal open-MPS Ritz vectors of energy `≤ E₀ + (etaLD - μ) + δ` with generator count
`M₀ = D s²` (no `Dδ^(2 aδ)` blowup). ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines
1869–1878. -/
theorem exists_uniform_bandwidth_ld_printed_node_tree_raw_chebyshev_source_buffer_high_prob :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (μ : ℝ) (_hL : 2 ≤ L) (hq : 2 ≤ q), q ≤ m → 0 < μ →
      μ * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD * Real.log L →
      let w : ℝ := μ / (3 * Real.log L)
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i),
        (∀ i, Φ.term i ≤ 1) →
      let eta := etaLD - 3 * w * Nat.clog 2 L
      let x := eta - 3 * w
      HasUniformLDPrintedNodeTree A K m etaLD w Φ h0 hq
        (fun _ beta _ _ M0 Good S0 ↦
          beta = 1 / (L : ℝ) ^ 2 →
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ((L - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (L : ℝ) ^ 2) ≤
              intervalSamplingMeasure L q Good ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              ∀ U ∈ Good,
                HasRawChebyshevRefinedRitzOutput K M0 etaLD x eta (etaLD - x) (etaLD - μ) δ
                  h0 (by omega) (S0 U)) := by
  obtain ⟨A, K, hA100, hK, hout⟩ :=
    exists_uniform_bandwidth_ld_printed_node_tree_raw_chebyshev_output
  refine ⟨A, K, hA100, hK, ?_⟩
  intro etaLD hLD L q m μ hL hq hqm hμ hμLD w Φ h0 h1 eta x
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hw : 0 < w := by dsimp only [w]; positivity
  have hdepth1 : 3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 1) =
        μ * ((Nat.clog 2 L : ℝ) + 1) / Real.log L by dsimp only [w]; field_simp [hlogL.ne'],
      div_le_iff₀ hlogL]
    exact hμLD
  have hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD := by linarith only [hdepth1, hw]
  have hx0 : 0 ≤ x := by dsimp only [x, eta]; linarith only [hdepth1]
  have hxlt : x < eta := by dsimp only [x]; linarith only [hw]
  obtain ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, hbeta⟩ :=
    hout etaLD hLD L q m w hq hqm hw hdepth x hx0 hxlt Φ h0 h1
  refine ⟨hell, hlogD, N, F, hN, hBtree, hlogBtree, hDref, hlogDref, fun beta h0b h1b ↦ ?_⟩
  obtain ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, hOut⟩ := hbeta beta h0b h1b
  refine ⟨hs, hcountLe, hfin, hMeas, hCompl, hSucc, fun hbeq ↦ ?_⟩
  subst hbeq
  obtain ⟨hComplLt, hSuccGe, hSuccLt, hRealLt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  refine ⟨hComplLt, hSuccGe, hSuccLt, hRealLt, fun δ hδ hδ1 U hU ↦ ?_⟩
  exact hasRawChebyshevRefinedRitzOutput_mono_energy ((hOut δ hδ hδ1).2.2 U hU).2 (by
    have hbuf := source_buffer_le_window_shortening hL hμ.le
    dsimp only [x, eta, w]; linarith only [hbuf])

end RawChebyshevRefinementAndTreeOutput

end TNLean.MPS.AreaLaw.ALVV
