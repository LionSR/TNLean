/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityApproximation
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDCanonicalTreeOutput
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.DyadicRegionalLowDensityWordFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport

/-!
# Bandwidth-uniform word families, reference bonds, and root refinement

Using the additive-bandwidth filter scale `ell = ⌈A * v² / g + etaLD⌉₊` from
`UniformBandwidthLowDensityParameters` and the bandwidth-uniform approximate orthonormal MPS basis
from `UniformBandwidthLowDensityApproximation`, universal constants `(A, K)` chosen before
`etaLD > 0` control:

* long-interval dyadic low-energy word families of arbitrary word length `a` with comparison loss
  `ν = (1 / 200) / 2^(4 i)` and suppression `D¹² Δ ≤ 10⁻⁵`;
* the uniform tree reference bond `Dref = rG² · ⌊exp Etree⌋` with additive-bandwidth logarithmic
  exponent `Etree = uniformLDBasisLogBound K' L q rG etaLD (3 w) 10⁻⁴`;
* deterministic (sample-independent) polynomial and logarithmic upper bounds on the refined root
  open-MPS bond dimension `Bout`;
* literal whole-chain root refinement and orthonormal open-MPS Ritz extraction from any
  `3/200`-close root subspace `S0`.

These lift the fixed-bandwidth constants of `LongIntervalLowDensityFamily`,
`PhysicalLDTreeRefinement`, and `LDCanonicalTreeOutput` to universal bandwidth-free constants for
ALVV, arXiv:1602.08828v2, Theorems `t:aisgapless` (lines 1027–1041), `thm:al-ld` (lines
1096–1105), and `t:alg2` (lines 1869–1878).

**Local fix (state count):** as in `LowDensityOutputParameters` and `LDCanonicalTreeOutput`, the
exact-margin Ritz extraction produces `dim G(x)` orthonormal open-MPS states rather than the
false-source full-window count `dim G(η_LD)` refuted by
`exists_chain_no_orthonormal_full_window_energy_le`.

**Scope restriction (modified refinement, extra buffer level, running time):** whole-chain root
refinement retains the full-space short-chain branch (`L ≤ 4 ℓ_δ`), one collective trim on the
long-chain branch, nontrivial local dimension `q ≥ 2`, the extra buffer level (`6 w ≤ η`, giving
`3 w (⌈log₂ L⌉ + 2) ≤ η_LD` at the tree root), and asserts no running-time bound or identification
with the printed `Generate` procedure; the fixed-bandwidth dependence of the leading constants is
eliminated here. See `docs/paper-gaps/alvv16_low_energy_family_scope.tex` and
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section UniformRefinementDefinitions

/-- Bandwidth-uniform logarithmic exponent bounding the reference-space MPS factor `B = ⌊exp E⌋`
from `exists_uniform_bandwidth_low_density_orthonormal_mps_basis` at deficit `v` and closeness
`eps`. ALVV, arXiv:1602.08828v2, `thm:al-ld` (lines 1096–1105) and `t:alg2` (lines 1869–1878). -/
noncomputable def uniformLDBasisLogBound (K : ℝ) (L q rInner : ℕ) (etaLD v eps : ℝ) : ℝ :=
  let g := min (min v (etaLD / 2) / 6) 1
  let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  let a := 16 + Real.log (1 / g) +
    Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
    (1 + Real.log a)

/-- Bandwidth-uniform generator-count envelope `M` for whole-chain root refinement at accuracy
`delta'` with additive-bandwidth window scale `ellδ = ⌈A * vδ² / g + etaLD⌉₊`. ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
noncomputable def uniformLDRefinementGeneratorCount (A : ℝ) (q m count : ℕ)
    (etaLD w delta' : ℝ) : ℕ :=
  let mδ := m * 2 ^ Nat.clog 16 ⌈1 / delta'⌉₊
  let g := min w 1
  let vδ := 1 + Real.log (mδ : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  let ellδ : ℕ := ⌈A * vδ ^ 2 / g + etaLD⌉₊
  let Dδ := (mδ * ellδ ^ 2) ^ (22 * ellδ)
  max (q ^ (4 * ellδ)) (Dδ ^ (2 * Nat.clog 2 ⌈32 / delta'⌉₊) * count)

/-- Bandwidth-uniform deterministic (sample-independent) open-MPS bond dimension bound `Bout` for
the refined root and its Ritz output vectors. ALVV, arXiv:1602.08828v2, Theorem `t:alg2`,
lines 1869–1878. -/
noncomputable def uniformLDRefinedOutputBond (A K : ℝ) (L q m count rInner rG : ℕ)
    (etaLD w v delta' : ℝ) : ℕ :=
  let DrefR :=
    rInner * rG * ⌊Real.exp (uniformLDBasisLogBound K L q rInner etaLD v (delta' / 48))⌋₊
  let M := uniformLDRefinementGeneratorCount A q m count etaLD w delta'
  M * ⌈256 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) / delta' ^ 2⌉₊

/-- Bandwidth-uniform literal root refinement and orthonormal open-MPS Ritz extraction from a
whole-chain root subspace `S0`: yields a refined space `R` `delta'`-close to `G(x)` (using the
additive-bandwidth scale `ellδ = ⌈A * vδ² / g + etaLD⌉₊`) and `dim G(x)` pairwise orthonormal Ritz
vectors of sample-independent open-MPS bond `≤ Bout` and energy `≤ E₀ + Eoff + δ`. ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
def HasUniformLDRefinedRitzOutput {L q : ℕ} (A K : ℝ) (m count : ℕ)
    (etaLD w x v Eoff δ : ℝ) {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i)
    (hq : 2 ≤ q) (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) : Prop :=
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
    hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
  let rG := Module.finrank ℂ (G etaLD)
  let delta' := ldOutputAccuracy x ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
  let mδ := m * 2 ^ Nat.clog 16 ⌈1 / delta'⌉₊
  let g := min w 1
  let vδ := 1 + Real.log (mδ : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  let ellδ : ℕ := ⌈A * vδ ^ 2 / g + etaLD⌉₊
  let Dδ := (mδ * ellδ ^ 2) ^ (22 * ellδ)
  let aδ := Nat.clog 2 ⌈32 / delta'⌉₊
  let rInner := Module.finrank ℂ (G x)
  let Bref := ⌊Real.exp (uniformLDBasisLogBound K L q rInner etaLD v (delta' / 48))⌋₊
  let Bout := uniformLDRefinedOutputBond A K L q m count rInner rG etaLD w v delta'
  let V := EuclideanSpace ℂ (interval L 0 L → Fin q)
  ∃ (R : Submodule ℂ V) (ψ : Fin rInner → EuclideanSpace ℂ (Fin L → Fin q)),
    ((L ≤ 4 * ellδ ∧ R = ⊤) ∨
      ∃ (B Nδ : ℕ) (Fδ : Fin Nδ → V →L[ℂ] V),
        1 ≤ B ∧ B ≤ Bref ∧ Nδ ≤ Dδ ^ 2 ∧
        let xiR := delta' / (16 * ((rInner * rG * B : ℕ) : ℝ) * Real.sqrt ((L : ℝ) + 1))
        R = intervalTrimSubspace L q 0 L xiR (fun k ↦
          (stdOrthonormalBasis ℂ ↥(⨆ y : Fin aδ → Fin Nδ,
            S0.map ((List.ofFn (fun j ↦ Fδ (y j))).prod : V →ₗ[ℂ] V) :
              Submodule ℂ V) k : V))) ∧
    Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) (G x) ∧
    (∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z)) ∧
    Orthonormal ℂ ψ ∧
    (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) rInner) ∧
    (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
    ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
      minEigenvalue hRaw + Eoff + δ

/-- Monotonicity of `HasUniformLDRefinedRitzOutput` in the energy-offset cap `Eoff`. ALVV,
arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem hasUniformLDRefinedRitzOutput_mono_energy {L q m count : ℕ}
    {A K etaLD w x v E1 E2 δ : ℝ} {Φ : ManyBody.BondInteraction L q}
    {h0 : ∀ i, 0 ≤ Φ.term i} {hq : 2 ≤ q}
    {S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (h : HasUniformLDRefinedRitzOutput A K m count etaLD w x v E1 δ h0 hq S0) (hE : E1 ≤ E2) :
    HasUniformLDRefinedRitzOutput A K m count etaLD w x v E2 δ h0 hq S0 := by
  obtain ⟨R, ψ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨R, ψ, h1, h2, h3, h4, h5, h6, fun i ↦ (h7 i).trans (by linarith only [hE])⟩

end UniformRefinementDefinitions

section ScalarHelpers

private theorem spectralSpanLE_ne_bot_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    Submodule.spectralSpanLE hA.eigenvectorBasis hA.eigenvalues (minEigenvalue hA + c) ≠ ⊥ := by
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
  exact hA.spectralSpanLE_ne_bot_of_mem_spectrum
    (by simpa only [hi] using hA.eigenvalues_mem_spectrum_real i) (by linarith only [hc])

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

private theorem uniformBasisArgs_bounds {etaLD v eps : ℝ} {L q r : ℕ}
    (hLD : 0 < etaLD) (hv : 0 < v) (hq : 0 < q) (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    let g := min (min v (etaLD / 2) / 6) 1
    let u := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
    let a := 16 + Real.log (1 / g) +
      Real.log (1024 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / eps) + Real.log (1 + etaLD)
    0 < g ∧ 1 ≤ 1 / g ∧ 0 ≤ u ∧ 1 ≤ a := by
  intro g u a
  have hg : 0 < g := lt_min (div_pos (lt_min hv (by positivity)) (by norm_num)) (by norm_num)
  have hinv : 1 ≤ 1 / g :=
    (le_div_iff₀ hg).mpr (by simpa only [one_mul] using (min_le_right _ 1 : g ≤ 1))
  have harg : 1 ≤ 1024 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / eps := by
    rw [one_le_div heps0]
    nlinarith only [heps1, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) r]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogeta : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
  exact ⟨hg, hinv,
    by dsimp only [u]; linarith [Real.log_nonneg hqR, Real.log_nonneg hinv, hlogeta],
    by dsimp only [a]; linarith [Real.log_nonneg hinv, Real.log_nonneg harg, hlogeta]⟩

private theorem uniformLDBasisLogBound_nonneg {K etaLD v eps : ℝ} {L q rInner : ℕ}
    (hK : 0 < K) (hLD : 0 < etaLD) (hv : 0 < v) (hq : 0 < q) (heps0 : 0 < eps)
    (heps1 : eps ≤ 1) : 0 ≤ uniformLDBasisLogBound K L q rInner etaLD v eps := by
  set g : ℝ := min (min v (etaLD / 2) / 6) 1
  set u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  set a : ℝ := 16 + Real.log (1 / g) +
    Real.log (1024 * ((L : ℝ) + 1) * ((rInner : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  change 0 ≤ K * (u ^ 3 / g + etaLD * u + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
    (1 + Real.log a)
  obtain ⟨hg, _, hu, ha⟩ := uniformBasisArgs_bounds (L := L) (r := rInner) hLD hv hq heps0 heps1
  have _ := Real.log_nonneg ha
  have _ := Real.rpow_nonneg (show 0 ≤ 1 / g by positivity) (1 / 4)
  have _ := Real.rpow_nonneg (show 0 ≤ a by linarith only [ha]) (3 / 4)
  positivity

private theorem uniformLDBasisLogBound_mono {K1 K2 etaLD v1 v2 eps : ℝ} {L q r1 r2 : ℕ}
    (hK1 : 0 < K1) (hK12 : K1 ≤ K2) (hLD : 0 < etaLD) (hv1 : 0 < v1) (hv12 : v1 ≤ v2)
    (hq : 0 < q) (hr12 : r1 ≤ r2) (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    uniformLDBasisLogBound K1 L q r1 etaLD v2 eps ≤
      uniformLDBasisLogBound K2 L q r2 etaLD v1 eps := by
  set g1 : ℝ := min (min v1 (etaLD / 2) / 6) 1
  set g2 : ℝ := min (min v2 (etaLD / 2) / 6) 1
  set u1 : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g2) + Real.log (1 + etaLD)
  set u2 : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g1) + Real.log (1 + etaLD)
  set a1 : ℝ := 16 + Real.log (1 / g2) +
    Real.log (1024 * ((L : ℝ) + 1) * ((r1 : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  set a2 : ℝ := 16 + Real.log (1 / g1) +
    Real.log (1024 * ((L : ℝ) + 1) * ((r2 : ℝ) + 1) / eps) + Real.log (1 + etaLD)
  change K1 * (u1 ^ 3 / g2 + etaLD * u1 + (1 / g2) ^ (1 / 4 : ℝ) * a1 ^ (3 / 4 : ℝ) * u1) *
      (1 + Real.log a1) ≤
    K2 * (u2 ^ 3 / g1 + etaLD * u2 + (1 / g1) ^ (1 / 4 : ℝ) * a2 ^ (3 / 4 : ℝ) * u2) *
      (1 + Real.log a2)
  obtain ⟨hg1, _, hu2, ha2⟩ := uniformBasisArgs_bounds (L := L) (r := r2) hLD hv1 hq heps0 heps1
  obtain ⟨hg2, _, hu1, ha1⟩ :=
    uniformBasisArgs_bounds (L := L) (r := r1) hLD (lt_of_lt_of_le hv1 hv12) hq heps0 heps1
  have hg12 : g1 ≤ g2 :=
    min_le_min_right 1 (div_le_div_of_nonneg_right (min_le_min_right _ hv12) (by norm_num))
  have hinv12 : 1 / g2 ≤ 1 / g1 := one_div_le_one_div_of_le hg1 hg12
  have hu12 : u1 ≤ u2 := by
    dsimp only [u1, u2]; linarith [Real.log_le_log (by positivity) hinv12]
  have ha12 : a1 ≤ a2 := by
    have hrR : (r1 : ℝ) ≤ r2 := by exact_mod_cast hr12
    dsimp only [a1, a2]
    linarith [Real.log_le_log (by positivity) hinv12, Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (show 1024 * ((L : ℝ) + 1) * ((r1 : ℝ) + 1) ≤
        1024 * ((L : ℝ) + 1) * ((r2 : ℝ) + 1) by nlinarith [Nat.cast_nonneg (α := ℝ) L])
        heps0.le)]
  have hlog1 : 0 ≤ 1 + Real.log a1 := by linarith [Real.log_nonneg ha1]
  have ha1_pos : 0 < a1 := by linarith only [ha1]
  have hK2 : 0 ≤ K2 := hK1.le.trans hK12
  have _ : 0 ≤ (1 / g2) ^ (1 / 4 : ℝ) ∧ 0 ≤ a1 ^ (3 / 4 : ℝ) ∧
      0 ≤ (1 / g1) ^ (1 / 4 : ℝ) ∧ 0 ≤ a2 ^ (3 / 4 : ℝ) :=
    ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg ha1_pos.le _,
      Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg (by linarith only [ha2]) _⟩
  gcongr

/-- **Deterministic bandwidth-uniform refined root bond bounds.** For any constants `A` and
`K > 0`, any `etaLD > 0`, `q ≥ 2`, `0 ≤ x`, `0 < v`, and `0 < δ`, the accuracy `delta'`,
reference factor `Bref = ⌊exp Eref⌋`, reference bond `DrefR = rInner * rG * Bref`, generator
count `M`, and refined output MPS bond `Bout` obey the explicit polynomial and logarithmic bounds
of ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem uniform_ld_refined_bond_bounds {L q m count : ℕ} {A K etaLD w x v δ : ℝ}
    (hK : 0 < K) (hLD : 0 < etaLD) (hq : 2 ≤ q) (hx : 0 ≤ x) (hv : 0 < v) (hδ : 0 < δ)
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
      hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
    let rG := Module.finrank ℂ (G etaLD)
    let delta' := ldOutputAccuracy x ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
    let rInner := Module.finrank ℂ (G x)
    let Eref := uniformLDBasisLogBound K L q rInner etaLD v (delta' / 48)
    let Bref := ⌊Real.exp Eref⌋₊
    let DrefR := rInner * rG * Bref
    let M := uniformLDRefinementGeneratorCount A q m count etaLD w delta'
    let Bout := uniformLDRefinedOutputBond A K L q m count rInner rG etaLD w v delta'
    0 < delta' ∧ delta' < 1 ∧ 1 ≤ Bref ∧ Real.log (Bref : ℝ) ≤ Eref ∧ 1 ≤ DrefR ∧
      Real.log (DrefR : ℝ) ≤ Real.log (rInner : ℝ) + Real.log (rG : ℝ) + Eref ∧
      1 ≤ Bout ∧
      (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 ∧
      Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
        Real.log ((L : ℝ) + 1) + 2 * Real.log (M : ℝ) + 2 * Real.log (1 / delta') := by
  intro config hRaw G rG delta' rInner Eref Bref DrefR M Bout
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨_, hd0, hd1, _⟩ := Matrix.low_density_output_accuracy hx
    (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1))) hδ
  change 0 < delta' at hd0; change delta' < 1 at hd1
  have hrInner : 1 ≤ rInner :=
    Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hx)
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBref, hlogBref⟩ := one_le_floor_exp_and_log_le (show 0 ≤ Eref from
    uniformLDBasisLogBound_nonneg hK hLD hv (by omega) (by positivity) (by linarith only [hd1]))
  have hDrefR1 : 1 ≤ DrefR := by
    simpa only [DrefR, one_mul] using Nat.mul_le_mul (Nat.mul_le_mul hrInner hrG) hBref
  obtain ⟨hBout1, hBout_poly, hBout_log⟩ := refined_bond_polynomial_and_log_le (L := L)
    ((Nat.one_le_pow _ q (by omega)).trans (le_max_left _ _)) hDrefR1 hd0 hd1.le
  exact ⟨hd0, hd1, hBref, hlogBref, hDrefR1, log_mul_mul_le hrInner hrG hBref hlogBref,
    hBout1, hBout_poly, hBout_log⟩

private theorem refinement_trimming_budget {L cuts D : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (hcuts : cuts ≤ L + 1) (hD : 1 ≤ D) :
    let xi := delta / (16 * (D : ℝ) * Real.sqrt ((L : ℝ) + 1))
    0 < xi ∧ xi ≤ 1 / 16 * delta ∧
      4 * xi * Real.sqrt ((cuts : ℝ) * (D : ℝ) ^ 2) ≤ delta / 4 := by
  intro xi
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hroot1 : 1 ≤ Real.sqrt ((L : ℝ) + 1) := Real.one_le_sqrt.mpr
    (by linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))])
  have hden : 0 < 16 * (D : ℝ) * Real.sqrt ((L : ℝ) + 1) := by positivity
  have hprod : 1 ≤ (D : ℝ) * Real.sqrt ((L : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hD0 hroot1
  refine ⟨by dsimp only [xi]; positivity,
    by dsimp only [xi]; rw [div_le_iff₀ hden]; nlinarith only [hprod, hdelta], ?_⟩
  have hcutsR : (cuts : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hcuts
  have hroot : Real.sqrt ((cuts : ℝ) * (D : ℝ) ^ 2) ≤ (D : ℝ) * Real.sqrt ((L : ℝ) + 1) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcutsR) (by positivity)
  calc
    4 * xi * Real.sqrt ((cuts : ℝ) * (D : ℝ) ^ 2) ≤
        4 * xi * ((D : ℝ) * Real.sqrt ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = delta / 4 := by dsimp only [xi]; field_simp; ring

end ScalarHelpers

section UniformTreeRefAndWordFamily

/-- **Bandwidth-uniform explicit logarithmic bound on the merge-tree reference bond.** One
universal constant `K > 0`, quantified before `etaLD > 0`, supplies for every `K' ≥ K`, every
`etaLD > 0`, and every positive local dimension `q ≥ 1` the uniform reference bond
`Dref = rG² · ⌊exp Etree⌋` (`Etree = uniformLDBasisLogBound K' L q rG etaLD (3 w) 10⁻⁴`) obeying
`log Dref ≤ 2 log rG + Etree` and bounding `1/10000`-accurate open-MPS reference subspaces at
every level `1 ≤ Klev ≤ ⌈log₂ L⌉`. Bandwidth-uniform lifting of
`exists_ld_tree_reference_bond_log_bound` for ALVV, arXiv:1602.08828v2, `thm:al-ld` and `t:alg2`. -/
theorem exists_uniform_bandwidth_ld_tree_reference_bond_log_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (w : ℝ) (hq : 0 < q), 0 < w →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rG := Module.finrank ℂ (G etaLD)
      let Etree := uniformLDBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
      let Btree := ⌊Real.exp Etree⌋₊
      let Dref := rG ^ 2 * Btree
      1 ≤ Btree ∧ Real.log (Btree : ℝ) ≤ Etree ∧
        1 ≤ Dref ∧ Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree ∧
        ∀ Klev : ℕ, 1 ≤ Klev → Klev ≤ Nat.clog 2 L →
          ∃ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
            Submodule.IsCloseTo (1 / 10000) (G (etaLD - 3 * w * Klev)) Uref ∧
            Submodule.IsCloseTo (1 / 10000) Uref (G (etaLD - 3 * w * Klev)) ∧
            ∀ v ∈ Uref, IsOpenMPS L q Dref (fun x ↦ v x) := by
  classical
  obtain ⟨K, hK, hbasis⟩ := exists_uniform_bandwidth_low_density_orthonormal_mps_basis
  refine ⟨K, hK, ?_⟩
  intro K' hKK' etaLD hLD L q w hq hw Φ h0 h1 config hRaw G rG Etree Btree Dref
  let : Nonempty (Fin L → Fin q) := config
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨hBtree, hlogBtree⟩ := one_le_floor_exp_and_log_le (show 0 ≤ Etree from
    uniformLDBasisLogBound_nonneg (lt_of_lt_of_le hK hKK') hLD (by positivity) hq
      (by norm_num) (by norm_num))
  have hDref1 : 1 ≤ Dref := by
    simpa only [Dref, one_mul] using Nat.mul_le_mul (Nat.one_le_pow 2 rG hrG) hBtree
  have hlogDref : Real.log (Dref : ℝ) ≤ 2 * Real.log (rG : ℝ) + Etree := by
    have h := log_mul_mul_le hrG hrG hBtree hlogBtree
    rw [show rG * rG * Btree = Dref by dsimp only [Dref]; ring] at h; linarith only [h]
  refine ⟨hBtree, hlogBtree, hDref1, hlogDref, fun Klev hKlev _ ↦ ?_⟩
  have hKlevR : (1 : ℝ) ≤ Klev := by exact_mod_cast hKlev
  obtain ⟨BK, hBK, hlogBK, _, _, _, _, _, _, hVG, hGV, _, hMPS, _⟩ :=
    hbasis etaLD hLD L q (3 * w * Klev) hq (by positivity) Φ h0 h1
      (1 / 10000) (by norm_num) (by norm_num)
  have hrK : Module.finrank ℂ (G (etaLD - 3 * w * (Klev : ℝ))) ≤ rG :=
    Submodule.finrank_mono (Submodule.spectralSpanLE_mono_cutoff
      hRaw.eigenvectorBasis hRaw.eigenvalues (by nlinarith only [hw, hKlevR]))
  have hBK_le : BK ≤ Btree := le_floor_exp_of_log_le hBK
    (hlogBK.trans (uniformLDBasisLogBound_mono hK hKK' hLD (by positivity)
      (by nlinarith only [hw, hKlevR]) hq hrK (by norm_num) (by norm_num)))
  exact ⟨_, hGV, hVG, fun v hv' ↦ (hMPS v hv').mono
    ((Nat.mul_le_mul (Nat.mul_le_mul_right rG hrK) hBK_le).trans_eq (by dsimp only [Dref]; ring))⟩

private noncomputable abbrev uniformFilterConst : ℝ :=
  Classical.choose Real.exists_uniform_bandwidth_low_density_filter_parameters

set_option maxHeartbeats 800000 in
-- The long-interval family retains dependent physical interval configuration coordinates.
private theorem uniform_long_interval_word_family :
    ∀ (etaLD : ℝ), 0 < etaLD →
    ∀ (L q m p r i : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → p ≤ r → r ≤ L → 0 < w →
    let mi := m * 2 ^ i
    let g := min w 1
    let v := 1 + Real.log (mi : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
    let ell : ℕ := ⌈uniformFilterConst * v ^ 2 / g + etaLD⌉₊
    let D := (mi * ell ^ 2) ^ (22 * ell)
    let nu := (1 / 200 : ℝ) / 2 ^ (4 * i)
    ∀ (Φ : ManyBody.BondInteraction L q),
    ∀ (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
    let _ : Nonempty (Fin L → Fin q) :=
      ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
    let H := Φ.hamiltonian
    let hRaw : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
    21 ≤ ell ∧
    Real.log (D : ℝ) ≤
      22 * (6 + 2 * Real.log (uniformFilterConst + 2)) *
        ((uniformFilterConst + 1) * v ^ 3 / g + etaLD * v) ∧
    ∀ _hlong : 4 * ell < r - p,
    let J := interval L p r
    let beta := fun _ : Fin L ↦ Fin q
    let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
    let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
      (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
      (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
    let EM := EuclideanSpace ℂ (J → Fin q)
    let EE := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)
    ∃ (N : ℕ) (F : Fin N → EM →L[ℂ] EM), N ≤ D ^ 2 ∧
      ∀ eta : ℝ, 6 * w ≤ eta → eta ≤ etaLD →
      ∃ (Tlo Thi : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
        Tlo ≤ Thi ∧
        Submodule.IsCloseTo nu
          (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
            (minEigenvalue hRaw + eta)) Thi ∧
        Submodule.IsCloseTo nu Tlo
          (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
            (minEigenvalue hRaw + eta - 3 * w)) ∧
        0 < Delta ∧ (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
        ∀ (a : ℕ) (S : Submodule ℂ EM) (delta : ℝ),
          Submodule.IsViable (F := EE) delta S (Thi.map Tm.toLinearEquiv.toLinearMap) →
          delta < 1 →
          let grow := ⨆ u : Fin a → Fin N,
            S.map ((List.ofFn (fun j ↦ F (u j))).prod : EM →ₗ[ℂ] EM)
          Module.finrank ℂ grow ≤ N ^ a * Module.finrank ℂ S ∧
            Submodule.IsViable (F := EE) (Delta ^ a / (1 - delta) ^ 2)
              grow (Tlo.map Tm.toLinearEquiv.toLinearMap) := by
  classical
  have hspec := Classical.choose_spec Real.exists_uniform_bandwidth_low_density_filter_parameters
  have hA100 : 100 ≤ uniformFilterConst := hspec.1
  have hparams := hspec.2
  intro etaLD hLD L q m p r i w hq hqm hpr hrL hw mi g v ell D nu Φ h0 h1 config H hRaw
  let : Nonempty (Fin L → Fin q) := config
  have hmmi : m ≤ mi := Nat.le_mul_of_pos_right m (pow_pos (by decide) i)
  have hqmi : q ≤ mi := hqm.trans hmmi
  have hparamsMi := hparams etaLD hLD mi w (hq.trans hqmi) hw
  have hell := hparamsMi.1
  have hcut := hparamsMi.2.1
  have hlogD := hparamsMi.2.2.1
  have hresBudget := hparamsMi.2.2.2.1
  have htrade := hparamsMi.2.2.2.2
  have hell1 : 1 ≤ ell := (by decide : 1 ≤ 21).trans hell
  refine ⟨hell, hlogD, ?_⟩
  intro hlong J beta tau U Phi Tm EM EE
  have hnu : 0 ≤ nu := by dsimp only [nu]; positivity
  have hxi1 : (288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - etaLD) / 8) ≤ 1 :=
    (hresBudget etaLD hLD.le le_rfl).1
  have hsmall : 2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) *
      Real.exp (-((ell : ℝ) - etaLD) / 8)) ≤ nu * w ^ 2 := by
    have hsmall0 := ((hparams etaLD hLD m w (hq.trans hqm) hw).2.2.2.1 etaLD hLD.le le_rfl).2
    have hg : 0 < g := lt_min hw zero_lt_one
    have hg1 : g ≤ 1 := min_le_right _ _
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hq.trans hqm
    have hm0 : (0 : ℝ) < m := by linarith only [hmR]
    let v0 := 1 + Real.log (m : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
    have hv0 : 1 ≤ v0 := by
      have h1 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith only [hmR])
      have h2 : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
      have h3 : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
      dsimp only [v0]; linarith only [h1, h2, h3]
    have hlogmi : Real.log (mi : ℝ) = Real.log (m : ℝ) + (i : ℝ) * Real.log 2 := by
      simp only [mi, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul hm0.ne' (pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow]
    have hvshift : v = v0 + (i : ℝ) * Real.log 2 := by
      dsimp only [v, v0]; rw [hlogmi]; ring
    have hexp : Real.exp (-((ell : ℝ) - etaLD) / 8) ≤
        Real.exp (-((⌈uniformFilterConst * v0 ^ 2 / g + etaLD⌉₊ : ℝ) - etaLD) / 8) /
          (2 : ℝ) ^ (4 * i) := by
      simpa only [ell, hvshift] using
        Real.uniform_bandwidth_dyadic_residual_le hA100 hv0 hg hg1 hLD i
    have h1 := mul_le_mul_of_nonneg_left hexp
      (by positivity : 0 ≤ 2 * (6 + etaLD) * (288 * Real.exp (11 / 8)))
    have h2 := div_le_div_of_nonneg_right hsmall0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * i))
    calc 2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - etaLD) / 8))
        = (2 * (6 + etaLD) * (288 * Real.exp (11 / 8))) * Real.exp (-((ell : ℝ) - etaLD) / 8) := by
          ring
      _ ≤ (2 * (6 + etaLD) * (288 * Real.exp (11 / 8))) *
            (Real.exp (-((⌈uniformFilterConst * v0 ^ 2 / g + etaLD⌉₊ : ℝ) - etaLD) / 8) /
              (2 : ℝ) ^ (4 * i)) := h1
      _ = (2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) *
            Real.exp (-((⌈uniformFilterConst * v0 ^ 2 / g + etaLD⌉₊ : ℝ) - etaLD) / 8))) /
              (2 : ℝ) ^ (4 * i) := by simp only [div_eq_mul_inv]; ring
      _ ≤ ((1 / 200 : ℝ) * w ^ 2) / (2 : ℝ) ^ (4 * i) := h2
      _ = nu * w ^ 2 := by dsimp only [nu]; simp only [div_eq_mul_inv]; ring
  let aCut := max p ell - ell
  let bCut := min r (L - ell) - ell - 1
  obtain ⟨_ha, _hb, hab, hbL, _hpp, _hpq, _hqq, _hlen,
    _hleft, _hright, _htotal, hsub, hcollar⟩ :=
    inward_effective_cuts L ell p r hell1 hpr hrL hlong
  have hcost : (interval L (aCut + ell) (bCut + ell + 1) \ J).card +
      (J \ interval L (aCut + ell) (bCut + ell + 1)).card ≤ 2 * ell := by
    have hsub' : interval L (aCut + ell) (bCut + ell + 1) ⊆ J := hsub
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub', Finset.card_empty, zero_add]
    exact hcollar
  have htargetData :=
    exists_five_region_low_energy_targets_of_residual_budget_at_error
      L q aCut bCut ell etaLD w nu hw hnu hcut hxi1 hsmall hq hell1 hab hbL Φ h0 h1
  rcases htargetData with ⟨e, E0, _x, z, hO, hClip, _, _, _, hcenter, hzunit, hz,
    hE0low, hE0, hE04, hnorm, htargets⟩
  obtain ⟨_hminimum, hidentity⟩ :=
    hRaw.spectralSpanLE_centered_ground_of_eq hO (∑ j, e j) E0 z hcenter hzunit hz hE0low
  have hdegree : 1 ≤ ell ^ 2 := hell1.trans (Nat.le_self_pow (by decide) ell)
  obtain ⟨N, W, hNraw, hdecomp⟩ :=
    exists_actual_regional_clipped_polynomial_family_fin
      L q aCut bCut ell (ell ^ 2) hell1 hq hdegree hab hbL Φ e (ell : ℝ) J
  have hN : N ≤ D ^ 2 := hNraw.trans (by
    simpa only [Nat.mul_add] using
      Nat.collar_card_le_square_of_larger_count_base q mi ell
        ((interval L (aCut + ell) (bCut + ell + 1) \ J).card +
          (J \ interval L (aCut + ell) (bCut + ell + 1)).card)
        (((q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))) ^ 2)
        hq hqmi hell1 hcost le_rfl)
  let F : Fin N → EM →L[ℂ] EM := fun j ↦
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W j)
  refine ⟨N, F, hN, ?_⟩
  intro eta hbuffer hetaLD
  let lower := Submodule.spectralSpanLE hClip.eigenvectorBasis hClip.eigenvalues
    (E0 + eta - 2 * w)
  let higher := Submodule.spectralSpanLE hClip.eigenvectorBasis hClip.eigenvalues
    (E0 + eta - w)
  let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
    Real.sqrt (w / (7 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
  obtain ⟨hnest, hupperClose, hlowerClose⟩ := htargets eta hbuffer hetaLD
  have hupper : E0 + eta - w ≤ 7 * (ell : ℝ) := by
    linarith only [hE04, hcut, hetaLD, hw, (Nat.cast_nonneg ell : (0 : ℝ) ≤ ell)]
  have hR : 0 < 7 * (ell : ℝ) - (E0 + eta - 2 * w) := by linarith only [hupper, hw]
  have hRup : 7 * (ell : ℝ) - (E0 + eta - 2 * w) ≤ 7 * (ell : ℝ) := by
    linarith only [hE0, hbuffer, hw]
  obtain ⟨_p, _hpdeg, _hp0, _M, _hM, hwords⟩ :=
    exists_chebyshev_nested_word_viability_of_polynomial_family
      _ hClip hClip.eigenvectorBasis hClip.eigenvalues hClip.toEuclideanCLM_eigenvectorBasis
      W Tm (fun Q hQ ↦ (hdecomp Q hQ).imp fun M hM ↦ by
        have hconj := hM.2; with_reducible exact hconj)
      (E0 + eta - 2 * w) (E0 + eta - w) (7 * (ell : ℝ))
      (by linarith only [hw]) hupper hnorm
  have hbudget : (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 := by
    have hgs : 4 * g / 5 ≤ w := by
      have hg : 0 < g := lt_min hw zero_lt_one
      have hgw : g ≤ w := min_le_left _ _
      linarith only [hg, hgw]
    have hsqrt := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hgs hR.le)
    have hDelta : Delta ≤ 4 * Real.exp (-4 * (ell : ℝ) ^ 2 *
        Real.sqrt ((4 * g / 5) / (7 * (ell : ℝ) - (E0 + eta - 2 * w)))) := by
      have heq : Delta = 4 * Real.exp (-4 * (ell : ℝ) ^ 2 *
          Real.sqrt (w / (7 * (ell : ℝ) - (E0 + eta - 2 * w)))) := by
        dsimp only [Delta]
        rw [Nat.cast_pow, mul_pow, ← Real.exp_nat_mul]
        norm_num only [Nat.cast_ofNat]
        congr 2; ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith only [mul_nonneg (sq_nonneg (ell : ℝ)) (sub_nonneg.mpr hsqrt)]
    exact (mul_le_mul_of_nonneg_left hDelta (by positivity)).trans
      (by simpa only [neg_mul] using htrade _ hR hRup)
  have hidentityLower :
      Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w) =
        Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + eta - 3 * w) := by
    simpa only [add_sub_assoc] using hidentity (eta - 3 * w)
  refine ⟨lower, higher, Delta, hnest, ?_, ?_, by dsimp only [Delta]; positivity, hbudget, ?_⟩
  · simpa only [hidentity eta] using hupperClose
  · simpa only [hidentityLower] using hlowerClose
  · intro a S delta hS hdelta
    simpa only [show (E0 + eta - w) - (E0 + eta - 2 * w) = w by ring] using
      hwords a S delta hS hdelta

set_option maxHeartbeats 1200000 in
-- Combines dependent regional coordinates of whole-chain word family, reference basis, and trim.
private theorem uniform_root_refinement_ritz :
    ∃ K : ℝ, 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      ∀ (eta : ℝ), 6 * w ≤ eta → eta ≤ etaLD →
      ∀ (count : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      let x := eta - 3 * w
      ∀ (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))),
        Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0) (G eta) →
        Module.finrank ℂ S0 ≤ count →
        HasUniformLDRefinedRitzOutput uniformFilterConst K' m count etaLD w x
          (etaLD - x) x δ h0 hq S0 := by
  classical
  obtain ⟨K, hK, hbasis⟩ := exists_uniform_bandwidth_low_density_orthonormal_mps_basis
  refine ⟨K, hK, ?_⟩
  intro K' hKK' etaLD hLD L q m w hq hqm hw Φ h0 h1 config hRaw G eta hbuffer hetaLD count δ
    hδ _hδ1 x S0 hS0 hdim0
  let : Nonempty (Fin L → Fin q) := config
  have hx : 0 ≤ x := by dsimp only [x]; linarith only [hbuffer, hw]
  have hv_pos : 0 < etaLD - x := by dsimp only [x]; linarith only [hetaLD, hw]
  let rG := Module.finrank ℂ (G etaLD)
  let rInner := Module.finrank ℂ (G x)
  let delta' := ldOutputAccuracy x ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
  let Eref := uniformLDBasisLogBound K' L q rInner etaLD (etaLD - x) (delta' / 48)
  let Bref := ⌊Real.exp Eref⌋₊
  let DrefR := rInner * rG * Bref
  let M := uniformLDRefinementGeneratorCount uniformFilterConst q m count etaLD w delta'
  let Bout := uniformLDRefinedOutputBond uniformFilterConst K' L q m count
    rInner rG etaLD w (etaLD - x) delta'
  have hBounds := uniform_ld_refined_bond_bounds (A := uniformFilterConst) (m := m) (count := count)
    (w := w) (lt_of_lt_of_le hK hKK') hLD hq hx hv_pos hδ h0
  have hd0 : 0 < delta' := hBounds.1
  have hd1 : delta' < 1 := hBounds.2.1
  have hrInner : 1 ≤ rInner :=
    Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hx)
  have hrG : 1 ≤ rG := Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  obtain ⟨B, hB, hlogB, _phi, _hphi, hrest⟩ :=
    hbasis etaLD hLD L q (etaLD - x) (by omega) hv_pos Φ h0 h1
      (delta' / 48) (by positivity) (by linarith only [hd1])
  obtain ⟨_, _, _, _, hVG0, hGV0, _, hMPS0, _⟩ := hrest
  obtain ⟨Uref, hVG, hGV, hMPS⟩ : ∃ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
      Submodule.IsCloseTo (delta' / 48) Uref (G (etaLD - (etaLD - x))) ∧
      Submodule.IsCloseTo (delta' / 48) (G (etaLD - (etaLD - x))) Uref ∧
      ∀ y ∈ Uref, IsOpenMPS L q
        (Module.finrank ℂ (G (etaLD - (etaLD - x))) * rG * B) (fun z ↦ y z) :=
    ⟨_, hVG0, hGV0, hMPS0⟩
  have hveq : etaLD - (etaLD - x) = x := by ring
  rw [hveq] at hlogB hVG hGV hMPS
  have hB_le : B ≤ Bref := le_floor_exp_of_log_le hB (hlogB.trans (uniformLDBasisLogBound_mono
    hK hKK' hLD hv_pos le_rfl (by omega) le_rfl (by positivity) (by linarith only [hd1])))
  let i := Nat.clog 16 ⌈1 / delta'⌉₊
  let mδ := m * 2 ^ i
  let g := min w 1
  let vδ := 1 + Real.log (mδ : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
  let ellδ : ℕ := ⌈uniformFilterConst * vδ ^ 2 / g + etaLD⌉₊
  let Dδ := (mδ * ellδ ^ 2) ^ (22 * ellδ)
  let aδ := Nat.clog 2 ⌈32 / delta'⌉₊
  let Dref := rInner * rG * B
  let xiR := delta' / (16 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
  have hDref : 1 ≤ Dref := by
    simpa only [Dref, one_mul] using Nat.mul_le_mul (Nat.mul_le_mul hrInner hrG) hB
  obtain ⟨hxi, hxi16, _⟩ := refinement_trimming_budget (L := L) (cuts := 0) hd0 (by omega) hDref
  have hxi1 : xiR ≤ 1 := hxi16.trans (by linarith only [hd1])
  let V := EuclideanSpace ℂ (interval L 0 L → Fin q)
  have hMPSofSpan : ∀ R : Submodule ℂ V, IsIntervalSpanWithRankBound L q 0 L M xiR R →
      ∀ y ∈ R, IsOpenMPS L q Bout (fullIntervalRead L q y) := by
    intro R hR y hy
    obtain ⟨n, hn, vectors, hspan, hranks⟩ := hR
    have hxi2 : xiR ^ 2 = delta' ^ 2 / (256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1)) := by
      dsimp only [xiR]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hrank (k : Fin n) (j : ℕ) (hj : j < L - 1) :
        Matrix.schmidtRank (WithLp.ofLp
          (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) ≤
          ⌈256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) * M / delta' ^ 2⌉₊ := by
      have hbound := hranks j hj k; rw [hxi2] at hbound
      have hc : (0 : ℝ) < 256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) := by positivity
      have hreal : (Matrix.schmidtRank (WithLp.ofLp
          (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) : ℝ) ≤
          256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) * M / delta' ^ 2 := by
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
    have hbond : M * ⌈256 * (Dref : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) / delta' ^ 2⌉₊ ≤ Bout :=
      Nat.mul_le_mul_left M (Nat.ceil_mono (by gcongr))
    exact ((isOpenMPS_fullIntervalRead_of_mem_span vectors hrank (by rw [← hspan]; exact hy)).mono
      (Nat.mul_le_mul_right _ hn)).mono hbond
  have hRbuild : ∃ R : Submodule ℂ V,
      ((L ≤ 4 * ellδ ∧ R = ⊤) ∨
        ∃ (Nδ : ℕ) (Fδ : Fin Nδ → V →L[ℂ] V), Nδ ≤ Dδ ^ 2 ∧
          R = intervalTrimSubspace L q 0 L xiR (fun k ↦
            (stdOrthonormalBasis ℂ ↥(⨆ y : Fin aδ → Fin Nδ,
              S0.map ((List.ofFn (fun j ↦ Fδ (y j))).prod : V →ₗ[ℂ] V) :
                Submodule ℂ V) k : V))) ∧
      Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) (G x) ∧
      IsIntervalSpanWithRankBound L q 0 L M xiR R := by
    by_cases hshort : L ≤ 4 * ellδ
    · obtain ⟨_, htop⟩ := interval_top_dimension_and_rank_bounds (L := L) (p := 0) (r := L)
        (by omega) hxi.le hxi1 (show q ^ (4 * ellδ) ≤ M from le_max_left _ _) (by omega)
      exact ⟨⊤, Or.inl ⟨hshort, rfl⟩,
        (isViable_fullInterval_iff_isCloseTo _ _).mp (Submodule.isViable_top _ hd0.le _), htop⟩
    · obtain ⟨hellδ, _hlogD, hfamily⟩ :=
        uniform_long_interval_word_family etaLD hLD L q m 0 L i w hq hqm
          (Nat.zero_le L) le_rfl hw Φ h0 h1
      obtain ⟨Nδ, Fδ, hNδ, hwords⟩ := hfamily (show 4 * ellδ < L - 0 by omega)
      obtain ⟨Tlo, Thi, Delta, _, hupper, hlower, hDelta, htrade, himprove⟩ :=
        hwords eta hbuffer hetaLD
      let RC := Entropy.regionTensorCoordinates q (interval L 0 L)
      have hnu : (1 / 200 : ℝ) / 2 ^ (4 * i) ≤ delta' / 200 := by
        have hpowR : 1 / delta' ≤ (2 : ℝ) ^ (4 * i) := by
          have h1 : (1 / delta' : ℝ) ≤ (⌈1 / delta'⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : ((⌈1 / delta'⌉₊ : ℕ) : ℝ) ≤ ((16 ^ i : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_pow_clog (by norm_num) _
          have h3 : ((16 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ (4 * i) := by rw [pow_mul]; norm_num
          linarith only [h1, h2, h3]
        rw [div_le_iff₀ (by positivity)]; nlinarith only [(div_le_iff₀ hd0).mp hpowR, hd0]
      have hhi : Submodule.IsViable (1 / 25 : ℝ) S0 (Thi.map RC.toLinearEquiv.toLinearMap) :=
        (Submodule.IsCloseTo.trans ((isViable_fullInterval_iff_isCloseTo S0 (G eta)).mpr hS0)
          ((Submodule.isCloseTo_map_iff RC).mpr hupper) (by norm_num)).of_le
            (by linarith only [hnu, hd1])
      have hhi' := hhi
      dsimp only [RC] at hhi'; rw [Entropy.regionTensorCoordinates_eq_exteriorFirst] at hhi'
      obtain ⟨hgrowdim, hgrow0⟩ := himprove aδ S0 (1 / 25) hhi' (by norm_num)
      let grow : Submodule ℂ V :=
        ⨆ y : Fin aδ → Fin Nδ, S0.map ((List.ofFn (fun j ↦ Fδ (y j))).prod : V →ₗ[ℂ] V)
      have hgrow : Submodule.IsViable (Delta ^ aδ / (1 - 1 / 25) ^ 2) grow
          (Tlo.map RC.toLinearEquiv.toLinearMap) := by
        dsimp only [RC]; rw [Entropy.regionTensorCoordinates_eq_exteriorFirst]; exact hgrow0
      have hDelta12 : Delta ≤ 1 / 2 := by
        have hbase : 1 ≤ mδ * ellδ ^ 2 := Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by norm_num)))
            (pow_ne_zero 2 (Nat.one_le_iff_ne_zero.mp ((by decide : 1 ≤ 21).trans hellδ))))
        have hD1 : (1 : ℝ) ≤ (Dδ : ℝ) ^ 12 :=
          one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ hbase)
        nlinarith only [hD1, hDelta, htrade]
      have hsuppress : Delta ^ aδ ≤ delta' / 32 := by
        have hpowR : 32 / delta' ≤ (2 : ℝ) ^ aδ := by
          have h1 : (32 / delta' : ℝ) ≤ (⌈32 / delta'⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : ((⌈32 / delta'⌉₊ : ℕ) : ℝ) ≤ ((2 ^ aδ : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_pow_clog (by norm_num) _
          have h3 : ((2 ^ aδ : ℕ) : ℝ) = (2 : ℝ) ^ aδ := by norm_num
          linarith only [h1, h2, h3]
        calc Delta ^ aδ ≤ (1 / 2 : ℝ) ^ aδ := pow_le_pow_left₀ hDelta.le hDelta12 aδ
          _ = 1 / (2 : ℝ) ^ aδ := by rw [_root_.one_div_pow]
          _ ≤ delta' / 32 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [(div_le_iff₀ hd0).mp hpowR]
      have hlo : Submodule.IsViable (delta' / 8) grow
          ((G x).map RC.toLinearEquiv.toLinearMap) := by
        have hlower' : Submodule.IsCloseTo ((1 / 200 : ℝ) / 2 ^ (4 * i)) Tlo (G x) := by
          simpa only [G, x, add_sub_assoc] using hlower
        apply (Submodule.IsCloseTo.trans hgrow ((Submodule.isCloseTo_map_iff RC).mpr hlower')
          (by positivity)).of_le
        have hfrac : Delta ^ aδ / (1 - 1 / 25 : ℝ) ^ 2 ≤ delta' / 25 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith only [hsuppress, hd0]
        linarith only [hfrac, hnu, hd0]
      obtain ⟨_, _, hbudget⟩ := refinement_trimming_budget (L := L) (cuts := L - 0 - 1)
        hd0 (by omega) hDref
      have htrim := isViable_intervalTrimSubspace_of_reference hDref
        (by positivity : (0 : ℝ) ≤ delta' / 48) (by positivity : (0 : ℝ) ≤ delta' / 8)
        hxi hGV hVG (fun y hy ↦ by simpa only [Dref, Nat.mul_assoc] using hMPS y hy)
        (stdOrthonormalBasis ℂ grow) hlo
      have hgrowM : Module.finrank ℂ grow ≤ M := calc
        Module.finrank ℂ grow ≤ Nδ ^ aδ * Module.finrank ℂ S0 := hgrowdim
        _ ≤ (Dδ ^ 2) ^ aδ * count := Nat.mul_le_mul (Nat.pow_le_pow_left hNδ aδ) hdim0
        _ = Dδ ^ (2 * aδ) * count := by rw [← pow_mul]
        _ ≤ M := le_max_right _ _
      refine ⟨_, Or.inr ⟨Nδ, Fδ, hNδ, rfl⟩,
        (isViable_fullInterval_iff_isCloseTo _ _).mp
          (htrim.of_le (by linarith only [hbudget, hd0])),
        isIntervalSpanWithRankBound_intervalTrimSubspace hxi (stdOrthonormalBasis ℂ grow) hgrowM⟩
  obtain ⟨R, hdesc, hclose, hspan⟩ := hRbuild
  have hRnMPS : ∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z) := by
    rintro _ ⟨y, hy, rfl⟩; exact hMPSofSpan R hspan y hy
  obtain ⟨ψ, hψ, hψmem, hψE⟩ :=
    Matrix.exists_orthonormal_ritz_energy_le hRaw hx hδ (nativeFullIntervalSpace L q R) hclose
  exact ⟨R, ψ, hdesc.imp id (fun ⟨Nδ, Fδ, hNδ, hR⟩ ↦ ⟨B, Nδ, Fδ, hB, hB_le, hNδ, hR⟩),
    hclose, hRnMPS, hψ, hψmem,
    fun j ↦ hRnMPS (ψ j) (Submodule.ritzSubspace_le _ _ _ (hψmem j)), hψE⟩

/-- **Joint bandwidth-uniform word families and root-refinement Ritz extraction.** One universal
pair `(A, K)` (`100 ≤ A`, `0 < K`), quantified before `etaLD > 0`, simultaneously supplies:
1. long-interval dyadic word families of arbitrary word length `a` with additive-bandwidth scale
   `ell = ⌈A * v² / g + etaLD⌉₊`;
2. for every `K' ≥ K`, `etaLD > 0`, `6 w ≤ eta ≤ etaLD`, and `0 < δ < 1`, literal root refinement
   and orthonormal open-MPS Ritz extraction (`HasUniformLDRefinedRitzOutput`) with the same `A`.

ALVV, arXiv:1602.08828v2, Theorems `t:aisgapless` (lines 1027–1041) and `t:alg2`
(lines 1869–1878). -/
theorem exists_uniform_bandwidth_ld_word_family_and_refinement :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      (∀ (etaLD : ℝ), 0 < etaLD →
        ∀ (L q m p r i : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → p ≤ r → r ≤ L → 0 < w →
        let mi := m * 2 ^ i
        let g := min w 1
        let v := 1 + Real.log (mi : ℝ) + Real.log (1 / g) + Real.log (1 + etaLD)
        let ell : ℕ := ⌈A * v ^ 2 / g + etaLD⌉₊
        let D := (mi * ell ^ 2) ^ (22 * ell)
        let nu := (1 / 200 : ℝ) / 2 ^ (4 * i)
        ∀ (Φ : ManyBody.BondInteraction L q),
        ∀ (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
        let _ : Nonempty (Fin L → Fin q) :=
          ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
        let H := Φ.hamiltonian
        let hRaw : H.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
        21 ≤ ell ∧
        Real.log (D : ℝ) ≤
          22 * (6 + 2 * Real.log (A + 2)) * ((A + 1) * v ^ 3 / g + etaLD * v) ∧
        ∀ _hlong : 4 * ell < r - p,
        let J := interval L p r
        let beta := fun _ : Fin L ↦ Fin q
        let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
        let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
        let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
          (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
        let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
          (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
          (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
        let EM := EuclideanSpace ℂ (J → Fin q)
        let EE := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)
        ∃ (N : ℕ) (F : Fin N → EM →L[ℂ] EM), N ≤ D ^ 2 ∧
          ∀ eta : ℝ, 6 * w ≤ eta → eta ≤ etaLD →
          ∃ (Tlo Thi : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
            Tlo ≤ Thi ∧
            Submodule.IsCloseTo nu
              (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
                (minEigenvalue hRaw + eta)) Thi ∧
            Submodule.IsCloseTo nu Tlo
              (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
                (minEigenvalue hRaw + eta - 3 * w)) ∧
            0 < Delta ∧ (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
            ∀ (a : ℕ) (S : Submodule ℂ EM) (delta : ℝ),
              Submodule.IsViable (F := EE) delta S (Thi.map Tm.toLinearEquiv.toLinearMap) →
              delta < 1 →
              let grow := ⨆ u : Fin a → Fin N,
                S.map ((List.ofFn (fun j ↦ F (u j))).prod : EM →ₗ[ℂ] EM)
              Module.finrank ℂ grow ≤ N ^ a * Module.finrank ℂ S ∧
                Submodule.IsViable (F := EE) (Delta ^ a / (1 - delta) ^ 2)
                  grow (Tlo.map Tm.toLinearEquiv.toLinearMap)) ∧
      (∀ (K' : ℝ), K ≤ K' →
        ∀ (etaLD : ℝ), 0 < etaLD →
        ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
        ∀ (Φ : ManyBody.BondInteraction L q)
          (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
          hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
        ∀ (eta : ℝ), 6 * w ≤ eta → eta ≤ etaLD →
        ∀ (count : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
        let x := eta - 3 * w
        ∀ (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))),
          Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0) (G eta) →
          Module.finrank ℂ S0 ≤ count →
          HasUniformLDRefinedRitzOutput A K' m count etaLD w x (etaLD - x) x δ h0 hq S0) := by
  obtain ⟨K, hK, href⟩ := uniform_root_refinement_ritz
  exact ⟨uniformFilterConst, K,
    (Classical.choose_spec Real.exists_uniform_bandwidth_low_density_filter_parameters).1,
    hK, uniform_long_interval_word_family, href⟩

/-- **Bandwidth-uniform deterministic root-refinement bond bounds and Ritz extraction.** One
universal pair `(A, K)` (`100 ≤ A`, `0 < K`), quantified before `etaLD > 0`, supplies for every
`K' ≥ K`, every `etaLD > 0`, every `6 w ≤ eta ≤ etaLD`, and every `0 < δ < 1` both the
sample-independent refined bond bounds on `DrefR` and `Bout` and `HasUniformLDRefinedRitzOutput`
from any `3/200`-close whole-chain subspace `S0` of dimension at most `count`. Bandwidth-uniform
lifting of `exists_ld_root_refinement_orthonormal_ritz_output` for ALVV, arXiv:1602.08828v2,
Theorem `t:alg2`, lines 1869–1878. -/
theorem exists_uniform_bandwidth_ld_root_refinement_orthonormal_ritz_output :
    ∃ A K : ℝ, 100 ≤ A ∧ 0 < K ∧
      ∀ (K' : ℝ), K ≤ K' →
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q m : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      ∀ (eta : ℝ), 6 * w ≤ eta → eta ≤ etaLD →
      ∀ (count : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      let x := eta - 3 * w
      let rG := Module.finrank ℂ (G etaLD)
      let rInner := Module.finrank ℂ (G x)
      let delta' := ldOutputAccuracy x ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
        (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ δ
      let Eref := uniformLDBasisLogBound K' L q rInner etaLD (etaLD - x) (delta' / 48)
      let Bref := ⌊Real.exp Eref⌋₊
      let DrefR := rInner * rG * Bref
      let M := uniformLDRefinementGeneratorCount A q m count etaLD w delta'
      let Bout := uniformLDRefinedOutputBond A K' L q m count rInner rG etaLD w (etaLD - x) delta'
      (0 < delta' ∧ delta' < 1 ∧ 1 ≤ Bref ∧ Real.log (Bref : ℝ) ≤ Eref ∧ 1 ≤ DrefR ∧
        Real.log (DrefR : ℝ) ≤ Real.log (rInner : ℝ) + Real.log (rG : ℝ) + Eref ∧
        1 ≤ Bout ∧
        (Bout : ℝ) ≤ 257 * (DrefR : ℝ) ^ 2 * ((L : ℝ) + 1) * (M : ℝ) ^ 2 / delta' ^ 2 ∧
        Real.log (Bout : ℝ) ≤ Real.log 257 + 2 * Real.log (DrefR : ℝ) +
          Real.log ((L : ℝ) + 1) + 2 * Real.log (M : ℝ) + 2 * Real.log (1 / delta')) ∧
      ∀ (S0 : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))),
        Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S0) (G eta) →
        Module.finrank ℂ S0 ≤ count →
        HasUniformLDRefinedRitzOutput A K' m count etaLD w x (etaLD - x) x δ h0 hq S0 := by
  obtain ⟨A, K, hA100, hK, _, href⟩ := exists_uniform_bandwidth_ld_word_family_and_refinement
  refine ⟨A, K, hA100, hK, ?_⟩
  intro K' hKK' etaLD hLD L q m w hq hqm hw Φ h0 h1 _ _ _ eta hbuffer hetaLD count δ hδ hδ1
    _ _ _ _ _ _ _ _ _
  exact ⟨uniform_ld_refined_bond_bounds (A := A) (m := m) (count := count) (w := w)
      (lt_of_lt_of_le hK hKK') hLD hq (by linarith only [hbuffer, hw])
      (by linarith only [hetaLD, hw]) hδ h0,
    href K' hKK' etaLD hLD L q m w hq hqm hw Φ h0 h1 eta hbuffer hetaLD count δ hδ hδ1⟩

end UniformTreeRefAndWordFamily

end TNLean.MPS.AreaLaw.ALVV
