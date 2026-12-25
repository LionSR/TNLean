/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.AffineFilterTrimConvergence
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLDTreeParameters
public import QICLean.Spectral.Eigenvalue.RitzCompression
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Spectral.LowEnergy.WindowExtraction
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityApproximation
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# Bandwidth-uniform Step 3 affine filter-and-trim root refinement and Ritz extraction

This module instantiates `isCloseTo_fullIntervalFilterTrimIterate_affine` with the
bandwidth-uniform open-MPS reference for `G(c₁)` (`0 ≤ c₀ < c₁ < η_LD`) to produce deterministic
(sample-independent) Step 3 parameters (`Dref1`, `ξ_R`, `Bout`) and orthonormal open-MPS Ritz
energy guarantees for every orthonormal basis of the compressed Ritz subspace
(`exists_affine_filter_trim_root_refinement_orthonormal_ritz_output`), matching ALVV,
arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1640) and Theorem 6.3 (`t:alg2`,
lines 1869–1878).

**Scope restriction (strictly interior upper cutoff and quantitative parameters):** the reverse
trajectory controls collective-trimming leakage via an open-MPS reference space for `G(c₁)`, which
requires `c₁ < η_LD` (automatically satisfied by every root of the balanced merge tree for `L ≥ 2`),
and uses explicit formalization constants for `τ`, `ξ_R`, and `Dref1`. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex` and `docs/paper-gaps/alvv16_cost_model.tex`.
-/

@[expose] public section

open ManyBody (interval)
open scoped MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section AffineRefinementBondParameters

/-- Deterministic reference MPS bond `Dref1 = rG² ⌊exp E_ref1⌋` for `G(c₁)` at accuracy `ζ²`.
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
noncomputable def ldAffineRefinementRefBond (K : ℝ) (L q rG : ℕ)
    (etaLD c₀ c₁ delta' : ℝ) : ℕ :=
  let ζ := ldAffinePerStepBudget L etaLD c₀ c₁ delta'
  rG ^ 2 * ⌊Real.exp (uniformLDBasisLogBound K L q rG etaLD (etaLD - c₁) (ζ ^ 2))⌋₊

/-- Explicit collective trimming radius `ξ_R = ζ / (Dref1 √(L + 1))` for the Step 3 loop.
Matches ALVV, arXiv:1602.08828v2, eq. `(eq:algo-xi-ld)`. -/
noncomputable def ldAffineRefinementTrimRadius (K : ℝ) (L q rG : ℕ)
    (etaLD c₀ c₁ delta' : ℝ) : ℝ :=
  ldAffinePerStepBudget L etaLD c₀ c₁ delta' /
    ((ldAffineRefinementRefBond K L q rG etaLD c₀ c₁ delta' : ℝ) * Real.sqrt ((L : ℝ) + 1))

/-- Deterministic certified open-MPS bond dimension bound `Bout = count * ⌈count / ξ_R²⌉` for every
positive iterate `fullIntervalFilterTrimIterate L q K ξ_R S₀ (t + 1)` and its Ritz vectors.
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
noncomputable def ldAffineRefinementOutputBond (K : ℝ) (L q count rG : ℕ)
    (etaLD c₀ c₁ delta' : ℝ) : ℕ :=
  let xiR := ldAffineRefinementTrimRadius K L q rG etaLD c₀ c₁ delta'
  count * ⌈(count : ℝ) / xiR ^ 2⌉₊


end AffineRefinementBondParameters

section AffineRefinementHeadline

/-- **Bandwidth-uniform Step 3 affine filter-and-trim root refinement and Ritz extraction.**
One universal constant `K > 0`, quantified before `etaLD > 0`, supplies for every `K' ≥ K`,
`etaLD > 0`, `q ≥ 1`, `0 ≤ c₀ < c₁ < etaLD`, `count ≥ 1`, `0 < δ < 1`, and every upper bound `rG`
of `dim G(etaLD)`:
1. positivity and finiteness of the deterministic parameters `delta' = ldOutputAccuracy c₀ L δ`,
   `τ = ldAffineRefinementSteps`, `Dref1 = ldAffineRefinementRefBond`,
   `xiR = ldAffineRefinementTrimRadius`, and `Bout = ldAffineRefinementOutputBond`;
2. for every root subspace `S₀` with `dim S₀ ≤ count` that is `3 / 200`-close to `G(c₁)`, the
   literal iterate `R = fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ` obeys
   `dim R ≤ count`, `IsCloseTo delta' (nativeFullIntervalSpace L q R) (G c₀)`,
   `∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z)`,
   `dim G(c₀) ≤ dim (nativeFullIntervalSpace L q R)`, and for **every** orthonormal basis
   `ψ : Fin (dim G(c₀)) → _` of the compressed Ritz subspace, `∀ i, IsOpenMPS L q Bout (ψ i)` and
   `∀ i, Re ⟨ψ i, H (ψ i)⟩ ≤ E₀ + c₀ + δ`.

ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1640) and Theorem 6.3 (`t:alg2`,
lines 1869–1878). -/
theorem exists_affine_filter_trim_root_refinement_orthonormal_ritz_output :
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
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → c₀ < c₁ → c₁ < etaLD →
      ∀ (count : ℕ) (_hcount : 1 ≤ count) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ rG : ℕ, Module.finrank ℂ (G etaLD) ≤ rG →
      let delta' := ldOutputAccuracy c₀ (L : ℝ) δ
      let A := affineFilterScale L etaLD
      let τ := ldAffineRefinementSteps L etaLD c₀ c₁ delta'
      let Dref1 := ldAffineRefinementRefBond K' L q rG etaLD c₀ c₁ delta'
      let xiR := ldAffineRefinementTrimRadius K' L q rG etaLD c₀ c₁ delta'
      let Bout := ldAffineRefinementOutputBond K' L q count rG etaLD c₀ c₁ delta'
      (0 < delta' ∧ delta' < 1 ∧ 1 ≤ τ ∧ 1 ≤ Dref1 ∧ 0 < xiR ∧ 1 ≤ Bout) ∧
      ∀ (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))),
        Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S₀) (G c₁) →
        Module.finrank ℂ S₀ ≤ count →
        let R := fullIntervalFilterTrimIterate L q (affineFilterCLM Φ A) xiR S₀ τ
        Module.finrank ℂ R ≤ count ∧
        Submodule.IsCloseTo delta' (nativeFullIntervalSpace L q R) (G c₀) ∧
        (∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z)) ∧
        Module.finrank ℂ (G c₀) ≤ Module.finrank ℂ (nativeFullIntervalSpace L q R) ∧
        ∀ ψ : Fin (Module.finrank ℂ (G c₀)) → EuclideanSpace ℂ (Fin L → Fin q),
          Orthonormal ℂ ψ →
          (∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr hRaw) (Module.finrank ℂ (G c₀))) →
          (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
          ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
            minEigenvalue hRaw + c₀ + δ := by
  classical
  obtain ⟨K, hK, hbasis⟩ := exists_uniform_bandwidth_low_density_orthonormal_mps_basis
  refine ⟨K, hK, ?_⟩
  intro K' hKK' etaLD hLD L q hq Φ h0 h1 config hRaw G c₀ c₁ hc₀ hsep hc₁ count hcount δ hδ _hδ1
    rG hrG_le delta' A τ Dref1 xiR Bout
  let : Nonempty (Fin L → Fin q) := config
  have hv1 : 0 < etaLD - c₁ := sub_pos.mpr hc₁
  obtain ⟨_, hd0, hd1, _⟩ := Matrix.low_density_output_accuracy hc₀ (Nat.cast_nonneg L) hδ
  change 0 < delta' at hd0; change delta' < 1 at hd1
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hApos : 0 < A := by
    dsimp only [A, affineFilterScale]; linarith only [hLD, Nat.cast_nonneg (α := ℝ) L]
  let ζ := ldAffinePerStepBudget L etaLD c₀ c₁ delta'
  have hMub1 : 1 ≤ ldAffineAmplificationBound L etaLD c₀ c₁ delta' :=
    Real.one_le_exp (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₀) (Nat.cast_nonneg τ))
      hApos.le)
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast (by omega : 0 < τ)
  have hζden : 0 < 256 * (τ : ℝ) * ldAffineAmplificationBound L etaLD c₀ c₁ delta' :=
    mul_pos (mul_pos (by norm_num) hτpos) (by linarith only [hMub1])
  have hζ0 : 0 < ζ := div_pos hd0 hζden
  have hζ1 : ζ < 1 := by
    have hτR : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
    exact (div_lt_one hζden).mpr (by nlinarith only [hd1, hτR, hMub1])
  have hζsq0 : 0 < ζ ^ 2 := sq_pos_of_pos hζ0
  have hζsq1 : ζ ^ 2 < 1 := by nlinarith only [hζ0, hζ1]
  have hrG : 1 ≤ rG :=
    (Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)).trans hrG_le
  have hEref1_nn : 0 ≤ uniformLDBasisLogBound K' L q rG etaLD (etaLD - c₁) (ζ ^ 2) :=
    uniformLDBasisLogBound_nonneg (lt_of_lt_of_le hK hKK') hLD hv1 hq hζsq0 hζsq1.le
  obtain ⟨hBref1, _⟩ := one_le_floor_exp_and_log_le hEref1_nn
  have hDref1 : 1 ≤ Dref1 := Nat.mul_pos (pow_pos hrG 2) hBref1
  have hDRpos : (0 : ℝ) < Dref1 := by exact_mod_cast hDref1
  have hxiR0 : 0 < xiR := div_pos hζ0 (mul_pos hDRpos (Real.sqrt_pos.mpr (by positivity)))
  have hBout1 : 1 ≤ Bout := Nat.mul_pos hcount (Nat.one_le_ceil_iff.mpr
    (div_pos (by exact_mod_cast (by omega : 0 < count)) (sq_pos_of_pos hxiR0)))
  refine ⟨⟨hd0, hd1, hτ1, hDref1, hxiR0, hBout1⟩, ?_⟩
  intro S₀ hS₀ hdim0 R
  obtain ⟨Uref, hVG0', hMPS_Dref1⟩ :
      ∃ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
        Submodule.IsCloseTo (ζ ^ 2) Uref (G c₁) ∧
          ∀ y ∈ Uref, IsOpenMPS L q Dref1 (fun z ↦ y z) := by
    obtain ⟨B, hB, hlogB, _, _, _, _, _, _, hVG0, _, _, hMPS0, _⟩ :=
      hbasis etaLD hLD L q (etaLD - c₁) hq hv1 Φ h0 h1 (ζ ^ 2) hζsq0 hζsq1.le
    have hGeq : G (etaLD - (etaLD - c₁)) = G c₁ := by rw [show etaLD - (etaLD - c₁) = c₁ by ring]
    have hr1_eq : Module.finrank ℂ (G (etaLD - (etaLD - c₁))) = Module.finrank ℂ (G c₁) := by
      rw [hGeq]
    have hr1_le : Module.finrank ℂ (G (etaLD - (etaLD - c₁))) ≤ rG := hr1_eq.trans_le
      ((Submodule.finrank_mono (Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis
        hRaw.eigenvalues (by linarith only [hc₁]))).trans hrG_le)
    have hB_le : B ≤ ⌊Real.exp (uniformLDBasisLogBound K' L q rG etaLD (etaLD - c₁) (ζ ^ 2))⌋₊ :=
      le_floor_exp_of_log_le hB (hlogB.trans (uniformLDBasisLogBound_mono hK hKK' hLD hv1 le_rfl
        hq (by with_reducible exact hr1_le) hζsq0 hζsq1.le))
    have hbd : Module.finrank ℂ (G (etaLD - (etaLD - c₁))) * Module.finrank ℂ (G etaLD) * B ≤
        Dref1 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hr1_le hrG_le) hB_le).trans_eq
        (by dsimp only [Dref1, ldAffineRefinementRefBond]; ring)
    refine ⟨_, ?_, fun y hy ↦ (hMPS0 y hy).mono (by with_reducible exact hbd)⟩
    rw [← hGeq]
    with_reducible exact hVG0
  have hbudget : xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref1 ^ 2 : ℕ)) + Real.sqrt (ζ ^ 2) ≤
      2 * ζ := by
    rw [Real.sqrt_sq hζ0.le]
    have hLle : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (by omega : L - 1 ≤ L + 1)
    have hroot : Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref1 ^ 2 : ℕ)) ≤
        (Dref1 : ℝ) * Real.sqrt ((L : ℝ) + 1) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _),
        mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLle) (Nat.cast_nonneg _)
    have h1 : xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref1 ^ 2 : ℕ)) ≤ ζ := by
      calc xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref1 ^ 2 : ℕ))
          ≤ xiR * ((Dref1 : ℝ) * Real.sqrt ((L : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hroot hxiR0.le
        _ = ζ := by
            dsimp only [xiR, ldAffineRefinementTrimRadius, ζ]
            have hDR : (Dref1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : Dref1 ≠ 0)
            have hsq : Real.sqrt ((L : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            change (ldAffinePerStepBudget L etaLD c₀ c₁ delta' /
                ((Dref1 : ℝ) * Real.sqrt ((L : ℝ) + 1))) *
              ((Dref1 : ℝ) * Real.sqrt ((L : ℝ) + 1)) = _
            field_simp [hDR, hsq]
    linarith only [h1]
  have hRclose := isCloseTo_fullIntervalFilterTrimIterate_affine hq hDref1 Φ h0 h1 hc₀ hsep hc₁
    hd0 hd1 hxiR0 Uref hVG0' hMPS_Dref1 hbudget S₀ hS₀
  have hRdim : Module.finrank ℂ R ≤ count :=
    (finrank_fullIntervalFilterTrimIterate_le _ xiR S₀ τ).trans hdim0
  have hRspan : IsIntervalSpanWithRankBound L q 0 L count xiR R := by
    have hτeq : τ = (τ - 1) + 1 := (Nat.sub_add_cancel hτ1).symm
    dsimp only [R]; rw [hτeq]
    exact isIntervalSpanWithRankBound_fullIntervalFilterTrimIterate_succ hxiR0 _ S₀ hdim0 (τ - 1)
  have hRMPS : ∀ y ∈ nativeFullIntervalSpace L q R, IsOpenMPS L q Bout (fun z ↦ y z) := by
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
  have hdim_le : Module.finrank ℂ (G c₀) ≤ Module.finrank ℂ (nativeFullIntervalSpace L q R) := by
    have h := hRclose.finrank_le hd1
    with_reducible exact h
  refine ⟨hRdim, hRclose, hRMPS, hdim_le, fun ψ hψ hψmem ↦ ?_⟩
  refine ⟨fun i ↦ hRMPS (ψ i) (Submodule.ritzSubspace_le _ _ _ (hψmem i)), fun i ↦ ?_⟩
  let A_op := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖
  have hA_op_le : A_op ≤ (L : ℝ) := norm_hamiltonian_sub_minEigenvalue_le_length hq Φ h0 h1
  have hd_mono : delta' ≤ ldOutputAccuracy c₀ A_op δ := by
    dsimp only [delta', ldOutputAccuracy]
    refine min_le_min_left (1 / 2) (div_le_div_of_nonneg_left hδ.le ?_ ?_)
    · have hρ0 : 0 ≤ 3 * c₀ / δ + 1 := by positivity
      have hA0 : 0 ≤ A_op := norm_nonneg _
      positivity
    · have hρ0 : 0 ≤ 1 + (3 * c₀ / δ + 1) := by positivity
      nlinarith only [hA_op_le, hρ0]
  have hRclose' : Submodule.IsCloseTo (ldOutputAccuracy c₀ A_op δ)
      (nativeFullIntervalSpace L q R) (G c₀) := hRclose.of_le hd_mono
  obtain ⟨hρ, hdA0, hdA1, hacc⟩ :=
    Matrix.low_density_output_accuracy hc₀ (norm_nonneg _ : 0 ≤ A_op) hδ
  obtain ⟨-, -, -, -, -, -, henergy⟩ :=
    Matrix.window_extraction_of_isCloseTo hRaw hc₀ hdA0.le hdA1 (nativeFullIntervalSpace L q R)
      hRclose'
  have hE := henergy (3 * c₀ / δ + 1) hρ (ψ i) (by with_reducible exact hψmem i)
  rw [hψ.1 i, one_pow, mul_one] at hE
  linarith only [hE, hacc]

end AffineRefinementHeadline

end TNLean.MPS.AreaLaw.ALVV
