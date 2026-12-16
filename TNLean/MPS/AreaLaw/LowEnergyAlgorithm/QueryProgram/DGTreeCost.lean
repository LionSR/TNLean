/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeProgramSpec
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeCostBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability

/-!
# Polynomial `n^{Õ(γ⁻²)}` query-complexity and accuracy theorem for `dgAlgorithmProgram`

This module combines the valid-oracle specification `DGTreeProgramSpec` with the polynomial
declared-cost envelope `DGTreeCostBounds` to establish the headline ALVV Theorem 6.1 (`t:alg1`)
statements for gapped degenerate ground spaces in the CSLib `FreeM` query-program framework:

- `dgAlgorithm_inv_sq_beta_bounds`: verifies the `β = 1 / L²` failure-budget bounds (`0 < β < 1`
  and `log(1 / β) ≤ 2 (L + 2)`) for every chain length `L ≥ 2`.
- `exists_dgAlgorithmProgram_success_poly_cost`: at fixed `q ≥ 2`, spectral gap `γ > 0`,
  polynomial ground degeneracy `dim G ≤ C_r (L + 1)^{p_r}`, and polynomial inverse precision
  `1 / δ ≤ C_δ (L + 1)^{p_δ}`, supplies a single polynomial degree
  `P_cost ≤ 7 × 10²⁹ * ((1 + 4 / γ)² * log q * S⁴ + p_r + p_δ + 1)` and constants `C_out, C_cost`
  independent of `(L, Φ, δ, o)` such that for **every valid oracle `o`**:
  1. `ForallQueries o ALVVQuery.IsBondBounded (prog U)` holds for every sample `U`;
  2. `FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)` and
     `FreeM.cost o ALVVQuery.queryCost (prog U) ≤ C_cost * (L + 2)^{P_cost}` for every `U`; and
  3. on a Borel event `Good` of probability strictly greater than `1 - 1 / L`,
     `FreeM.eval o (prog U)` returns `dim G` orthonormal open-MPS Ritz vectors of bond
     `≤ Bout ≤ C_out * (L + 2)^{6 p_r + 2 p_δ + 12}`, mutually `δ / 2`-close to `G`, with energy at
     most `E₀ + δ`.
- `exists_dgAlgorithmProgram_honest_success_poly_cost`: direct specialization to
  `ALVVQuery.honestOracle`.

**Scope restriction (cost model):** bounds are on the declared oracle cost
`FreeM.cost o ALVVQuery.queryCost` in exact arithmetic rather than bit-level running time; see
`docs/paper-gaps/alvv16_cost_model.tex`.

**Local fix (iterated factor-`D` macro-round tree):** uses `R = c + 1` sequential `power = 1`
sample-improve-trim macro-rounds per internal merge node instead of sample-once interleaved
trimming, avoiding the fourth-order soft-truncation obstruction at ALVV lines 1801–1805 while
preserving the `n^{Õ(γ⁻²)}` scaling; see `docs/paper-gaps/alvv16_approximation_parameters.tex`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

open Cslib Matrix
open scoped MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section HeadlineDGTheorems

/-- Verifies the `β = 1 / L²` failure-budget inequalities (`0 < β < 1` and
`log(1 / β) ≤ 2 (L + 2)`) for every chain length `L ≥ 2`. Supporting ALVV, arXiv:1602.08828v2,
Theorem `t:alg1`. -/
theorem dgAlgorithm_inv_sq_beta_bounds {L : ℕ} (hL : 2 ≤ L) :
    0 < 1 / (L : ℝ) ^ 2 ∧ 1 / (L : ℝ) ^ 2 < 1 ∧
      Real.log (1 / (1 / (L : ℝ) ^ 2)) ≤ 2 * ((L : ℝ) + 2) := by
  have hL2 : (1 : ℝ) < (L : ℝ) ^ 2 := by exact_mod_cast (show 1 < L ^ 2 by nlinarith only [hL])
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr hL2, dg_log_inv_beta_le hL⟩

/-- Auxiliary form of `exists_dgAlgorithmProgram_success_poly_cost`, with the same statement up
to the numerals `(2 : ℝ)` in the closeness radius `δ / 2`. Elaborating these numerals with an
explicit type keeps the statement free of an instance term abstracted over the local `let`s, whose
type checking at default transparency compares two Hermitian certificates of the Hamiltonian and
exhausts the heartbeat budget. -/
private theorem exists_dgAlgorithmProgram_success_poly_cost_aux
    (q p_r p_δ : ℕ) (γ C_r C_δ : ℝ)
    (hq : 2 ≤ q) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    let w := min (1 : ℝ) (γ / 4)
    let S := fourthOrderLogScale q w (3 * w)
    ∃ (P_cost : ℕ) (C_out C_cost : ℝ),
      0 < C_out ∧ 0 < C_cost ∧
      (P_cost : ℝ) ≤
        (7e29 : ℝ) * ((1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 + (p_r : ℝ) + (p_δ : ℝ) + 1) ∧
      ∀ (L : ℕ) (_ : 2 ≤ L)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (δ : ℝ), 0 < δ → δ < 1 →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw)
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z) →
        (Module.finrank ℂ G : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        ∃ (R Bout : ℕ)
          (prog : MultiRoundIntervalSamplingChoices L q R →
            ALVVProgram L q (Fin (Module.finrank ℂ G) →
              EuclideanSpace ℂ (Fin L → Fin q))),
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) ∧
          ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
            (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
            (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
            (∀ U, ((FreeM.cost o ALVVQuery.queryCost (prog U) : ℕ) : ℝ) ≤
              C_cost * ((L : ℝ) + 2) ^ P_cost) ∧
            ∃ Good : Set (MultiRoundIntervalSamplingChoices L q R),
              MeasurableSet Good ∧
              multiRoundIntervalSamplingMeasure L q R Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
              1 - ENNReal.ofReal (1 / (L : ℝ)) < multiRoundIntervalSamplingMeasure L q R Good ∧
              1 - 1 / (L : ℝ) < (multiRoundIntervalSamplingMeasure L q R).real Good ∧
              ∀ U ∈ Good,
                let ψ := FreeM.eval o (prog U)
                Orthonormal ℂ ψ ∧
                (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
                Submodule.IsCloseTo (δ / (2 : ℝ)) G (Submodule.span ℂ (Set.range ψ)) ∧
                Submodule.IsCloseTo (δ / (2 : ℝ)) (Submodule.span ℂ (Set.range ψ)) G ∧
                ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
                  minEigenvalue hRaw + δ := by
  intro w S
  obtain ⟨K, hK, hspec⟩ := exists_dgAlgorithmProgram_valid_oracle_spec
  obtain ⟨hPcost_le, C_out, C_cost, hCout, hCcost, hcostBound⟩ :=
    dgAlgorithmCostBound_le_poly (K' := K) (γ := γ) (C_r := C_r) (C_δ := C_δ)
      (q := q) (p_r := p_r) (p_δ := p_δ) hK hq hγ hCr hCδ
  let ell := softLDTreeEll q w (3 * w)
  let P_B := Nat.ceil (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
  let P_cost := 3 * P_B + 40 * p_r + 6 * p_δ + 46
  refine ⟨P_cost, C_out, C_cost, hCout, hCcost, hPcost_le, ?_⟩
  intro L hL Φ h0 h1 δ hδ hδ1 config hRaw G hgap hrG hδ_hi
  let : Nonempty (Fin L → Fin q) := config
  have hrG1 : 1 ≤ Module.finrank ℂ G := by
    obtain ⟨i0, hi0⟩ := minEigenvalue_achieved hRaw
    have hmem : (hRaw.eigenvectorBasis i0 : EuclideanSpace ℂ (Fin L → Fin q)) ∈ G :=
      Submodule.subset_span ⟨i0, hi0.le, rfl⟩
    have hne : (hRaw.eigenvectorBasis i0 : EuclideanSpace ℂ (Fin L → Fin q)) ≠ 0 :=
      hRaw.eigenvectorBasis.orthonormal.ne_zero i0
    exact Submodule.one_le_finrank_iff.mpr fun h ↦ hne ((Submodule.eq_bot_iff G).mp h _ hmem)
  obtain ⟨hbeta0, hbeta1, hlogb⟩ := dgAlgorithm_inv_sq_beta_bounds hL
  obtain ⟨hwidth, _, hall⟩ := hspec K le_rfl L q hL hq Φ h0 h1 γ hγ hgap
    (1 / (L : ℝ) ^ 2) δ hbeta0 hbeta1 hlogb hδ hδ1
  obtain ⟨hBout_le, hCost_le⟩ := hcostBound L (Module.finrank ℂ G) δ hL hrG1 hrG hδ hδ1 hδ_hi
  let rG := Module.finrank ℂ G
  let etaLD := 3 * w
  let width := 4 * ell
  let D := softLDGenerateCount q w etaLD
  let Bop := softLDGenerateMPOBond L q w etaLD
  let Dref := dgReferenceBond K L q rG γ (1 / 10000)
  let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
  let beta' := (1 / (L : ℝ) ^ 2) / ((L : ℝ) + (rG : ℝ) + 10)
  let s := Nat.ceil (4096 * (rG : ℝ) *
    (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
  let c := Nat.clog D s
  let delta' := dgStep3TargetCloseness δ γ L
  let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
  let xiR := dgAffineRefinementTrimRadius K L q rG γ δ
  let Bout := dgAffineRefinementOutputBond K L q (D * s) rG γ δ
  let prog := fun U : MultiRoundIntervalSamplingChoices L q (c + 1) ↦
    dgAlgorithmProgram hq Φ h0 w etaLD width hwidth D Bop c s xi
      (affineFilterScale L γ) τ Bout rG xiR U
  refine ⟨c + 1, Bout, prog, hBout_le, ?_⟩
  intro o ho
  obtain ⟨hBond, hCount, hCost, Good, hMeas, hCompl, hGood⟩ := hall o ho
  obtain ⟨hComplLt, _, hGoodGt, hRealGt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le _ hL hMeas hCompl
  with_reducible refine ⟨hBond, hCount, fun U ↦ ?_, Good, hMeas, hComplLt, hGoodGt, hRealGt, hGood⟩
  with_reducible exact ((Nat.cast_le (α := ℝ)).mpr (hCost U)).trans hCost_le

/-- **Headline Theorem 6.1 (`t:alg1`) in the CSLib `FreeM` query model (valid-oracle form).**
At fixed `q ≥ 2`, spectral gap `γ > 0`, polynomial ground degeneracy `dim G ≤ C_r (L + 1)^{p_r}`,
and polynomial inverse precision `1 / δ ≤ C_δ (L + 1)^{p_δ}`, supplies one polynomial degree
`P_cost ≤ 7 × 10²⁹ * ((1 + 4 / γ)² * log q * S⁴ + p_r + p_δ + 1)` and constants `C_out, C_cost > 0`
independent of `(L, Φ, δ, o)` such that for every chain length `L ≥ 2` and **every valid oracle
`o`**:
- unconditional MPS/MPO bond certification `ForallQueries o ALVVQuery.IsBondBounded (prog U)`;
- unconditional polynomial declared query cost `countQueries ≤ cost ≤ C_cost * (L + 2)^{P_cost}`;
- certified output open-MPS bond `Bout ≤ C_out * (L + 2)^{6 p_r + 2 p_δ + 12}`; and
- a Borel event `Good` of probability strictly greater than `1 - 1 / L` on which
  `FreeM.eval o (prog U)` outputs `dim G` orthonormal open-MPS Ritz vectors of bond `≤ Bout`,
  mutually `δ / 2`-close to `G`, with energy at most `E₀ + δ`.

ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
theorem exists_dgAlgorithmProgram_success_poly_cost
    (q p_r p_δ : ℕ) (γ C_r C_δ : ℝ)
    (hq : 2 ≤ q) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    let w := min (1 : ℝ) (γ / 4)
    let S := fourthOrderLogScale q w (3 * w)
    ∃ (P_cost : ℕ) (C_out C_cost : ℝ),
      0 < C_out ∧ 0 < C_cost ∧
      (P_cost : ℝ) ≤
        (7e29 : ℝ) * ((1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 + (p_r : ℝ) + (p_δ : ℝ) + 1) ∧
      ∀ (L : ℕ) (hL : 2 ≤ L)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
        (δ : ℝ), 0 < δ → δ < 1 →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw)
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z) →
        (Module.finrank ℂ G : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        ∃ (R Bout : ℕ)
          (prog : MultiRoundIntervalSamplingChoices L q R →
            ALVVProgram L q (Fin (Module.finrank ℂ G) →
              EuclideanSpace ℂ (Fin L → Fin q))),
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) ∧
          ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
            (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
            (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
            (∀ U, ((FreeM.cost o ALVVQuery.queryCost (prog U) : ℕ) : ℝ) ≤
              C_cost * ((L : ℝ) + 2) ^ P_cost) ∧
            ∃ Good : Set (MultiRoundIntervalSamplingChoices L q R),
              MeasurableSet Good ∧
              multiRoundIntervalSamplingMeasure L q R Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
              1 - ENNReal.ofReal (1 / (L : ℝ)) < multiRoundIntervalSamplingMeasure L q R Good ∧
              1 - 1 / (L : ℝ) < (multiRoundIntervalSamplingMeasure L q R).real Good ∧
              ∀ U ∈ Good,
                let ψ := FreeM.eval o (prog U)
                Orthonormal ℂ ψ ∧
                (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
                Submodule.IsCloseTo (δ / 2) G (Submodule.span ℂ (Set.range ψ)) ∧
                Submodule.IsCloseTo (δ / 2) (Submodule.span ℂ (Set.range ψ)) G ∧
                ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
                  minEigenvalue hRaw + δ :=
  exists_dgAlgorithmProgram_success_poly_cost_aux q p_r p_δ γ C_r C_δ hq hγ hCr hCδ

/-- **Headline Theorem 6.1 (`t:alg1`) in the CSLib `FreeM` query model (honest-oracle form).**
Direct specialization of `exists_dgAlgorithmProgram_success_poly_cost` to
`ALVVQuery.honestOracle`. ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
theorem exists_dgAlgorithmProgram_honest_success_poly_cost
    (q p_r p_δ : ℕ) (γ C_r C_δ : ℝ)
    (hq : 2 ≤ q) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    let w := min (1 : ℝ) (γ / 4)
    let S := fourthOrderLogScale q w (3 * w)
    ∃ (P_cost : ℕ) (C_out C_cost : ℝ),
      0 < C_out ∧ 0 < C_cost ∧
      (P_cost : ℝ) ≤
        (7e29 : ℝ) * ((1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 + (p_r : ℝ) + (p_δ : ℝ) + 1) ∧
      ∀ (L : ℕ) (hL : 2 ≤ L)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
        (δ : ℝ), 0 < δ → δ < 1 →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw)
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z) →
        (Module.finrank ℂ G : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        ∃ (R Bout : ℕ)
          (prog : MultiRoundIntervalSamplingChoices L q R →
            ALVVProgram L q (Fin (Module.finrank ℂ G) →
              EuclideanSpace ℂ (Fin L → Fin q))),
          let o : {ι : Type} → ALVVQuery L q ι → ι := ALVVQuery.honestOracle (L := L) (q := q)
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) ∧
          (∀ U, ALVVQuery.ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, ((FreeM.cost o ALVVQuery.queryCost (prog U) : ℕ) : ℝ) ≤
            C_cost * ((L : ℝ) + 2) ^ P_cost) ∧
          ∃ Good : Set (MultiRoundIntervalSamplingChoices L q R),
            MeasurableSet Good ∧
            multiRoundIntervalSamplingMeasure L q R Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < multiRoundIntervalSamplingMeasure L q R Good ∧
            1 - 1 / (L : ℝ) < (multiRoundIntervalSamplingMeasure L q R).real Good ∧
            ∀ U ∈ Good,
              let ψ := FreeM.eval o (prog U)
              Orthonormal ℂ ψ ∧
              (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
              Submodule.IsCloseTo (δ / 2) G (Submodule.span ℂ (Set.range ψ)) ∧
              Submodule.IsCloseTo (δ / 2) (Submodule.span ℂ (Set.range ψ)) G ∧
              ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
                minEigenvalue hRaw + δ := by
  intro w S
  obtain ⟨P_cost, C_out, C_cost, hCout, hCcost, hPcost, hmain⟩ :=
    exists_dgAlgorithmProgram_success_poly_cost q p_r p_δ γ C_r C_δ hq hγ hCr hCδ
  refine ⟨P_cost, C_out, C_cost, hCout, hCcost, hPcost,
    fun L hL Φ h0 h1 δ hδ hδ1 hgap hrG hδ_hi ↦ ?_⟩
  obtain ⟨R, Bout, prog, hBout, hall⟩ := hmain L hL Φ h0 h1 δ hδ hδ1 hgap hrG hδ_hi
  exact ⟨R, Bout, prog, hBout, hall _ (ALVVQuery.isValidOracle_honestOracle L q)⟩

end HeadlineDGTheorems

end TNLean.MPS.AreaLaw.ALVV
