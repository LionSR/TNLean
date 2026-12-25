/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IntervalSamplingChoices
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgramSpec
public import TNLean.MPS.AreaLaw.QueryProgram.ForallQueries
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeCostBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.EnergyEstimateCostBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeBasisEnvelopes
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LowDensityOutputParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quasipolynomial query-complexity and accuracy theorem for the ALVV low-density algorithm

This module combines the valid-oracle specification `LDTreeProgramSpec` with the uniform
quasipolynomial envelope `LDTreeCostBounds` to establish the headline Theorem 6.3 (`t:alg2`)
statements of ALVV in the CSLib `FreeM` query-program framework:

- `ldAlgorithm`: the algorithm with all its parameters fixed, as explicit functions of its inputs.
- `exists_ldAlgorithmProgram_success_quasipoly_cost`: `ldAlgorithm` at the exact-margin schedule
  (`0 < μ ≤ etaLD`, `w = μ / (3 * (⌈log₂ L⌉ + 1))`, `β = 1 / L²`, `L ≥ 2`), returning
  `dim G(etaLD - μ)` orthonormal open-MPS Ritz vectors of energy `≤ E₀ + (etaLD - μ) + δ` and
  certified bond `Bout ≤ exp(C * Λ³ * (log(Λ + 2))⁵)`, `Λ = log(L + 2) * max 1 (1 / μ)`, on a
  Borel event of probability strictly greater than `1 - 1 / L`, together with unconditional MPS/MPO
  bond certification `ForallQueries o ALVVQuery.IsBondBounded` and unconditional quasipolynomial
  declared query cost `countQueries ≤ cost ≤ exp(C * Λ³ * (log(Λ + 2))⁵)` for
  **every valid oracle `o`**.
- `exists_ldAlgorithmProgram_source_buffer_success_quasipoly_cost`: `ldAlgorithm` at the
  source-buffer schedule (`w = μ / (3 * log L)`, `μ * (⌈log₂ L⌉ + 1) ≤ etaLD * log L`,
  `β = 1 / L²`, `L ≥ 2`), with the same simultaneous `> 1 - 1 / L` orthonormal open-MPS Ritz
  accuracy, MPS/MPO bond certification, and quasipolynomial declared query cost for every valid
  oracle `o`.
- `exists_marginScale_exponent_le_log_pow`: for `μ ≥ c / log(L + 2)` the exponent of both bounds is
  at most `O(log⁶(L + 2) (log(log(L + 2) + 2))⁵)`.

**Scope restriction (cost model):** the bounds are on the declared oracle cost
`FreeM.cost o ALVVQuery.queryCost`, not on a proved bit-level running time of an implementation:
each query is charged an explicit textbook polynomial cost in its declared dimensions and MPS/MPO
bond budgets, arithmetic is exact, and the implementation behind each oracle answer is left
abstract; see `docs/paper-gaps/alvv16_cost_model.tex`.

The constant `C` is independent of `L` and of `μ`, so `μ` may depend on the length as in Theorem
`t:alg2` (line 1869); at `μ ≥ c / log(L + 2)` both bounds are `2^{polylog(L)}`.

**Local fix (state count, sampling, and lower-estimate convention):** exact-margin Ritz extraction
yields `dim G(etaLD - μ)` states rather than the false-source full-window count `dim G(etaLD)`;
sampling is parametrized by `β = 1 / L²` (giving success probability `> 1 - 1 / L`); soft
truncation centers follow the one-sided lower-estimate convention. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex` and
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, Theorem `t:aisgaplessefficient`
(lines 1424–1437), and Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

@[expose] public section

open Cslib Matrix
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section ScheduleBounds

private lemma log_le_clog_cost {L : ℕ} (hL : 2 ≤ L) :
    Real.log (L : ℝ) ≤ (Nat.clog 2 L : ℝ) := by
  have hle : (L : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 L := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) L
  have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hle
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 L)]

private lemma inv_sq_bounds {L : ℕ} (hL : 2 ≤ L) :
    0 < 1 / (L : ℝ) ^ 2 ∧ 1 / (L : ℝ) ^ 2 < 1 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (1 : ℝ) < (L : ℝ) ^ 2 := by
    exact_mod_cast (show 1 < L ^ 2 by nlinarith)
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr hL2⟩

private lemma log_add_two_le_marginScale {L : ℕ} (hL : 2 ≤ L) (μ : ℝ) :
    Real.log ((L : ℝ) + 2) ≤ Real.log ((L : ℝ) + 2) * max 1 (1 / μ) ∧
      Real.log ((L : ℝ) + 2) / μ ≤ Real.log ((L : ℝ) + 2) * max 1 (1 / μ) := by
  have hlog : 0 ≤ Real.log ((L : ℝ) + 2) := zero_le_one.trans (one_le_log_add_two hL)
  refine ⟨le_mul_of_one_le_right hlog (le_max_left _ _), ?_⟩
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hlog

/-- **The cost exponent at a margin of order `1 / log L`.** If `μ ≥ c / log (L + 2)`, the exponent
`Λ³ (log (Λ + 2))⁵` at `Λ = log (L + 2) * max 1 (1 / μ)` is at most a constant times
`log⁶ (L + 2) (log (log (L + 2) + 2))⁵`. This covers the margins `μ = Ω(1 / log n)` of ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, line 1869), whose running time is `2^{polylog(n)}`. -/
theorem exists_marginScale_exponent_le_log_pow {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (μ : ℝ), 2 ≤ L → c / Real.log ((L : ℝ) + 2) ≤ μ →
      let LL := Real.log ((L : ℝ) + 2)
      let Λ := LL * max 1 (1 / μ)
      Λ ^ 3 * (Real.log (Λ + 2)) ^ 5 ≤ K * (LL ^ 6 * (Real.log (LL + 2)) ^ 5) := by
  set m : ℝ := max 1 (1 / c)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  refine ⟨m ^ 3 * (Real.log m + 2) ^ 5, by positivity, ?_⟩
  intro L μ hL hμc LL Λ
  have hLL1 : 1 ≤ LL := one_le_log_add_two hL
  have hLLL1 : 1 ≤ Real.log (LL + 2) := one_le_log_add_two_of_one_le hLL1
  have hinv : 1 / μ ≤ m * LL := by
    have h1 : 1 / μ ≤ 1 / c * LL :=
      (one_div_le_one_div_of_le (by positivity) hμc).trans_eq (by
        rw [one_div_div]; ring)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hLL1]))
  have hΛ : Λ ≤ m * LL ^ 2 := by
    have h1 : max 1 (1 / μ) ≤ m * LL := max_le (one_le_mul_of_one_le_of_one_le hm1 hLL1) hinv
    calc Λ ≤ LL * (m * LL) := mul_le_mul_of_nonneg_left h1 (by linarith only [hLL1])
      _ = m * LL ^ 2 := by ring
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hLL1 (le_max_left _ _)
  have hlogΛ : Real.log (Λ + 2) ≤ (Real.log m + 2) * Real.log (LL + 2) := by
    have h1 : Λ + 2 ≤ m * (LL + 2) ^ 2 := by nlinarith only [hΛ, hm1, hLL1]
    have h2 := Real.log_le_log (by linarith only [hΛ1]) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    push_cast at h2
    nlinarith only [h2, mul_le_mul_of_nonneg_left hLLL1 hlogm]
  have hlogΛ0 : 0 ≤ Real.log (Λ + 2) := Real.log_nonneg (by linarith only [hΛ1])
  calc Λ ^ 3 * (Real.log (Λ + 2)) ^ 5
      ≤ (m * LL ^ 2) ^ 3 * ((Real.log m + 2) * Real.log (LL + 2)) ^ 5 := by gcongr
    _ = m ^ 3 * (Real.log m + 2) ^ 5 * (LL ^ 6 * (Real.log (LL + 2)) ^ 5) := by ring

/-- The cost of the merge tree from single sites with its energy estimates, and of the refinement,
has the same quasipolynomial order as `ldAlgorithmCostBound` at the short-interval width `4 ℓ`.
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`). -/
private theorem exists_total_cost_le_exp {q : ℕ} (hq : 2 ≤ q) {C : ℝ} (hC : 0 < C) :
    ∃ C' : ℝ, C ≤ C' ∧ ∀ (L rG power τ Bout : ℕ) (w etaLD Λ xi : ℝ), 2 ≤ L → 0 < w → 0 ≤ etaLD →
      1 ≤ rG → Real.log ((L : ℝ) + 2) ≤ Λ →
      let Q := Λ ^ 3 * (Real.log (Λ + 2)) ^ 5
      let D := softLDGenerateCount q w etaLD
      let Bop := softLDGenerateMPOBond L q w etaLD
      let s := Nat.ceil (4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
      let count := D ^ power * s
      (ldAlgorithmCostBound L q (4 * softLDTreeEll q w etaLD) D Bop power s count τ xi Bout : ℝ) ≤
        Real.exp (C * Q) →
      ((max 1 L * energyEstimateCost L q D Bop count (ldTreeNodeBond q 1 count xi) +
        ldAlgorithmCostBound L q 1 D Bop power s count τ xi Bout : ℕ) : ℝ) ≤
          Real.exp (C' * Q) := by
  obtain ⟨C', hCC', h⟩ := exists_energyEstimateCost_add_ldAlgorithmCostBound_le_exp q hC
  refine ⟨C', hCC', ?_⟩
  intro L rG power τ Bout w etaLD Λ xi hL hw heta hrG hΛ Q D Bop s count hT
  have hell := (softLDTree_parameter_summary (L := L) hq hw heta).1
  have hD : 2 ≤ D := (softLDTree_parameter_summary (L := L) hq hw heta).2.2.1
  obtain ⟨hbeta0, hbeta1⟩ := inv_sq_bounds hL
  have hs : 2 ≤ s := two_le_uniform_sample_size (by omega) hrG hbeta0 hbeta1.le
  have hcount : 1 ≤ count := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hΛ1 : 1 ≤ Λ := (one_le_log_add_two hL).trans hΛ
  have hΛQ : Λ ≤ Q := calc
    Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ1 (by decide)
    _ ≤ Q := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_log_add_two_of_one_le hΛ1))
  exact h L 1 D Bop power s count τ Bout xi Q (by omega) (by omega) (by omega)
    (Nat.one_le_pow _ _ (Nat.succ_pos _)) hcount (hΛ1.trans hΛQ) (hΛ.trans hΛQ)
    ((Nat.cast_le.mpr (ldAlgorithmCostBound_mono_width (by omega) (by omega) _ _ _ _ _ _ _ _
      _)).trans hT)

end ScheduleBounds

section NamedAlgorithm

variable {L q : ℕ}

/-- The universal constant `K` in the reference bond dimensions of the low-density algorithm.
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`). -/
noncomputable def ldAlgorithmConst : ℝ :=
  Classical.choose exists_ldAlgorithmProgram_valid_oracle_spec

/-- The number `s` of vectors sampled at a merge when at most `r` eigenvalues lie in the window, at
failure probability `1 / L²` per merge. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3
(`t:alg2`). -/
noncomputable def ldAlgorithmSampleSize (L q : ℕ) (etaLD w : ℝ) (r : ℕ) : ℕ :=
  Nat.ceil (4096 * (r : ℝ) * (1 + Real.log (r : ℝ) +
    Real.log (softLDGenerateCount q w etaLD : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))

/-- The bound `D^c s` on the dimension of the spaces of the merge tree. Supporting ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`). -/
noncomputable def ldAlgorithmDimension (L q : ℕ) (etaLD w : ℝ) (r : ℕ) : ℕ :=
  let D := softLDGenerateCount q w etaLD
  let s := ldAlgorithmSampleSize L q etaLD w r
  D ^ Nat.clog D s * s

/-- The bond dimension of the output states. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3
(`t:alg2`). -/
noncomputable def ldAlgorithmOutputBond (L q : ℕ) (etaLD w c₀ δ : ℝ) (r : ℕ) : ℕ :=
  ldAffineRefinementOutputBond ldAlgorithmConst L q (ldAlgorithmDimension L q etaLD w r) r etaLD c₀
    (etaLD - 3 * w * (Nat.clog 2 L : ℝ)) (ldOutputAccuracy c₀ (L : ℝ) δ)

/-- **The low-energy algorithm under Assumption (LD)**, with all its parameters fixed. The inputs
are the interaction `Φ`, the window `η_LD`, the buffer `w` lost at each level of the tree, the
cutoff `c₀` of the output, the accuracy `δ`, the number `r` of eigenvalues within `η_LD` of the
least one, the number `k` of states to return, and the random choices `U`. All other parameters are
explicit functions of `q, η_LD, w, c₀, L, r, δ`, and `Φ` enters only through the queries. ALVV,
arXiv:1602.08828v2, Figure `fig:algo1` (lines 1620–1645) and Theorem 6.3 (`t:alg2`,
lines 1869–1878). -/
noncomputable def ldAlgorithm (hq : 2 ≤ q) (etaLD w c₀ δ : ℝ) (r k : ℕ)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (U : IntervalSamplingChoices L q) :
    ALVVProgram L q (Fin k → EuclideanSpace ℂ (Fin L → Fin q)) :=
  let D := softLDGenerateCount q w etaLD
  let s := ldAlgorithmSampleSize L q etaLD w r
  let Dref := r ^ 2 *
    ⌊Real.exp (uniformLDBasisLogBound ldAlgorithmConst L q r etaLD (3 * w) (1 / 10000))⌋₊
  let c₁ := etaLD - 3 * w * (Nat.clog 2 L : ℝ)
  let delta' := ldOutputAccuracy c₀ (L : ℝ) δ
  ldAlgorithmProgram hq Φ h0 w etaLD 1 le_rfl D (softLDGenerateMPOBond L q w etaLD) (Nat.clog D s) s
    (ldAlgorithmDimension L q etaLD w r) (1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)))
    (affineFilterScale L etaLD) (ldAffineRefinementSteps L etaLD c₀ c₁ delta')
    (ldAlgorithmOutputBond L q etaLD w c₀ δ r) k
    (ldAffineRefinementTrimRadius ldAlgorithmConst L q r etaLD c₀ c₁ delta') U

end NamedAlgorithm

section HeadlineTheorems

/-- **Theorem 6.3 (`t:alg2`) for the algorithm `ldAlgorithm`, at every margin.** At fixed `q ≥ 2`
and `η_LD > 0`, let the number of eigenvalues within `η_LD` of the least one be
`r ≤ C_r (L + 1)^{p_r}` and let `1 / δ ≤ C_δ (L + 1)^{p_δ}`. There is a constant `C > 0`,
independent of `(L, μ, Φ, δ, o)`, such that for every `L ≥ 2`, every margin `0 < μ ≤ η_LD` and
**every valid oracle `o`** the program `ldAlgorithm` with buffer `w = μ / (3 (⌈log₂ L⌉ + 1))` and
cutoff `η_LD - μ`
1. makes only bond-bounded queries, for every `U`;
2. has declared query cost `countQueries ≤ cost ≤ exp(C * Λ³ * (log(Λ + 2))⁵)`, for every `U`, where
   `Λ = log(L + 2) * max 1 (1 / μ)`; and
3. on a Borel event of probability strictly greater than `1 - 1 / L` returns `dim G(η_LD - μ)`
   orthonormal open-MPS Ritz vectors of bond at most
   `ldAlgorithmOutputBond ≤ exp(C * Λ³ * (log(Λ + 2))⁵)` and energy at most `E₀ + (η_LD - μ) + δ`.

The statement names the program: a program chosen after the interaction could return the answer
without any query, so that a bound on its cost would say nothing.

ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, Theorem `t:aisgaplessefficient`, and Theorem 6.3
(`t:alg2`, lines 1869–1878). -/
theorem exists_ldAlgorithmProgram_success_quasipoly_cost
    (q p_r p_δ : ℕ) (etaLD C_r C_δ : ℝ)
    (hq : 2 ≤ q) (hLD : 0 < etaLD) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (μ : ℝ), 0 < μ → μ ≤ etaLD →
        ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
        (δ : ℝ), 0 < δ → δ < 1 →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
          hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
        ∀ r k : ℕ, Module.finrank ℂ (G etaLD) = r → Module.finrank ℂ (G (etaLD - μ)) = k →
        (r : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        let Λ := Real.log ((L : ℝ) + 2) * max 1 (1 / μ)
        let Q := Λ ^ 3 * (Real.log (Λ + 2)) ^ 5
        let w := μ / (3 * ((Nat.clog 2 L : ℝ) + 1))
        let Bout := ldAlgorithmOutputBond L q etaLD w (etaLD - μ) δ r
        let prog := ldAlgorithm hq etaLD w (etaLD - μ) δ r k Φ h0;
        (Bout : ℝ) ≤ Real.exp (C * Q) ∧
        ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
          (∀ U, ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, ((FreeM.cost o ALVVQuery.queryCost (prog U) : ℕ) : ℝ) ≤ Real.exp (C * Q)) ∧
          ∃ Good : Set (IntervalSamplingChoices L q),
            MeasurableSet Good ∧
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ U ∈ Good,
              let ψ := FreeM.eval o (prog U)
              Orthonormal ℂ ψ ∧
              (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
              ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
                minEigenvalue hRaw + (etaLD - μ) + δ := by
  let K := ldAlgorithmConst
  obtain ⟨hK, hspec⟩ : 0 < K ∧ _ :=
    Classical.choose_spec exists_ldAlgorithmProgram_valid_oracle_spec
  obtain ⟨C, hC, hcostBound⟩ := ldAlgorithmCostBound_le_quasipoly (K' := K) (etaLD := etaLD)
    (C_r := C_r) (C_δ := C_δ) (q := q) (p_r := p_r) (p_δ := p_δ)
    hK hq hLD hCr hCδ
  obtain ⟨C', hCC', htotal⟩ := exists_total_cost_le_exp hq hC
  refine ⟨C', hC.trans_le hCC', ?_⟩
  rintro L hL μ hμ hμLD Φ h0 h1 δ hδ hδ1 config hRaw G _ _ rfl rfl hrG hδ_hi Λ Q w Bout prog
  set LL := Real.log ((L : ℝ) + 2)
  obtain ⟨hΛ, hΛμ⟩ : LL ≤ Λ ∧ LL / μ ≤ Λ := log_add_two_le_marginScale hL μ
  let : Nonempty (Fin L → Fin q) := config
  have hrG1 : 1 ≤ Module.finrank ℂ (G etaLD) :=
    Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  have hclog1 : 1 ≤ Nat.clog 2 L := by
    have : 0 < Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
    omega
  have hclogR : (1 : ℝ) ≤ (Nat.clog 2 L : ℝ) := by exact_mod_cast hclog1
  have hw : 0 < w := by dsimp only [w]; positivity
  have hclog4 : (Nat.clog 2 L : ℝ) + 1 ≤ 4 * LL := clog_add_one_le_four_log_add_two hL
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hlog_le : Real.log (L : ℝ) ≤ (Nat.clog 2 L : ℝ) + 1 := by
    linarith only [log_le_clog_cost hL]
  have hw_lo : μ / (12 * LL) ≤ w := by
    dsimp only [w]
    exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith only [hclog4])
  have hw_hi : w ≤ μ / (3 * Real.log (L : ℝ)) := by
    dsimp only [w]
    exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith only [hlog_le])
  set c₁ : ℝ := etaLD - 3 * w * (Nat.clog 2 L : ℝ)
  set c₀ : ℝ := etaLD - μ
  have h3w_eq : 3 * w * ((Nat.clog 2 L : ℝ) + 1) = μ := by
    dsimp only [w]; field_simp [show (Nat.clog 2 L : ℝ) + 1 ≠ 0 by linarith only [hclogR]]
  have hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD := by linarith only [h3w_eq, hw, hμLD]
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; linarith only [hμLD]
  have hc₁_sub_c₀ : c₁ - c₀ = 3 * w := by dsimp only [c₁, c₀]; linarith only [h3w_eq]
  have hc₀₁ : c₀ < c₁ := by linarith only [hc₁_sub_c₀, hw]
  have hc₁_lt : c₁ < etaLD := by dsimp only [c₁]; nlinarith only [hw, hclogR]
  have hsep : μ / (8 * LL) ≤ c₁ - c₀ := by
    rw [hc₁_sub_c₀, show 3 * w = μ / ((Nat.clog 2 L : ℝ) + 1) by
      dsimp only [w]
      field_simp [show (Nat.clog 2 L : ℝ) + 1 ≠ 0 by linarith only [hclogR]]]
    exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith only [hclog4])
  have htop : μ / 2 ≤ etaLD - c₁ := by
    have h1 : etaLD - c₁ = μ * (Nat.clog 2 L : ℝ) / ((Nat.clog 2 L : ℝ) + 1) := by
      dsimp only [c₁, w]
      field_simp [show (Nat.clog 2 L : ℝ) + 1 ≠ 0 by linarith only [hclogR]]
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hμ, hclogR]
  obtain ⟨hbeta0, hbeta1⟩ := inv_sq_bounds hL
  obtain ⟨_, hall⟩ := hspec K le_rfl etaLD hLD L q w hL hq hw hdepth Φ h0 h1 c₀ hc₀_nn
    hc₀₁ (1 / (L : ℝ) ^ 2) δ hbeta0 hbeta1 hδ hδ1
  obtain ⟨hBout_le, hCost_le⟩ := hcostBound L (Module.finrank ℂ (G etaLD)) μ w c₀ c₁ δ Λ hL hμ
    hμLD hΛ hΛμ hrG1 hrG hw hw_lo hw_hi hc₀_nn hc₀₁ hc₁_lt hsep htop hδ hδ1 hδ_hi
  let rG := Module.finrank ℂ (G etaLD)
  let D := softLDGenerateCount q w etaLD
  let Dref := rG ^ 2 * ⌊Real.exp (uniformLDBasisLogBound K L q rG etaLD (3 * w) (1 / 10000))⌋₊
  let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
  let s := Nat.ceil (4096 * (rG : ℝ) *
    (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
  let power := Nat.clog D s
  let delta' := ldOutputAccuracy c₀ (L : ℝ) δ
  let τ := ldAffineRefinementSteps L etaLD c₀ c₁ delta'
  have hQ0 : 0 ≤ Q := by
    have hΛ0 : 0 ≤ Λ := (zero_le_one.trans (one_le_log_add_two hL)).trans hΛ
    have := Real.log_nonneg (show (1 : ℝ) ≤ Λ + 2 by linarith only [hΛ0])
    positivity
  refine ⟨hBout_le.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hCC' hQ0)), ?_⟩
  have htot := htotal L rG power τ Bout w etaLD Λ xi hL hw hLD.le hrG1 hΛ hCost_le
  intro o ho
  obtain ⟨hBond, hCount, hCost, Good, hMeas, hCompl, hGood⟩ := hall o ho
  obtain ⟨hComplLt, _, hGoodGt, hRealGt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  refine ⟨hBond, hCount, fun U ↦ ?_, Good, hMeas, hComplLt, hGoodGt, hRealGt, hGood⟩
  exact ((Nat.cast_le (α := ℝ)).mpr (hCost U)).trans htot

/-- **Theorem 6.3 (`t:alg2`) for the algorithm `ldAlgorithm`, at the source's buffer.** As
`exists_ldAlgorithmProgram_success_quasipoly_cost`, with the buffer `w = μ / (3 log L)` of the
source, under `μ * (⌈log₂ L⌉ + 1) ≤ η_LD * log L`. The cutoff is
`x = η_LD - 3 w (⌈log₂ L⌉ + 1) ≤ η_LD - μ`: the program returns `dim G(x)` states, of energy at most
`E₀ + (η_LD - μ) + δ`.

ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, Theorem `t:aisgaplessefficient`, and Theorem 6.3
(`t:alg2`, lines 1869–1878). -/
theorem exists_ldAlgorithmProgram_source_buffer_success_quasipoly_cost
    (q p_r p_δ : ℕ) (etaLD C_r C_δ : ℝ)
    (hq : 2 ≤ q) (hLD : 0 < etaLD) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (μ : ℝ), 0 < μ →
        μ * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD * Real.log (L : ℝ) →
        ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
          (δ : ℝ), 0 < δ → δ < 1 →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
          hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
        let x := etaLD - 3 * (μ / (3 * Real.log (L : ℝ))) * ((Nat.clog 2 L : ℝ) + 1)
        ∀ r k : ℕ, Module.finrank ℂ (G etaLD) = r → Module.finrank ℂ (G x) = k →
        (r : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        let Λ := Real.log ((L : ℝ) + 2) * max 1 (1 / μ)
        let Q := Λ ^ 3 * (Real.log (Λ + 2)) ^ 5
        let w := μ / (3 * Real.log (L : ℝ))
        let Bout := ldAlgorithmOutputBond L q etaLD w x δ r
        let prog := ldAlgorithm hq etaLD w x δ r k Φ h0;
        (Bout : ℝ) ≤ Real.exp (C * Q) ∧
        ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
          (∀ U, ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, ((FreeM.cost o ALVVQuery.queryCost (prog U) : ℕ) : ℝ) ≤ Real.exp (C * Q)) ∧
          ∃ Good : Set (IntervalSamplingChoices L q),
            MeasurableSet Good ∧
            intervalSamplingMeasure L q Goodᶜ < ENNReal.ofReal (1 / (L : ℝ)) ∧
            1 - ENNReal.ofReal (1 / (L : ℝ)) < intervalSamplingMeasure L q Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ U ∈ Good,
              let ψ := FreeM.eval o (prog U)
              Orthonormal ℂ ψ ∧
              (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
              ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
                minEigenvalue hRaw + (etaLD - μ) + δ := by
  let K := ldAlgorithmConst
  obtain ⟨hK, hspec⟩ : 0 < K ∧ _ :=
    Classical.choose_spec exists_ldAlgorithmProgram_valid_oracle_spec
  obtain ⟨C, hC, hcostBound⟩ := ldAlgorithmCostBound_le_quasipoly (K' := K) (etaLD := etaLD)
    (C_r := C_r) (C_δ := C_δ) (q := q) (p_r := p_r) (p_δ := p_δ)
    hK hq hLD hCr hCδ
  obtain ⟨C', hCC', htotal⟩ := exists_total_cost_le_exp hq hC
  refine ⟨C', hC.trans_le hCC', ?_⟩
  rintro L hL μ hμ hbuf Φ h0 h1 δ hδ hδ1 config hRaw G x _ _ rfl rfl hrG hδ_hi Λ Q w Bout
    prog
  set LL := Real.log ((L : ℝ) + 2)
  obtain ⟨hΛ, hΛμ⟩ : LL ≤ Λ ∧ LL / μ ≤ Λ := log_add_two_le_marginScale hL μ
  let : Nonempty (Fin L → Fin q) := config
  have hrG1 : 1 ≤ Module.finrank ℂ (G etaLD) :=
    Submodule.one_le_finrank_iff.mpr (spectralSpanLE_ne_bot_nonneg hRaw hLD.le)
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hlogLL : Real.log (L : ℝ) ≤ LL :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by linarith)
  have hμLD : μ ≤ etaLD := by
    refine le_of_mul_le_mul_right (hbuf.trans (mul_le_mul_of_nonneg_left ?_ hLD.le))
      (by positivity : (0 : ℝ) < (Nat.clog 2 L : ℝ) + 1)
    linarith only [log_le_clog_cost hL]
  have hw : 0 < w := by dsimp only [w]; positivity
  have hw_lo : μ / (12 * LL) ≤ w := by
    dsimp only [w]
    exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith only [hlogL, hlogLL])
  have hdepth1 : 3 * w * ((Nat.clog 2 L : ℝ) + 1) ≤ etaLD := by
    rw [show 3 * w * ((Nat.clog 2 L : ℝ) + 1) =
        μ * ((Nat.clog 2 L : ℝ) + 1) / Real.log (L : ℝ) by dsimp only [w]; field_simp [hlogL.ne'],
      div_le_iff₀ hlogL]
    exact hbuf
  have hdepth : 3 * w * (Nat.clog 2 L : ℝ) ≤ etaLD := by linarith only [hdepth1, hw]
  set c₁ : ℝ := etaLD - 3 * w * (Nat.clog 2 L : ℝ)
  have hx_nn : 0 ≤ x := by dsimp only [x]; linarith only [hdepth1]
  have hx_sub : c₁ - x = 3 * w := by dsimp only [c₁, x, w]; ring
  have hx_lt : x < c₁ := by linarith only [hx_sub, hw]
  have hclog1 : 1 ≤ Nat.clog 2 L := by
    have : 0 < Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
    omega
  have hclogR : (1 : ℝ) ≤ (Nat.clog 2 L : ℝ) := by exact_mod_cast hclog1
  have hc₁_lt : c₁ < etaLD := by dsimp only [c₁]; nlinarith only [hw, hclogR]
  have hsep : μ / (8 * LL) ≤ c₁ - x := by
    rw [hx_sub, show 3 * w = μ / Real.log (L : ℝ) by dsimp only [w]; field_simp [hlogL.ne']]
    exact div_le_div_of_nonneg_left hμ.le hlogL (by linarith only [hlogL, hlogLL])
  have htop : μ / 2 ≤ etaLD - c₁ := by
    have h1 : etaLD - c₁ = μ * (Nat.clog 2 L : ℝ) / Real.log (L : ℝ) := by
      dsimp only [c₁, w]; field_simp [hlogL.ne']; ring
    rw [h1, div_le_div_iff₀ (by norm_num) hlogL]
    have hlog_clog := log_le_clog_cost hL
    nlinarith only [hμ, hlog_clog, hlogL]
  have hwin := shortened_window_le_source_window hL hμ.le etaLD (minEigenvalue hRaw) δ
  obtain ⟨hbeta0, hbeta1⟩ := inv_sq_bounds hL
  obtain ⟨_, hall⟩ := hspec K le_rfl etaLD hLD L q w hL hq hw hdepth Φ h0 h1 x hx_nn
    hx_lt (1 / (L : ℝ) ^ 2) δ hbeta0 hbeta1 hδ hδ1
  obtain ⟨hBout_le, hCost_le⟩ := hcostBound L (Module.finrank ℂ (G etaLD)) μ w x c₁ δ Λ hL hμ
    hμLD hΛ hΛμ hrG1 hrG hw hw_lo le_rfl hx_nn hx_lt hc₁_lt hsep htop hδ hδ1 hδ_hi
  let rG := Module.finrank ℂ (G etaLD)
  let D := softLDGenerateCount q w etaLD
  let Dref := rG ^ 2 * ⌊Real.exp (uniformLDBasisLogBound K L q rG etaLD (3 * w) (1 / 10000))⌋₊
  let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
  let s := Nat.ceil (4096 * (rG : ℝ) *
    (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
  let power := Nat.clog D s
  let delta' := ldOutputAccuracy x (L : ℝ) δ
  let τ := ldAffineRefinementSteps L etaLD x c₁ delta'
  have hQ0 : 0 ≤ Q := by
    have hΛ0 : 0 ≤ Λ := (zero_le_one.trans (one_le_log_add_two hL)).trans hΛ
    have := Real.log_nonneg (show (1 : ℝ) ≤ Λ + 2 by linarith only [hΛ0])
    positivity
  refine ⟨hBout_le.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hCC' hQ0)), ?_⟩
  have htot := htotal L rG power τ Bout w etaLD Λ xi hL hw hLD.le hrG1 hΛ hCost_le
  intro o ho
  obtain ⟨hBond, hCount, hCost, Good, hMeas, hCompl, hGood⟩ := hall o ho
  obtain ⟨hComplLt, _, hGoodGt, hRealGt⟩ :=
    one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (intervalSamplingMeasure L q) hL hMeas hCompl
  have hCostU := fun U ↦ ((Nat.cast_le (α := ℝ)).mpr (hCost U)).trans htot
  refine ⟨hBond, hCount, hCostU, Good, hMeas, hComplLt, hGoodGt, hRealGt, fun U hU ↦ ?_⟩
  obtain ⟨horth, hmps, henergy⟩ := hGood U hU
  refine ⟨horth, hmps, fun i ↦ ?_⟩
  refine le_trans (b := minEigenvalue hRaw + x + δ) (henergy i) ?_
  · have hxeq : minEigenvalue hRaw + x + δ =
        minEigenvalue hRaw + ((etaLD - 3 * w * (Nat.clog 2 L : ℝ)) - 3 * w) + δ := by
      dsimp only [x, w]; ring
    linarith only [hwin, hxeq]

end HeadlineTheorems

end TNLean.MPS.AreaLaw.ALVV
