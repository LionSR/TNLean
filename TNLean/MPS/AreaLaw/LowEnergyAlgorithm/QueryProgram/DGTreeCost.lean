/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeProgramSpec
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeCostBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability
import TNLean.Algebra.MinEigenvalueOrder

/-!
# Polynomial `n^{Õ(γ⁻²)}` query-complexity and accuracy theorem for `dgAlgorithmProgram`

This module combines the valid-oracle specification `DGTreeProgramSpec` with the polynomial
declared-cost envelope `DGTreeCostBounds` to establish the headline ALVV Theorem 6.1 (`t:alg1`)
statements for gapped degenerate ground spaces in the CSLib `FreeM` query-program framework:

- `dgAlgorithm_beta_bounds`: verifies the failure-budget bounds of `β = 1 / L ^ (m + 1)`
  (`0 < β < 1` and `log(1 / β) ≤ 2 m L`) for every chain length `L ≥ 2`.
- `dgAlgorithm`: the algorithm with all its parameters fixed, as explicit functions of its inputs.
- `exists_dgAlgorithmProgram_success_poly_cost`: for every valid oracle, `dgAlgorithm` makes only
  bond-bounded queries, has polynomial declared cost, and with probability greater than
  `1 - 1 / L ^ m` returns orthonormal states that span a space `δ / 2`-close to the ground space.

**Scope restriction (cost model):** bounds are on the declared oracle cost
`FreeM.cost o ALVVQuery.queryCost` in exact arithmetic rather than bit-level running time; see
`docs/paper-gaps/alvv16_cost_model.tex`.

**Local fix (iterated factor-`D` macro-round tree):** uses `R = c + 1` sequential `power = 1`
sample-improve-trim macro-rounds per internal merge node instead of sample-once interleaved
trimming, avoiding the fourth-order soft-truncation obstruction at ALVV lines 1801–1805 while
preserving the `n^{Õ(γ⁻²)}` scaling; see `docs/paper-gaps/alvv16_approximation_parameters.tex`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

@[expose] public section

open Cslib Matrix
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section NamedAlgorithm

variable {L q : ℕ}

/-- The universal constant `K` in the reference bond dimensions of the degenerate-ground-space
algorithm. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`). -/
noncomputable def dgAlgorithmConst : ℝ :=
  Classical.choose exists_dgAlgorithmProgram_valid_oracle_spec

/-- The number `s` of vectors sampled at a merge for a ground space of dimension at most `r`, at
failure probability `1 / L ^ (m + 1)` per merge. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1
(`t:alg1`). -/
noncomputable def dgAlgorithmSampleSize (L q : ℕ) (γ : ℝ) (m r : ℕ) : ℕ :=
  let w := min (1 : ℝ) (γ / 4)
  let D := softLDGenerateCount q w (3 * w)
  let beta' := (1 / (L : ℝ) ^ (m + 1)) / ((m * (L + r + 10) : ℕ) : ℝ)
  Nat.ceil (4096 * (r : ℝ) *
    (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))

/-- The number of rounds of sampling, improvement and trimming at a merge. Supporting ALVV,
arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`). -/
noncomputable def dgAlgorithmRounds (L q : ℕ) (γ : ℝ) (m r : ℕ) : ℕ :=
  let w := min (1 : ℝ) (γ / 4)
  Nat.clog (softLDGenerateCount q w (3 * w)) (dgAlgorithmSampleSize L q γ m r) + 1

/-- The bond dimension of the output states. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1
(`t:alg1`). -/
noncomputable def dgAlgorithmOutputBond (L q : ℕ) (γ δ : ℝ) (m r : ℕ) : ℕ :=
  let w := min (1 : ℝ) (γ / 4)
  dgAffineRefinementOutputBond dgAlgorithmConst L q
    (softLDGenerateCount q w (3 * w) * dgAlgorithmSampleSize L q γ m r) r γ δ

/-- **The low-energy algorithm for a gapped degenerate ground space**, with all its parameters
fixed. The inputs are the interaction `Φ`, the gap `γ`, the accuracy `δ`, an upper bound `r` of the
dimension of the ground space, the number `k` of states to return and the random choices `U`. The
number `k` enters only in the last extraction; all other parameters are explicit functions of
`q, γ, L, r, δ`, and `Φ` enters only through the queries. ALVV, arXiv:1602.08828v2, Figure
`fig:algo1` (lines 1620–1645, returning the `k` smallest eigenvectors) and Theorem 6.1 (`t:alg1`);
that the gap is given is the footnote at line 1618. -/
noncomputable def dgAlgorithm (hq : 2 ≤ q) (γ δ : ℝ) (m r k : ℕ) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i)
    (U : MultiRoundIntervalSamplingChoices L q (dgAlgorithmRounds L q γ m r)) :
    ALVVProgram L q (Fin k → EuclideanSpace ℂ (Fin L → Fin q)) :=
  let w := min (1 : ℝ) (γ / 4)
  let D := softLDGenerateCount q w (3 * w)
  let s := dgAlgorithmSampleSize L q γ m r
  let Dref := dgReferenceBond dgAlgorithmConst L q r γ (1 / 10000)
  dgAlgorithmProgram hq Φ h0 w (3 * w) 1 le_rfl D (softLDGenerateMPOBond L q w (3 * w))
    (Nat.clog D s) s (1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)))
    (affineFilterScale L γ)
    (ldAffineRefinementSteps L γ 0 (γ / 2) (dgStep3TargetCloseness δ γ L))
    (dgAlgorithmOutputBond L q γ δ m r) k
    (dgAffineRefinementTrimRadius dgAlgorithmConst L q r γ δ) U

end NamedAlgorithm

section HeadlineDGTheorems

/-- Verifies the failure-budget inequalities of `β = 1 / L ^ (m + 1)` (`0 < β < 1` and
`log(1 / β) ≤ 2 m L`) for every chain length `L ≥ 2` and every `m ≥ 1`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`. -/
theorem dgAlgorithm_beta_bounds {L m : ℕ} (hL : 2 ≤ L) (hm : 1 ≤ m) :
    0 < 1 / (L : ℝ) ^ (m + 1) ∧ 1 / (L : ℝ) ^ (m + 1) < 1 ∧
      Real.log (1 / (1 / (L : ℝ) ^ (m + 1))) ≤ 2 * ((m : ℝ) * L) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (one_lt_pow₀ hL1 (by omega)), ?_⟩
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (show m + 1 ≤ 2 * m by omega)
  rw [one_div_one_div, Real.log_pow, ← mul_assoc]
  exact mul_le_mul hm' (Real.log_le_self (Nat.cast_nonneg L)) (Real.log_nonneg hL1.le)
    (by positivity)

/-- **Theorem 6.1 (`t:alg1`) for the algorithm `dgAlgorithm`.** At fixed `q ≥ 2`, spectral gap
`γ > 0`, exponent `m ≥ 1` of the failure probability, upper bound `r ≤ C_r (L + 1)^{p_r}` of the
ground-space dimension `k`, and accuracy `1 / δ ≤ C_δ (L + 1)^{p_δ}`, there are one
polynomial degree `P_cost ≤ 7 × 10²⁹ * ((1 + 4 / γ)² * log q * S⁴ + p_r + p_δ + 1)` and
constants `C_out, C_cost > 0`, independent of `(L, Φ, δ, o)`, such that for every `L ≥ 2` and
**every valid oracle `o`** the program `dgAlgorithm hq γ δ m r k Φ h0 U`
- uses at most `m (L + r + 10)` rounds of random choices at a merge;
- makes only bond-bounded queries, for every `U`;
- has declared query cost `countQueries ≤ cost ≤ C_cost * (L + 2)^{P_cost}`, for every `U`; and
- on a Borel event of probability strictly greater than `1 - 1 / L ^ m` returns `k` orthonormal
  open-MPS Ritz vectors of bond at most
  `dgAlgorithmOutputBond L q γ δ m r ≤ C_out * (L + 2)^{6 p_r + 2 p_δ + 12}`, mutually
  `δ / 2`-close to `G`, with energy at most `E₀ + δ`.

The theorem of the source is the case `m = 1`; its footnote improves the probability to
`1 - 1 / poly(n)` by a constant factor in the number of samples, and the bound of the degree
`P_cost` does not depend on `m`.

The statement names the program: a program chosen after the interaction could return the answer
without any query, so that a bound on its cost would say nothing.

The type ascription in the closeness radius `δ / (2 : ℝ)` keeps the statement free of an instance
term abstracted over the local `let`s, whose type checking at default transparency compares two
Hermitian certificates of the Hamiltonian and exhausts the heartbeat budget.

ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
theorem exists_dgAlgorithmProgram_success_poly_cost
    (q p_r p_δ m : ℕ) (γ C_r C_δ : ℝ)
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    let w := min (1 : ℝ) (γ / 4)
    let S := fourthOrderLogScale q w (3 * w)
    ∃ (P_cost : ℕ) (C_out C_cost : ℝ),
      0 < C_out ∧ 0 < C_cost ∧
      (P_cost : ℝ) ≤
        (7e29 : ℝ) * ((1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 + (p_r : ℝ) + (p_δ : ℝ) + 1) ∧
      ∀ (L : ℕ) (_ : 2 ≤ L)
        (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (δ : ℝ), 0 < δ →
        let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        let hRaw : Φ.hamiltonian.IsHermitian :=
          (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
        let G := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw)
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = minEigenvalue hRaw ∨ minEigenvalue hRaw + γ ≤ z) →
        ∀ r k : ℕ, Module.finrank ℂ G ≤ r → Module.finrank ℂ G = k →
        (r : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        let R := dgAlgorithmRounds L q γ m r
        let Bout := dgAlgorithmOutputBond L q γ δ m r
        let prog := dgAlgorithm hq γ δ m r k Φ h0;
        R ≤ m * (L + r + 10) ∧ (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) ∧
        ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
          (∀ U, ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ U, FreeM.countQueries o (prog U) ≤ FreeM.cost o ALVVQuery.queryCost (prog U)) ∧
          (∀ U, ((FreeM.cost o ALVVQuery.queryCost (prog U) : ℕ) : ℝ) ≤
            C_cost * ((L : ℝ) + 2) ^ P_cost) ∧
          ∃ Good : Set (MultiRoundIntervalSamplingChoices L q R),
            MeasurableSet Good ∧
            multiRoundIntervalSamplingMeasure L q R Goodᶜ < ENNReal.ofReal (1 / (L : ℝ) ^ m) ∧
            1 - ENNReal.ofReal (1 / (L : ℝ) ^ m) < multiRoundIntervalSamplingMeasure L q R Good ∧
            1 - 1 / (L : ℝ) ^ m < (multiRoundIntervalSamplingMeasure L q R).real Good ∧
            ∀ U ∈ Good,
              let ψ := FreeM.eval o (prog U)
              Orthonormal ℂ ψ ∧
              (∀ i, IsOpenMPS L q Bout (fun z ↦ ψ i z)) ∧
              Submodule.IsCloseTo (δ / (2 : ℝ)) G (Submodule.span ℂ (Set.range ψ)) ∧
              Submodule.IsCloseTo (δ / (2 : ℝ)) (Submodule.span ℂ (Set.range ψ)) G ∧
              ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin Φ.hamiltonian (ψ i))).re ≤
                minEigenvalue hRaw + δ := by
  intro w S
  let K := dgAlgorithmConst
  obtain ⟨hK, hspec⟩ : 0 < K ∧ _ :=
    Classical.choose_spec exists_dgAlgorithmProgram_valid_oracle_spec
  obtain ⟨hPcost_le, C_out, C_cost, hCout, hCcost, hcostBound⟩ :=
    dgAlgorithmCostBound_le_poly (K' := K) (γ := γ) (C_r := C_r) (C_δ := C_δ)
      (q := q) (p_r := p_r) (p_δ := p_δ) hK hq hm hγ hCr hCδ
  let ell := softLDTreeEll q w (3 * w)
  let P_B := Nat.ceil (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
  let P_cost := 3 * P_B + 40 * p_r + 6 * p_δ + 46
  refine ⟨P_cost, C_out, C_cost, hCout, hCcost, hPcost_le, ?_⟩
  rintro L hL Φ h0 h1 δ hδ config hRaw G hgap r _ hGr rfl hrG hδ_hi R Bout prog
  let : Nonempty (Fin L → Fin q) := config
  have hrG1 : 1 ≤ r := (Submodule.one_le_finrank_iff.mpr (by
    simpa only [G, add_zero] using hRaw.spectralSpanLE_minEigenvalue_add_ne_bot le_rfl)).trans hGr
  obtain ⟨hbeta0, hbeta1, hlogb⟩ := dgAlgorithm_beta_bounds hL hm
  have hM : r + 10 ≤ m * (L + r + 10) := (by omega : r + 10 ≤ L + r + 10).trans
    (Nat.le_mul_of_pos_left _ hm)
  replace hlogb : Real.log (1 / (1 / (L : ℝ) ^ (m + 1))) ≤ 2 * ((m * (L + r + 10) : ℕ) : ℝ) :=
    hlogb.trans (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left m (by omega)))
  obtain ⟨⟨_, _, _, _, _, hR, _⟩, hall⟩ := hspec K le_rfl L q hL hq Φ h0 h1 γ hγ hgap
    (1 / (L : ℝ) ^ (m + 1)) δ _ hbeta0 hbeta1 hlogb hδ r _ hGr hM rfl
  obtain ⟨hBout_le, hCost_le⟩ := hcostBound L r δ hL hrG1 hrG hδ hδ_hi
  refine ⟨hR, hBout_le, ?_⟩
  intro o ho
  obtain ⟨hBond, hCount, hCost, Good, hMeas, hCompl, hGood⟩ := hall o ho
  obtain ⟨hComplLt, _, hGoodGt, hRealGt⟩ :=
    one_sub_inv_pow_lt_probMeasure_of_compl_le _ hL m hMeas hCompl
  refine ⟨hBond, hCount, fun U ↦ ?_, Good, hMeas, hComplLt, hGoodGt, hRealGt, hGood⟩
  exact ((Nat.cast_le (α := ℝ)).mpr (hCost U)).trans hCost_le

end HeadlineDGTheorems

end TNLean.MPS.AreaLaw.ALVV
