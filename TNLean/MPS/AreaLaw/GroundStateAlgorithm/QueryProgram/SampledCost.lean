/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.Cost
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.SampledProgram
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.SampledCutDecomposition
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# The polynomial cost of the sampled ground-state program

On good words the sampled program costs at most its budget under every valid oracle: the nets of a
valid oracle have the standard point bound, its sampled factors number at most `ℓ D`, and its sweep
families have the cardinality budget of the sampled sweep. Combined with correctness on good words,
one event of probability at least `1 - 1/(2 n²)` carries both the accuracy of the output and the
polynomial cost of the run, uniform over ground energies with `ε₀ / Δ ≤ B`. This is Theorem 1 of
Landau, Vazirani and Vidick in the form "with probability at least `1 - 1/(2n²)` the algorithm
outputs a good approximation in polynomial time", for every solver of the convex programs, in the
cost model of the query type (`docs/paper-gaps/lvv13_cost_model.tex`) and the documented scope of
the ground-energy ratio (`docs/paper-gaps/lvv13_runtime_ground_energy.tex`).

**Scope restriction (constant-cut bond):** the step budget `stepCostBound` uses the
library bound `constantCutBond q 1 1 Δ c` in place of the quantitative AKLV bond, and the
corrected net exponent `2 (q D')²`; see `docs/paper-gaps/lvv13_constant_bond.tex`.

**Local fix (trimming radius):** the bond-trimming budget uses the corrected quadratic
radius recorded at <https://sirui-lu.com/QICLean/paper-gaps/lvv13_trimming_radius.pdf>.

**Scope restriction (cost model):** the bounds are on the declared oracle cost
`FreeM.cost o queryCost`, not on a proved running time of an implementation: each query is
charged a declared polynomial cost in the dimensions of its arguments, arithmetic is exact, and
nothing is proved about how a query is answered; see `docs/paper-gaps/lvv13_cost_model.tex`.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, lines 213--219 and 652--678.
-/

@[expose] public section

open ManyBody (ChainSupport interval)

open Matrix Cslib MeasureTheory

open ManyBody (IsGapped groundSpace)
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ} {o : {ι : Type} → LinearAlgebraQuery q ι → ι}

open LinearAlgebraQuery

/-- The size budget of the sampled sweep at every positive cut. -/
noncomputable def sampledSizeBudget (q : ℕ) (Δ : ℝ) (L ℓ D : ℕ) : ℕ :=
  ℓ * D * (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)

/-- On good words, the sampled sweep under a valid oracle up to cut `i ≤ L` costs at most
`i` steps at the size budget. -/
theorem cost_sampledSweepProgram_le_of_valid (hv : IsValidOracle o) (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b : ℕ) (i : ℕ) (hi : i ≤ L) :
    FreeM.cost o queryCost (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ)) i) ≤
      i * stepCostBound q Δ L ℓ (q ^ (2 * κ)) b
        (max 1 (sampledSizeBudget q Δ L ℓ (q ^ (2 * κ)))) := by
  induction i with
  | zero => simp [sampledSweepProgram]
  | succ i ih =>
    have hi' : i + 1 ≤ L := hi
    simp only [sampledSweepProgram, hi', ↓reduceDIte, FreeM.cost_bind]
    have hF := (hv.sampledFactors L (i + 1) Φ E₀ ℓ m (q ^ (2 * κ)) (I ⟨i, by omega⟩)
      fun t k ↦ operatorSchmidtRank_cutOperator_bondComplementWord_le_all (by omega) Φ _
        ((hgood ⟨i, by omega⟩).2 t) k).2.1
    have hstep := cost_stepProgram_le_of_valid hv hL hq Φ hΔ (b := b) _
      (queryCost_sampledFactors ..).le hF hi'
      (FreeM.eval o (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ)) i))
    have hcard : (FreeM.eval o (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ)) i)).card ≤
        max 1 (sampledSizeBudget q Δ L ℓ (q ^ (2 * κ))) := by
      refine (sampledSweepProgram_spec_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I
        hm hgood b i (by omega)).1.trans ?_
      unfold sampledSizeBudget
      split_ifs <;> simp
    rw [Nat.succ_mul i]
    exact Nat.add_le_add (ih (by omega))
      (hstep.trans (stepCostBound_mono q Δ L le_rfl le_rfl le_rfl hcard))

/-- **The cost budget of the sampled ground-state program.** -/
noncomputable def sampledGroundStateCostBound (q : ℕ) (Δ : ℝ) (L ℓ D b : ℕ) : ℕ :=
  L * stepCostBound q Δ L ℓ D b (max 1 (sampledSizeBudget q Δ L ℓ D)) +
    energyMinimizerCost L q b (max 1 (sampledSizeBudget q Δ L ℓ D))

theorem sampledGroundStateCostBound_mono (q : ℕ) (Δ : ℝ) (L : ℕ) {ℓ ℓ' D D' b b' : ℕ}
    (hℓ : ℓ ≤ ℓ') (hD : D ≤ D') (hb : b ≤ b') :
    sampledGroundStateCostBound q Δ L ℓ D b ≤ sampledGroundStateCostBound q Δ L ℓ' D' b' := by
  have hsize : sampledSizeBudget q Δ L ℓ D ≤ sampledSizeBudget q Δ L ℓ' D' :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hℓ hD)
  have hmax : max 1 (sampledSizeBudget q Δ L ℓ D) ≤ max 1 (sampledSizeBudget q Δ L ℓ' D') :=
    max_le_max le_rfl hsize
  unfold sampledGroundStateCostBound
  exact Nat.add_le_add (Nat.mul_le_mul_left L (stepCostBound_mono q Δ L hℓ hD hb hmax))
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
      (Nat.pow_le_pow_left hmax 3)) 1)

/-- On good words, the sampled ground-state program under a valid oracle costs at most its
budget. -/
theorem cost_sampledGroundStateProgram_le_of_valid (hv : IsValidOracle o) (hL : 0 < L)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b : ℕ) :
    FreeM.cost o queryCost (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ))) ≤
      sampledGroundStateCostBound q Δ L ℓ (q ^ (2 * κ)) b := by
  classical
  simp only [sampledGroundStateProgram, FreeM.cost_bind, FreeM.cost_lift,
    queryCost_energyMinimizer, sampledGroundStateCostBound]
  have hsweep := cost_sampledSweepProgram_le_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1
    hδc I hm hgood b L le_rfl
  have hcard : ((FreeM.eval o (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ)) L)).image
      fun w ↦ (fullLeftEquiv L q).symm w).card ≤
      max 1 (sampledSizeBudget q Δ L ℓ (q ^ (2 * κ))) := by
    refine Finset.card_image_le.trans ?_
    refine (sampledSweepProgram_spec_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I hm
      hgood b L le_rfl).1.trans ?_
    simp only [show L ≠ 0 by omega, ↓reduceIte]
    exact le_max_of_le_right le_rfl
  exact Nat.add_le_add hsweep (energyMinimizerCost_mono le_rfl q b hcard)

/-- The budget is polynomial in the chain length when `ℓ`, `D` and `b` are replaced by
polynomials. -/
theorem isNatPolynomialBounded_sampledGroundStateCostBound (q : ℕ) (Δ : ℝ) (C₁ p₁ C₂ p₂ : ℕ) :
    IsNatPolynomialBounded fun L ↦
      sampledGroundStateCostBound q Δ L (C₁ * L ^ p₁) (C₁ * L ^ p₁) (C₂ * L ^ p₂) := by
  have hℓ : ∀ C p : ℕ, IsNatPolynomialBounded fun L ↦ C * L ^ p := fun C p ↦
    ⟨C, p, fun L _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) _)⟩
  have hF := (hℓ C₁ p₁).mul (hℓ C₁ p₁)
  have hs : IsNatPolynomialBounded fun L ↦
      max 1 (sampledSizeBudget q Δ L (C₁ * L ^ p₁) (C₁ * L ^ p₁)) :=
    (hF.mul (hℓ _ _)).max_one
  exact (IsNatPolynomialBounded.id.mul (isNatPolynomialBounded_stepCostBound q Δ hF (hℓ _ _)
    (hℓ _ _) hs)).add (isNatPolynomialBounded_energyMinimizerCost q (hℓ _ _) hs)

/-- **The sampled program has polynomial cost on good words under every valid oracle** (Theorem 1
on the sampled route, the running-time part, in the cost model of the query type and the
documented scope of the ground-energy ratio). With the bond budget `C L^p` and the rank budget of
the words declared, there are `P ≥ 1` and `d` such that on every good family of words the program
costs at most `P (L + 1)^d` and issues at most that many queries. LVV13, `algo53.tex`, lines
213--219 and 657. -/
theorem exists_sampledGroundStateProgram_cost_polynomial_of_valid (hq : 2 ≤ q) {Δ B η : ℝ}
    (hΔ : 0 < Δ) (hη : 0 < η) (C p : ℕ) :
    ∃ P d : ℕ, 1 ≤ P ∧ ∀ (L : ℕ) [NeZero L]
      (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ : ℝ)
      (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      ∀ o : {ι : Type} → LinearAlgebraQuery q ι → ι, IsValidOracle o →
      let δ := sampledPrecisionConstant Δ η / L
      ∀ I : Fin L → Fin (sampledWordCount q L E₀ Δ δ) → Fin (sampledPower L E₀ Δ δ) → Fin L,
        (∀ i, GoodWords Φ E₀ (sampledPower L E₀ Δ δ) (δ / 8) (sampledLetterBound q L E₀ Δ δ)
          (I i)) →
        let program := sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I (C * L ^ p)
          (sampledRankBound q L E₀ Δ δ)
        FreeM.countQueries o program ≤ FreeM.cost o queryCost program ∧
          FreeM.cost o queryCost program ≤ P * (L + 1) ^ d := by
  obtain ⟨C₁, p₁, -, hbud⟩ := exists_sampled_budgets_polynomial (B := B) hq hΔ hη
  obtain ⟨P, d, hP, hpoly⟩ :=
    (isNatPolynomialBounded_sampledGroundStateCostBound q Δ C₁ p₁ C p).exists_one_le
  refine ⟨P, d, hP, ?_⟩
  intro L _ Φ h0 h1 E₀ Γ hΩ hgap hspan hEB o hv δ I hgood program
  refine ⟨countQueries_le_cost o queryCost one_le_queryCost _, ?_⟩
  have hL : 1 ≤ L := Nat.pos_of_neZero L
  obtain ⟨hE₀, hE₀L⟩ := groundEnergy_nonneg_and_le Φ h0 h1 hΩ hspan
  obtain ⟨hℓD, hD⟩ := hbud L E₀ hL hE₀ hE₀L hEB
  obtain ⟨hδ0, hδ1, hδc, -⟩ := sampledPrecision_spec hΔ hη hL
  have hℓ : sampledWordCount q L E₀ Δ δ ≤ C₁ * L ^ p₁ :=
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))).trans hℓD
  exact (cost_sampledGroundStateProgram_le_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc
    I (Nat.le_ceil _) hgood (C * L ^ p)).trans
      ((sampledGroundStateCostBound_mono q Δ L hℓ hD le_rfl).trans (hpoly L hL))

/-- **Theorem 1 on the sampled route under every valid oracle, with one event for accuracy
and running time.** Fix `q ≥ 2`, `Δ > 0`, a bound `B` on the ratio of ground energy to gap,
and an accuracy `η > 0`. There are `C, P ≥ 1` and `p, d`, chosen before the chain, such that
for every chain of `L ≥ 1` sites with a ground pair `(E₀, Γ)` of gap `Δ` and `E₀ / Δ ≤ B`, and
every valid oracle, with probability at least `1 - 1/(2 L²)` over the sampled words the
sampled ground-state program, with the bond budget `C L^p` and the rank budget of the words
declared, outputs a unit open-boundary matrix product state of bond dimension at most
`C L^p` with overlap at least `1 - η` with `Γ`, and its declared cost is at most
`P (L + 1)^d`. LVV13, `algo53.tex`, lines 213--219 and 657, in the cost model of the query
type and the documented scope of the ground-energy ratio. -/
theorem exists_sampledGroundStateProgram_success_cost_polynomial_of_valid (hq : 2 ≤ q)
    {Δ B η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p P d : ℕ, 1 ≤ C ∧ 1 ≤ P ∧ ∀ (L : ℕ) [NeZero L]
      (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ : ℝ)
      (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      ∀ o : {ι : Type} → LinearAlgebraQuery q ι → ι, IsValidOracle o →
      let δ := sampledPrecisionConstant Δ η / L
      1 - 1 / (2 * (L : ℝ) ^ 2) ≤
        (stepWordsMeasure L (sampledWordCount q L E₀ Δ δ) (sampledPower L E₀ Δ δ)).real
          {I | let ψ := FreeM.eval o
                (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I (C * L ^ p)
                  (sampledRankBound q L E₀ Δ δ))
            ‖ψ‖ = 1 ∧ 1 - η ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧ IsOpenMPS L q (C * L ^ p) (fun x ↦ ψ x) ∧
              FreeM.cost o queryCost
                  (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I (C * L ^ p)
                    (sampledRankBound q L E₀ Δ δ)) ≤ P * (L + 1) ^ d} := by
  obtain ⟨C, p, hC, hbond⟩ := exists_sampledBond_polynomial (B := B) hq hΔ hη
  obtain ⟨P, d, hP, hcost⟩ :=
    exists_sampledGroundStateProgram_cost_polynomial_of_valid (B := B) hq hΔ hη C p
  refine ⟨C, p, P, d, hC, hP, ?_⟩
  intro L _ Φ h0 h1 E₀ Γ hΩ hgap hspan hEB o hv δ
  have hL : 1 ≤ L := Nat.pos_of_neZero L
  obtain ⟨hE₀, hE₀L⟩ := groundEnergy_nonneg_and_le Φ h0 h1 hΩ hspan
  obtain ⟨hδ0, hδ1, hδc, hover⟩ := sampledPrecision_spec hΔ hη hL
  refine (measureReal_forall_goodWords_ge Φ h0 h1 hΩ hgap hspan hΔ hδ0).trans (measureReal_mono ?_)
  intro I hI
  obtain ⟨hψ1, hψover, hψmps⟩ := sampledGroundStateProgram_spec_of_valid hv
    (Nat.pos_of_neZero L) hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I (Nat.le_ceil _) hI
    (C * L ^ p)
  exact ⟨hψ1, le_trans (by linarith) hψover, hψmps.mono (hbond L E₀ hL hE₀ hE₀L hEB),
    (hcost L Φ h0 h1 E₀ Γ hΩ hgap hspan hEB o hv I hI).2⟩

end TNLean.MPS.AreaLaw
