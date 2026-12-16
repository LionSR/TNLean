/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.Cost
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.ValidOracleSampled
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The polynomial cost of the sampled ground-state program

On good words the sampled program costs at most its budget under every valid oracle (in
particular, the honest oracle): the nets of a valid oracle have the standard point bound, its
sampled factors number at most `ℓ D`, and its sweep families have the cardinality budget of the
sampled sweep. Combined with correctness on good words, one event of probability at least
`1 - 1/(2 n²)` carries both the accuracy of the output and the polynomial cost of the run, uniform
over ground energies with `ε₀ / Δ ≤ B`. This is Theorem 1 of Landau, Vazirani and Vidick in the
form "with probability at least `1 - 1/(2n²)` the algorithm outputs a good approximation in
polynomial time", for every solver of the convex programs, in the cost model of the query type
(`docs/paper-gaps/lvv13_cost_model.tex`) and the documented scope of the ground-energy ratio
(`docs/paper-gaps/lvv13_runtime_ground_energy.tex`).

**Scope restriction (constant-cut bond):** the step budget `sampledStepCostBound` uses the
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

open ManyBody (ChainSupport interval)

open Matrix Cslib MeasureTheory

open ManyBody (IsGapped groundSpace)
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ} {o : {ι : Type} → LinearAlgebraQuery q ι → ι}

open LinearAlgebraQuery

/-- **The cost budget of one sampled step** on a family of at most `s` members, with `ℓ`
words, rank budget `D`, incoming bond budget `b`, and span bond budget `q s max(1, b)` for
bond trimming after size trimming. -/
noncomputable def sampledStepCostBound (q : ℕ) (Δ : ℝ) (L ℓ D b s : ℕ) : ℕ :=
  let c : ℝ := (Δ / 169) ^ 2
  let D' := constantCutBond q 1 1 Δ c
  let K := (2 * ⌈((q * D' : ℕ) : ℝ) ^ 2 / (c / (2 * L))⌉₊ + 1) ^ (2 * (q * D') ^ 2)
  let m := bondTrimmingRadius L (lvvReferenceBond q Δ L)
  let size := lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ
  s * (q * extensionCost q b) +
    ((D' + 1) * (netCost q D' (c / (2 * L)) + K * (2 * convexProgramCost L q b (q * s) D')) +
    (size * schmidtTrimCost L q (q * s * max 1 b) + (filterFactorsCost L q ℓ D +
    ℓ * D * (size * applyFactorCost L q D (max 1 m)))))

theorem sampledStepCostBound_mono (q : ℕ) (Δ : ℝ) (L : ℕ) {ℓ ℓ' D D' b b' s s' : ℕ}
    (hℓ : ℓ ≤ ℓ') (hD : D ≤ D') (hb : b ≤ b') (hs : s ≤ s') :
    sampledStepCostBound q Δ L ℓ D b s ≤ sampledStepCostBound q Δ L ℓ' D' b' s' := by
  have hb1 : max 1 b ≤ max 1 b' := max_le_max le_rfl hb
  simp only [sampledStepCostBound, extensionCost, convexProgramCost, schmidtTrimCost,
    filterFactorsCost, applyFactorCost]
  gcongr

private theorem cost_sampledSweepStepProgram_le_of_valid_card (hv : IsValidOracle o) (hL : 0 < L)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {ℓ m : ℕ} (I : Fin ℓ → Fin m → Fin L) (b D : ℕ) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i))
    (hF : (o (LinearAlgebraQuery.sampledFactors L (i + 1) Φ E₀ ℓ m D I)).card ≤ ℓ * D) :
    FreeM.cost o queryCost (sampledSweepStepProgram hq Φ E₀ Δ I b D hi S) ≤
      sampledStepCostBound q Δ L ℓ D b S.card := by
  classical
  let : NeZero q := ⟨by omega⟩
  simp only [sampledSweepStepProgram, FreeM.cost_bind, FreeM.eval_lift,
    eval_extensionProgram_of_valid hv, eval_sizeTrimmingProgram_of_valid hv,
    eval_bondTrimmingProgram_of_valid hv, FreeM.cost_lift, queryCost_sampledFactors,
    sampledStepCostBound]
  set chain := ManyBody.BondInteraction.toChainInteraction Φ with hchain
  set m' := bondTrimmingRadius L (lvvReferenceBond q Δ L) with hm'
  set c : ℝ := (Δ / 169) ^ 2 with hc
  set D' := constantCutBond q 1 1 Δ c with hD'
  set S₁ := AreaLaw.extend (i + 1) S with hS₁
  set S₂ := chain.sizeTrimmingSelectionWith hq Δ S₁
    (oracleNets o L (i + 1) ((Δ / 169) ^ 2 / (2 * L)))
    (oracleSolver o L (i + 1) b S₁ (leftCutOperator (i + 1) (chain.partialHamiltonian
        (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 (i + 1))))
      ((Δ / 169) ^ 2 / (2 * L))) with hS₂
  set S₃ := bondTrimSet hi m' S₂ with hS₃
  set F := o (LinearAlgebraQuery.sampledFactors L (i + 1) Φ E₀ ℓ m D I) with hF'
  set size := lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ with hsize
  have hcard₁ : S₁.card ≤ q * S.card := card_extend_le (i + 1) S
  have hcard₂ : S₂.card ≤ size :=
    chain.card_sizeTrimmingSelectionWith_le_polynomial hL hq hΔ S₁ _
      (card_oracleNets_le hv hL hq hΔ)
  have hcard₃ : S₃.card ≤ S₂.card := card_bondTrimSet_le hi m' S₂
  have h₁ := cost_extensionProgram_le_of_valid (o := o) L (i + 1) b S
  have h₂ := cost_sizeTrimmingProgram_le_of_valid hv L (i + 1) b chain hL hq hΔ S₁
  have h₃ := cost_bondTrimmingProgram_le_of_valid (o := o) L (i + 1) hi (S₁.card * max 1 b) m' S₂
  have h₅ := cost_errorReductionProgram_le_of_valid (o := o) L (i + 1) D (max 1 m') F S₃
  dsimp only at h₂
  have h₂' := h₂.trans (Nat.mul_le_mul_left (D' + 1) (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left 2 (convexProgramCost_mono L q b hcard₁ le_rfl))) _))
  have h₃' := h₃.trans (Nat.mul_le_mul hcard₂
    (schmidtTrimCost_mono L q (Nat.mul_le_mul_right (max 1 b) hcard₁)))
  have h₅' := h₅.trans (Nat.mul_le_mul hF (Nat.mul_le_mul_right _ (hcard₃.trans hcard₂)))
  exact Nat.add_le_add h₁ (Nat.add_le_add h₂' (Nat.add_le_add h₃' (Nat.add_le_add le_rfl h₅')))

/-- One sampled step under a valid oracle costs at most the budget at the cardinality of
the input, when every word has rank at most `D` at every cut. -/
theorem cost_sampledSweepStepProgram_le_of_valid (hv : IsValidOracle o) (hL : 0 < L)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {ℓ m : ℕ} (I : Fin ℓ → Fin m → Fin L) (b D : ℕ) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i))
    (hrank : ∀ t k, operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
      (interval L 0 k) (bondComplementWord Φ (I t))) ≤ D) :
    FreeM.cost o queryCost (sampledSweepStepProgram hq Φ E₀ Δ I b D hi S) ≤
      sampledStepCostBound q Δ L ℓ D b S.card :=
  cost_sampledSweepStepProgram_le_of_valid_card hv hL hq Φ E₀ hΔ I b D hi S
    (hv.sampledFactors L (i + 1) Φ E₀ ℓ m D I hrank).2.1

/-- One sampled step costs at most the budget at the cardinality of the input, when the
sampled factors number at most `ℓ D`. -/
theorem cost_sampledSweepStepProgram_le (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {ℓ m : ℕ} (I : Fin ℓ → Fin m → Fin L) (b D : ℕ) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i)) (hF : (sampledFactors Φ E₀ I (i + 1)).card ≤ ℓ * D) :
    FreeM.cost honestOracle queryCost (sampledSweepStepProgram hq Φ E₀ Δ I b D hi S) ≤
      sampledStepCostBound q Δ L ℓ D b S.card :=
  cost_sampledSweepStepProgram_le_of_valid_card isValidOracle_honestOracle hL hq Φ E₀ hΔ I b D hi
    S (by simpa only [honestOracle_sampledFactors] using hF)

/-- The size budget of the sampled sweep at every positive cut. -/
noncomputable def sampledSizeBudget (q : ℕ) (Δ : ℝ) (L ℓ D : ℕ) : ℕ :=
  ℓ * D * (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)

private theorem cost_sampledSweepProgram_le_aux (hv : IsValidOracle o) (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {ℓ m κ : ℕ} (I : Fin L → Fin ℓ → Fin m → Fin L) (b D : ℕ)
    (hF : ∀ (i : ℕ) (hi : i + 1 ≤ L),
      (o (LinearAlgebraQuery.sampledFactors L (i + 1) Φ E₀ ℓ m D (I ⟨i, by omega⟩))).card ≤ ℓ * D)
    (hcard : ∀ i, i < L →
      (FreeM.eval o (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D i)).card ≤
        max 1 (sampledSizeBudget q Δ L ℓ (q ^ (2 * κ))))
    (i : ℕ) (hi : i ≤ L) :
    FreeM.cost o queryCost (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D i) ≤
      i * sampledStepCostBound q Δ L ℓ D b
        (max 1 (sampledSizeBudget q Δ L ℓ (q ^ (2 * κ)))) := by
  induction i with
  | zero => simp [sampledSweepProgram]
  | succ i ih =>
    have hi' : i + 1 ≤ L := hi
    simp only [sampledSweepProgram, hi', ↓reduceDIte, FreeM.cost_bind]
    have hstep := cost_sampledSweepStepProgram_le_of_valid_card hv hL hq Φ E₀ hΔ
      (I ⟨i, by omega⟩) b D hi'
      (FreeM.eval o (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D i)) (hF i hi')
    have hstep' := hstep.trans (sampledStepCostBound_mono q Δ L le_rfl le_rfl le_rfl
      (hcard i (by omega)))
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) hstep'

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
      i * sampledStepCostBound q Δ L ℓ (q ^ (2 * κ)) b
        (max 1 (sampledSizeBudget q Δ L ℓ (q ^ (2 * κ)))) :=
  cost_sampledSweepProgram_le_aux hv hL hq Φ h0 h1 hΔ I b (q ^ (2 * κ))
    (fun j hj ↦ (hv.sampledFactors L (j + 1) Φ E₀ ℓ m (q ^ (2 * κ)) (I ⟨j, by omega⟩)
      fun t k ↦ operatorSchmidtRank_cutOperator_bondComplementWord_le_all (by omega) Φ _
        ((hgood ⟨j, by omega⟩).2 t) k).2.1)
    (fun j hj ↦ (sampledSweepProgram_spec_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I
      hm hgood b j (by omega)).1.trans (by unfold sampledSizeBudget; split_ifs <;> simp))
    i hi

/-- On good words, the sampled sweep up to cut `i ≤ L` costs at most `i` steps at the size
budget, with the rank bound `q^{2κ}` declared at least as large as the rank of the words. -/
theorem cost_sampledSweepProgram_le (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b D : ℕ) (hD : q ^ (2 * κ) ≤ D)
    (i : ℕ) (hi : i ≤ L) :
    FreeM.cost honestOracle queryCost (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D i) ≤
      i * sampledStepCostBound q Δ L ℓ D b (max 1 (sampledSizeBudget q Δ L ℓ (q ^ (2 * κ)))) :=
  cost_sampledSweepProgram_le_aux isValidOracle_honestOracle hL hq Φ h0 h1 hΔ I b D
    (fun j hj ↦ by
      simpa only [honestOracle_sampledFactors] using
        (card_sampledFactors_le Φ E₀ (I ⟨j, by omega⟩) (j + 1) fun t ↦
          operatorSchmidtRank_cutOperator_bondComplementWord_le_all (by omega) Φ _
            ((hgood ⟨j, by omega⟩).2 t) (j + 1)).trans (Nat.mul_le_mul_left ℓ hD))
    (fun j hj ↦ by
      rw [eval_sampledSweepProgram]
      refine (sampledSweep_spec hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I hm hgood j
        (by omega)).1.trans ?_
      unfold sampledSizeBudget
      split_ifs <;> simp)
    i hi

/-- **The cost budget of the sampled ground-state program.** -/
noncomputable def sampledGroundStateCostBound (q : ℕ) (Δ : ℝ) (L ℓ D b : ℕ) : ℕ :=
  L * sampledStepCostBound q Δ L ℓ D b (max 1 (sampledSizeBudget q Δ L ℓ D)) +
    energyMinimizerCost L q b (max 1 (sampledSizeBudget q Δ L ℓ D))

theorem sampledGroundStateCostBound_mono (q : ℕ) (Δ : ℝ) (L : ℕ) {ℓ ℓ' D D' b b' : ℕ}
    (hℓ : ℓ ≤ ℓ') (hD : D ≤ D') (hb : b ≤ b') :
    sampledGroundStateCostBound q Δ L ℓ D b ≤ sampledGroundStateCostBound q Δ L ℓ' D' b' := by
  have hsize : sampledSizeBudget q Δ L ℓ D ≤ sampledSizeBudget q Δ L ℓ' D' :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hℓ hD)
  have hmax : max 1 (sampledSizeBudget q Δ L ℓ D) ≤ max 1 (sampledSizeBudget q Δ L ℓ' D') :=
    max_le_max le_rfl hsize
  unfold sampledGroundStateCostBound
  exact Nat.add_le_add (Nat.mul_le_mul_left L (sampledStepCostBound_mono q Δ L hℓ hD hb hmax))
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

/-- On good words, the sampled ground-state program costs at most its budget, with the rank
bound `q^{2κ}` declared. -/
theorem cost_sampledGroundStateProgram_le (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b D : ℕ) (hD : q ^ (2 * κ) ≤ D) :
    FreeM.cost honestOracle queryCost (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b D) ≤
      sampledGroundStateCostBound q Δ L ℓ D b := by
  classical
  simp only [sampledGroundStateProgram, FreeM.cost_bind, FreeM.cost_lift,
    eval_sampledSweepProgram, queryCost_energyMinimizer, sampledGroundStateCostBound]
  have hsweep := cost_sampledSweepProgram_le hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I hm
    hgood b D hD L le_rfl
  have hcard : ((sampledSweep hq Φ h0 h1 E₀ Δ I L).image fun w ↦
      (fullLeftEquiv L q).symm w).card ≤ max 1 (sampledSizeBudget q Δ L ℓ D) := by
    refine Finset.card_image_le.trans ?_
    refine (sampledSweep_spec hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I hm hgood L
      le_rfl).1.trans ?_
    simp only [show L ≠ 0 by omega, ↓reduceIte]
    exact le_max_of_le_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left ℓ hD))
  have hsize : max 1 (sampledSizeBudget q Δ L ℓ (q ^ (2 * κ))) ≤
      max 1 (sampledSizeBudget q Δ L ℓ D) :=
    max_le_max le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left ℓ hD))
  exact Nat.add_le_add
    (hsweep.trans (Nat.mul_le_mul_left L (sampledStepCostBound_mono q Δ L le_rfl le_rfl le_rfl
      hsize)))
    (energyMinimizerCost_mono le_rfl q b hcard)

/-- The budget is polynomial in the chain length when `ℓ`, `D` and `b` are replaced by
polynomials. -/
theorem isNatPolynomialBounded_sampledGroundStateCostBound {Δ : ℝ}
    (hΔ : 0 < Δ) (C₁ p₁ C₂ p₂ : ℕ) :
    IsNatPolynomialBounded fun L ↦
      sampledGroundStateCostBound q Δ L (C₁ * L ^ p₁) (C₁ * L ^ p₁) (C₂ * L ^ p₂) := by
  have hc : 0 < (Δ / 169) ^ 2 := sq_pos_of_pos (div_pos hΔ (by norm_num))
  set D' := constantCutBond q 1 1 Δ ((Δ / 169) ^ 2) with hD'
  have hK : IsNatPolynomialBounded fun L ↦
      (2 * ⌈((q * D' : ℕ) : ℝ) ^ 2 / ((Δ / 169) ^ 2 / (2 * L))⌉₊ + 1) ^ (2 * (q * D') ^ 2) :=
    ⟨(2 * ⌈2 * ((q * D' : ℕ) : ℝ) ^ 2 / (Δ / 169) ^ 2⌉₊ + 1) ^ (2 * (q * D') ^ 2),
      2 * (q * D') ^ 2, fun L hL ↦
      (boundaryNet_card_bound_le_polynomial (q := q) (D := D') hL hc).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) _))⟩
  have hsize : IsNatPolynomialBounded fun L ↦
      lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ :=
    ⟨lvvSizeTrimmingCoefficient q Δ, lvvSizeTrimmingDegree q Δ, fun L _ ↦
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) _)⟩
  have hm : IsNatPolynomialBounded fun L ↦
      max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) := by
    obtain ⟨M, r, -, hrad⟩ := exists_bondTrimmingRadius_lvvReferenceBond_polynomial q Δ
    refine IsNatPolynomialBounded.max_one ⟨⌈M⌉₊, r, fun L hL ↦ ?_⟩
    have h1 := hrad L hL
    have h2 : (M : ℝ) * (L : ℝ) ^ r ≤ (⌈M⌉₊ : ℝ) * ((L + 1 : ℕ) : ℝ) ^ r := by
      gcongr
      · exact Nat.le_ceil M
      · exact_mod_cast Nat.le_succ L
    exact_mod_cast h1.trans h2
  have hpoly : ∀ (C p : ℕ), IsNatPolynomialBounded fun L ↦ C * L ^ p := fun C p ↦
    ⟨C, p, fun L _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) _)⟩
  have hℓ := hpoly C₁ p₁
  have hb := hpoly C₂ p₂
  have hL : IsNatPolynomialBounded fun L ↦ L := IsNatPolynomialBounded.id
  have hone := IsNatPolynomialBounded.const 1
  have hs : IsNatPolynomialBounded fun L ↦
      max 1 (C₁ * L ^ p₁ * (C₁ * L ^ p₁) *
        (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) :=
    ((hℓ.mul hℓ).mul hsize).max_one
  have hext : IsNatPolynomialBounded fun L ↦
      max 1 (C₁ * L ^ p₁ * (C₁ * L ^ p₁) *
        (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) *
        (q * (1 + q * (C₂ * L ^ p₂) ^ 2)) :=
    hs.mul ((IsNatPolynomialBounded.const q).mul (hone.add
      ((IsNatPolynomialBounded.const q).mul (hb.pow 2))))
  have hconv : IsNatPolynomialBounded fun L ↦ 1 + L * q * (C₂ * L ^ p₂) ^ 2 *
      (q * max 1 (C₁ * L ^ p₁ * (C₁ * L ^ p₁) *
        (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) * D') ^ 3 :=
    hone.add (((hL.mul (IsNatPolynomialBounded.const q)).mul (hb.pow 2)).mul
      ((((IsNatPolynomialBounded.const q).mul hs).mul (IsNatPolynomialBounded.const D')).pow 3))
  have hnet : IsNatPolynomialBounded fun L ↦ (D' + 1) * ((1 + (q * D') ^ 2 *
      (2 * ⌈((q * D' : ℕ) : ℝ) ^ 2 / ((Δ / 169) ^ 2 / (2 * L))⌉₊ + 1) ^ (2 * (q * D') ^ 2)) +
      (2 * ⌈((q * D' : ℕ) : ℝ) ^ 2 / ((Δ / 169) ^ 2 / (2 * L))⌉₊ + 1) ^ (2 * (q * D') ^ 2) *
        (2 * (1 + L * q * (C₂ * L ^ p₂) ^ 2 *
          (q * max 1 (C₁ * L ^ p₁ * (C₁ * L ^ p₁) *
            (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) * D') ^ 3))) :=
    (IsNatPolynomialBounded.const (D' + 1)).mul
      ((hone.add ((IsNatPolynomialBounded.const ((q * D') ^ 2)).mul hK)).add
        (hK.mul ((IsNatPolynomialBounded.const 2).mul hconv)))
  have htrim : IsNatPolynomialBounded fun L ↦
      lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ *
        (1 + L * q * (q * max 1 (C₁ * L ^ p₁ * (C₁ * L ^ p₁) *
          (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) *
          max 1 (C₂ * L ^ p₂)) ^ 3) :=
    hsize.mul (hone.add ((hL.mul (IsNatPolynomialBounded.const q)).mul
      ((((IsNatPolynomialBounded.const q).mul hs).mul hb.max_one).pow 3)))
  have hfilt : IsNatPolynomialBounded fun L ↦ 1 + C₁ * L ^ p₁ * (C₁ * L ^ p₁) * L * q ^ 2 :=
    hone.add (((hℓ.mul hℓ).mul hL).mul (IsNatPolynomialBounded.const (q ^ 2)))
  have happly : IsNatPolynomialBounded fun L ↦ C₁ * L ^ p₁ * (C₁ * L ^ p₁) *
      (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ *
        (1 + L * q ^ 2 * (C₁ * L ^ p₁) ^ 2 *
          max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) ^ 2)) :=
    (hℓ.mul hℓ).mul (hsize.mul (hone.add
      (((hL.mul (IsNatPolynomialBounded.const (q ^ 2))).mul (hℓ.pow 2)).mul (hm.pow 2))))
  have hstep : IsNatPolynomialBounded fun L ↦
      sampledStepCostBound q Δ L (C₁ * L ^ p₁) (C₁ * L ^ p₁) (C₂ * L ^ p₂)
        (max 1 (sampledSizeBudget q Δ L (C₁ * L ^ p₁) (C₁ * L ^ p₁))) := by
    simp only [sampledStepCostBound, sampledSizeBudget, extensionCost, netCost,
      convexProgramCost, schmidtTrimCost, filterFactorsCost, applyFactorCost]
    exact hext.add (hnet.add (htrim.add (hfilt.add happly)))
  have hfinal : IsNatPolynomialBounded fun L ↦ 1 + L * q * (C₂ * L ^ p₂) ^ 2 *
      max 1 (C₁ * L ^ p₁ * (C₁ * L ^ p₁) *
        (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) ^ 3 :=
    hone.add (((hL.mul (IsNatPolynomialBounded.const q)).mul (hb.pow 2)).mul (hs.pow 3))
  simp only [sampledGroundStateCostBound, energyMinimizerCost, sampledSizeBudget]
  exact (hL.mul hstep).add hfinal

/-- **The sampled program has polynomial cost on good words** (Theorem 1 on the sampled
route, the running-time part, in the cost model of the query type and the documented scope
of the ground-energy ratio). With the bond budget `C L^p` and the rank budget of the words
declared as in the success theorem, there are `P ≥ 1` and `d` such that on every good family
of words the program costs at most `P (L + 1)^d` and issues at most that many queries.
LVV13, `algo53.tex`, lines 213--219 and 657. -/
theorem exists_sampledGroundStateProgram_cost_polynomial (hq : 2 ≤ q) {Δ B η : ℝ}
    (hΔ : 0 < Δ) (hη : 0 < η) (C p : ℕ) :
    ∃ P d : ℕ, 1 ≤ P ∧ ∀ (L : ℕ) [NeZero L]
      (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ : ℝ)
      (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      let δ := sampledPrecisionConstant Δ η / L
      ∀ I : Fin L → Fin (sampledWordCount q L E₀ Δ δ) → Fin (sampledPower L E₀ Δ δ) → Fin L,
        (∀ i, GoodWords Φ E₀ (sampledPower L E₀ Δ δ) (δ / 8) (sampledLetterBound q L E₀ Δ δ)
          (I i)) →
        FreeM.countQueries honestOracle
            (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I (C * L ^ p)
              (sampledRankBound q L E₀ Δ δ)) ≤
          FreeM.cost honestOracle queryCost
            (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I (C * L ^ p)
              (sampledRankBound q L E₀ Δ δ)) ∧
        FreeM.cost honestOracle queryCost
            (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I (C * L ^ p)
              (sampledRankBound q L E₀ Δ δ)) ≤
          P * (L + 1) ^ d := by
  obtain ⟨C₁, p₁, hC₁, hbud⟩ := exists_sampled_budgets_polynomial (B := B) hq hΔ hη
  obtain ⟨P, d, hP, hbound⟩ := (isNatPolynomialBounded_sampledGroundStateCostBound hΔ
    (max C₁ C) (max p₁ p) C p).exists_one_le
  refine ⟨P, d, hP, ?_⟩
  intro L _ Φ h0 h1 E₀ Γ hΩ hgap hspan hEB δ I hgood
  refine ⟨countQueries_le_cost honestOracle queryCost one_le_queryCost _, ?_⟩
  have hL : 1 ≤ L := Nat.pos_of_neZero L
  obtain ⟨hE₀, hE₀L⟩ := groundEnergy_nonneg_and_le Φ h0 h1 hΩ hspan
  obtain ⟨hℓD, hD⟩ := hbud L E₀ hL hE₀ hE₀L hEB
  obtain ⟨hδ0, hδ1, hδc, -⟩ := sampledPrecision_spec hΔ hη hL
  have hD1 : 1 ≤ sampledRankBound q L E₀ Δ δ := Nat.one_le_pow _ _ (by omega)
  have hℓ : sampledWordCount q L E₀ Δ δ ≤ C₁ * L ^ p₁ :=
    (Nat.le_mul_of_pos_right _ hD1).trans hℓD
  have hpow' : C₁ * L ^ p₁ ≤ max C₁ C * L ^ max p₁ p :=
    Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hL (le_max_left _ _))
  calc
    _ ≤ sampledGroundStateCostBound q Δ L (sampledWordCount q L E₀ Δ δ)
          (sampledRankBound q L E₀ Δ δ) (C * L ^ p) :=
        cost_sampledGroundStateProgram_le (Nat.pos_of_neZero L) hq Φ h0 h1 hΔ hΩ hgap hspan hδ0
          hδ1 hδc
          I (Nat.le_ceil _) hgood (C * L ^ p) (sampledRankBound q L E₀ Δ δ) le_rfl
    _ ≤ sampledGroundStateCostBound q Δ L (max C₁ C * L ^ max p₁ p) (max C₁ C * L ^ max p₁ p)
          (C * L ^ p) :=
        sampledGroundStateCostBound_mono q Δ L (hℓ.trans hpow') (hD.trans hpow') le_rfl
    _ ≤ P * (L + 1) ^ d := hbound L hL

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
  obtain ⟨C₁, p₁, -, hbud⟩ := exists_sampled_budgets_polynomial (B := B) hq hΔ hη
  obtain ⟨P, d, hP, hpoly⟩ := (isNatPolynomialBounded_sampledGroundStateCostBound (q := q) hΔ
    C₁ p₁ C p).exists_one_le
  refine ⟨C, p, P, d, hC, hP, ?_⟩
  intro L _ Φ h0 h1 E₀ Γ hΩ hgap hspan hEB o hv δ
  have hL : 1 ≤ L := Nat.pos_of_neZero L
  obtain ⟨hE₀, hE₀L⟩ := groundEnergy_nonneg_and_le Φ h0 h1 hΩ hspan
  obtain ⟨hδ0, hδ1, hδc, hover⟩ := sampledPrecision_spec hΔ hη hL
  obtain ⟨hℓD, hD⟩ := hbud L E₀ hL hE₀ hE₀L hEB
  have hD1 : 1 ≤ sampledRankBound q L E₀ Δ δ := Nat.one_le_pow _ _ (by omega)
  have hℓ : sampledWordCount q L E₀ Δ δ ≤ C₁ * L ^ p₁ :=
    (Nat.le_mul_of_pos_right _ hD1).trans hℓD
  refine (measureReal_forall_goodWords_ge Φ h0 h1 hΩ hgap hspan hΔ hδ0).trans (measureReal_mono ?_)
  intro I hI
  obtain ⟨hψ1, hψover, hψmps⟩ := sampledGroundStateProgram_spec_of_valid hv
    (Nat.pos_of_neZero L) hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I (Nat.le_ceil _) hI
    (C * L ^ p)
  have hcost := cost_sampledGroundStateProgram_le_of_valid hv (Nat.pos_of_neZero L) hq Φ h0 h1
    hΔ hΩ hgap hspan hδ0 hδ1 hδc I (Nat.le_ceil _) hI (C * L ^ p)
  refine ⟨hψ1, le_trans (by linarith) hψover, hψmps.mono (hbond L E₀ hL hE₀ hE₀L hEB), ?_⟩
  exact hcost.trans ((sampledGroundStateCostBound_mono q Δ L hℓ hD le_rfl).trans (hpoly L hL))

end TNLean.MPS.AreaLaw
