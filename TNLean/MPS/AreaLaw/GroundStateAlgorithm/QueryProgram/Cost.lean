/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.NatPolynomialBound
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.GroundStateProgram
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.BoundaryNetPolynomial

/-!
# The polynomial cost of the ground-state program

With the declared costs of the queries, the ground-state program run with any valid oracle has
total cost at most `P (L + 2 R² + 1) ^ d`, where `P` and `d` depend only on the local dimension
and the gap parameter. This is the running-time part of
Theorem 1 of Landau, Vazirani and Vidick, `n^{c(d, ε)} poly(n / η)`, quantified over all solvers
of the convex programs, in the cost model of the query type: the step at every cut issues
polynomially many queries on data of polynomial dimension, because the nets of a valid oracle have
the standard point bound, its filter factors have the standard count, and its sweep families have
the polynomial cardinality and bond-dimension budgets of the sweep.

**Scope restriction (cost model):** the bounds are on the declared oracle cost
`FreeM.cost o queryCost`, not on a proved running time of an implementation: each query is
charged a declared polynomial cost in the dimensions of its arguments, arithmetic is exact, and
nothing is proved about how a query is answered; see `docs/paper-gaps/lvv13_cost_model.tex`.

**Scope restriction (quantitative constants):** the step budgets use the library constant-cut
bond `constantCutBond`, the corrected net exponent and the size-trimming budget built from them,
not the printed quantitative bounds; see `docs/paper-gaps/lvv13_constant_bond.tex`.

**Local fix (trimming radius):** the bond-trimming budget uses the corrected quadratic radius
`bondTrimmingRadius` recorded at
<https://sirui-lu.com/QICLean/paper-gaps/lvv13_trimming_radius.pdf>.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, lines 213--219 (Theorem 1) and 652--668
(the polynomial number of steps); the cost model is recorded in
`docs/paper-gaps/lvv13_cost_model.tex`.
-/

@[expose] public section

open ManyBody (interval ChainInteraction ChainSupport)

open Matrix Cslib
open scoped ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

variable {q : ℕ} {o : {ι : Type} → LinearAlgebraQuery q ι → ι}

open LinearAlgebraQuery

/-! ## Monotonicity of the declared costs -/

theorem netCost_mono {m m' : ℕ} (hm : m ≤ m') {η : ℝ} (hη : 0 ≤ η) :
    netCost q m η ≤ netCost q m' η := by
  unfold netCost
  have hbase : q * m ≤ q * m' := Nat.mul_le_mul_left q hm
  have hceil : ⌈((q * m : ℕ) : ℝ) ^ 2 / η⌉₊ ≤ ⌈((q * m' : ℕ) : ℝ) ^ 2 / η⌉₊ := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hη
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hbase) 2
  have h1 : (2 * ⌈((q * m : ℕ) : ℝ) ^ 2 / η⌉₊ + 1) ^ (2 * (q * m) ^ 2) ≤
      (2 * ⌈((q * m' : ℕ) : ℝ) ^ 2 / η⌉₊ + 1) ^ (2 * (q * m') ^ 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2)))
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.pow_le_pow_left hbase 2) h1) 1

theorem convexProgramCost_mono (L q b : ℕ) {s s' m m' : ℕ} (hs : s ≤ s') (hm : m ≤ m') :
    convexProgramCost L q b s m ≤ convexProgramCost L q b s' m' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hs hm) 3)) 1

theorem schmidtTrimCost_mono (L q : ℕ) {b b' : ℕ} (hb : b ≤ b') :
    schmidtTrimCost L q b ≤ schmidtTrimCost L q b' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 3)) 1

theorem energyMinimizerCost_mono {L L' : ℕ} (hL : L ≤ L') (q b : ℕ) {s s' : ℕ} (hs : s ≤ s') :
    energyMinimizerCost L q b s ≤ energyMinimizerCost L' q b s' :=
  Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL)) (Nat.pow_le_pow_left hs 3))
    1

/-! ## The cost of the four steps -/

/-- At one net point, step 2 issues the feasibility query and at most one leading-vector
query. -/
theorem cost_feasible_ite_le (o : {ι : Type} → LinearAlgebraQuery q ι → ι)
    (L k b m : ℕ) (S : Finset (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ) (η : ℝ)
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :
    queryCost (LinearAlgebraQuery.feasible L k b S m η X) +
      FreeM.cost o queryCost
        (if o (LinearAlgebraQuery.feasible L k b S m η X) = true then do
          let u ← FreeM.lift (LinearAlgebraQuery.leadingVector L k b S HL m η X)
          pure (leftColumnsOf u)
        else pure (∅ : Finset (LeftBlockVector L q k))) ≤
      2 * convexProgramCost L q b S.card m := by
  rw [queryCost_feasible]
  split_ifs
  · simp only [FreeM.cost_liftBind, FreeM.cost_pure, add_zero, queryCost_leadingVector]
    omega
  · simp only [FreeM.cost_pure, add_zero]
    omega

/-- Step 1 issues `q` extension queries per member of the family. -/
theorem cost_extensionProgram_le (L i b : ℕ) (S : Finset (LeftBlockVector L q (i - 1))) :
    FreeM.cost o queryCost (extensionProgram L i b S) ≤ S.card * (q * extensionCost q b) := by
  rw [extensionProgram, cost_unionOver]
  refine (List.sum_le_length_nsmul _ (q * extensionCost q b) fun x hx ↦ ?_).trans_eq ?_
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    rw [cost_unionOver]
    refine (List.sum_le_length_nsmul _ (extensionCost q b) fun y hy ↦ ?_).trans_eq ?_
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
      simp only [FreeM.cost_liftBind, FreeM.cost_pure, add_zero, queryCost_extendSite, le_refl]
    · rw [List.length_map, List.length_finRange, smul_eq_mul]
  · rw [List.length_map, Finset.length_toList, smul_eq_mul]

/-- Step 2 under a valid oracle costs, for every bond dimension up to the uniform cut bound, one
net query and at most two convex-program queries per net point. -/
theorem cost_sizeTrimmingProgram_le_of_valid (hv : IsValidOracle o) (L k b : ℕ)
    (h : ChainInteraction L q 1) (hL : 0 < L) (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (LeftBlockVector L q k)) :
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    let K : ℕ := (2 * ⌈((q * D : ℕ) : ℝ) ^ 2 / (c / (2 * L))⌉₊ + 1) ^ (2 * (q * D) ^ 2)
    FreeM.cost o queryCost (sizeTrimmingProgram L k b h hq Δ S) ≤
      (D + 1) * (netCost q D (c / (2 * L)) + K * (2 * convexProgramCost L q b S.card D)) := by
  intro c D K
  let : NeZero q := ⟨by omega⟩
  have hη : 0 < c / (2 * L) :=
    div_pos (sq_pos_of_pos (div_pos hΔ (by norm_num))) (by positivity)
  simp only [sizeTrimmingProgram, cost_unionOver, FreeM.cost_liftBind, queryCost_boundaryNet]
  refine (List.sum_le_length_nsmul _
    (netCost q D (c / (2 * L)) + K * (2 * convexProgramCost L q b S.card D))
    fun x hx ↦ ?_).trans_eq ?_
  · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
    refine Nat.add_le_add (netCost_mono (Nat.le_of_lt_succ m.isLt) hη.le) ?_
    refine (List.sum_le_length_nsmul _ (2 * convexProgramCost L q b S.card D)
      fun y hy ↦ ?_).trans ?_
    · obtain ⟨X, -, rfl⟩ := List.mem_map.mp hy
      exact (cost_feasible_ite_le o L k b m.val S _ _ X).trans
        (Nat.mul_le_mul_left 2 (convexProgramCost_mono L q b le_rfl (Nat.le_of_lt_succ m.isLt)))
    · rw [List.length_map, Finset.length_toList, smul_eq_mul]
      exact Nat.mul_le_mul_right _
        ((hv.boundaryNet_card (by omega) L k m.val _ hη).trans
          (netPointBound_mono (Nat.le_of_lt_succ m.isLt) hη.le))
  · rw [List.length_map, List.length_finRange, smul_eq_mul]

/-- Step 3 issues one trimming query per member of the family. -/
theorem cost_bondTrimmingProgram_le (L i : ℕ) (hi : i ≤ L) (b m : ℕ)
    (S : Finset (LeftBlockVector L q i)) :
    FreeM.cost o queryCost (bondTrimmingProgram L i hi b m S) ≤ S.card * schmidtTrimCost L q b := by
  rw [bondTrimmingProgram, cost_unionOver]
  refine (List.sum_le_length_nsmul _ (schmidtTrimCost L q b) fun x hx ↦ ?_).trans_eq ?_
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
    simp only [FreeM.cost_liftBind, FreeM.cost_pure, add_zero, queryCost_schmidtTrim, le_refl]
  · rw [List.length_map, Finset.length_toList, smul_eq_mul]

/-- Step 4 issues one application query per factor and member of the family. -/
theorem cost_errorReductionProgram_le (L i r b : ℕ) (F : Finset (LeftBlockMatrix L q i))
    (T : Finset (LeftBlockVector L q i)) :
    FreeM.cost o queryCost (errorReductionProgram L i r b F T) ≤
      F.card * (T.card * applyFactorCost L q r b) := by
  rw [errorReductionProgram, cost_unionOver]
  refine (List.sum_le_length_nsmul _ (T.card * applyFactorCost L q r b)
    fun x hx ↦ ?_).trans_eq ?_
  · obtain ⟨A, -, rfl⟩ := List.mem_map.mp hx
    rw [cost_unionOver]
    refine (List.sum_le_length_nsmul _ (applyFactorCost L q r b) fun y hy ↦ ?_).trans_eq ?_
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hy
      simp only [FreeM.cost_liftBind, FreeM.cost_pure, add_zero, queryCost_applyFactor, le_refl]
    · rw [List.length_map, Finset.length_toList, smul_eq_mul]
  · rw [List.length_map, Finset.length_toList, smul_eq_mul]

/-! ## The cost of one step of the algorithm -/

/-- **The cost budget of one step** on a family of at most `s` members of bond dimension at most
`b`, with `ℓ D` factors of rank at most `D`: the extension queries, the net and convex-program
queries over all bond dimensions up to the uniform cut bound, the trimming queries on the
selection at the span bond budget `q s max(1, b)`, the factor query and the application
queries. -/
noncomputable def stepCostBound (q : ℕ) (Δ : ℝ) (L ℓ D b s : ℕ) : ℕ :=
  let c := lvvSuccessiveError Δ
  let D' := constantCutBond q 1 1 Δ c
  let K := (2 * ⌈((q * D' : ℕ) : ℝ) ^ 2 / (c / (2 * L))⌉₊ + 1) ^ (2 * (q * D') ^ 2)
  let m := bondTrimmingRadius L (lvvReferenceBond q Δ L)
  let size := lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ
  s * (q * extensionCost q b) +
    ((D' + 1) * (netCost q D' (c / (2 * L)) + K * (2 * convexProgramCost L q b (q * s) D')) +
    (size * schmidtTrimCost L q (q * s * max 1 b) + (filterFactorsCost L q ℓ D +
    ℓ * D * (size * applyFactorCost L q D (max 1 m)))))

theorem stepCostBound_mono (q : ℕ) (Δ : ℝ) (L : ℕ) {ℓ ℓ' D D' b b' s s' : ℕ}
    (hℓ : ℓ ≤ ℓ') (hD : D ≤ D') (hb : b ≤ b') (hs : s ≤ s') :
    stepCostBound q Δ L ℓ D b s ≤ stepCostBound q Δ L ℓ' D' b' s' := by
  have hb1 : max 1 b ≤ max 1 b' := max_le_max le_rfl hb
  simp only [stepCostBound, extensionCost, convexProgramCost, schmidtTrimCost,
    filterFactorsCost, applyFactorCost]
  gcongr

/-- One step of the program under a valid oracle costs at most the step budget, when the factor
query costs at most the budget of `ℓ D` factors and its answer has at most `ℓ D` members. -/
theorem cost_stepProgram_le_of_valid (hv : IsValidOracle o) {L : ℕ} (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) {Δ : ℝ} (hΔ : 0 < Δ) {ℓ b D i : ℕ}
    (qf : LinearAlgebraQuery q (Finset (LeftBlockMatrix L q (i + 1))))
    (hcost : queryCost qf ≤ filterFactorsCost L q ℓ D) (hF : (o qf).card ≤ ℓ * D)
    (hi : i + 1 ≤ L) (S : Finset (LeftBlockVector L q i)) :
    FreeM.cost o queryCost (stepProgram hq Φ Δ b D qf hi S) ≤ stepCostBound q Δ L ℓ D b S.card := by
  classical
  let : NeZero q := ⟨by omega⟩
  simp only [stepProgram, FreeM.cost_bind, FreeM.eval_lift, eval_extensionProgram_of_valid hv,
    eval_sizeTrimmingProgram_of_valid hv, eval_bondTrimmingProgram_of_valid hv, FreeM.cost_lift,
    stepCostBound]
  set chain := ManyBody.BondInteraction.toChainInteraction Φ with hchain
  set m := bondTrimmingRadius L (lvvReferenceBond q Δ L) with hm
  set S₁ := AreaLaw.extend (i + 1) S with hS₁
  set S₂ := chain.sizeTrimmingSelectionWith hq Δ S₁
    (oracleNets o L (i + 1) ((Δ / 169) ^ 2 / (2 * L)))
    (oracleSolver o L (i + 1) b S₁ (leftCutOperator (i + 1) (chain.partialHamiltonian
        (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 (i + 1))))
      ((Δ / 169) ^ 2 / (2 * L))) with hS₂
  have hcard₁ : S₁.card ≤ q * S.card := card_extend_le (i + 1) S
  have hcard₂ : S₂.card ≤ lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ :=
    chain.card_sizeTrimmingSelectionWith_le_polynomial hL hq S₁ _
      (card_oracleNets_le hv hL hq hΔ)
  have h₂ := cost_sizeTrimmingProgram_le_of_valid hv L (i + 1) b chain hL hq hΔ S₁
  dsimp only at h₂
  refine Nat.add_le_add (cost_extensionProgram_le L (i + 1) b S) (Nat.add_le_add
    (h₂.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left 2 (convexProgramCost_mono L q b hcard₁ le_rfl))) _)))
    (Nat.add_le_add ((cost_bondTrimmingProgram_le L (i + 1) hi _ m S₂).trans
      (Nat.mul_le_mul hcard₂ (schmidtTrimCost_mono L q (Nat.mul_le_mul_right (max 1 b) hcard₁))))
    (Nat.add_le_add hcost ((cost_errorReductionProgram_le L (i + 1) D (max 1 m) _ _).trans
      (Nat.mul_le_mul hF (Nat.mul_le_mul_right _
        ((card_bondTrimSet_le hi m S₂).trans hcard₂)))))))

/-- The step budget is polynomial in the chain length when the number of factors, their rank, and
the bond and size budgets are. -/
theorem isNatPolynomialBounded_stepCostBound (q : ℕ) (Δ : ℝ) {ℓ D b s : ℕ → ℕ}
    (hF : IsNatPolynomialBounded fun L ↦ ℓ L * D L) (hD : IsNatPolynomialBounded D)
    (hb : IsNatPolynomialBounded b) (hs : IsNatPolynomialBounded s) :
    IsNatPolynomialBounded fun L ↦ stepCostBound q Δ L (ℓ L) (D L) (b L) (s L) := by
  set c := lvvSuccessiveError Δ with hc
  set D' := constantCutBond q 1 1 Δ c with hD'
  have hK : IsNatPolynomialBounded fun L ↦
      (2 * ⌈((q * D' : ℕ) : ℝ) ^ 2 / (c / (2 * L))⌉₊ + 1) ^ (2 * (q * D') ^ 2) :=
    ⟨(2 * ⌈2 * ((q * D' : ℕ) : ℝ) ^ 2 / c⌉₊ + 1) ^ (2 * (q * D') ^ 2), 2 * (q * D') ^ 2,
      fun L hL ↦ (boundaryNet_card_bound_le_polynomial (q := q) (D := D') hL).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) _))⟩
  have hsize : IsNatPolynomialBounded fun L ↦
      lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ :=
    ⟨lvvSizeTrimmingCoefficient q Δ, lvvSizeTrimmingDegree q Δ, fun L _ ↦
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) _)⟩
  have hm : IsNatPolynomialBounded fun L ↦
      max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) := by
    obtain ⟨M, r, -, hrad⟩ := exists_bondTrimmingRadius_lvvReferenceBond_polynomial q Δ
    refine IsNatPolynomialBounded.max_one ⟨⌈M⌉₊, r, fun L hL ↦ ?_⟩
    have h2 : (M : ℝ) * (L : ℝ) ^ r ≤ (⌈M⌉₊ : ℝ) * ((L + 1 : ℕ) : ℝ) ^ r := by
      gcongr
      · exact Nat.le_ceil M
      · exact_mod_cast Nat.le_succ L
    exact_mod_cast (hrad L hL).trans h2
  have hL : IsNatPolynomialBounded fun L ↦ L := IsNatPolynomialBounded.id
  have hone := IsNatPolynomialBounded.const 1
  have hq := IsNatPolynomialBounded.const q
  have hq2 := IsNatPolynomialBounded.const (q ^ 2)
  have hconv : IsNatPolynomialBounded fun L ↦ 1 + L * q * b L ^ 2 * (q * s L * D') ^ 3 :=
    hone.add (((hL.mul hq).mul (hb.pow 2)).mul
      (((hq.mul hs).mul (IsNatPolynomialBounded.const D')).pow 3))
  simp only [stepCostBound, extensionCost, netCost, convexProgramCost, schmidtTrimCost,
    filterFactorsCost, applyFactorCost]
  exact (hs.mul (hq.mul (hone.add (hq.mul (hb.pow 2))))).add
    (((IsNatPolynomialBounded.const (D' + 1)).mul
      ((hone.add ((IsNatPolynomialBounded.const ((q * D') ^ 2)).mul hK)).add
        (hK.mul ((IsNatPolynomialBounded.const 2).mul hconv)))).add
    ((hsize.mul (hone.add ((hL.mul hq).mul (((hq.mul hs).mul hb.max_one).pow 3)))).add
      ((hone.add ((hF.mul hL).mul hq2)).add
        (hF.mul (hsize.mul (hone.add (((hL.mul hq2).mul (hD.pow 2)).mul (hm.pow 2))))))))

/-- The budget of the final convex program is polynomial in the chain length when the bond and
size budgets are. -/
theorem isNatPolynomialBounded_energyMinimizerCost (q : ℕ) {b s : ℕ → ℕ}
    (hb : IsNatPolynomialBounded b) (hs : IsNatPolynomialBounded s) :
    IsNatPolynomialBounded fun L ↦ energyMinimizerCost L q (b L) (s L) :=
  (IsNatPolynomialBounded.const 1).add (((IsNatPolynomialBounded.id.mul
    (IsNatPolynomialBounded.const q)).mul (hb.pow 2)).mul (hs.pow 3))

/-! ## The cost of the sweep and of the ground-state program -/

/-- **The cost budget of one step of the sweep** on a family of at most `s` members: the step
budget at the counts and ranks of the Gaussian filter factors and the bond budget of the
sweep. -/
noncomputable def sweepStepCostBound (q : ℕ) (Delta : ℝ) (L s : ℕ) : ℕ :=
  stepCostBound q Delta L (huangEnergyCount (lvvSuccessiveError Delta) Delta L)
    (huangFilterRankBound q (lvvSuccessiveError Delta) Delta L)
    (lvvSuccessiveBondBound q Delta L) s

/-- The sweep up to cut `i` under a valid oracle costs at most `i` step budgets. -/
theorem cost_sweepProgram_le_of_valid (hv : IsValidOracle o) {L : ℕ} (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) (i : ℕ) (hi : i ≤ L) :
    FreeM.cost o queryCost (sweepProgram hq Φ h0 h1 Delta i) ≤
      i * sweepStepCostBound q Delta L (max 1 (lvvSuccessiveCardBound q Delta L)) := by
  induction i with
  | zero => simp [sweepProgram]
  | succ i ih =>
    have hi' : i + 1 ≤ L := hi
    simp only [sweepProgram, hi', ↓reduceDIte, FreeM.cost_bind]
    have hstep := cost_stepProgram_le_of_valid hv hL hq Φ hDelta
      (b := lvvSuccessiveBondBound q Delta L)
      (LinearAlgebraQuery.gaussianFilterFactors L (i + 1) (Nat.le_of_lt hq) Φ h0
        (lvvSuccessiveError Delta) Delta) (queryCost_gaussianFilterFactors ..).le
      (hv.gaussianFilterFactors_card L (i + 1) (Nat.le_of_lt hq) Φ h0 h1 _ _
        (lvvSuccessiveError_pos hDelta) hDelta) hi'
      (FreeM.eval o (sweepProgram hq Φ h0 h1 Delta i))
    have hcard : (FreeM.eval o (sweepProgram hq Φ h0 h1 Delta i)).card ≤
        max 1 (lvvSuccessiveCardBound q Delta L) := by
      refine (sweepProgram_spec_of_valid hv hq Φ h0 h1 hDelta i (by omega)).1.trans ?_
      split_ifs <;> simp
    have hstep' := hstep.trans (stepCostBound_mono q Delta L le_rfl le_rfl le_rfl hcard)
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) hstep'

/-- **The cost budget of the ground-state program** on the padded chain of `N` sites. -/
noncomputable def groundStateCostBound (q : ℕ) (Delta : ℝ) (N : ℕ) : ℕ :=
  N * sweepStepCostBound q (min Delta 1) N (max 1 (lvvSuccessiveCardBound q (min Delta 1) N)) +
    energyMinimizerCost N q (lvvSuccessiveBondBound q (min Delta 1) N)
      (max 1 (lvvSuccessiveCardBound q (min Delta 1) N))

/-- The ground-state program under a valid oracle costs at most the budget on the padded chain. -/
theorem cost_groundStateProgram_le_of_valid (hv : IsValidOracle o) {L : ℕ} (hL : 1 ≤ L)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) (R : ℕ) :
    FreeM.cost o queryCost (groundStateProgram hq Φ h0 h1 Delta R) ≤
      groundStateCostBound q Delta (L + 2 * R ^ 2) := by
  classical
  have hg : 0 < min Delta 1 := lt_min hDelta zero_lt_one
  simp only [groundStateProgram, FreeM.cost_bind, FreeM.cost_lift, queryCost_energyMinimizer,
    groundStateCostBound]
  set N := L + 2 * R ^ 2 with hN
  have hi : L ≤ N := Nat.le_add_right _ _
  let z : Fin q := ⟨0, by omega⟩
  set e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (leftConfigOfFinEquiv (q := q) hi) with he
  set S := FreeM.eval o (sweepProgram hq
    (Φ.padded hi (fun _ ↦ ManyBody.siteBasisPenalty z))
    (ManyBody.BondInteraction.padded_term_nonneg (hi := hi) h0
      fun _ ↦ (ManyBody.siteBasisPenalty_posSemidef z).nonneg)
    (ManyBody.BondInteraction.padded_term_le_one (hi := hi) h1
      fun _ ↦ ManyBody.siteBasisPenalty_le_one z) (min Delta 1) L) with hS
  set B := sweepStepCostBound q (min Delta 1) N (max 1 (lvvSuccessiveCardBound q (min Delta 1) N))
    with hB
  have hsweep := cost_sweepProgram_le_of_valid hv (by omega) hq
    (Φ.padded hi (fun _ ↦ ManyBody.siteBasisPenalty z))
    (ManyBody.BondInteraction.padded_term_nonneg (hi := hi) h0
      fun _ ↦ (ManyBody.siteBasisPenalty_posSemidef z).nonneg)
    (ManyBody.BondInteraction.padded_term_le_one (hi := hi) h1
      fun _ ↦ ManyBody.siteBasisPenalty_le_one z) hg L hi
  have hcard : (S.image fun w ↦ e.symm w).card ≤
      max 1 (lvvSuccessiveCardBound q (min Delta 1) N) := by
    refine Finset.card_image_le.trans ?_
    refine (sweepProgram_spec_of_valid hv hq
      (Φ.padded hi (fun _ ↦ ManyBody.siteBasisPenalty z))
      (ManyBody.BondInteraction.padded_term_nonneg (hi := hi) h0
        fun _ ↦ (ManyBody.siteBasisPenalty_posSemidef z).nonneg)
      (ManyBody.BondInteraction.padded_term_le_one (hi := hi) h1
        fun _ ↦ ManyBody.siteBasisPenalty_le_one z) hg L hi).1.trans ?_
    split_ifs <;> simp
  have hmin := energyMinimizerCost_mono hi q (lvvSuccessiveBondBound q (min Delta 1) N) hcard
  exact Nat.add_le_add (hsweep.trans (Nat.mul_le_mul_right B hi)) hmin

/-! ## Polynomial bounds -/

/-- The budget of the ground-state program is polynomial in the padded chain length. -/
theorem isNatPolynomialBounded_groundStateCostBound (hq : 2 ≤ q) {Delta : ℝ}
    (hDelta : 0 < Delta) : IsNatPolynomialBounded fun N ↦ groundStateCostBound q Delta N := by
  obtain ⟨P, d, -, hbud⟩ := exists_lvvSuccessive_uniform_polynomial (q := q) (by omega)
    (lt_min hDelta zero_lt_one)
  have hs : IsNatPolynomialBounded fun N ↦ max 1 (lvvSuccessiveCardBound q (min Delta 1) N) :=
    ⟨P, d, fun N hN ↦ (hbud N hN).1⟩
  have hb : IsNatPolynomialBounded fun N ↦ lvvSuccessiveBondBound q (min Delta 1) N :=
    ⟨P, d, fun N hN ↦ (le_max_right _ _).trans (hbud N hN).2.1⟩
  exact (IsNatPolynomialBounded.id.mul (isNatPolynomialBounded_stepCostBound q _
    ⟨P, d, fun N hN ↦ (hbud N hN).2.2.2.1⟩ ⟨P, d, fun N hN ↦ (hbud N hN).2.2.2.2⟩ hb hs)).add
    (isNatPolynomialBounded_energyMinimizerCost q hb hs)

/-- **The ground-state program has polynomial cost under every valid oracle** (LVV13,
Theorem 1, the running-time part, quantified over all solvers of the convex programs, in the
cost model of the query type). There are `P ≥ 1` and `d`, depending only on the local dimension
and the gap parameter, such that for every valid oracle, every chain of `L ≥ 1` sites and every
accuracy parameter `R`, the program has declared cost at most `P (L + 2 R² + 1) ^ d`, and issues
at most that many queries. LVV13, `algo53.tex`, lines 213--219 and 652--668. -/
theorem exists_groundStateProgram_cost_polynomial_of_valid (hq : 2 ≤ q) {Delta : ℝ}
    (hDelta : 0 < Delta) :
    ∃ P d : ℕ, 1 ≤ P ∧ ∀ (o : {ι : Type} → LinearAlgebraQuery q ι → ι), IsValidOracle o →
      ∀ (L R : ℕ), 1 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1),
      FreeM.countQueries o (groundStateProgram hq Φ h0 h1 Delta R) ≤
        FreeM.cost o queryCost (groundStateProgram hq Φ h0 h1 Delta R) ∧
      FreeM.cost o queryCost (groundStateProgram hq Φ h0 h1 Delta R) ≤
        P * (L + 2 * R ^ 2 + 1) ^ d := by
  obtain ⟨P, d, hP, hbound⟩ :=
    (isNatPolynomialBounded_groundStateCostBound hq hDelta).exists_one_le
  refine ⟨P, d, hP, fun o hv L R hL Φ h0 h1 ↦ ⟨?_, ?_⟩⟩
  · exact countQueries_le_cost o queryCost one_le_queryCost _
  · exact (cost_groundStateProgram_le_of_valid hv hL hq Φ h0 h1 hDelta R).trans
      (hbound (L + 2 * R ^ 2) (by omega))

end TNLean.MPS.AreaLaw
