/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.NatPolynomialBound
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BondTrimmingBound
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ConstantRankCut
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.GaussianFilter.FilterParameters
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.GaussianFilter.FilterPolynomial

/-!
# Uniform budgets for successive viable sets

Size trimming resets the family size at each cut, and independent bond trimming resets
the individual bond bound. The finite Gaussian filter then multiplies these budgets by
its actual energy count and simultaneous operator-Schmidt rank bound. The resulting
budgets are polynomial uniformly before the chain length is chosen.

**Local fix (trimming radius):** The construction uses the corrected quadratic radius
recorded at <https://sirui-lu.com/QICLean/paper-gaps/lvv13_trimming_radius.pdf>.
The size coefficient uses the library constant-cut bond and corrected net exponent,
as documented in `docs/paper-gaps/lvv13_constant_bond.tex`; the Gaussian parameters have
the conservative quantitative scope of Huang, arXiv:1406.6355v6, Section 5.4.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, Claims `c:2`, `c:trim`,
`c:errorreduction`, lines 520--592, and the final induction, lines 652--678.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw

/-- The viability precision constant used in size trimming and the successive induction.
LVV13, `algo53.tex`, Claims `c:2` and `c:errorreduction`, lines 520--592. -/
noncomputable def lvvSuccessiveError (Delta : ℝ) : ℝ := (Delta / 169) ^ 2

/-- Natural degree of the library-bond size-trimming cardinality estimate.
LVV13, `algo53.tex`, Claim `c:2`, lines 520--527, with the documented net exponent. -/
noncomputable def lvvSizeTrimmingDegree (q : ℕ) (Delta : ℝ) : ℕ :=
  2 * (q * constantCutBond q 1 1 Delta (lvvSuccessiveError Delta)) ^ 2

/-- Coefficient of the actual polynomial size-trimming family, before length is chosen.
LVV13, `algo53.tex`, Claim `c:2`, lines 520--527, using the library constant-cut bound. -/
noncomputable def lvvSizeTrimmingCoefficient (q : ℕ) (Delta : ℝ) : ℕ :=
  let c := lvvSuccessiveError Delta
  let D := constantCutBond q 1 1 Delta c
  let A := ⌈2 * ((q * D : ℕ) : ℝ) ^ 2 / c⌉₊
  (D + 1) * D * (2 * A + 1) ^ lvvSizeTrimmingDegree q Delta

/-- Cardinality budget at every positive cut, after actual trimming and filtering.
LVV13, `algo53.tex`, final induction, lines 652--678, with Huang's finite Gaussian filter. -/
noncomputable def lvvSuccessiveCardBound (q : ℕ) (Delta : ℝ) (L : ℕ) : ℕ :=
  lvvSizeTrimmingCoefficient q Delta * L ^ lvvSizeTrimmingDegree q Delta *
    huangEnergyCount (lvvSuccessiveError Delta) Delta L *
    huangFilterRankBound q (lvvSuccessiveError Delta) Delta L

/-- Individual MPS bond budget at every positive cut, after actual trimming and filtering.
LVV13, `algo53.tex`, Claims `c:trim`, `c:errorreduction`, lines 549--592. -/
noncomputable def lvvSuccessiveBondBound (q : ℕ) (Delta : ℝ) (L : ℕ) : ℕ :=
  huangFilterRankBound q (lvvSuccessiveError Delta) Delta L *
    max 1 (bondTrimmingRadius L (lvvReferenceBond q Delta L))

/-- The chosen viability precision constant is positive for a positive gap.
LVV13, `algo53.tex`, Claim `c:2`, lines 520--527. -/
theorem lvvSuccessiveError_pos {Delta : ℝ} (hDelta : 0 < Delta) :
    0 < lvvSuccessiveError Delta := sq_pos_of_pos (div_pos hDelta (by norm_num))

/-- The size budget of the size-trimming family is polynomial in the chain length.
LVV13, `algo53.tex`, Claim `c:2`, lines 520--527. -/
theorem isNatPolynomialBounded_lvvSizeTrimming (q : ℕ) (Delta : ℝ) :
    IsNatPolynomialBounded fun L ↦
      lvvSizeTrimmingCoefficient q Delta * L ^ lvvSizeTrimmingDegree q Delta :=
  (IsNatPolynomialBounded.const _).mul (IsNatPolynomialBounded.id.pow _)

/-- The corrected bond-trimming radius is polynomial in the chain length.
LVV13, `algo53.tex`, Claim `c:trim`, lines 549--559, with the documented radius. -/
theorem isNatPolynomialBounded_max_one_bondTrimmingRadius (q : ℕ) (Delta : ℝ) :
    IsNatPolynomialBounded fun L ↦
      max 1 (bondTrimmingRadius L (lvvReferenceBond q Delta L)) :=
  let ⟨M, u, _, h⟩ := exists_max_one_bondTrimmingRadius_lvvReferenceBond_le q Delta
  ((IsNatPolynomialBounded.const M).mul (IsNatPolynomialBounded.id.pow u)).of_le h

/-- One natural-coefficient polynomial bounds the successive family size, individual
bond budget and final-span bond budget, with constants chosen before length, together
with the filter-factor budget `E_L R_L` and the filter rank budget `R_L` of one step.
LVV13, `algo53.tex`, final induction, lines 652--678, in the stated quantitative scope. -/
theorem exists_lvvSuccessive_uniform_polynomial {q : ℕ} (hq : 1 ≤ q) {Delta : ℝ}
    (hDelta : 0 < Delta) :
    ∃ P d : ℕ, 1 ≤ P ∧ ∀ L : ℕ, 1 ≤ L →
      max 1 (lvvSuccessiveCardBound q Delta L) ≤ P * (L + 1) ^ d ∧
      max 1 (lvvSuccessiveBondBound q Delta L) ≤ P * (L + 1) ^ d ∧
      lvvSuccessiveCardBound q Delta L * max 1 (lvvSuccessiveBondBound q Delta L) ≤
        P * (L + 1) ^ d ∧
      huangEnergyCount (lvvSuccessiveError Delta) Delta L *
        huangFilterRankBound q (lvvSuccessiveError Delta) Delta L ≤ P * (L + 1) ^ d ∧
      huangFilterRankBound q (lvvSuccessiveError Delta) Delta L ≤ P * (L + 1) ^ d := by
  obtain ⟨C, d, -, hfilter⟩ :=
    exists_huangFilter_uniform_nat_polynomial hq (lvvSuccessiveError_pos hDelta) hDelta
  have hfactors : IsNatPolynomialBounded fun L ↦
      huangEnergyCount (lvvSuccessiveError Delta) Delta L *
        huangFilterRankBound q (lvvSuccessiveError Delta) Delta L :=
    ⟨C, d, fun L _ ↦ (hfilter L).2.2.2⟩
  have hrank : IsNatPolynomialBounded (huangFilterRankBound q (lvvSuccessiveError Delta) Delta) :=
    ⟨C, d, fun L _ ↦ (hfilter L).2.2.1⟩
  have hcard : IsNatPolynomialBounded (lvvSuccessiveCardBound q Delta) :=
    ((isNatPolynomialBounded_lvvSizeTrimming q Delta).mul hfactors).of_le
      fun L _ ↦ (Nat.mul_assoc _ _ _).le
  have hbond : IsNatPolynomialBounded (lvvSuccessiveBondBound q Delta) :=
    hrank.mul (isNatPolynomialBounded_max_one_bondTrimmingRadius q Delta)
  -- The sum of the five quantities is polynomially bounded and dominates each of them.
  obtain ⟨P, D, hP, hbound⟩ := (hcard.max_one.add (hbond.max_one.add
    ((hcard.mul hbond.max_one).add (hfactors.add hrank)))).exists_one_le
  refine ⟨P, D, hP, fun L hL ↦ ?_⟩
  have := hbound L hL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end TNLean.MPS.AreaLaw
