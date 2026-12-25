/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.CommonMiddleMPOFamily
public import QICLean.Algebra.Word.TwoWindowPolynomialRecovery
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank

/-!
# A common physical middle family for every polynomial

The two supported windows and an open-boundary operator on the central
interval determine one finite family on the prescribed middle interval.
The family is chosen before all supported exterior bulk operators and every
polynomial through the degree cutoff. The first theorem retains the
canonical dependent index; the next enumerates that same family, and the
last gives its polynomial-evaluation form.

The number of terms is bounded by the square of an explicit counting
parameter. Every middle operator has open-boundary bond at most `(B + 2) ^ k`
in increasing physical order, and hence also admits an identity-cap trace
presentation of virtual dimension `(B + 2) ^ k`.

**Local fix (bond base):** The open-boundary bond `(B + 2) ^ k` replaces the
printed `B ^ k` because the left-collar and right-collar ordinary sums each
contribute one to the single-factor cut rank. Documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.

**Local fix (interpolation):** The recovery step uses spanning interpolation
without independence of the coefficient operators. The source distinction
is recorded at:
https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_common_physical_aeval_periodic_family_fin`: identity-cap trace
  presentations of the common polynomial family.

## References

Supporting algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333.
-/

@[expose] public section

section TwoWindowFamilyCardinality

/-!
## Cardinality of a common two-window polynomial family

The low-frequency crossing choices and interpolation samples contribute finite
factors to the number of middle operators. The numerical estimate below absorbs
these factors into the square of an explicit power of the local dimension and
the polynomial degree. It is supporting arithmetic for ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. No operator representation,
bond bound or running-time estimate is part of this implication.
-/

namespace TNLean.MPS.AreaLaw

/-- The selected crossing positions and low frequencies have at most
`(q * k) ^ (4 * ell)` choices. This coarse estimate uses only existing power
bounds. Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1324–1333; it concerns the size of the index set alone. -/
private theorem card_crossing_frequency_choices_le {q k ell : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hell : 1 ≤ ell) :
    Fintype.card (Fin (2 * ell) × Fin (2 * ell) ×
      Fin (k / (2 * ell) + 1) × Fin (k / (2 * ell) + 1)) ≤ (q * k) ^ (4 * ell) := by
  have htwo : 2 ≤ q * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul hq hk
  have hbase : k + 1 ≤ q * k :=
    (show k + 1 ≤ 2 * k by omega).trans (Nat.mul_le_mul_right k hq)
  have hposition : 2 * ell ≤ (q * k) ^ ell :=
    (Nat.mul_le_pow (by decide : (2 : ℕ) ≠ 1) ell).trans
      (Nat.pow_le_pow_left htwo ell)
  have hfrequency : k / (2 * ell) + 1 ≤ (q * k) ^ ell :=
    ((Nat.add_le_add_right (Nat.div_le_self k (2 * ell)) 1).trans hbase).trans
      (Nat.le_self_pow (by omega : ell ≠ 0) (q * k))
  calc
    Fintype.card (Fin (2 * ell) × Fin (2 * ell) ×
      Fin (k / (2 * ell) + 1) × Fin (k / (2 * ell) + 1)) =
        (2 * ell) ^ 2 * (k / (2 * ell) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin, pow_two, Nat.mul_assoc]
    _ ≤ ((q * k) ^ ell) ^ 2 * ((q * k) ^ ell) ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hposition 2) (Nat.pow_le_pow_left hfrequency 2)
    _ = (q * k) ^ (4 * ell) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

/-- Absorb the crossing choices and a supplied sampling-grid bound into one
coarse polynomial-base estimate for the complete family. The parameter `Z`
is the number of sampling nodes. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333; no operator bond or running-time conclusion
is part of this numerical implication. -/
private theorem crossing_grid_cardinality_absorption {q k ell Z N : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hell : 1 ≤ ell)
    (hZ : Z ≤ (k + 1) ^ (4 * ell + 3))
    (hN : N ≤ Fintype.card (Fin (2 * ell) × Fin (2 * ell) ×
      Fin (k / (2 * ell) + 1) × Fin (k / (2 * ell) + 1)) * Z *
      (q * k) ^ (24 * ell + 4 * (k / ell))) :
    N ≤ (q * k) ^ (35 * ell + 4 * (k / ell)) := by
  have hpos : 0 < q * k := Nat.mul_pos (by omega) (by omega)
  have hbase : k + 1 ≤ q * k :=
    (show k + 1 ≤ 2 * k by omega).trans (Nat.mul_le_mul_right k hq)
  have hgrid : Z ≤ (q * k) ^ (7 * ell) :=
    (hZ.trans (Nat.pow_le_pow_left hbase _)).trans
      (Nat.pow_le_pow_right hpos (by omega : 4 * ell + 3 ≤ 7 * ell))
  calc
    N ≤ Fintype.card (Fin (2 * ell) × Fin (2 * ell) ×
      Fin (k / (2 * ell) + 1) × Fin (k / (2 * ell) + 1)) * Z *
        (q * k) ^ (24 * ell + 4 * (k / ell)) := hN
    _ ≤ (q * k) ^ (4 * ell) * (q * k) ^ (7 * ell) *
        (q * k) ^ (24 * ell + 4 * (k / ell)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (card_crossing_frequency_choices_le hq hk hell) hgrid)
    _ = (q * k) ^ (35 * ell + 4 * (k / ell)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega

/-- An explicit square cardinal bound for the complete crossing/grid family.
Its exponent has a margin of `ell` relative to the preceding estimate.
Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333;
this is a count parameter, not a sharp virtual dimension or complexity bound. -/
theorem crossing_grid_cardinality_le_square {q k ell Z N : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hell : 1 ≤ ell)
    (hZ : Z ≤ (k + 1) ^ (4 * ell + 3))
    (hN : N ≤ Fintype.card (Fin (2 * ell) × Fin (2 * ell) ×
      Fin (k / (2 * ell) + 1) × Fin (k / (2 * ell) + 1)) * Z *
      (q * k) ^ (24 * ell + 4 * (k / ell))) :
    let D := (q * k) ^ (18 * ell + 2 * (k / ell))
    N ≤ D ^ 2 := by
  have hpos : 0 < q * k := Nat.mul_pos (by omega) (by omega)
  change N ≤ ((q * k) ^ (18 * ell + 2 * (k / ell))) ^ 2
  rw [← pow_mul]
  exact (crossing_grid_cardinality_absorption hq hk hell hZ hN).trans
    (Nat.pow_le_pow_right hpos (by omega))

end TNLean.MPS.AreaLaw

end TwoWindowFamilyCardinality

open ManyBody (interval)
open Matrix QuantumCircuit WordMultiplicity
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

namespace TwoWindowCore

variable {L q ell a b B k χ : ℕ} {S : TwoWindowCore L q ell a b B}

/-- A finite family `W` of operators on `[a + ell, b + ell + 1)` that represents every polynomial
of degree at most `k` in the two-window Hamiltonian, whatever the exterior operators: it has at
most `D ^ 2` members, where `D = (q * k) ^ (18 * ell + 2 * (k / ell))`, and each of them has
open-boundary bond at most `χ`. The family does not depend on the exterior operators or on the
polynomial. ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
structure IsPolynomialFamily (S : TwoWindowCore L q ell a b B) (k χ : ℕ) {ι : Type*} [Fintype ι]
    (W : ι → Matrix (interval L (a + ell) (b + ell + 1) → Fin q)
      (interval L (a + ell) (b + ell + 1) → Fin q) ℂ) : Prop where
  /-- The number of members. -/
  card_le : Fintype.card ι ≤ ((q * k) ^ (18 * ell + 2 * (k / ell))) ^ 2
  /-- The open-boundary bond of the members. -/
  isIntervalMPO : ∀ r, IsIntervalMPO S.target_bounds.1 S.target_bounds.2 q χ (W r)
  /-- The representation of the polynomials. -/
  isMiddleCombination : ∀ PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
    ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
    ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
    ∀ P : Polynomial ℂ, P.natDegree ≤ k →
      IsMiddleCombination _ W (Polynomial.aeval (∑ t, S.family PL PR t) P)

namespace IsPolynomialFamily

variable {ι : Type*} [Fintype ι]
  {W : ι → Matrix (interval L (a + ell) (b + ell + 1) → Fin q)
    (interval L (a + ell) (b + ell + 1) → Fin q) ℂ}

/-- A polynomial family represents every combination of the powers of degree at most `k`.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem sum_smul_pow (hW : S.IsPolynomialFamily k χ W)
    {PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hPL : ManyBody.IsSupportedOn PL (interval L 0 (a + 1)))
    (hPR : ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L)) (c : Fin (k + 1) → ℂ) :
    IsMiddleCombination _ W (∑ r : Fin (k + 1), c r • (∑ t, S.family PL PR t) ^ r.val) := by
  have h := hW.isMiddleCombination PL PR hPL hPR
    (∑ r : Fin (k + 1), Polynomial.C (c r) * Polynomial.X ^ r.val)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ r.isLt))
  simpa only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    ← Algebra.smul_def] using h

/-- Relabelling the members by a bijection gives a polynomial family. -/
theorem comp_equiv (hW : S.IsPolynomialFamily k χ W) {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    S.IsPolynomialFamily k χ (W ∘ e) :=
  ⟨(Fintype.card_congr e).trans_le hW.card_le, fun r ↦ hW.isIntervalMPO (e r),
    fun PL PR hPL hPR P hP ↦ (hW.isMiddleCombination PL PR hPL hPR P hP).comp_equiv e⟩

/-- Every member of a polynomial family is the trace of a site-dependent matrix product operator
with virtual dimension `χ` and identity closing matrix. Supporting explicit trace algebra for ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem exists_traceChainOperator (hW : S.IsPolynomialFamily k χ W) (hχ : 1 ≤ χ) (r : ι) :
    let eJ := intervalShiftOrderIso S.target_bounds.1 S.target_bounds.2
    ∃ A : Fin ((b + ell + 1) - (a + ell)) → MPOTensor q χ,
      (W r).submatrix (fun σ v ↦ σ (eJ.symm v)) (fun σ v ↦ σ (eJ.symm v)) =
        MPOTensor.traceChainOperator A 1 :=
  MPOTensor.exists_traceChainOperator_of_isOpenMPS_paired
    (by have h := S.windows_le; omega) hχ _ (hW.isIntervalMPO r)

end IsPolynomialFamily

end TwoWindowCore

/-- The polynomials in the whole-chain operator have a common family of middle operators, chosen
before the supported exterior pair and the polynomial. Its members are the matrices `V v u r`, for a
crossing position and low-frequency pair `v` and a sampling node `u`, read on the selected interval
and moved to `[a + ell, b + ell + 1)`. Scalar recovery expresses a polynomial by the coefficients
that these matrices represent. Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1311–1333, with open-boundary bond `(B + 2) ^ k`. -/
theorem exists_common_physical_polynomial_mpo_family {L q ell a b B k : ℕ}
    (S : TwoWindowCore L q ell a b B) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    let hE := fun v : crossingFrequencyIndex ell k ↦
      selected_middle_fixed_interval_bounds S.windows_le S.right_le v.1 v.2.1
    ∃ (n : crossingFrequencyIndex ell k → Fin ((k + 1) ^ (4 * ell + 1)) → ℕ)
      (V : (v : crossingFrequencyIndex ell k) → (u : Fin ((k + 1) ^ (4 * ell + 1))) →
        Fin (n v u) → Matrix (Fin ((b + v.2.1.val + 1) - (a + v.1.val + 1)) → Fin q)
          (Fin ((b + v.2.1.val + 1) - (a + v.1.val + 1)) → Fin q) ℂ),
      S.IsPolynomialFamily k ((B + 2) ^ k)
        (fun r : Σ v : crossingFrequencyIndex ell k, Σ u,
            TransferIndex q (interval L (a + v.1.val + 1) (b + v.2.1.val + 1))
              (interval L (a + ell) (b + ell + 1)) (Fin (n v u)) ↦
          transferredFamily (hE r.1).1 (hE r.1).2.1 _ (V r.1) r.2) := by
  classical
  intro hE
  have hell := S.one_le
  obtain ⟨z, gamma, hrecovery⟩ := exists_global_two_window_polynomial_recovery
    (R := Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ell k hell
  choose n V hcard hW hdecomp using fun v : crossingFrequencyIndex ell k ↦
    exists_common_fixed_middle_grid_mpo_family S v.1 v.2.1 (by omega) (z v) k
      v.2.2.1.val v.2.2.2.val
  refine ⟨n, V, ?_, fun r ↦ hW r.1 r.2, fun PL PR hPL hPR P hP ↦ ?_⟩
  · refine crossing_grid_cardinality_le_square hq hk hell
      (Z := Fintype.card (Fin ((k + 1) ^ (4 * ell + 1)))) ?_ ?_
    · simpa only [Fintype.card_fin] using
        Nat.pow_le_pow_right (Nat.succ_pos k) (by omega : 4 * ell + 1 ≤ 4 * ell + 3)
    · rw [Fintype.card_sigma, mul_assoc]
      refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ ↦ (hcard v).trans ?_).trans_eq
        (smul_eq_mul _ _)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (actual_common_fixed_middle_mpo_card_low_frequency_le
        S.windows_le S.right_le v.1 v.2.1 hq hk (Nat.le_of_lt_succ v.2.2.1.isLt)
        (Nat.le_of_lt_succ v.2.2.2.isLt) le_rfl)
  · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range,
      hrecovery (S.family PL PR) fun r ↦ P.coeff r.val]
    exact .sum_sigma fun v ↦ hdecomp v PL PR hPL hPR fun u r ↦ P.coeff r.val * gamma v u

/-- A common family of middle operators numbered by `Fin N`, with open-boundary bond at most
`(B + 2) ^ k`, represents every polynomial of degree at most `k` in the whole-chain operator,
uniformly in the supported exterior operators. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333. -/
theorem exists_common_physical_aeval_mpo_family_fin {L q ell a b B k : ℕ}
    (S : TwoWindowCore L q ell a b B) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ∃ (N : ℕ) (W : Fin N → Matrix (interval L (a + ell) (b + ell + 1) → Fin q)
      (interval L (a + ell) (b + ell + 1) → Fin q) ℂ),
      S.IsPolynomialFamily k ((B + 2) ^ k) W := by
  classical
  obtain ⟨n, V, hW⟩ := exists_common_physical_polynomial_mpo_family S hq hk
  exact ⟨_, _, hW.comp_equiv (Fintype.equivFin _).symm⟩

end TNLean.MPS.AreaLaw

end
