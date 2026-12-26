/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.CompressedEnergy
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.RegionalEnergyRecursion

/-!
# Integer energy estimates along the merge tree

The energy estimates of the merge tree of ALVV, arXiv:1602.08828v2, Figure `fig:algo1`
(lines 1620–1645) need only be accurate to a constant. Here they are integers: at a merge, with `e`
the sum of the estimates of the two halves, `Z` the operator that `Generate` returns for `e`, and
`y` the least energy of `Z` on the candidate space computed to accuracy `1 / 2`, the new estimate
is `⌊e - 10 + y⌋`. It lies between `ε_M - 2` and `ε_M + 5`, where `ε_M` is the least energy of the
interval. The sum of two such estimates is within `10` of the energy of the union, which is what
the next step requires.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.IsIntegerEnergyEstimate`

## Main results

* `TNLean.MPS.AreaLaw.ALVV.IsIntegerEnergyEstimate.abs_regionalEnergy_sub_add_le`
* `TNLean.MPS.AreaLaw.ALVV.IsRegionalEnergyOperator.isIntegerEnergyEstimate_floor`
-/

@[expose] public section

open ManyBody (interval)
open Matrix
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

variable {L q l m r : ℕ} [NeZero q]

/-- The integer `e` lies between `ε_M - 2` and `ε_M + 5`, where `ε_M` is the least energy of the
interval `M = [l, r)`. Supporting ALVV, arXiv:1602.08828v2, proof of `t:alg1`, lines 1793–1807. -/
def IsIntegerEnergyEstimate (hlr : l ≤ r) (hrL : r ≤ L) {Φ : ManyBody.BondInteraction L q}
    (h0 : ∀ i, 0 ≤ Φ.term i) (e : ℤ) : Prop :=
  regionalEnergy hlr hrL h0 - 2 < e ∧ (e : ℝ) < regionalEnergy hlr hrL h0 + 5

/-- The estimate `0` of an interval of at most one site. -/
theorem isIntegerEnergyEstimate_zero (hlr : l ≤ r) (hrL : r ≤ L) (hr : r ≤ l + 1)
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) :
    IsIntegerEnergyEstimate hlr hrL h0 0 := by
  rw [IsIntegerEnergyEstimate, regionalEnergy_eq_zero hlr hrL hr h0]
  norm_num

/-- The sum of the estimates of two adjacent intervals is within `10` of the energy of their
union. ALVV, arXiv:1602.08828v2, proof of `t:alg1`, lines 1793–1807. -/
theorem IsIntegerEnergyEstimate.abs_regionalEnergy_sub_add_le (hlm : l ≤ m) (hmr : m ≤ r)
    (hrL : r ≤ L) {Φ : ManyBody.BondInteraction L q} {h0 : ∀ i, 0 ≤ Φ.term i}
    (h1 : ∀ i, Φ.term i ≤ 1) {e₁ e₂ : ℤ}
    (he₁ : IsIntegerEnergyEstimate hlm (hmr.trans hrL) h0 e₁)
    (he₂ : IsIntegerEnergyEstimate hmr hrL h0 e₂) :
    |regionalEnergy (hlm.trans hmr) hrL h0 - ((e₁ + e₂ : ℤ) : ℝ)| ≤ 10 := by
  obtain ⟨hlo, hhi⟩ := regionalEnergy_add_le hlm hmr hrL h0 h1
  obtain ⟨a1, a2⟩ := he₁
  obtain ⟨b1, b2⟩ := he₂
  rw [abs_le]
  push_cast
  constructor <;> linarith only [hlo, hhi, a1, a2, b1, b2]

/-- **The new estimate.** Let `|ε_M - e| ≤ 10`, let `Z` be an operator reading off the energy of
`M` from `e`, let `V` be `1 / 1000`-viable for the ground space of the whole chain, and let `y` be
within `1 / 2` of the least energy of `Z` on `V`. Then `⌊e - 10 + y⌋` is an integer estimate of the
energy of `M`. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1631–1632, and the proof of
`t:alg1`, lines 1793–1807. -/
theorem IsRegionalEnergyOperator.isIntegerEnergyEstimate_floor {hlr : l ≤ r} {hrL : r ≤ L}
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {e : ℤ} {Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ}
    (hZ : IsRegionalEnergyOperator hlr hrL Φ e Z)
    (hest : |regionalEnergy hlr hrL h0 - e| ≤ 10)
    (V : Submodule ℂ (EuclideanSpace ℂ (interval L l r → Fin q)))
    (hV : let hH : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
      Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L l r} → Fin q)) (1 / 1000) V
        (G.map (Entropy.regionTensorCoordinates q (interval L l r)).toLinearEquiv.toLinearMap))
    {y : ℝ} (hy : V ≠ ⊥ → |y - V.leastCompressedEnergy
      (toEuclideanCLM (𝕜 := ℂ) (n := interval L l r → Fin q) (onInterval hlr hrL Z))| ≤ 1 / 2) :
    IsIntegerEnergyEstimate hlr hrL h0 ⌊(e : ℝ) - 10 + y⌋ := by
  obtain ⟨n, hn, hlo, hhi⟩ := hZ.exists_compressed_energy h0 h1 hest (by norm_num) le_rfl V hV
  have hne : V ≠ ⊥ := by
    rintro rfl
    simp at hn
  have hy' := abs_le.mp (hy hne)
  have hlam := V.eigenvalues_last_eq_leastCompressedEnergy
    (A := toEuclideanCLM (𝕜 := ℂ) (n := interval L l r → Fin q) (onInterval hlr hrL Z))
    (isSymmetric_toEuclideanLin_iff.mpr
      (ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q)
        (intervalShiftOrderIso hlr hrL).toEquiv.toEmbedding hZ.isHermitian)) hn
  rw [← hlam] at hy'
  have h1' := Int.floor_le ((e : ℝ) - 10 + y)
  have h2' := Int.lt_floor_add_one ((e : ℝ) - 10 + y)
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (sub_le_iff_le_add.mpr h2'.le)
    linarith! only [hlo, hy'.1]
  · refine lt_of_le_of_lt h1' ?_
    linarith! only [hhi, hy'.2]

end TNLean.MPS.AreaLaw.ALVV
