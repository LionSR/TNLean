/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Filter.Prefix
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.Entropy.Surprisal.TailRadiusWeights
import QICLean.ManyBody.Entropy.Filter.BufferDiscount
import QICLean.Algebra.Hermitian.HermitianPartSum

/-!
# The buffered discount with uniform shell weights

Let `X ⊆ D 0 ⊆ D 1 ⊆ …` be nested regions of a finite set of sites, let `Z` contain
`D 0, …, D (m - 1)`, and give each of these `m` regions the weight `2/m`. For a gapped ground
vector of a sum of local terms, `2 (S(Z) - S(Z \ X)) ≤ S(X) + 4096 e (J/Δ) B / m - m log (1 - E/Δ)`,
where `B` bounds the logarithmic cut budgets of the regions and `E < Δ` bounds the energy of the
maximizing filter prefixes. The chain and the strip differ only in their regions and in the bound
on `E`.

## Main results

* `prefixEnergyLE_uniform_quadratic`, `prefixEnergyLE_uniform_logarithmic`: the energy bounds
  `4 κ W / m` and `32 e W / m` from a bound `W` on the sums over the split supports of one region.
* `two_mul_condEntropy_le_of_uniform_shells`: the discount for an energy bound `E < Δ`.
* `two_mul_condEntropy_le_of_uniform_shells_half`: the discount for `E ≤ Δ / 2`, with overlap loss
  `m log 2`.

## References

* TNLean note, *A one-dimensional area law and matrix product state approximation from a global
  gap* (`gapped-2d-notes/one_dimensional_area_law_and_mps`), Lemma 4.2 (`lem:buffer`) and
  Remark 6.3 (`rem:sharper`).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {ι : Type*} [Fintype ι]
  {D : ℕ → Finset V} {m : ℕ} {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
  {h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {S : ι → Finset V} {J Δ E₀ : ℝ}

private theorem sum_uniform_le {κ W : ℝ} {F : ℕ → ℝ} (hm : 0 < m) (hκ : 0 ≤ κ)
    (hF : ∀ j < m, F j ≤ W) :
    ∑ j ∈ Finset.range m, κ * (2 / (m : ℝ)) ^ 2 * F j ≤ 4 * κ * W / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc _ ≤ ∑ _j ∈ Finset.range m, κ * (2 / (m : ℝ)) ^ 2 * W :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hF j (Finset.mem_range.mp hj)) (by positivity)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring

/-- The squared-dimension energy bound with uniform weights: if the split supports of each of the
first `m` regions have `∑ d_i² J ≤ W`, the maximizing prefixes have energy at most `4 κ W / m`.
TNLean note, `eq:energy`. -/
theorem prefixEnergyLE_uniform_quadratic (hD : Monotone D) (hm : 2 ≤ m) (hΩ : ‖Ω‖ = 1)
    (hsupp : ∀ i, ManyBody.IsSupportedOn (h i) (S i)) (hherm : ∀ i, (h i).IsHermitian)
    (hnorm : ∀ i, ‖h i‖ ≤ J)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ D j) ∧ ∃ v ∈ S i, v ∉ D j) →
      ((∃ v ∈ S i, v ∈ D j') ∧ ∃ v ∈ S i, v ∉ D j') → j = j')
    (hspan : groundSpace (∑ i, h i) E₀ = Submodule.span ℂ {Ω}) {κ W : ℝ} (hκ : 1 ≤ κ)
    (hW : ∀ j < m, ∑ i ∈ ManyBody.crossingTerms S (D j),
      (Entropy.supportDim n (S i) : ℝ) ^ 2 * J ≤ W) :
    Entropy.PrefixEnergyLE D (fun _ ↦ 2 / m) Ω (∑ i, h i) E₀ (4 * κ * W / m) m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact Entropy.prefixEnergyLE_quadratic D (fun _ _ hij ↦ hD hij) _ (fun _ ↦ by positivity)
    (fun _ ↦ (div_le_one (by linarith)).mpr hm') (norm_ne_zero_iff.mp (by simp [hΩ])) h S hsupp
    hherm hnorm hsingle
    (ManyBody.mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω)) hκ
    (sum_uniform_le (by omega) (zero_le_one.trans hκ) hW)

/-- The logarithmic energy bound with uniform weights: if the split supports of each of the first
`m` regions have `∑ log² (e d_i) J ≤ W` and logarithmic cut budget at most `B`, with
`128 √((1 + J/Δ) B) ≤ m`, the maximizing prefixes have energy at most `32 e W / m`.
TNLean note, Remark 6.3 (`rem:sharper`). -/
theorem prefixEnergyLE_uniform_logarithmic (hD : Monotone D) (hm : 0 < m) (hΩ : ‖Ω‖ = 1)
    (hsupp : ∀ i, ManyBody.IsSupportedOn (h i) (S i)) (hherm : ∀ i, (h i).IsHermitian)
    (hnorm : ∀ i, ‖h i‖ ≤ J) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ D j) ∧ ∃ v ∈ S i, v ∉ D j) →
      ((∃ v ∈ S i, v ∈ D j') ∧ ∃ v ∈ S i, v ∉ D j') → j = j')
    (hspan : groundSpace (∑ i, h i) E₀ = Submodule.span ℂ {Ω}) {B W : ℝ}
    (hB : ∀ j < m, Entropy.cutLogBudget (ManyBody.crossingTerms S (D j))
      (Entropy.supportDim n ∘ S) ≤ B)
    (hmT : 128 * Real.sqrt ((1 + J / Δ) * B) ≤ m)
    (hW : ∀ j < m, ∑ i ∈ ManyBody.crossingTerms S (D j),
      Real.log (Real.exp 1 * Entropy.supportDim n (S i)) ^ 2 * J ≤ W) :
    Entropy.PrefixEnergyLE D (fun _ ↦ 2 / m) Ω (∑ i, h i) E₀ (32 * Real.exp 1 * W / m) m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine Entropy.prefixEnergyLE_logarithmic D (fun _ _ hij ↦ hD hij) _ (fun _ ↦ by positivity)
    (norm_ne_zero_iff.mp (by simp [hΩ])) h S hsupp hherm hnorm hsingle
    (ManyBody.mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω))
    ((sum_uniform_le hm (by positivity) hW).trans_eq (by ring)) fun j hj i hi ↦ ?_
  have hℓ : Real.log (Real.exp 1 * Entropy.supportDim n (S i)) ≤ Real.sqrt ((1 + J / Δ) * B) := by
    have hϑ : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
    have h1 := (Entropy.one_le_cutLogBudget _ _).trans (hB j hj)
    refine Real.le_sqrt_of_sq_le ((Entropy.log_sq_le_cutLogBudget
      (dim := Entropy.supportDim n ∘ S) hi).trans ((hB j hj).trans ?_))
    nlinarith only [hϑ, h1]
  rw [show 2 * (2 / (m : ℝ)) * Real.log (Real.exp 1 * Entropy.supportDim n (S i)) =
    4 * Real.log (Real.exp 1 * Entropy.supportDim n (S i)) / m by ring, div_le_one hm']
  linarith only [hℓ, hmT, Real.sqrt_nonneg ((1 + J / Δ) * B)]

/-- **The buffered discount with uniform shell weights.** Let `X ⊆ D 0 ⊆ D 1 ⊆ …` be nested
regions, the first `m` of them contained in `Z` and of logarithmic cut budget at most `B`, where
`4 ≤ m` and `128 √((1 + J/Δ) B) ≤ m`. If the maximizing prefixes of a gapped ground vector have
energy at most `E < Δ`, then
`2 (S(Z) - S(Z \ X)) ≤ S(X) + 4096 e (J/Δ) B / m - m log (1 - E/Δ)`.
TNLean note, Lemma 4.2 (`lem:buffer`). -/
theorem two_mul_condEntropy_le_of_uniform_shells {X Z : Finset V} (hD : Monotone D)
    (hXD : ∀ j, X ⊆ D j) (hDZ : ∀ j < m, D j ⊆ Z) (hm : 4 ≤ m) (hΩ : ‖Ω‖ = 1)
    (hsupp : ∀ i, ManyBody.IsSupportedOn (h i) (S i)) (hherm : ∀ i, (h i).IsHermitian)
    (hnorm : ∀ i, ‖h i‖ ≤ J) (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hgap : IsGapped (∑ i, h i) E₀ Δ)
    (hspan : groundSpace (∑ i, h i) E₀ = Submodule.span ℂ {Ω}) {B : ℝ}
    (hB : ∀ j < m, Entropy.cutLogBudget (ManyBody.crossingTerms S (D j))
      (Entropy.supportDim n ∘ S) ≤ B)
    (hmT : 128 * Real.sqrt ((1 + J / Δ) * B) ≤ m) {E : ℝ} (hEΔ : E < Δ)
    (hE : Entropy.PrefixEnergyLE D (fun _ ↦ 2 / m) Ω (∑ i, h i) E₀ E m) :
    2 * (ManyBody.regionEntropy Ω (X ∪ Z \ X) - ManyBody.regionEntropy Ω (Z \ X)) ≤
      ManyBody.regionEntropy Ω X + 4096 * Real.exp 1 * (J / Δ) * B / m -
        m * Real.log (1 - E / Δ) := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0 : ℝ) < m := by linarith only [hm4]
  have hϑ : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
  have hU : ∀ j, X ∪ D j \ X = D j := fun j ↦ Finset.union_sdiff_of_subset (hXD j)
  have key := Entropy.two_mul_condEntropy_le_of_prefixEnergyLE X (fun j ↦ D j \ X)
    (fun _ _ hij ↦ Finset.sdiff_subset_sdiff (hD hij) le_rfl) (fun _ ↦ Finset.disjoint_sdiff)
    (fun _ ↦ 2 / m) (fun _ ↦ by positivity)
    (fun _ ↦ by simpa only [mul_one] using Entropy.harmonic_weight_le_half hm4 (le_refl (1 : ℝ)))
    hΩ h S hsupp hherm hJ hnorm hΔ
    (ManyBody.mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω))
    (hgap.posSemidef_sub_smul_one (Matrix.isHermitian_sum _ fun i _ ↦ hherm i) hΩ hspan) hEΔ
    (by simpa only [hU] using hE)
    (fun j hj ↦ by
      have h1 := Entropy.harmonic_weight_ratio_le hm4 (le_refl (1 : ℝ))
      have h2 := Entropy.le_tailRadius_of_le (c := 1) hmT hm' le_rfl hϑ
        (Entropy.one_le_cutLogBudget _ _) (by simpa only [mul_one] using hB j hj)
      simpa only [mul_one, hU] using h1.trans h2)
    (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
    (Finset.disjoint_sdiff (t := Z))
    (fun j hj ↦ Finset.sdiff_subset_sdiff (hDZ j hj) le_rfl)
  have herr := sum_uniform_le (κ := 1024 * Real.exp 1 * (J / Δ)) (by omega : 0 < m)
    (by positivity) hB
  simp only [hU] at key
  refine key.trans (sub_le_sub_right (add_le_add_right ?_ _) _)
  calc _ = _ := Finset.sum_congr rfl fun j _ ↦ by simp only [ManyBody.cutLogBudget]; ring
    _ ≤ _ := herr
    _ = _ := by ring

/-- The uniform-shell discount when the energy is at most half the gap: the overlap loss is at
most `m log 2`. -/
theorem two_mul_condEntropy_le_of_uniform_shells_half {X Z : Finset V} (hD : Monotone D)
    (hXD : ∀ j, X ⊆ D j) (hDZ : ∀ j < m, D j ⊆ Z) (hm : 4 ≤ m) (hΩ : ‖Ω‖ = 1)
    (hsupp : ∀ i, ManyBody.IsSupportedOn (h i) (S i)) (hherm : ∀ i, (h i).IsHermitian)
    (hnorm : ∀ i, ‖h i‖ ≤ J) (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hgap : IsGapped (∑ i, h i) E₀ Δ)
    (hspan : groundSpace (∑ i, h i) E₀ = Submodule.span ℂ {Ω}) {B : ℝ}
    (hB : ∀ j < m, Entropy.cutLogBudget (ManyBody.crossingTerms S (D j))
      (Entropy.supportDim n ∘ S) ≤ B)
    (hmT : 128 * Real.sqrt ((1 + J / Δ) * B) ≤ m) {E : ℝ} (hEΔ : E ≤ Δ / 2)
    (hE : Entropy.PrefixEnergyLE D (fun _ ↦ 2 / m) Ω (∑ i, h i) E₀ E m) :
    2 * (ManyBody.regionEntropy Ω (X ∪ Z \ X) - ManyBody.regionEntropy Ω (Z \ X)) ≤
      ManyBody.regionEntropy Ω X +
        (4096 * Real.exp 1 * (J / Δ) * B / m + m * Real.log 2) := by
  have key := two_mul_condEntropy_le_of_uniform_shells hD hXD hDZ hm hΩ hsupp hherm hnorm hJ hΔ
    hgap hspan hB hmT (hEΔ.trans_lt (half_lt_self hΔ)) hE
  have h2 : (2 : ℝ)⁻¹ ≤ 1 - E / Δ := by
    have := (div_le_iff₀ hΔ).mpr (hEΔ.trans_eq (div_eq_inv_mul Δ 2))
    linarith only [this]
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h2) (Nat.cast_nonneg m)
  rw [Real.log_inv] at hlog
  linarith only [key, hlog]

end TNLean.MPS.AreaLaw
