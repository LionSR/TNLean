/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.LinearAlgebra.Vandermonde
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedBlocksNormalized
import TNLean.MPS.CanonicalForm.BNTPresentation.SectorBlocking
import TNLean.MPS.FundamentalTheorem.Sectors.FundamentalCoord

/-!
# Finite-range power-sum comparison and normalized BNT matching

Closes the proportional and equal-MPV comparison on line-246 normalized
basis-of-normal-tensors (BNT) canonical forms using finite-range power-sum
identities and weight-modulus rigidity, without convergence or nonzero-limit
hypotheses.

## Main results

* `MPSTensor.matched_sector_weight_equiv_of_finite_range`,
  `MPSTensor.SectorBNTCopyWeightMatching.of_finite_range_coeff_identity`:
  copy-weight matching over `1 ≤ N ≤ max (P.copies j₀) (Q.copies k₀)`
  (arXiv:1606.00608, Appendix A, lines 1155--1163 and 1184--1188).
* `MPSTensor.matched_sector_weight_equiv_of_shifted_finite_range`,
  `MPSTensor.SectorBNTCopyWeightMatching.of_shifted_finite_range_coeff_identity`:
  copy-weight matching over `N₀ + 1 ≤ N ≤ N₀ + P.copies j₀ + Q.copies k₀`
  past any linear-independence threshold `N₀`.
* `MPSTensor.single_length_coeff_identity_of_linearIndependent`,
  `MPSTensor.single_witness_weight_pow_eq_of_copies_eq_one`: fixed-length
  coefficient extraction and the one-copy (`copies = 1`) root-of-unity weight
  identity at a single witness length `N₀`, valid even when `‖μ‖ < 1`.
* `MPSTensor.norm_scale_eq_one_of_normalized_matched_weights`: line-246
  weight normalization (`‖μ‖ ≤ 1` with unit witness) forces unit modulus for
  any common scalar ratio across matched copy weights.
* `MPSTensor.exists_common_blocking_normalized_isLeftCanonicalBNTPresentation_pair`,
  `MPSTensor.normalized_bnt_proportional_comparison_afterBlocking`,
  `MPSTensor.normalized_bnt_geometric_proportional_comparison`,
  `MPSTensor.normalized_bnt_geometric_proportional_comparison_afterBlocking`,
  `MPSTensor.normalized_bnt_equal_comparison_afterBlocking`: two-sided line-246
  normalized comparisons after common blocking, forcing `m_A = m_B` and a
  global unitary gauge `U * P.toTensor i * Uᴴ = Q.toTensor i` under
  `SameMPV₂Pos A B`.

**Local fix (nonzero coefficients):** `SectorDecomposition` retains only nonzero
copy weights; see
`https://sirui-lu.com/QICLean/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.pdf`
(pointer in `docs/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.tex`).

## References

* arXiv:1606.00608 (`Papers/1606.00608/MPDO-22-12-17-2.tex`): lines 237--246,
  349--361, 1155--1163, 1167--1199.
* `docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`.
* `docs/paper-gaps/cpsv16_proportional_length_scalar_gap.tex`.
-/

open MPTensor

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

section FiniteRangePowerSum

variable {α : Type*}

/-- Equal power sums of two finite nonzero complex families across `m + n`
consecutive shifted exponents `N₀ + 1 ≤ N ≤ N₀ + m + n` force their weight
multisets to coincide via a Vandermonde system on the `q ≤ m + n` distinct
nonzero values (arXiv:1606.00608, Appendix A, lines 1155--1163). -/
private lemma multiset_eq_of_shifted_finite_range_sum_pow_eq
    {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) (N₀ : ℕ)
    (hPow : ∀ N : ℕ, N₀ + 1 ≤ N → N ≤ N₀ + m + n →
      (∑ i : Fin m, a i ^ N) = ∑ j : Fin n, b j ^ N) :
    (Finset.univ : Finset (Fin m)).val.map a =
      (Finset.univ : Finset (Fin n)).val.map b := by
  classical
  set Λ : Multiset ℂ := (Finset.univ : Finset (Fin m)).val.map a with hΛ
  set Λ' : Multiset ℂ := (Finset.univ : Finset (Fin n)).val.map b with hΛ'
  set S : Finset ℂ := Λ.toFinset ∪ Λ'.toFinset with hS
  have hScard : S.card ≤ m + n := by
    calc S.card ≤ Λ.toFinset.card + Λ'.toFinset.card := Finset.card_union_le _ _
      _ ≤ Λ.card + Λ'.card :=
        Nat.add_le_add (Multiset.toFinset_card_le Λ) (Multiset.toFinset_card_le Λ')
      _ = m + n := by simp [hΛ, hΛ']
  have hx0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h0; subst h0
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx) with ⟨i, -, hi⟩; exact ha i hi
    · rcases Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx) with ⟨j, -, hj⟩; exact hb j hj
  have hSumOver : ∀ (M : Multiset ℂ), M.toFinset ⊆ S → ∀ N : ℕ,
      (M.map (· ^ N)).sum = ∑ x ∈ S, (M.count x : ℂ) * x ^ N := fun M hsub N => by
    rw [Finset.sum_multiset_map_count M (fun x => x ^ N), ← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun x _ => by rw [nsmul_eq_mul]
    · intro x _ hx
      rw [Multiset.count_eq_zero_of_notMem fun hm => hx (Multiset.mem_toFinset.mpr hm)]; simp
  set diff : ℂ → ℂ := fun x => (Λ.count x : ℂ) - (Λ'.count x : ℂ) with hdiff
  have hDiffZero : ∀ N : ℕ, N₀ + 1 ≤ N → N ≤ N₀ + m + n → ∑ x ∈ S, diff x * x ^ N = 0 := by
    intro N hN1 hN2
    have hsplit : ∑ x ∈ S, diff x * x ^ N =
        (∑ x ∈ S, (Λ.count x : ℂ) * x ^ N) - ∑ x ∈ S, (Λ'.count x : ℂ) * x ^ N := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by rw [hdiff]; ring
    rw [hsplit, ← hSumOver Λ Finset.subset_union_left N,
      ← hSumOver Λ' Finset.subset_union_right N, hΛ, hΛ', Multiset.map_map, Multiset.map_map]
    change (∑ i : Fin m, a i ^ N) - (∑ j : Fin n, b j ^ N) = 0
    rw [hPow N hN1 hN2, sub_self]
  set q := Fintype.card {x // x ∈ S} with hq
  have hq_le : q ≤ m + n := by simpa [hq, Fintype.card_coe] using hScard
  set eqv : {x // x ∈ S} ≃ Fin q := Fintype.equivFin {x // x ∈ S}
  set e : Fin q → ℂ := fun j => (eqv.symm j : ℂ) with he
  have he_inj : Function.Injective e := fun _ _ h => eqv.symm.injective (Subtype.ext h)
  set v : Fin q → ℂ := fun j => diff (e j) * (e j) ^ (N₀ + 1) with hv
  have hvzero : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero he_inj fun i => by
    have hcomp : ∑ j : Fin q, v j * (e j) ^ (i : ℕ) =
        ∑ j : Fin q, diff (e j) * (e j) ^ (N₀ + 1 + i) :=
      Finset.sum_congr rfl fun j _ => by rw [hv]; ring
    rw [hcomp]; simp only [he]
    rw [Equiv.sum_comp eqv.symm
      (fun y : {x // x ∈ S} => diff (y : ℂ) * (y : ℂ) ^ (N₀ + 1 + i))]
    have hsum := Finset.sum_attach S (fun x => diff x * x ^ (N₀ + 1 + i))
    exact (by simpa using hsum : _ = _).trans
      (hDiffZero (N₀ + 1 + i) (by omega) (by have hi := i.isLt; omega))
  have hdiff0 : ∀ x ∈ S, diff x = 0 := fun x hx => by
    let j : Fin q := eqv ⟨x, hx⟩
    have hj : e j = x := by simp [he, j]
    have hvj : v j = 0 := by rw [hvzero]; rfl
    simp only [hv, hj] at hvj
    exact (mul_eq_zero.mp hvj).resolve_right (pow_ne_zero (N₀ + 1) (hx0 x hx))
  ext x
  by_cases hxS : x ∈ S
  · have hcast : (Λ.count x : ℂ) = (Λ'.count x : ℂ) := sub_eq_zero.mp (hdiff0 x hxS)
    exact_mod_cast hcast
  · rw [Multiset.count_eq_zero_of_notMem fun h =>
        hxS (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h)),
      Multiset.count_eq_zero_of_notMem fun h =>
        hxS (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))]

/-- Convert equality of matched-sector weight multisets into an explicit copy
bijection satisfying `Q.weight k₀ (τ q) = ζ⁻¹ * P.weight j₀ q`. -/
private lemma matched_sector_weight_equiv_of_multiset_eq [Finite α]
    {P Q : SectorDecomposition α}
    (j₀ : Fin P.basisCount) (k₀ : Fin Q.basisCount) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hMult : (Finset.univ : Finset (Fin (P.copies j₀))).val.map (P.weight j₀) =
      (Finset.univ : Finset (Fin (Q.copies k₀))).val.map (fun q => ζ * Q.weight k₀ q)) :
    ∃ (_hCopies : P.copies j₀ = Q.copies k₀)
      (τ : Fin (P.copies j₀) ≃ Fin (Q.copies k₀)),
      ∀ q : Fin (P.copies j₀), Q.weight k₀ (τ q) = ζ⁻¹ * P.weight j₀ q := by
  refine matched_sector_weight_equiv (P := P) (Q := Q) j₀ k₀ ζ hζ (N₀ := 0) fun N _ => ?_
  have hP : P.coeff N j₀ =
      (((Finset.univ : Finset (Fin (P.copies j₀))).val.map (P.weight j₀)).map (· ^ N)).sum := by
    rw [P.coeff_eq_sum_weight_pow, Multiset.map_map]; rfl
  have hQ : ζ ^ N * Q.coeff N k₀ =
      (((Finset.univ : Finset (Fin (Q.copies k₀))).val.map
        (fun q => ζ * Q.weight k₀ q)).map (· ^ N)).sum := by
    rw [Q.coeff_eq_sum_weight_pow, Finset.mul_sum, Multiset.map_map]
    change ∑ q : Fin (Q.copies k₀), ζ ^ N * Q.weight k₀ q ^ N =
      ∑ q : Fin (Q.copies k₀), (ζ * Q.weight k₀ q) ^ N
    exact Finset.sum_congr rfl fun q _ => (mul_pow ζ (Q.weight k₀ q) N).symm
  rw [hP, hQ, hMult]

/-- Rewrite `P.coeff N j₀ = ζ^N * Q.coeff N k₀` as equality of power sums. -/
private lemma sum_weight_pow_eq_of_coeff_eq
    {P Q : SectorDecomposition α}
    (j₀ : Fin P.basisCount) (k₀ : Fin Q.basisCount) (ζ : ℂ) {N : ℕ}
    (hN : P.coeff N j₀ = ζ ^ N * Q.coeff N k₀) :
    (∑ q : Fin (P.copies j₀), P.weight j₀ q ^ N) =
      ∑ q : Fin (Q.copies k₀), (ζ * Q.weight k₀ q) ^ N := by
  rw [← P.coeff_eq_sum_weight_pow, hN, Q.coeff_eq_sum_weight_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => (mul_pow ζ (Q.weight k₀ q) N).symm

/-- **Unshifted finite-range power-sum copy-weight matching.**

If `P.coeff N j₀ = ζ^N * Q.coeff N k₀` for `1 ≤ N ≤ max (P.copies j₀) (Q.copies k₀)`
with `ζ ≠ 0`, then `P.copies j₀ = Q.copies k₀` and a copy bijection
`τ : Fin (P.copies j₀) ≃ Fin (Q.copies k₀)` satisfies
`Q.weight k₀ (τ q) = ζ⁻¹ * P.weight j₀ q` (arXiv:1606.00608, Appendix A,
lines 1155--1163 and 1184--1188;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem matched_sector_weight_equiv_of_finite_range [Finite α]
    {P Q : SectorDecomposition α}
    (j₀ : Fin P.basisCount) (k₀ : Fin Q.basisCount) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hCoeff : ∀ N : ℕ, 1 ≤ N → N ≤ max (P.copies j₀) (Q.copies k₀) →
      P.coeff N j₀ = ζ ^ N * Q.coeff N k₀) :
    ∃ (_hCopies : P.copies j₀ = Q.copies k₀)
      (τ : Fin (P.copies j₀) ≃ Fin (Q.copies k₀)),
      ∀ q : Fin (P.copies j₀), Q.weight k₀ (τ q) = ζ⁻¹ * P.weight j₀ q :=
  matched_sector_weight_equiv_of_multiset_eq j₀ k₀ ζ hζ
    (Matrix.sum_pow_eq_implies_card_eq_and_multiset_eq_of_le_max_card
      (P.copies j₀) (Q.copies k₀) (P.weight j₀) (fun q => ζ * Q.weight k₀ q)
      (P.weight_ne_zero j₀) (fun q => mul_ne_zero hζ (Q.weight_ne_zero k₀ q))
      (fun N hN1 hN2 => sum_weight_pow_eq_of_coeff_eq j₀ k₀ ζ (hCoeff N hN1 hN2))).2

/-- **Shifted finite-range power-sum copy-weight matching.**

If `P.coeff N j₀ = ζ^N * Q.coeff N k₀` across `P.copies j₀ + Q.copies k₀`
consecutive witness lengths `N₀ + 1 ≤ N ≤ N₀ + P.copies j₀ + Q.copies k₀` past
any threshold `N₀`, with `ζ ≠ 0`, then `P.copies j₀ = Q.copies k₀` and a copy
bijection `τ : Fin (P.copies j₀) ≃ Fin (Q.copies k₀)` satisfies
`Q.weight k₀ (τ q) = ζ⁻¹ * P.weight j₀ q`.  No convergence or nonzero-limit
hypothesis is needed; when `N₀ ≥ 1`, `m + n` consecutive lengths is sharp
(e.g. `1^2 = (-1)^2` at `N = 2 = 1 + max 1 1`).  Source: arXiv:1606.00608,
Appendix A, lines 1155--1163 and 1184--1188;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`. -/
theorem matched_sector_weight_equiv_of_shifted_finite_range [Finite α]
    {P Q : SectorDecomposition α}
    (j₀ : Fin P.basisCount) (k₀ : Fin Q.basisCount) (ζ : ℂ) (hζ : ζ ≠ 0) (N₀ : ℕ)
    (hCoeff : ∀ N : ℕ, N₀ + 1 ≤ N → N ≤ N₀ + P.copies j₀ + Q.copies k₀ →
      P.coeff N j₀ = ζ ^ N * Q.coeff N k₀) :
    ∃ (_hCopies : P.copies j₀ = Q.copies k₀)
      (τ : Fin (P.copies j₀) ≃ Fin (Q.copies k₀)),
      ∀ q : Fin (P.copies j₀), Q.weight k₀ (τ q) = ζ⁻¹ * P.weight j₀ q :=
  matched_sector_weight_equiv_of_multiset_eq j₀ k₀ ζ hζ
    (multiset_eq_of_shifted_finite_range_sum_pow_eq
      (P.weight j₀) (fun q => ζ * Q.weight k₀ q)
      (P.weight_ne_zero j₀) (fun q => mul_ne_zero hζ (Q.weight_ne_zero k₀ q)) N₀
      (fun N hN1 hN2 => sum_weight_pow_eq_of_coeff_eq j₀ k₀ ζ (hCoeff N hN1 hN2)))

/-- **Copy-weight matching from unshifted finite-range power sums**
(`1 ≤ N ≤ max (P.copies (β k)) (Q.copies k)`; arXiv:1606.00608, Appendix A,
lines 1155--1163 and 1188). -/
noncomputable def SectorBNTCopyWeightMatching.of_finite_range_coeff_identity
    {d : ℕ} {P Q : SectorDecomposition (Fin d)}
    (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ)
    (hζ_ne : ∀ k : Fin Q.basisCount, ζ k ≠ 0)
    (hCoeff : ∀ k : Fin Q.basisCount, ∀ N : ℕ, 1 ≤ N →
      N ≤ max (P.copies (β k)) (Q.copies k) →
      P.coeff N (β k) = (ζ k) ^ N * Q.coeff N k) :
    SectorBNTCopyWeightMatching (P := P) (Q := Q) β ζ := by
  classical
  have hData := fun k =>
    matched_sector_weight_equiv_of_finite_range (β k) k (ζ k) (hζ_ne k) (hCoeff k)
  exact ⟨fun k => (hData k).choose_spec.choose.symm, fun k q => by
    simpa using (hData k).choose_spec.choose_spec ((hData k).choose_spec.choose.symm q)⟩

/-- **Copy-weight matching from shifted finite-range power sums**
(`N₀ + 1 ≤ N ≤ N₀ + P.copies (β k) + Q.copies k`; arXiv:1606.00608, Appendix A,
lines 1155--1163 and 1188;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
noncomputable def SectorBNTCopyWeightMatching.of_shifted_finite_range_coeff_identity
    {d : ℕ} {P Q : SectorDecomposition (Fin d)}
    (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ)
    (hζ_ne : ∀ k : Fin Q.basisCount, ζ k ≠ 0)
    (hCoeff : ∀ k : Fin Q.basisCount, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ + 1 ≤ N →
      N ≤ N₀ + P.copies (β k) + Q.copies k →
      P.coeff N (β k) = (ζ k) ^ N * Q.coeff N k) :
    SectorBNTCopyWeightMatching (P := P) (Q := Q) β ζ := by
  classical
  have hData : ∀ k : Fin Q.basisCount,
      ∃ (_hCopies : P.copies (β k) = Q.copies k)
        (τ : Fin (P.copies (β k)) ≃ Fin (Q.copies k)),
        ∀ q : Fin (P.copies (β k)), Q.weight k (τ q) = (ζ k)⁻¹ * P.weight (β k) q :=
    fun k => by
      obtain ⟨N₀, hN₀⟩ := hCoeff k
      exact matched_sector_weight_equiv_of_shifted_finite_range (β k) k (ζ k) (hζ_ne k) N₀ hN₀
  exact ⟨fun k => (hData k).choose_spec.choose.symm, fun k q => by
    simpa using (hData k).choose_spec.choose_spec ((hData k).choose_spec.choose.symm q)⟩

end FiniteRangePowerSum

section SingleWitnessComparison

variable {α : Type*}

/-- **Single-length matched-sector coefficient identity.**

At a single witness length `N₀` where the `P`-basis states are linearly
independent, `V^(N₀)(P) = c₀ · V^(N₀)(Q)` and
`V^(N₀)(Q_k) = (ζ_k)^N₀ · V^(N₀)(P_{β k})` yield
`P.coeff N₀ (β k) = c₀ * (ζ k)^N₀ * Q.coeff N₀ k` (arXiv:1606.00608, Appendix A,
lines 1187--1188;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem single_length_coeff_identity_of_linearIndependent [Finite α]
    {P Q : SectorDecomposition α}
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (ζ : Fin Q.basisCount → ℂ) (N₀ : ℕ) (c₀ : ℂ)
    (hLI : LinearIndependent ℂ (fun j : Fin P.basisCount => mpvState (α := α) (P.basis j) N₀))
    (hProp : ∀ σ : Fin N₀ → α, mpv P.toTensor σ = c₀ * mpv Q.toTensor σ)
    (hMpv : ∀ (k : Fin Q.basisCount) (σ : Fin N₀ → α),
      mpv (Q.basis k) σ = (ζ k) ^ N₀ * mpv (P.basis (β k)) σ)
    (k : Fin Q.basisCount) :
    P.coeff N₀ (β k) = c₀ * (ζ k) ^ N₀ * Q.coeff N₀ k := by
  have hStateEq : mpvState (α := α) P.toTensor N₀ = c₀ • mpvState (α := α) Q.toTensor N₀ :=
    PiLp.ext fun σ => by simpa [mpvState_apply, Pi.smul_apply, smul_eq_mul] using hProp σ
  have hQsubst :
      c₀ • (∑ l : Fin Q.basisCount, Q.coeff N₀ l • mpvState (α := α) (Q.basis l) N₀) =
        ∑ j : Fin P.basisCount,
          (c₀ * (ζ (β.symm j)) ^ N₀ * Q.coeff N₀ (β.symm j)) •
            mpvState (α := α) (P.basis j) N₀ := by
    rw [Finset.smul_sum]
    calc ∑ l : Fin Q.basisCount, c₀ • (Q.coeff N₀ l • mpvState (α := α) (Q.basis l) N₀)
        = ∑ l : Fin Q.basisCount,
            (c₀ * (ζ l) ^ N₀ * Q.coeff N₀ l) • mpvState (α := α) (P.basis (β l)) N₀ :=
          Finset.sum_congr rfl fun l _ => by
            have hSl : mpvState (α := α) (Q.basis l) N₀ =
                ((ζ l) ^ N₀) • mpvState (α := α) (P.basis (β l)) N₀ :=
              PiLp.ext fun σ => by simpa [mpvState_apply, smul_eq_mul] using hMpv l σ
            rw [hSl, smul_smul, smul_smul]; congr 1; ring
      _ = _ := Fintype.sum_equiv β _ _ fun l => by simp
  have hSumEq :
      (∑ j : Fin P.basisCount, P.coeff N₀ j • mpvState (α := α) (P.basis j) N₀) =
        ∑ j : Fin P.basisCount,
          (c₀ * (ζ (β.symm j)) ^ N₀ * Q.coeff N₀ (β.symm j)) •
            mpvState (α := α) (P.basis j) N₀ := by
    rw [← P.mpvState_toTensor_eq_sum_coeff N₀, hStateEq,
      Q.mpvState_toTensor_eq_sum_coeff N₀, hQsubst]
  have hDiff :
      ∑ j : Fin P.basisCount,
        (P.coeff N₀ j - c₀ * (ζ (β.symm j)) ^ N₀ * Q.coeff N₀ (β.symm j)) •
          mpvState (α := α) (P.basis j) N₀ = 0 := by
    simpa [Finset.sum_sub_distrib, sub_smul] using sub_eq_zero.mpr hSumEq
  simpa using sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hLI _ hDiff (β k))

/-- **Single-witness-length strict-weight specialization (`copies = 1`).**

When every sector of `P, Q` has `copies = 1` and `V^(N₀)(P) = c^N₀ · V^(N₀)(Q)`
at a single linear-independence witness length `N₀`, every matched sector
satisfies `(μ_{β k})^N₀ = (c · ζ_k · ν_k)^N₀`, fixing `μ_{β k}` up to an
`N₀`-th root of unity when `c ≠ 0` and `ζ_k ≠ 0`.  Valid without convergence or
nonzero-limit hypotheses, including for sub-unit weights `‖μ_{β k}‖ < 1`
(`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`;
arXiv:1606.00608, Appendix A, lines 1182--1188). -/
theorem single_witness_weight_pow_eq_of_copies_eq_one [Finite α]
    {P Q : SectorDecomposition α}
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (ζ : Fin Q.basisCount → ℂ) (N₀ : ℕ) (c : ℂ)
    (hCopiesP : ∀ j : Fin P.basisCount, P.copies j = 1)
    (hCopiesQ : ∀ k : Fin Q.basisCount, Q.copies k = 1)
    (hLI : LinearIndependent ℂ (fun j : Fin P.basisCount => mpvState (α := α) (P.basis j) N₀))
    (hProp : ∀ σ : Fin N₀ → α, mpv P.toTensor σ = c ^ N₀ * mpv Q.toTensor σ)
    (hMpv : ∀ (k : Fin Q.basisCount) (σ : Fin N₀ → α),
      mpv (Q.basis k) σ = (ζ k) ^ N₀ * mpv (P.basis (β k)) σ)
    (k : Fin Q.basisCount) :
    (P.weight (β k) ⟨0, P.copies_pos (β k)⟩) ^ N₀ =
      (c * ζ k * Q.weight k ⟨0, Q.copies_pos k⟩) ^ N₀ ∧
    (c ≠ 0 → ζ k ≠ 0 →
      ∃ ω : ℂ, ω ^ N₀ = 1 ∧
        P.weight (β k) ⟨0, P.copies_pos (β k)⟩ =
          ω * (c * ζ k * Q.weight k ⟨0, Q.copies_pos k⟩)) := by
  have hOne : ∀ (R : SectorDecomposition α) (j : Fin R.basisCount),
      R.copies j = 1 → R.coeff N₀ j = (R.weight j ⟨0, R.copies_pos j⟩) ^ N₀ := fun R j h1 => by
    rw [R.coeff_eq_sum_weight_pow]
    have hU : (Finset.univ : Finset (Fin (R.copies j))) = {⟨0, R.copies_pos j⟩} := by
      ext q; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]
      have hlt : q.val < 1 := by rw [← h1]; exact q.isLt
      omega
    rw [hU, Finset.sum_singleton]
  have hCoeff := single_length_coeff_identity_of_linearIndependent
    β ζ N₀ (c ^ N₀) hLI hProp hMpv k
  have hPowEq : (P.weight (β k) ⟨0, P.copies_pos (β k)⟩) ^ N₀ =
      (c * ζ k * Q.weight k ⟨0, Q.copies_pos k⟩) ^ N₀ := by
    rw [hOne P (β k) (hCopiesP (β k)), hOne Q k (hCopiesQ k)] at hCoeff
    simpa [mul_pow, mul_assoc] using hCoeff
  refine ⟨hPowEq, fun hc hζk => ?_⟩
  set denom : ℂ := c * ζ k * Q.weight k ⟨0, Q.copies_pos k⟩
  have hdenom : denom ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc hζk) (Q.weight_ne_zero k ⟨0, Q.copies_pos k⟩)
  refine ⟨P.weight (β k) ⟨0, P.copies_pos (β k)⟩ / denom, ?_, (div_mul_cancel₀ _ hdenom).symm⟩
  rw [div_pow, hPowEq]; exact div_self (pow_ne_zero N₀ hdenom)

end SingleWitnessComparison

section NormalizedComparison

/-- **Line-246 weight-modulus rigidity across matched sectors.**

If two sector decompositions satisfy line-246 normalization (`‖μ‖ ≤ 1` with a
unit-modulus witness) and their matched copy weights satisfy
`P.weight (β k) (τ k q) = γ * ζ k * Q.weight k q` with `‖ζ k‖ = 1`, then
comparing maximal weight moduli forces `‖γ‖ = 1` (arXiv:1606.00608, line 246
and Appendix A, lines 1184--1188). -/
theorem norm_scale_eq_one_of_normalized_matched_weights {α : Type*}
    {P Q : SectorDecomposition α}
    (hP_le : ∀ j q, ‖P.weight j q‖ ≤ 1) (hP_unit : ∃ j q, ‖P.weight j q‖ = 1)
    (hQ_le : ∀ k q, ‖Q.weight k q‖ ≤ 1) (hQ_unit : ∃ k q, ‖Q.weight k q‖ = 1)
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
    (ζ : Fin Q.basisCount → ℂ) (hζ : ∀ k, ‖ζ k‖ = 1) {γ : ℂ}
    (hWeight : ∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
      P.weight (β k) (τ k q) = γ * ζ k * Q.weight k q) :
    ‖γ‖ = 1 := by
  have hNormRel : ∀ k q, ‖P.weight (β k) (τ k q)‖ = ‖γ‖ * ‖Q.weight k q‖ := fun k q => by
    rw [hWeight k q, norm_mul, norm_mul, hζ k, mul_one]
  have hLe : ‖γ‖ ≤ 1 := by
    obtain ⟨k₀, q₀, hk₀⟩ := hQ_unit
    have h := hNormRel k₀ q₀; rw [hk₀, mul_one] at h
    exact h ▸ hP_le (β k₀) (τ k₀ q₀)
  have hGe : 1 ≤ ‖γ‖ := by
    obtain ⟨j₁, q₁, hj₁⟩ := hP_unit
    obtain ⟨k₁, rfl⟩ := β.surjective j₁
    have h := hNormRel k₁ ((τ k₁).symm q₁)
    rw [(τ k₁).apply_symm_apply, hj₁] at h
    calc (1 : ℝ) = ‖γ‖ * ‖Q.weight k₁ ((τ k₁).symm q₁)‖ := h
      _ ≤ ‖γ‖ * 1 := mul_le_mul_of_nonneg_left (hQ_le k₁ _) (norm_nonneg γ)
      _ = ‖γ‖ := mul_one _
  exact le_antisymm hLe hGe

/-- Physical blocking preserves eventual nonzero MPV proportionality. -/
private lemma eventuallyNonzeroProportionalMPV₂_block {α : Type*}
    {DA DB : ℕ} (A : MPTensor α (Fin DA)) (B : MPTensor α (Fin DB))
    (hProp : EventuallyNonzeroProportionalMPV₂ A B) {p : ℕ} (hp : 0 < p) :
    EventuallyNonzeroProportionalMPV₂ (Kraus.block A p) (Kraus.block B p) := by
  rw [EventuallyNonzeroProportionalMPV₂, Filter.eventually_atTop] at hProp ⊢
  obtain ⟨N₀, hN₀⟩ := hProp
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨c, hc, hEq⟩ := hN₀ (N * p) (hN.trans (Nat.le_mul_of_pos_right N hp))
  exact ⟨c, hc, fun σ => by
    rw [mpv_block_eq_mpv_blockConfig, mpv_block_eq_mpv_blockConfig]; exact hEq _⟩

variable {α : Type*} [Fintype α]

/-- Transport proportional unitary sector matching, MPV phase identities, and
the scalar-threaded coefficient identity from `Fin d` to any finite alphabet. -/
private lemma unitary_sector_match_of_eventuallyProportional
    {P Q : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (ζ : Fin Q.basisCount → ℂ)
      (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α),
        Q.basis k i =
          ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
            (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
      (∀ (k : Fin Q.basisCount) (N : ℕ) (σ : Fin N → α),
        mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ) ∧
      ∃ c : ℕ → ℂ, (∀ᶠ N in atTop, c N ≠ 0) ∧
        ∃ N₀ : ℕ, ∀ N > N₀, ∀ k : Fin Q.basisCount,
          P.coeff N (β k) = c N * (ζ k) ^ N * Q.coeff N k := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hP' := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hP e
  have hQ' := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hQ e
  have hProp' : EventuallyNonzeroProportionalMPV₂
      (P.reindexPhysical e).toTensor (Q.reindexPhysical e).toTensor :=
    hProp.mono fun N ⟨c, hc, hEq⟩ => ⟨c, hc, fun σ => by
      change mpv (Kraus.reindexPhysical e P.toTensor) σ =
        c * mpv (Kraus.reindexPhysical e Q.toTensor) σ
      rw [mpv_reindexPhysical, mpv_reindexPhysical]; exact hEq fun n => e (σ n)⟩
  obtain ⟨β', hDim', ζ', U', hζ', hConj'⟩ :=
    ft_sector_bnt_proportional_unitary_sector_match_witnesses hP' hQ' hProp'
  let β : Fin Q.basisCount ≃ Fin P.basisCount := β'
  have hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k := hDim'
  let ζ : Fin Q.basisCount → ℂ := ζ'
  let U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ := U'
  have hCastReindex : ∀ {n m : ℕ} (h : n = m) (T : MPTensor α (Fin n))
      (i : Fin (Fintype.card α)),
      (cast (congr_arg (MPSTensor (Fintype.card α)) h) (Kraus.reindexPhysical e T)) i =
        (cast (congr_arg (fun d => MPTensor α (Fin d)) h) T) (e i) := by
    intro n m h T i; subst h; rfl
  have hConj : ∀ (k : Fin Q.basisCount) (i : α),
      Q.basis k i =
        ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
          (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
          (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ) := fun k i => by
    have hi : Q.basis k (e (e.symm i)) =
        ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
          (cast (congr_arg (MPSTensor (Fintype.card α)) (hDim k))
            (Kraus.reindexPhysical e (P.basis (β k)))) (e.symm i) *
          (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ) := hConj' k (e.symm i)
    rw [hCastReindex (hDim k) (P.basis (β k)) (e.symm i), e.apply_symm_apply] at hi
    exact hi
  have hMpv : ∀ (k : Fin Q.basisCount) (N : ℕ) (σ : Fin N → α),
      mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ := fun k N σ => by
    rw [mpv_eq_pow_mul_of_gaugePhase
      (A := cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k)))
      (B := Q.basis k) (unitaryGL (U k)) (ζ k) (fun i => hConj k i) N σ,
      mpv_cast_dim (hDim k) (P.basis (β k)) N σ]
  obtain ⟨c, hc_ne, N₀, hCoeff'⟩ :=
    coeff_identity_via_matched_mpv_phase_proportional hP' hProp' β' ζ' fun k N σ => by
      change mpv (Kraus.reindexPhysical e (Q.basis k)) σ =
        (ζ k) ^ N * mpv (Kraus.reindexPhysical e (P.basis (β k))) σ
      rw [mpv_reindexPhysical, mpv_reindexPhysical]; exact hMpv k N fun n => e (σ n)
  exact ⟨β, hDim, ζ, U, hζ', hConj, hMpv, c, hc_ne, N₀, hCoeff'⟩

/-- Transport the equal-MPV global unitary gauge from `Fin d` to any finite
physical alphabet `α`. -/
private lemma unitary_global_gauge_of_sameMPV₂Pos
    {P Q : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (hTotal : P.totalDim = Q.totalDim)
      (Uglob : Matrix.unitaryGroup (Fin Q.totalDim) ℂ),
      ∀ i : α,
        (Uglob : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
            cast (by rw [hTotal] :
              Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
              Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) *
            (Uglob : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ =
          Q.toTensor i := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  obtain ⟨hTotal', Y', hYunitary', hConj'⟩ :=
    fundamentalTheorem_equal_canonicalForm_unitary
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hP e)
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hQ e) fun N hN σ => by
        change mpv (Kraus.reindexPhysical e P.toTensor) σ =
          mpv (Kraus.reindexPhysical e Q.toTensor) σ
        rw [mpv_reindexPhysical, mpv_reindexPhysical]; exact hEqual N hN fun n => e (σ n)
  have hTotal : P.totalDim = Q.totalDim := hTotal'
  let Y : GL (Fin Q.totalDim) ℂ := Y'
  have hYunitary : (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) ∈
      Matrix.unitaryGroup (Fin Q.totalDim) ℂ := hYunitary'
  let Uglob : Matrix.unitaryGroup (Fin Q.totalDim) ℂ := ⟨(Y : Matrix _ _ ℂ), hYunitary⟩
  have hYinv : ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) =
      (Uglob : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ := by
    have hMul : (Uglob : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ *
        (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hYunitary
    have hYY : (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
        ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) = 1 := by
      exact_mod_cast Y.mul_inv
    calc ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
        = (Uglob : Matrix _ _ ℂ)ᴴ * ((Y : Matrix _ _ ℂ) *
            ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix _ _ ℂ)) := by
          rw [← Matrix.mul_assoc, hMul, Matrix.one_mul]
      _ = (Uglob : Matrix _ _ ℂ)ᴴ := by rw [hYY, Matrix.mul_one]
  refine ⟨hTotal, Uglob, fun i => ?_⟩
  have hi : Q.toTensor (e (e.symm i)) =
      (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
        cast (by rw [hTotal] :
          Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
          Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor (e (e.symm i))) *
        ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) :=
    hConj' (e.symm i)
  rw [e.apply_symm_apply, hYinv] at hi
  exact hi.symm

/-- Reblock a single line-246 normalized presentation from `p₁` to `p = p₁ * q`. -/
private lemma reblock_normalized_presentation
    {D p₁ q p : ℕ} (hq : 0 < q) (hp : p = p₁ * q)
    {A : MPTensor α (Fin D)} {m : ℝ} {P₁ : SectorDecomposition (Fin p₁ → α)}
    (hP₁ : IsLeftCanonicalBNTPresentation P₁)
    (hP₁_le : ∀ j r, ‖P₁.weight j r‖ ≤ 1) (hP₁_unit : ∃ j r, ‖P₁.weight j r‖ = 1)
    (hEq : ∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p₁ → α,
      mpv (Kraus.block A p₁) σ = (m : ℂ) ^ N * mpv P₁.toTensor σ) :
    ∃ P : SectorDecomposition (Fin p → α), IsLeftCanonicalBNTPresentation P ∧
      (∀ j r, ‖P.weight j r‖ ≤ 1) ∧ (∃ j r, ‖P.weight j r‖ = 1) ∧
      ∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
        mpv (Kraus.block A p) σ = ((m ^ q : ℝ) : ℂ) ^ N * mpv P.toTensor σ := by
  classical
  let e := nestedBlockEquiv α hp
  refine ⟨(P₁.block q).reindexPhysical e,
    SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.block hP₁ hq) e,
    fun j r => by
      change ‖(P₁.weight j r) ^ q‖ ≤ 1
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hP₁_le j r),
    by obtain ⟨j₀, r₀, hu⟩ := hP₁_unit
       exact ⟨j₀, r₀, by change ‖(P₁.weight j₀ r₀) ^ q‖ = 1; rw [norm_pow, hu, one_pow]⟩,
    fun N hN σ => by
      rw [← reindexPhysical_nestedBlockEquiv_block_block A hp, mpv_reindexPhysical,
        mpv_block_eq_mpv_blockConfig, hEq (N * q) (Nat.mul_pos hN hq),
        ← mpv_block_eq_mpv_blockConfig P₁.toTensor q,
        SectorDecomposition.sameMPV₂_block_toTensor P₁ q N]
      change (m : ℂ) ^ (N * q) * mpv (P₁.block q).toTensor (fun n => e (σ n)) =
        ((m ^ q : ℝ) : ℂ) ^ N * mpv (Kraus.reindexPhysical e (P₁.block q).toTensor) σ
      rw [mpv_reindexPhysical, Complex.ofReal_pow, ← pow_mul, Nat.mul_comm q N]⟩

/-- **Common-blocking line-246 normalized BNT presentations for two tensors.**

For two nonzero-MPV tensors `A, B`, produces a common blocking `p > 0`, scales
`m_A, m_B > 0`, and line-246 normalized left-canonical BNT decompositions `P, Q`
satisfying `V^(N)(A^[p]) = m_A^N V^(N)(P)` and `V^(N)(B^[p]) = m_B^N V^(N)(Q)`
at every positive length `N` (arXiv:1606.00608, lines 237--246 and 271--279;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem exists_common_blocking_normalized_isLeftCanonicalBNTPresentation_pair
    {DA DB : ℕ} (A : MPTensor α (Fin DA)) (B : MPTensor α (Fin DB))
    (hNZA : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0)
    (hNZB : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0) :
    ∃ p : ℕ, 0 < p ∧ ∃ (mA mB : ℝ), 0 < mA ∧ 0 < mB ∧
      ∃ P Q : SectorDecomposition (Fin p → α),
        IsLeftCanonicalBNTPresentation P ∧ IsLeftCanonicalBNTPresentation Q ∧
        (∀ j q, ‖P.weight j q‖ ≤ 1) ∧ (∃ j q, ‖P.weight j q‖ = 1) ∧
        (∀ k q, ‖Q.weight k q‖ ≤ 1) ∧ (∃ k q, ‖Q.weight k q‖ = 1) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block A p) σ = (mA : ℂ) ^ N * mpv P.toTensor σ) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block B p) σ = (mB : ℂ) ^ N * mpv Q.toTensor σ) := by
  obtain ⟨pA, hpA, mA, hmA, PA, hPA, hPA_le, hPA_unit, hEqA⟩ :=
    exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized A hNZA
  obtain ⟨pB, hpB, mB, hmB, PB, hPB, hPB_le, hPB_unit, hEqB⟩ :=
    exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized B hNZB
  obtain ⟨P, hP, hP_le, hP_unit, hPeq⟩ :=
    reblock_normalized_presentation hpB (rfl : pA * pB = pA * pB) hPA hPA_le hPA_unit hEqA
  obtain ⟨Q, hQ, hQ_le, hQ_unit, hQeq⟩ :=
    reblock_normalized_presentation hpA (Nat.mul_comm pA pB) hPB hPB_le hPB_unit hEqB
  exact ⟨pA * pB, Nat.mul_pos hpA hpB, mA ^ pB, mB ^ pA, pow_pos hmA pB, pow_pos hmB pA,
    P, Q, hP, hQ, hP_le, hP_unit, hQ_le, hQ_unit, hPeq, hQeq⟩

/-- **Two-sided line-246 normalized proportional comparison after blocking.**

Under `EventuallyNonzeroProportionalMPV₂ A B`, after a common blocking `p > 0`
the line-246 normalized presentations `P, Q` have bijectively matched normal
basis tensors up to unit phases and unitary block gauges, together with
`P.coeff N (β k) = c N * (ζ k)^N * Q.coeff N k` (arXiv:1606.00608, lines
237--246, Theorem 2.10, Appendix A lines 1167--1199;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem normalized_bnt_proportional_comparison_afterBlocking
    {DA DB : ℕ} (A : MPTensor α (Fin DA)) (B : MPTensor α (Fin DB))
    (hNZA : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0)
    (hNZB : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0)
    (hProp : EventuallyNonzeroProportionalMPV₂ A B) :
    ∃ p : ℕ, 0 < p ∧ ∃ (mA mB : ℝ), 0 < mA ∧ 0 < mB ∧
      ∃ P Q : SectorDecomposition (Fin p → α),
        IsLeftCanonicalBNTPresentation P ∧ IsLeftCanonicalBNTPresentation Q ∧
        (∀ j q, ‖P.weight j q‖ ≤ 1) ∧ (∃ j q, ‖P.weight j q‖ = 1) ∧
        (∀ k q, ‖Q.weight k q‖ ≤ 1) ∧ (∃ k q, ‖Q.weight k q‖ = 1) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block A p) σ = (mA : ℂ) ^ N * mpv P.toTensor σ) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block B p) σ = (mB : ℂ) ^ N * mpv Q.toTensor σ) ∧
        ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
          (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
          (ζ : Fin Q.basisCount → ℂ)
          (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
          (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
          (∀ (k : Fin Q.basisCount) (i : Fin p → α),
            Q.basis k i =
              ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
                (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                  (P.basis (β k))) i *
                (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
          ∃ c : ℕ → ℂ, (∀ᶠ N in atTop, c N ≠ 0) ∧
            ∃ N₀ : ℕ, ∀ N > N₀, ∀ k : Fin Q.basisCount,
              P.coeff N (β k) = c N * (ζ k) ^ N * Q.coeff N k := by
  obtain ⟨p, hp, mA, mB, hmA, hmB, P, Q, hP, hQ, hP_le, hP_unit, hQ_le, hQ_unit, hEqA, hEqB⟩ :=
    exists_common_blocking_normalized_isLeftCanonicalBNTPresentation_pair A B hNZA hNZB
  have hPropBlk := eventuallyNonzeroProportionalMPV₂_block A B hProp hp
  have hmA_ne : (mA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmA.ne'
  have hmB_ne : (mB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmB.ne'
  have hPropPQ : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor := by
    filter_upwards [hPropBlk, Filter.eventually_gt_atTop 0] with N ⟨c, hc, hEq⟩ hNpos
    refine ⟨c * (mB : ℂ) ^ N / (mA : ℂ) ^ N,
      div_ne_zero (mul_ne_zero hc (pow_ne_zero N hmB_ne)) (pow_ne_zero N hmA_ne), fun σ => ?_⟩
    have hEqσ := hEq σ; rw [hEqA N hNpos σ, hEqB N hNpos σ] at hEqσ
    have hmaN : (mA : ℂ) ^ N ≠ 0 := pow_ne_zero N hmA_ne
    apply mul_left_cancel₀ hmaN
    calc (mA : ℂ) ^ N * mpv P.toTensor σ = c * ((mB : ℂ) ^ N * mpv Q.toTensor σ) := hEqσ
      _ = (mA : ℂ) ^ N * (c * (mB : ℂ) ^ N / (mA : ℂ) ^ N * mpv Q.toTensor σ) := by
          field_simp [hmaN]
  obtain ⟨β, hDim, ζ, U, hζ, hConj, _hMpv, c, hc_ne, N₀, hCoeff⟩ :=
    unitary_sector_match_of_eventuallyProportional hP hQ hPropPQ
  exact ⟨p, hp, mA, mB, hmA, hmB, P, Q, hP, hQ, hP_le, hP_unit, hQ_le, hQ_unit, hEqA, hEqB,
    β, hDim, ζ, U, hζ, hConj, c, hc_ne, N₀, hCoeff⟩

/-- **Geometric-proportional normalized comparison on a fixed alphabet.**

Given line-246 normalized left-canonical BNT decompositions `P, Q` with scales
`m_A, m_B > 0` satisfying `m_A^N V^(N)(P) = c^N m_B^N V^(N)(Q)` eventually
(`c ≠ 0`), shifted finite-range power-sum comparison matches copy multiplicities
and weights up to `γ = c * m_B / m_A`, and line-246 normalization forces
`m_A = ‖c‖ * m_B` (arXiv:1606.00608, line 246 and Appendix A, lines 1155--1199;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem normalized_bnt_geometric_proportional_comparison
    {P Q : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hP_le : ∀ j q, ‖P.weight j q‖ ≤ 1) (hP_unit : ∃ j q, ‖P.weight j q‖ = 1)
    (hQ_le : ∀ k q, ‖Q.weight k q‖ ≤ 1) (hQ_unit : ∃ k q, ‖Q.weight k q‖ = 1)
    {mA mB : ℝ} (hmA : 0 < mA) (hmB : 0 < mB) {c : ℂ} (hc : c ≠ 0)
    (hGeom : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → α,
      (mA : ℂ) ^ N * mpv P.toTensor σ = c ^ N * ((mB : ℂ) ^ N * mpv Q.toTensor σ)) :
    mA = ‖c‖ * mB ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
        (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
        (_hCopies : ∀ k : Fin Q.basisCount, P.copies (β k) = Q.copies k)
        (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
        (ζ : Fin Q.basisCount → ℂ)
        (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
        (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
        (∀ (k : Fin Q.basisCount) (i : α),
          Q.basis k i =
            ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
              (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
              (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
        ∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
          Q.weight k q = ((c * (mB : ℂ) / (mA : ℂ)) * ζ k)⁻¹ * P.weight (β k) (τ k q) := by
  classical
  have hmA_ne : (mA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmA.ne'
  set γ : ℂ := c * (mB : ℂ) / (mA : ℂ) with hγ_def
  have hγ_ne : γ ≠ 0 := div_ne_zero (mul_ne_zero hc (Complex.ofReal_ne_zero.mpr hmB.ne')) hmA_ne
  have hPQ : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → α, mpv P.toTensor σ = γ ^ N * mpv Q.toTensor σ :=
    hGeom.mono fun N hN σ => by
      have hmaN : (mA : ℂ) ^ N ≠ 0 := pow_ne_zero N hmA_ne
      apply mul_left_cancel₀ hmaN
      calc (mA : ℂ) ^ N * mpv P.toTensor σ = c ^ N * ((mB : ℂ) ^ N * mpv Q.toTensor σ) := hN σ
        _ = (mA : ℂ) ^ N * (γ ^ N * mpv Q.toTensor σ) := by
            rw [hγ_def, div_pow, mul_pow]; field_simp [hmaN]
  obtain ⟨β, hDim, ζ, U, hζ, hConj, hMpv, _, _, _, _⟩ :=
    unitary_sector_match_of_eventuallyProportional hP hQ
      (hPQ.mono fun N hN => ⟨γ ^ N, pow_ne_zero N hγ_ne, hN⟩)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hPQ
  obtain ⟨N₂, hN₂⟩ := hP.eventually_li
  have hMatchWeights : ∀ k : Fin Q.basisCount,
      ∃ (_hCopies : P.copies (β k) = Q.copies k)
        (τ : Fin (Q.copies k) ≃ Fin (P.copies (β k))),
        ∀ q : Fin (Q.copies k), Q.weight k q = (γ * ζ k)⁻¹ * P.weight (β k) (τ q) := fun k => by
    have hγζ_ne : γ * ζ k ≠ 0 := mul_ne_zero hγ_ne (Complex.ne_zero_of_norm_eq_one (hζ k))
    obtain ⟨hCopies, τ', hτ'⟩ := matched_sector_weight_equiv_of_shifted_finite_range
      (β k) k (γ * ζ k) hγζ_ne (max N₁ N₂) fun N hNlo _ => by
        simpa [mul_pow] using single_length_coeff_identity_of_linearIndependent β ζ N (γ ^ N)
          (hN₂ N (by omega)) (hN₁ N (by omega)) (fun l σ => hMpv l N σ) k
    exact ⟨hCopies, τ'.symm, fun q => by simpa using hτ' (τ'.symm q)⟩
  let τ := fun k => (hMatchWeights k).choose_spec.choose
  have hWeightQ := fun k => (hMatchWeights k).choose_spec.choose_spec
  have hNormγ : ‖γ‖ = 1 :=
    norm_scale_eq_one_of_normalized_matched_weights hP_le hP_unit hQ_le hQ_unit β τ ζ hζ
      fun k q => by
        have hγζ_ne : γ * ζ k ≠ 0 := mul_ne_zero hγ_ne (Complex.ne_zero_of_norm_eq_one (hζ k))
        rw [hWeightQ k q, ← mul_assoc, mul_inv_cancel₀ hγζ_ne, one_mul]
  have hmEq : mA = ‖c‖ * mB := by
    rw [hγ_def, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hmB.le, Real.norm_of_nonneg hmA.le] at hNormγ
    exact ((div_eq_one_iff_eq hmA.ne').mp hNormγ).symm
  exact ⟨hmEq, β, hDim, fun k => (hMatchWeights k).choose, τ, ζ, U, hζ, hConj, hWeightQ⟩

/-- **Two-sided geometric-proportional normalized comparison after blocking.**

Under `mpv A σ = c^N * mpv B σ` eventually (`c ≠ 0`), after common blocking
`p > 0` the line-246 normalized presentations satisfy `m_A = ‖c‖^p m_B`,
unitary sector matching, and copy-weight matching up to `c^p * m_B / m_A`
(arXiv:1606.00608, line 246 and Appendix A, lines 1155--1199;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem normalized_bnt_geometric_proportional_comparison_afterBlocking
    {DA DB : ℕ} (A : MPTensor α (Fin DA)) (B : MPTensor α (Fin DB))
    (hNZA : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0)
    (hNZB : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0)
    {c : ℂ} (hc : c ≠ 0)
    (hGeom : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → α, mpv A σ = c ^ N * mpv B σ) :
    ∃ p : ℕ, 0 < p ∧ ∃ (mA mB : ℝ), 0 < mA ∧ 0 < mB ∧ mA = ‖c‖ ^ p * mB ∧
      ∃ P Q : SectorDecomposition (Fin p → α),
        IsLeftCanonicalBNTPresentation P ∧ IsLeftCanonicalBNTPresentation Q ∧
        (∀ j q, ‖P.weight j q‖ ≤ 1) ∧ (∃ j q, ‖P.weight j q‖ = 1) ∧
        (∀ k q, ‖Q.weight k q‖ ≤ 1) ∧ (∃ k q, ‖Q.weight k q‖ = 1) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block A p) σ = (mA : ℂ) ^ N * mpv P.toTensor σ) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block B p) σ = (mB : ℂ) ^ N * mpv Q.toTensor σ) ∧
        ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
          (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
          (_hCopies : ∀ k : Fin Q.basisCount, P.copies (β k) = Q.copies k)
          (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
          (ζ : Fin Q.basisCount → ℂ)
          (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
          (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
          (∀ (k : Fin Q.basisCount) (i : Fin p → α),
            Q.basis k i =
              ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
                (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                  (P.basis (β k))) i *
                (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
          ∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
            Q.weight k q =
              ((c ^ p * (mB : ℂ) / (mA : ℂ)) * ζ k)⁻¹ * P.weight (β k) (τ k q) := by
  obtain ⟨p, hp, mA, mB, hmA, hmB, P, Q, hP, hQ, hP_le, hP_unit, hQ_le, hQ_unit, hEqA, hEqB⟩ :=
    exists_common_blocking_normalized_isLeftCanonicalBNTPresentation_pair A B hNZA hNZB
  have hGeomBlk : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → Fin p → α,
      (mA : ℂ) ^ N * mpv P.toTensor σ = (c ^ p) ^ N * ((mB : ℂ) ^ N * mpv Q.toTensor σ) := by
    rw [Filter.eventually_atTop] at hGeom ⊢
    obtain ⟨N₁, hN₁⟩ := hGeom
    refine ⟨max N₁ 1, fun N hN σ => ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    rw [← hEqA N hNpos σ, ← hEqB N hNpos σ, mpv_block_eq_mpv_blockConfig,
      mpv_block_eq_mpv_blockConfig, ← pow_mul, Nat.mul_comm p N]
    exact hN₁ (N * p) ((le_trans (le_max_left _ _) hN).trans (Nat.le_mul_of_pos_right N hp)) _
  obtain ⟨hmEq, β, hDim, hCopies, τ, ζ, U, hζ, hConj, hWeight⟩ :=
    normalized_bnt_geometric_proportional_comparison hP hQ hP_le hP_unit hQ_le hQ_unit
      hmA hmB (pow_ne_zero p hc) hGeomBlk
  rw [norm_pow] at hmEq
  exact ⟨p, hp, mA, mB, hmA, hmB, hmEq, P, Q, hP, hQ, hP_le, hP_unit, hQ_le, hQ_unit,
    hEqA, hEqB, β, hDim, hCopies, τ, ζ, U, hζ, hConj, hWeight⟩

/-- **Two-sided line-246 normalized equal-MPV comparison after blocking.**

Under `SameMPV₂Pos A B` with a nonzero positive-length MPV coefficient, after a
common blocking `p > 0` the line-246 normalized presentations `P, Q` satisfy
`m_A = m_B` (by comparing maximal weight moduli across matched sectors),
bijective unitary sector and copy-weight matching, and a global unitary gauge
`Uglob * P.toTensor i * Uglobᴴ = Q.toTensor i` (arXiv:1606.00608, line 246,
Corollary 2.11, Appendix A lines 1155--1199;
`docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`). -/
theorem normalized_bnt_equal_comparison_afterBlocking
    {DA DB : ℕ} (A : MPTensor α (Fin DA)) (B : MPTensor α (Fin DB))
    (hNZ : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0)
    (hEqual : SameMPV₂Pos A B) :
    ∃ p : ℕ, 0 < p ∧ ∃ (mA mB : ℝ), 0 < mA ∧ 0 < mB ∧ mA = mB ∧
      ∃ P Q : SectorDecomposition (Fin p → α),
        IsLeftCanonicalBNTPresentation P ∧ IsLeftCanonicalBNTPresentation Q ∧
        (∀ j q, ‖P.weight j q‖ ≤ 1) ∧ (∃ j q, ‖P.weight j q‖ = 1) ∧
        (∀ k q, ‖Q.weight k q‖ ≤ 1) ∧ (∃ k q, ‖Q.weight k q‖ = 1) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block A p) σ = (mA : ℂ) ^ N * mpv P.toTensor σ) ∧
        (∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin p → α,
          mpv (Kraus.block B p) σ = (mB : ℂ) ^ N * mpv Q.toTensor σ) ∧
        (∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
          (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
          (_hCopies : ∀ k : Fin Q.basisCount, P.copies (β k) = Q.copies k)
          (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
          (ζ : Fin Q.basisCount → ℂ)
          (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
          (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
          (∀ (k : Fin Q.basisCount) (i : Fin p → α),
            Q.basis k i =
              ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
                (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                  (P.basis (β k))) i *
                (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
          (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
            Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q))) ∧
        ∃ (hTotal : P.totalDim = Q.totalDim)
          (Uglob : Matrix.unitaryGroup (Fin Q.totalDim) ℂ),
          ∀ i : Fin p → α,
            (Uglob : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
                cast (by rw [hTotal] :
                  Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                  Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) *
                (Uglob : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ =
              Q.toTensor i := by
  have hNZB : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0 := by
    obtain ⟨N, hN, σ, hσ⟩ := hNZ; exact ⟨N, hN, σ, by rwa [← hEqual N hN σ]⟩
  have hGeom1 : ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → α, mpv A σ = (1 : ℂ) ^ N * mpv B σ := by
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN σ
    simpa using hEqual N hN σ
  obtain ⟨p, hp, mA, mB, hmA, hmB, hmEq, P, Q, hP, hQ, hP_le, hP_unit, hQ_le, hQ_unit,
      hEqA, hEqB, β, hDim, hCopies, τ, ζ, U, hζ, hConj, hWeight⟩ :=
    normalized_bnt_geometric_proportional_comparison_afterBlocking A B hNZ hNZB one_ne_zero hGeom1
  have hmAB : mA = mB := by simpa using hmEq
  have hWeightClean : ∀ k q, Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q) := fun k q => by
    have hratio : (1 : ℂ) ^ p * (mB : ℂ) / (mA : ℂ) = 1 := by
      rw [one_pow, one_mul, hmAB]; exact div_self (Complex.ofReal_ne_zero.mpr hmB.ne')
    have hw := hWeight k q; rw [hratio, one_mul] at hw; exact hw
  have hSamePQ : SameMPV₂Pos P.toTensor Q.toTensor := fun N hN σ => by
    have hBlk := sameMPV₂Pos_block A B hEqual p hp N hN σ
    rw [hEqA N hN σ, hEqB N hN σ, hmAB] at hBlk
    exact mul_left_cancel₀ (pow_ne_zero N (Complex.ofReal_ne_zero.mpr hmB.ne')) hBlk
  obtain ⟨hTotal, Uglob, hGlob⟩ := unitary_global_gauge_of_sameMPV₂Pos hP hQ hSamePQ
  exact ⟨p, hp, mA, mB, hmA, hmB, hmAB, P, Q, hP, hQ, hP_le, hP_unit, hQ_le, hQ_unit,
    hEqA, hEqB, ⟨β, hDim, hCopies, τ, ζ, U, hζ, hConj, hWeightClean⟩, hTotal, Uglob, hGlob⟩

end NormalizedComparison

end MPSTensor
