/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicBounds

/-!
# General Multi-Species PVBS Periodic Uniform Spectral Gap and Phase-Diagram Dichotomy

Establishes the uniform periodic spectral gap and complete periodic phase-diagram dichotomy of the
general `n`-species PVBS model of Bachmann and Nachtergaele (`arXiv:1112.4097` / PRB 86, 035149,
Section II; `arXiv:1212.3718` / CMP 329, 509–544, Sections 2–3) across the full
`(n + 1)^N`-dimensional Hilbert space for every `n : ℕ`, every admissible exchange phase `η`, and
every complex parameter vector `q : Fin n → ℂ`:

1. **Uniform closing-bond energy lower bound:** for nonzero noncritical `q`
   (`∀ i, q i ≠ 0 ∧ ‖q i‖ ≠ 1`), proves
   `Re ⟨ψ_N(S), h_{N-1, 0} ψ_N(S)⟩ ≥ (32 (2 + D(q)))⁻¹ Z_N(S)` for all sufficiently large `N` and
   every nonempty species subset `S ⊆ Fin n`.
2. **Uniform positive periodic spectral gap (`N ≥ 2`):** combines the open-chain uniform gap
   `exists_pos_isGapped_pvbsMultiOpen_of_ne_zero`, the closing-bond lower bound, a two-term
   projection inequality on `(ker H^{ring})ᗮ`, finite-dimensional positive gaps for `2 ≤ N < N₀`,
   and the zero-parameter reduction `pvbsMultiRing_zeroParam_reduction` to produce a single uniform
   `γ > 0` with `IsGapped (H^{ring}_{q, η, N}) 0 γ` for every `N ≥ 2` whenever `∀ i, ‖q i‖ ≠ 1`.
3. **Complete periodic phase-diagram dichotomy:** combines the uniform periodic gap with the
   critical gaplessness theorem `not_exists_pos_uniform_gap_pvbsMultiRing_of_exists_norm_eq_one` to
   characterize both all-`N ≥ 2` and eventual uniform periodic spectral gaps by `∀ i, ‖q i‖ ≠ 1`.

The exact periodic-ring thermodynamic gap value `min_i (1 - ‖q i‖)² / (1 + ‖q i‖²)` for all
`n ≥ 1` and its sharp `N = n + 1` zero-vacuum obstruction are established in
`PVBSMultiSpeciesPeriodicExactGap` and `PVBSMultiSpeciesPeriodicObstruction`, resolving
`docs/paper-gaps/bn12_pvbs_periodic_gap.tex`.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097, Section II, equations (1)–(8).
- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509–544 (2014), arXiv:1212.3718, Sections 2–3.
-/

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder Topology
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Finset (univ)
open EuclideanSpace (single)

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "Hring" => pvbsMultiRingInteraction
local notation "Hopen" => pvbsMultiOpenInteraction
local notation "extP" => pvbsMultiExtParam
local notation "extE" => pvbsMultiExtPhase
local notation "wt" => pvbsMultiWeight
local notation "ψOpen" => pvbsMultiOpenGroundState

variable {n : ℕ}

/-! ### Section 1: Uniform closing-bond energy lower bound on open ground states -/

private theorem re_inner_and_norm_le_of_isStarProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (v : EuclideanSpace ℂ ι) :
    (⟪v, toEuclideanLin P v⟫_ℂ).re = ‖toEuclideanLin P v‖ ^ 2 ∧ ‖toEuclideanLin P v‖ ≤ ‖v‖ := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isSelfAdjoint
  have hid : toEuclideanLin P (toEuclideanLin P v) = toEuclideanLin P v := by
    rw [← LinearMap.comp_apply, ← Matrix.toEuclideanLin_mul, hP.isIdempotentElem.eq]
  have hinner : ⟪v, toEuclideanLin P v⟫_ℂ = ⟪toEuclideanLin P v, toEuclideanLin P v⟫_ℂ :=
    (by rw [hid] : ⟪v, toEuclideanLin P v⟫_ℂ =
      ⟪v, toEuclideanLin P (toEuclideanLin P v)⟫_ℂ).trans (hsym v _).symm
  refine ⟨by rw [hinner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast, ?_⟩
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (toEuclideanLin P v)
    (v - toEuclideanLin P v) (by rw [inner_sub_right, hsym v v, hinner, sub_self])
  rw [add_sub_cancel, ← sq, ← sq, ← sq] at hpy
  nlinarith [norm_nonneg (toEuclideanLin P v), norm_nonneg v,
    sq_nonneg ‖v - toEuclideanLin P v‖]

private theorem closingBond_pointwise_lower_bound {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) {S : Finset (Fin n)} {σ : Cfg (n + 1) N}
    (hnd : NoDuplicateSpecies σ) (hset : pvbsSpeciesSet σ = S) {r : ℝ} (hr1 : r < 1)
    (hrN : r ^ N ≤ 1 / 2) (hx0 : 0 < ‖extP q (σ ⟨N - 1, by omega⟩)‖)
    (hratio : ‖extP q (σ ⟨0, by omega⟩)‖ ≤ r * ‖extP q (σ ⟨N - 1, by omega⟩)‖) :
    haveI : NeZero N := ⟨by omega⟩;
    (1 / 16 : ℝ) * ‖wt q η σ‖ ^ 2 ≤
      ‖toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S) σ‖ ^ 2 := by
  let : NeZero N := ⟨by omega⟩
  let eL : Fin N := ⟨N - 1, by omega⟩
  let e0 : Fin N := ⟨0, by omega⟩
  set x := σ eL
  set y := σ e0
  set a : ℝ := ‖extP q x‖
  set b : ℝ := ‖extP q y‖
  have hba : b < a := by nlinarith
  have hxy : x ≠ y := fun h => hba.ne (by simp [a, b, h])
  have hd_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have hd_le : a ^ 2 + b ^ 2 ≤ 2 * a ^ 2 := by nlinarith [norm_nonneg (extP q y)]
  have hsw := (noDuplicateSpecies_and_pvbsSpeciesSet_comp_swap σ eL e0 S).mpr ⟨hnd, hset⟩
  rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN, cyclicForwardSite_last hN]
  change (1 / 16 : ℝ) * ‖wt q η σ‖ ^ 2 ≤
    ‖pvbsLocalStep q η x y (ψOpen q η N S σ) (ψOpen q η N S (σ ∘ Equiv.swap eL e0))‖ ^ 2
  have hψ1 : ψOpen q η N S σ = wt q η σ := by simp [pvbsMultiOpenGroundState, hnd, hset]
  have hψ2 : ψOpen q η N S (σ ∘ Equiv.swap eL e0) = wt q η (σ ∘ Equiv.swap eL e0) := by
    simp [pvbsMultiOpenGroundState, hsw]
  rw [hψ1, hψ2, pvbsLocalStep, ite_eq_right hxy,
    ite_eq_right (show a ^ 2 + b ^ 2 ≠ 0 from hd_pos.ne'),
    norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
  have hterm2_le : ‖extE η y x * star (extP q x) * extP q y *
      wt q η (σ ∘ Equiv.swap eL e0)‖ ≤ a ^ 2 * (1 / 2 : ℝ) * ‖wt q η σ‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pvbsMultiExtPhase_eq_one hη, one_mul, norm_star]
    have hmul : a ^ (N - 1) * (a * b * ‖wt q η (σ ∘ Equiv.swap eL e0)‖) ≤
        a ^ (N - 1) * (a ^ 2 * r ^ N * ‖wt q η σ‖) := by
      have h1 : a ^ (N - 1) * (a * b * ‖wt q η (σ ∘ Equiv.swap eL e0)‖) =
          a * b ^ N * ‖wt q η σ‖ := by
        calc a ^ (N - 1) * (a * b * ‖wt q η (σ ∘ Equiv.swap eL e0)‖)
            = a * b * (a ^ (N - 1) * ‖wt q η (σ ∘ Equiv.swap eL e0)‖) := by ring
          _ = a * b * (b ^ (N - 1) * ‖wt q η σ‖) := by
              rw [norm_pvbsMultiWeight_swap_ends q hη hN σ]
          _ = a * b ^ N * ‖wt q η σ‖ := by
              rw [← mul_assoc, mul_assoc a b, ← pow_succ', show N - 1 + 1 = N by omega]
      have h3 : a * (r * a) ^ N = a ^ (N - 1) * a ^ 2 * r ^ N := by
        rw [mul_pow, ← pow_add, show N - 1 + 2 = N + 1 by omega, pow_succ]; ring
      rw [h1, ← mul_assoc, ← mul_assoc, ← h3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hratio N) hx0.le) (norm_nonneg _)
    exact (le_of_mul_le_mul_left hmul (pow_pos hx0 _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrN (sq_nonneg a)) (norm_nonneg _))
  have hnum_ge : (1 / 2 : ℝ) * a ^ 2 * ‖wt q η σ‖ ≤
      ‖((a ^ 2 : ℝ) : ℂ) * wt q η σ -
        extE η y x * star (extP q x) * extP q y * wt q η (σ ∘ Equiv.swap eL e0)‖ := by
    have htri := norm_sub_norm_le (((a ^ 2 : ℝ) : ℂ) * wt q η σ)
      (extE η y x * star (extP q x) * extP q y * wt q η (σ ∘ Equiv.swap eL e0))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg a)] at htri
    linarith
  have hfrac_ge : (1 / 4 : ℝ) * ‖wt q η σ‖ ≤
      ‖((a ^ 2 : ℝ) : ℂ) * wt q η σ -
        extE η y x * star (extP q x) * extP q y * wt q η (σ ∘ Equiv.swap eL e0)‖ /
          (a ^ 2 + b ^ 2) := by
    rw [le_div_iff₀ hd_pos]
    exact le_trans (mul_le_mul_of_nonneg_left hd_le (by positivity)) (by linarith)
  nlinarith [norm_nonneg (wt q η σ)]

private theorem wtSq_comp_swap_zero {q : Fin n → ℂ} {N : ℕ} {σ : Cfg (n + 1) N} {x₀ x : Fin N}
    {a : Fin n} (h0 : σ x₀ = 0) (hx : σ x = a.succ) :
    (‖q a‖ ^ 2) ^ x₀.val * (∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val) =
      (‖q a‖ ^ 2) ^ x.val *
        ∏ y : Fin N, (‖extP q ((σ ∘ Equiv.swap x₀ x) y)‖ ^ 2) ^ y.val := by
  have hne : x₀ ≠ x := fun h => (Fin.succ_ne_zero a).symm (h0.symm.trans (h ▸ hx))
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ x₀),
    ← Finset.mul_prod_erase (univ.erase x₀) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x⟩),
    ← Finset.mul_prod_erase univ
      (fun y : Fin N => (‖extP q ((σ ∘ Equiv.swap x₀ x) y)‖ ^ 2) ^ y.val) (Finset.mem_univ x₀),
    ← Finset.mul_prod_erase (univ.erase x₀) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x⟩)]
  have hrest :
      (∏ y ∈ (univ.erase x₀).erase x, (‖extP q ((σ ∘ Equiv.swap x₀ x) y)‖ ^ 2) ^ y.val) =
      ∏ y ∈ (univ.erase x₀).erase x, (‖extP q (σ y)‖ ^ 2) ^ y.val :=
    Finset.prod_congr rfl fun y hy => by
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Finset.mem_erase.mp hy).1]
  rw [hrest]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    h0, hx, pvbsMultiExtParam, Fin.cases_zero, Fin.cases_succ, norm_one, one_pow, one_mul]
  ring

open Classical in
private theorem sum_wtSq_zero_le_of_swap {q : Fin n → ℂ} {N : ℕ} (S : Finset (Fin n)) {a : Fin n}
    (ha : a ∈ S) (x₀ : Fin N) (coeff : Fin N → ℝ) (hcoeff : ∀ x, 0 ≤ coeff x)
    (hrel : ∀ (σ : Cfg (n + 1) N) (x : Fin N), σ x₀ = 0 → σ x = a.succ →
      (∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val) =
        coeff x * ∏ y : Fin N, (‖extP q ((σ ∘ Equiv.swap x₀ x) y)‖ ^ 2) ^ y.val) :
    (∑ σ : Cfg (n + 1) N, if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = 0 then
        ∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val else 0) ≤
      (∑ x : Fin N, coeff x) * ∑ σ : Cfg (n + 1) N,
        if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = a.succ then
          ∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val else 0 := by
  let wtSq (σ : Cfg (n + 1) N) : ℝ := ∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val
  have hsplit : (∑ σ : Cfg (n + 1) N,
        if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = 0 then wtSq σ else 0) =
      ∑ x : Fin N, ∑ σ : Cfg (n + 1) N,
        if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = 0 ∧ σ x = a.succ then
          wtSq σ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = 0
    · rw [ite_eq_left h]
      obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp (h.2.1 ▸ ha)).2
      rw [Finset.sum_eq_single x₁ (fun x _ hne => ite_eq_right
          fun (h' : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = 0 ∧ σ x = a.succ) =>
            hne (h.1 x x₁ (h'.2.2.2 ▸ Fin.succ_ne_zero a) (h'.2.2.2.trans hx₁.symm)))
          (fun hn => absurd (Finset.mem_univ x₁) hn), ite_eq_left ⟨h.1, h.2.1, h.2.2, hx₁⟩]
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      exact fun x _ => ite_eq_right
        fun (h' : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = 0 ∧ σ x = a.succ) =>
          h ⟨h'.1, h'.2.1, h'.2.2.1⟩
  rw [hsplit, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  let φ : Cfg (n + 1) N ≃ Cfg (n + 1) N := Equiv.arrowCongr (Equiv.swap x₀ x) (Equiv.refl _)
  rw [Finset.mul_sum]
  refine le_trans ?_ (le_of_eq (Equiv.sum_comp φ fun σ =>
    coeff x * if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = a.succ then wtSq σ else 0))
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x₀ = 0 ∧ σ x = a.succ
  · have hφ : NoDuplicateSpecies (φ σ) ∧ pvbsSpeciesSet (φ σ) = S ∧ (φ σ) x₀ = a.succ := by
      have h1 := (noDuplicateSpecies_and_pvbsSpeciesSet_comp_swap σ x₀ x S).mpr ⟨h.1, h.2.1⟩
      exact ⟨h1.1, h1.2, by simpa [φ] using h.2.2.2⟩
    rw [ite_eq_left h, ite_eq_left hφ]
    exact le_of_eq (hrel σ x h.2.2.1 h.2.2.2)
  · rw [ite_eq_right h]; split_ifs
    · exact mul_nonneg (hcoeff x) (Finset.prod_nonneg fun _ _ => by positivity)
    · rw [mul_zero]

private theorem geom_sum_le_inv_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    (∑ x : Fin N, t ^ x.val) ≤ (1 - t)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun k => t ^ k), geom_sum_eq ht1.ne,
    show (t ^ N - 1) / (t - 1) = (1 - t ^ N) / (1 - t) by
      field_simp [sub_ne_zero.mpr ht1.ne, sub_ne_zero.mpr ht1.ne']; ring,
    inv_eq_one_div, div_le_div_iff_of_pos_right (sub_pos.mpr ht1)]
  linarith [pow_nonneg ht0 N]

open Classical in
private theorem sum_exists_at_site_le {N : ℕ} (S F : Finset (Fin n)) (x : Fin N)
    (w : Cfg (n + 1) N → ℝ) (hw : ∀ σ, 0 ≤ w σ) :
    (∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ F, σ x = b.succ then w σ else 0) ≤
    ∑ b ∈ F, ∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = b.succ then w σ else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ F, σ x = b.succ
  · rw [ite_eq_left h]; obtain ⟨b₀, hb₀, heq⟩ := h.2.2
    simpa [h.1, h.2.1, heq] using Finset.single_le_sum (f := fun b : Fin n =>
        if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = b.succ then w σ else 0)
      (fun _ _ => by split_ifs <;> linarith [hw σ]) hb₀
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith [hw σ]

open Classical in
/-- The weight carried by a species with `‖q b‖ > 1` at the first site is exponentially small. -/
private theorem sum_wtSq_first_site_le (q : Fin n → ℂ) (hq1 : ∀ i, ‖q i‖ ≠ 1) {N : ℕ} (hN : 2 ≤ N)
    (hnN : n ≤ N) (S : Finset (Fin n)) {b : Fin n} (hbS : b ∈ S) (hqb1 : 1 < ‖q b‖) :
    (∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ ⟨0, by omega⟩ = b.succ then
        ∏ x : Fin N, (‖extP q (σ x)‖ ^ 2) ^ x.val else 0) ≤
      pvbsBoundaryScale q * (pvbsMultiDecayRate q ^ 2) ^ (N - 1) * pvbsPartitionFn q N S := by
  let r := pvbsMultiDecayRate q
  let B := pvbsBoundaryScale q
  have hr1 : r < 1 := pvbsMultiDecayRate_lt_one hq1
  have hr0 : 0 ≤ r := pvbsMultiDecayRate_nonneg q
  have hqb0 : 0 < ‖q b‖ := zero_lt_one.trans hqb1
  have hsite := sum_wtSq_at_site_le q N S hbS ⟨0, by omega⟩
  simp only [pow_zero, one_mul] at hsite
  have hZ := pvbsPartitionFn_insert_ge_right (Finset.notMem_erase b S) hqb1 hnN
  rw [Finset.insert_erase hbS] at hZ
  have hpow : (‖q b‖ ^ 2) ^ (N - n) * (‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ N) = 1 := by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, show 2 * N = 2 * (N - n) + 2 * n by omega,
      pow_add, mul_inv_rev]
    field_simp [hqb0.ne']
  have hr_le : (‖q b‖⁻¹ ^ 2) ^ N ≤ (r ^ 2) ^ (N - 1) :=
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
      (norm_inv_le_pvbsMultiDecayRate q hqb1) 2) N).trans
      (pow_le_pow_of_le_one (sq_nonneg r) (by nlinarith) (by omega))
  calc _ ≤ pvbsPartitionFn q N (S.erase b) := hsite
    _ = (‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ N) *
          ((‖q b‖ ^ 2) ^ (N - n) * pvbsPartitionFn q N (S.erase b)) := by
        linear_combination -pvbsPartitionFn q N (S.erase b) * hpow
    _ ≤ (B * (r ^ 2) ^ (N - 1)) * pvbsPartitionFn q N S :=
        mul_le_mul (mul_le_mul (norm_pow_le_pvbsBoundaryScale q b) hr_le
          (by positivity) (pvbsBoundaryScale_pos q).le)
          hZ (mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q N _))
          (mul_nonneg (pvbsBoundaryScale_pos q).le (by positivity))

open Classical in
/-- The weight carried by a species with `‖q b‖ < 1` at the last site is exponentially small. -/
private theorem sum_wtSq_last_site_le {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    (hnN : n ≤ N) (S : Finset (Fin n)) {b : Fin n} (hbS : b ∈ S) (hqb1 : ‖q b‖ < 1) :
    (∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ ⟨N - 1, by omega⟩ = b.succ then
        ∏ x : Fin N, (‖extP q (σ x)‖ ^ 2) ^ x.val else 0) ≤
      pvbsBoundaryScale q * (pvbsMultiDecayRate q ^ 2) ^ (N - 1) * pvbsPartitionFn q N S := by
  let r := pvbsMultiDecayRate q
  let B := pvbsBoundaryScale q
  have hqb0 : 0 < ‖q b‖ := norm_pos_iff.mpr (hq0 b)
  have hZ := pvbsPartitionFn_insert_ge_left (Finset.notMem_erase b S) hqb1 hnN
  rw [Finset.insert_erase hbS] at hZ
  have hpow : (‖q b‖ ^ 2) ^ n * ‖q b‖⁻¹ ^ (2 * n) = 1 := by
    rw [inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ hqb0.ne')]
  have hZle : pvbsPartitionFn q N (S.erase b) ≤ B * pvbsPartitionFn q N S :=
    calc pvbsPartitionFn q N (S.erase b)
        = ‖q b‖⁻¹ ^ (2 * n) * ((‖q b‖ ^ 2) ^ n * pvbsPartitionFn q N (S.erase b)) := by
          linear_combination -pvbsPartitionFn q N (S.erase b) * hpow
      _ ≤ B * pvbsPartitionFn q N S := mul_le_mul (norm_inv_pow_le_pvbsBoundaryScale q b)
          hZ (mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q N _))
          (pvbsBoundaryScale_pos q).le
  calc _ ≤ (‖q b‖ ^ 2) ^ (N - 1) * pvbsPartitionFn q N (S.erase b) :=
        sum_wtSq_at_site_le q N S hbS ⟨N - 1, by omega⟩
    _ ≤ (r ^ 2) ^ (N - 1) * (B * pvbsPartitionFn q N S) :=
        mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_pvbsMultiDecayRate q hqb1) 2) _) hZle (pvbsPartitionFn_nonneg q N _)
          (by positivity)
    _ = B * (r ^ 2) ^ (N - 1) * pvbsPartitionFn q N S := by ring

open Classical in
private theorem sum_exists_at_site_le_mul {N : ℕ} (S F : Finset (Fin n)) (x : Fin N)
    {w : Cfg (n + 1) N → ℝ} (hw : ∀ σ, 0 ≤ w σ) {ε c Z : ℝ} (hε : 0 ≤ ε) (hZ : 0 ≤ Z)
    (hc : (n : ℝ) * ε ≤ c)
    (h : ∀ b ∈ F, (∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = b.succ then w σ else 0) ≤ ε * Z) :
    (∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ F, σ x = b.succ then w σ else 0) ≤
      c * Z := by
  have hsum := (sum_exists_at_site_le S F x w hw).trans (Finset.sum_le_sum h)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hF : (F.card : ℝ) ≤ n := by exact_mod_cast (by simpa using F.card_le_univ)
  refine hsum.trans ((mul_le_mul_of_nonneg_right hF (mul_nonneg hε hZ)).trans ?_)
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hZ

/-- The reversed geometric sum in `‖q a‖⁻²` is bounded by one plus the gap denominators. -/
private theorem sum_inv_sq_pow_rev_le (q : Fin n → ℂ) {a : Fin n} (hqa1 : 1 < ‖q a‖) (N : ℕ) :
    (∑ x : Fin N, (‖q a‖⁻¹ ^ 2) ^ (N - 1 - x.val)) ≤ 1 + pvbsGapDenomSum q := by
  have hqa0 : 0 < ‖q a‖ := zero_lt_one.trans hqa1
  have hrev : (∑ x : Fin N, (‖q a‖⁻¹ ^ 2) ^ (N - 1 - x.val)) =
      ∑ x : Fin N, (‖q a‖⁻¹ ^ 2) ^ x.val :=
    (Finset.sum_congr rfl fun x _ => by
      rw [show N - 1 - x.val = (Fin.revPerm x).val by simp [Fin.val_rev]; omega]).trans
      (Equiv.sum_comp (Fin.revPerm (n := N)) (fun x : Fin N => (‖q a‖⁻¹ ^ 2) ^ x.val))
  have hlt1 : ‖q a‖⁻¹ ^ 2 < 1 := by
    have := inv_lt_one_of_one_lt₀ hqa1; nlinarith [inv_nonneg.mpr hqa0.le]
  have heq : (1 - ‖q a‖⁻¹ ^ 2)⁻¹ = 1 + (‖q a‖ ^ 2 - 1)⁻¹ := by
    have hne1 : ‖q a‖ ^ 2 - 1 ≠ 0 := by nlinarith
    have hne2 : ‖q a‖ ^ 2 ≠ 0 := by positivity
    rw [inv_pow]; field_simp [hne1, hne2]; ring
  rw [hrev]
  exact (geom_sum_le_inv_one_sub (sq_nonneg _) hlt1 N).trans
    (by rw [heq]; linarith [inv_sub_one_le_pvbsGapDenomSum q hqa1])

open Classical in
/-- If the good configurations carry a fixed fraction of the partition function and the closing bond
acts with a fixed amplitude on them, then the closing-bond energy has a uniform lower bound. -/
private theorem closingBond_lower_bound_of_good {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} [NeZero N] (hN : 2 ≤ N) {S : Finset (Fin n)} {r C₀ : ℝ}
    (hr1 : r < 1) (hrN : r ^ N ≤ 1 / 2) (hC₀_pos : 0 < C₀) (good : Cfg (n + 1) N → Prop)
    (hgood : (1 / (2 * C₀)) * pvbsPartitionFn q N S ≤ ∑ σ : Cfg (n + 1) N,
      if good σ then ∏ x : Fin N, (‖extP q (σ x)‖ ^ 2) ^ x.val else 0)
    (hrat : ∀ σ, good σ → NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧
      0 < ‖extP q (σ ⟨N - 1, by omega⟩)‖ ∧
      ‖extP q (σ ⟨0, by omega⟩)‖ ≤ r * ‖extP q (σ ⟨N - 1, by omega⟩)‖) :
    1 / (32 * C₀) * pvbsPartitionFn q N S ≤ ∑ σ : Cfg (n + 1) N,
      ‖toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S) σ‖ ^ 2 := by
  have hwtSq_eq (σ : Cfg (n + 1) N) :
      (∏ x : Fin N, (‖extP q (σ x)‖ ^ 2) ^ x.val) = ‖wt q η σ‖ ^ 2 := by
    rw [norm_pvbsMultiWeight q hη, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun x _ => by rw [← pow_mul, ← pow_mul, mul_comm x.val 2]
  have hpt : (1 / 16 : ℝ) * (∑ σ : Cfg (n + 1) N, if good σ then
        ∏ x : Fin N, (‖extP q (σ x)‖ ^ 2) ^ x.val else 0) ≤
      ∑ σ : Cfg (n + 1) N,
        ‖toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S) σ‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hg : good σ
    · rw [ite_eq_left hg, hwtSq_eq]
      obtain ⟨hnd, hset, hx0, hrat'⟩ := hrat σ hg
      exact closingBond_pointwise_lower_bound hη hN hnd hset hr1 hrN hx0 hrat'
    · rw [ite_eq_right hg, mul_zero]; positivity
  have hδ_eq : 1 / (32 * C₀) * pvbsPartitionFn q N S =
      (1 / 16 : ℝ) * ((1 / (2 * C₀)) * pvbsPartitionFn q N S) := by
    field_simp [hC₀_pos.ne']; ring
  linarith

open Classical in
/-- The partition function is bounded by the weights of the configurations whose site `x` carries a
species of `F`, is empty, or carries a species of `G`, when `F` and `G` cover `S`. -/
private theorem pvbsPartitionFn_le_sum_site {q : Fin n → ℂ} {N : ℕ} {S F G : Finset (Fin n)}
    (hFG : ∀ b ∈ S, b ∈ F ∨ b ∈ G) (x : Fin N) :
    pvbsPartitionFn q N S ≤
      (∑ σ : Cfg (n + 1) N,
        if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ F, σ x = b.succ then
          ∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val else 0) +
      (∑ σ : Cfg (n + 1) N,
        if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = 0 then
          ∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val else 0) +
      ∑ σ : Cfg (n + 1) N,
        if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ G, σ x = b.succ then
          ∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val else 0 := by
  let wtSq (σ : Cfg (n + 1) N) : ℝ := ∏ y : Fin N, (‖extP q (σ y)‖ ^ 2) ^ y.val
  have hwt_nn (σ : Cfg (n + 1) N) : 0 ≤ wtSq σ := Finset.prod_nonneg fun _ _ => by positivity
  rw [pvbsPartitionFn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  change (if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S then wtSq σ else 0) ≤
    (if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ F, σ x = b.succ then wtSq σ else 0) +
      (if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = 0 then wtSq σ else 0) +
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ G, σ x = b.succ then wtSq σ else 0
  have hw := hwt_nn σ
  by_cases h : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S
  · rw [ite_eq_left h]
    cases h0 : σ x using Fin.cases with
    | zero => simp only [h, and_self, ↓reduceIte]; split_ifs <;> linarith
    | succ b =>
      rcases hFG b (h.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, h0⟩) with hb | hb
      · have hm : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b' ∈ F, b.succ = b'.succ :=
          ⟨h.1, h.2, b, hb, rfl⟩
        rw [ite_eq_left hm]; split_ifs <;> linarith
      · have hm : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b' ∈ G, b.succ = b'.succ :=
          ⟨h.1, h.2, b, hb, rfl⟩
        rw [ite_eq_left hm]; split_ifs <;> linarith
  · rw [ite_eq_right h]; split_ifs <;> linarith

/-- **Uniform closing-bond energy lower bound on nonempty open-chain boundary states.**
For every `n : ℕ`, every admissible exchange phase `η`, and every nonzero noncritical parameter
vector `q : Fin n → ℂ` (`∀ i, q i ≠ 0 ∧ ‖q i‖ ≠ 1`), there exist `δ ∈ (0, 1]` and
`N₀ ≥ max 2 (n + 1)` such that for all `N ≥ N₀` and every nonempty `S ⊆ Fin n`,
`Re ⟨ψ_N(S), h_{N-1, 0} ψ_N(S)⟩ ≥ δ · Z_N(S)`. -/
theorem exists_closingBond_lower_bound_pvbsMultiOpenGroundState {q : Fin n → ℂ}
    {η : Fin n → Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1)
    (hη : IsPVBSExchangePhase η) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ δ ≤ 1 ∧ max 2 (n + 1) ≤ N₀ ∧
      ∀ (N : ℕ) (hN : 2 ≤ N), N₀ ≤ N → ∀ S : Finset (Fin n), S.Nonempty →
        haveI : NeZero N := ⟨by omega⟩;
        δ * pvbsPartitionFn q N S ≤
          (⟪ψOpen q η N S,
            toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S)⟫_ℂ).re := by
  classical
  let r := pvbsMultiDecayRate q
  let D := pvbsGapDenomSum q
  let B := pvbsBoundaryScale q
  let C₀ : ℝ := 2 + D
  let δ : ℝ := 1 / (32 * C₀)
  have hr0 := pvbsMultiDecayRate_nonneg q
  have hr1 := pvbsMultiDecayRate_lt_one hq1
  have hD0 := pvbsGapDenomSum_nonneg q
  have hBpos := pvbsBoundaryScale_pos q
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; linarith
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
  have ht1 : Filter.Tendsto (fun N : ℕ => r ^ N) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have ht2 : Filter.Tendsto (fun N : ℕ => (n : ℝ) * B * (r ^ 2) ^ (N - 1))
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r)
      (by nlinarith)).comp (Filter.tendsto_sub_atTop_nat 1)).const_mul ((n : ℝ) * B)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((ht1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))).and
      (ht2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * C₀))))).and
      (Filter.eventually_ge_atTop (max 2 (n + 1))))
  refine ⟨δ, N₀, hδpos, hδ1, (hN₀ N₀ le_rfl).2, fun N hN hNN₀ S hS => ?_⟩
  let : NeZero N := ⟨by omega⟩
  obtain ⟨⟨hrN_lt, htail_lt⟩, hNge⟩ := hN₀ N hNN₀
  have hrN : r ^ N ≤ 1 / 2 := hrN_lt.le
  have htail : (n : ℝ) * B * (r ^ 2) ^ (N - 1) ≤ 1 / (4 * C₀) := htail_lt.le
  have hnN : n ≤ N := by have := (le_max_right 2 (n + 1)).trans hNge; omega
  let e0 : Fin N := ⟨0, by omega⟩
  let eL : Fin N := ⟨N - 1, by omega⟩
  let wtSq (σ : Cfg (n + 1) N) : ℝ := ∏ x : Fin N, (‖extP q (σ x)‖ ^ 2) ^ x.val
  have hwt_nn (σ : Cfg (n + 1) N) : 0 ≤ wtSq σ := Finset.prod_nonneg fun _ _ => by positivity
  have hZnn := pvbsPartitionFn_nonneg q N S
  rw [(re_inner_and_norm_le_of_isStarProjection
    (isStarProjection_pvbsMultiRingInteraction_term q η hN eL) _).1, PiLp.norm_sq_eq_of_L2]
  let Slt := S.filter fun i : Fin n => ‖q i‖ < 1
  let Sgt := S.filter fun i : Fin n => 1 < ‖q i‖
  let badGt := ∑ σ : Cfg (n + 1) N,
    if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ Sgt, σ e0 = b.succ then wtSq σ else 0
  have hbadGt_le : badGt ≤ (1 / (4 * C₀)) * pvbsPartitionFn q N S := by
    exact sum_exists_at_site_le_mul S Sgt e0 hwt_nn (by positivity) hZnn
      (by rwa [mul_assoc] at htail) fun b hb => sum_wtSq_first_site_le q hq1 hN hnN S
        (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
  have hfinish := closingBond_lower_bound_of_good (S := S) (q := q) hη hN hr1 hrN hC₀_pos
  by_cases hSlt : Slt.Nonempty
  · obtain ⟨a, ha_mem⟩ := hSlt
    have haS := (Finset.mem_filter.mp ha_mem).1
    have hqa1 := (Finset.mem_filter.mp ha_mem).2
    let Mlt := ∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ Slt, σ e0 = b.succ then wtSq σ
      else 0
    let M0 := ∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ e0 = 0 then wtSq σ else 0
    let badLt := ∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ Slt, σ eL = b.succ then wtSq σ
      else 0
    have hpart : pvbsPartitionFn q N S ≤ Mlt + M0 + badGt :=
      pvbsPartitionFn_le_sum_site (fun b hb => (lt_or_gt_of_ne (hq1 b)).imp
        (fun h => Finset.mem_filter.mpr ⟨hb, h⟩) (fun h => Finset.mem_filter.mpr ⟨hb, h⟩)) e0
    have hM0_le : M0 ≤ D * Mlt :=
      (sum_wtSq_zero_le_of_swap S haS e0 (fun x => (‖q a‖ ^ 2) ^ x.val) (fun _ => by positivity)
        fun σ x h0 hx => by simpa [e0] using wtSq_comp_swap_zero h0 hx).trans
      (mul_le_mul ((geom_sum_le_inv_one_sub (sq_nonneg _)
          (by nlinarith [norm_nonneg (q a)]) N).trans (inv_one_sub_le_pvbsGapDenomSum q hqa1))
        (Finset.sum_le_sum fun σ _ => by
          by_cases h : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ e0 = a.succ
          · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1, a, ha_mem, h.2.2⟩]
          · rw [ite_eq_right h]; split_ifs <;> linarith [hwt_nn σ])
        (Finset.sum_nonneg fun σ _ => by split_ifs <;> linarith [hwt_nn σ]) hD0)
    have hbadLt_le : badLt ≤ (1 / (4 * C₀)) * pvbsPartitionFn q N S := by
      exact sum_exists_at_site_le_mul S Slt eL hwt_nn (by positivity) hZnn
        (by rwa [mul_assoc] at htail) fun b hb => sum_wtSq_last_site_le hq0 hN hnN S
          (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    let good (σ : Cfg (n + 1) N) : Prop := NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧
      (∃ b ∈ Slt, σ e0 = b.succ) ∧ ∀ c ∈ Slt, σ eL ≠ c.succ
    refine hfinish good ?_ ?_
    · have hMlt_nn : 0 ≤ Mlt :=
        Finset.sum_nonneg fun σ _ => by split_ifs <;> linarith [hwt_nn σ]
      have hMgt_le : badGt ≤ (1 / 4 : ℝ) * pvbsPartitionFn q N S := hbadGt_le.trans
        (mul_le_mul_of_nonneg_right (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          dsimp [C₀]; linarith) hZnn)
      have hMlt_ge : (3 / (4 * C₀)) * pvbsPartitionFn q N S ≤ Mlt := by
        have h1 : (3 / 4 : ℝ) * pvbsPartitionFn q N S ≤ C₀ * Mlt := by dsimp [C₀]; linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      calc (1 / (2 * C₀)) * pvbsPartitionFn q N S
          = (3 / (4 * C₀)) * pvbsPartitionFn q N S - (1 / (4 * C₀)) * pvbsPartitionFn q N S := by
              field_simp [hC₀_pos.ne']; ring
        _ ≤ Mlt - badLt := sub_le_sub hMlt_ge hbadLt_le
        _ ≤ _ := sub_le_iff_le_add.mpr (by
              dsimp only [Mlt, badLt]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun σ _ => ?_
              by_cases h1 :
                  NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ Slt, σ e0 = b.succ
              · rw [ite_eq_left h1]; by_cases h2 : ∀ c ∈ Slt, σ eL ≠ c.succ
                · rw [ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h2⟩]
                  split_ifs <;> linarith [hwt_nn σ]
                · have h2' : ∃ c ∈ Slt, σ eL = c.succ := by push Not at h2; exact h2
                  rw [ite_eq_right (fun hg => h2 hg.2.2.2), zero_add,
                    ite_eq_left ⟨h1.1, h1.2.1, h2'⟩]
              · rw [ite_eq_right h1]; split_ifs <;> linarith [hwt_nn σ])
    · rintro σ ⟨hnd, hset, ⟨b, hb_mem, h0⟩, hnot⟩
      have hx1 : 1 ≤ ‖extP q (σ eL)‖ := by
        cases hL : σ eL using Fin.cases with
        | zero => simp [pvbsMultiExtParam]
        | succ c =>
          have hcS : c ∈ S := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, eL, hL⟩
          have hnotlt : ¬ ‖q c‖ < 1 := fun hlt => hnot c (Finset.mem_filter.mpr ⟨hcS, hlt⟩) hL
          simp only [pvbsMultiExtParam, Fin.cases_succ]; linarith
      exact ⟨hnd, hset, lt_of_lt_of_le zero_lt_one hx1, by
        rw [h0]; simp only [pvbsMultiExtParam, Fin.cases_succ]
        exact (norm_le_pvbsMultiDecayRate q (Finset.mem_filter.mp hb_mem).2).trans
          (le_mul_of_one_le_right hr0 hx1)⟩
  · have hSgt_mem (i : Fin n) (hi : i ∈ S) : 1 < ‖q i‖ := (lt_or_gt_of_ne (hq1 i)).resolve_left
      fun hlt => hSlt ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
    obtain ⟨a, haS⟩ := hS
    have hqa1 := hSgt_mem a haS
    have hqa0 : 0 < ‖q a‖ := zero_lt_one.trans hqa1
    let MR := ∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ S, σ eL = b.succ then wtSq σ else 0
    let M0' := ∑ σ : Cfg (n + 1) N,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ eL = 0 then wtSq σ else 0
    have hpart : pvbsPartitionFn q N S ≤ MR + M0' := by
      have h := pvbsPartitionFn_le_sum_site (q := q) (S := S) (F := S) (G := ∅)
        (fun b hb => .inl hb) eL
      simp only [Finset.notMem_empty, false_and, exists_false, and_false, ↓reduceIte,
        Finset.sum_const_zero, add_zero] at h
      exact h
    have hM0'_le : M0' ≤ (1 + D) * MR := by
      have hsw := sum_wtSq_zero_le_of_swap S haS eL (fun x => (‖q a‖⁻¹ ^ 2) ^ (N - 1 - x.val))
        (fun _ => by positivity) fun σ x h0 hx => by
          have hpow : (‖q a‖ ^ 2) ^ (N - 1) * (‖q a‖⁻¹ ^ 2) ^ (N - 1 - x.val) =
              (‖q a‖ ^ 2) ^ x.val := by
            have := x.isLt
            rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul,
              show 2 * (N - 1) = 2 * x.val + 2 * (N - 1 - x.val) by omega, pow_add,
              mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hqa0.ne'), mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hqa0.ne')) <|
            (wtSq_comp_swap_zero (x₀ := eL) h0 hx).trans (by rw [← mul_assoc, hpow])
      exact hsw.trans (mul_le_mul (sum_inv_sq_pow_rev_le q hqa1 N) (Finset.sum_le_sum fun σ _ => by
          by_cases h : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ eL = a.succ
          · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1, a, haS, h.2.2⟩]
          · rw [ite_eq_right h]; split_ifs <;> linarith [hwt_nn σ])
        (Finset.sum_nonneg fun σ _ => by split_ifs <;> linarith [hwt_nn σ]) (by linarith))
    let good' (σ : Cfg (n + 1) N) : Prop :=
      NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ (∃ b ∈ S, σ eL = b.succ) ∧ σ e0 = 0
    refine hfinish good' ?_ ?_
    · have hMR_ge : (1 / C₀) * pvbsPartitionFn q N S ≤ MR := by
        rw [one_div, inv_mul_le_iff₀ hC₀_pos]; dsimp [C₀]; linarith
      have hcoef : (1 / (2 * C₀) : ℝ) ≤ 1 / C₀ - 1 / (4 * C₀) := by
        rw [show 1 / C₀ - 1 / (4 * C₀) = 3 / (4 * C₀) by field_simp [hC₀_pos.ne']; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (1 / (2 * C₀)) * pvbsPartitionFn q N S
          ≤ (1 / C₀ - 1 / (4 * C₀)) * pvbsPartitionFn q N S :=
              mul_le_mul_of_nonneg_right hcoef hZnn
        _ = (1 / C₀) * pvbsPartitionFn q N S - (1 / (4 * C₀)) * pvbsPartitionFn q N S := by ring
        _ ≤ MR - badGt := sub_le_sub hMR_ge hbadGt_le
        _ ≤ _ := sub_le_iff_le_add.mpr (by
              dsimp only [MR, badGt]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun σ _ => ?_
              by_cases h1 :
                  NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ ∃ b ∈ S, σ eL = b.succ
              · rw [ite_eq_left h1]; by_cases h0 : σ e0 = 0
                · rw [ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h0⟩]
                  split_ifs <;> linarith [hwt_nn σ]
                · obtain ⟨b₀, hb₀⟩ := Fin.exists_succ_eq.mpr h0
                  have hb₀S : b₀ ∈ S :=
                    h1.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0, hb₀.symm⟩
                  rw [ite_eq_right (fun hg => h0 hg.2.2.2), zero_add,
                    ite_eq_left ⟨h1.1, h1.2.1, b₀,
                      Finset.mem_filter.mpr ⟨hb₀S, hSgt_mem b₀ hb₀S⟩, hb₀.symm⟩]
              · rw [ite_eq_right h1]; split_ifs <;> linarith [hwt_nn σ])
    · rintro σ ⟨hnd, hset, ⟨b, hbS, hL⟩, h0⟩
      have hqb1 := hSgt_mem b hbS
      have hqb0 : 0 < ‖q b‖ := zero_lt_one.trans hqb1
      refine ⟨hnd, hset, by rw [hL]; simpa [pvbsMultiExtParam] using hqb0, ?_⟩
      rw [hL, h0]; simp only [pvbsMultiExtParam, Fin.cases_zero, Fin.cases_succ, norm_one]
      rw [show (1 : ℝ) = ‖q b‖⁻¹ * ‖q b‖ from (inv_mul_cancel₀ hqb0.ne').symm]
      exact mul_le_mul_of_nonneg_right (norm_inv_le_pvbsMultiDecayRate q hqb1) hqb0.le

/-! ### Section 2: Uniform periodic spectral gap (`N ≥ 2`) and phase-diagram dichotomy -/

private theorem two_term_lower_bound {γ δ a b u w : ℝ} (hγ : 0 < γ) (hδ1 : δ ≤ 1)
    (hb : 0 ≤ b) (hbw : b ≤ w) (hau : δ * u ^ 2 ≤ a ^ 2) :
    (γ / (2 + γ)) * δ * (u ^ 2 + w ^ 2) ≤ γ * w ^ 2 + (a - b) ^ 2 := by
  have hquad : (γ / (2 + γ)) * a ^ 2 ≤ (a - b) ^ 2 + (γ / 2) * b ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * a - (2 + γ) * b)]
  have hcoef : (γ / (2 + γ)) * δ ≤ γ / 2 := (mul_le_of_le_one_right (by positivity) hδ1).trans
    (div_le_div_of_nonneg_left hγ.le (by positivity) (by linarith))
  have hbw2 : b ^ 2 ≤ w ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hau (show 0 ≤ γ / (2 + γ) by positivity),
    sq_nonneg u, sq_nonneg w]

/-- **Uniform periodic multi-particle spectral gap for nonzero noncritical parameters.**
For every `n : ℕ`, every admissible exchange phase `η`, and every `q : Fin n → ℂ` with
`∀ i, q i ≠ 0 ∧ ‖q i‖ ≠ 1`, there exists `γ > 0` such that `pvbsMultiRingInteraction q η N` is
gapped above `0` with gap `γ` across all particle-number sectors for every ring length `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II; arXiv:1212.3718, Sections 2–3. -/
theorem exists_pos_isGapped_pvbsMultiRing_of_ne_zero {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ := by
  classical
  obtain ⟨γ_open, hγ_open_pos, hγ_open⟩ :=
    exists_pos_isGapped_pvbsMultiOpen_of_ne_zero hq0 hq1 hη
  obtain ⟨δ, N₀, hδpos, hδ1, hN₀ge, hclose_lb⟩ :=
    exists_closingBond_lower_bound_pvbsMultiOpenGroundState hq0 hq1 hη
  let γ_tail : ℝ := (γ_open / (2 + γ_open)) * δ
  have hγ_tail_pos : 0 < γ_tail := by dsimp [γ_tail]; positivity
  have htail_gap : ∀ (N : ℕ) (hN : 2 ≤ N), N₀ ≤ N → haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ_tail := by
    intro N hN hNN₀
    let : NeZero N := ⟨by omega⟩
    have hnN : n < N := by have := (le_max_right 2 (n + 1)).trans (hN₀ge.trans hNN₀); omega
    rw [ManyBody.isGapped_zero_iff_inner (posSemidef_pvbsMultiRingInteraction_hamiltonian q η)]
    refine ⟨groundSpace_pvbsMultiRingInteraction_ne_bot q hη hN, fun v hv => ?_⟩
    let K := ker (toEuclideanLin (Hopen q η N).hamiltonian)
    let u := K.starProjection v
    let w := v - u
    have huK : u ∈ K := Submodule.starProjection_apply_mem K v
    have hwK : w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hv_eq : v = u + w := (add_sub_cancel u v).symm
    have hpy : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) u w
        ((Submodule.mem_orthogonal (𝕜 := ℂ) _ _).mp hwK u huK)
      rw [← hv_eq, ← sq, ← sq, ← sq] at h; exact h
    have hvac_v : ⟪single (0 : Cfg (n + 1) N) (1 : ℂ), v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (𝕜 := ℂ) _ _).mp hv _
        (vacuum_mem_ker_pvbsMultiRingInteraction q hη hN)
    have hvac_u : ⟪single (0 : Cfg (n + 1) N) (1 : ℂ), u⟫_ℂ = 0 := by
      have hvac_K : single (0 : Cfg (n + 1) N) (1 : ℂ) ∈ K := by
        rw [← pvbsMultiOpenGroundState_empty_eq_vacuum q η N]
        exact pvbsMultiOpenGroundState_mem_ker hq0 hη N ∅
      have hvac_w : ⟪single (0 : Cfg (n + 1) N) (1 : ℂ), w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal (𝕜 := ℂ) _ _).mp hwK _ hvac_K
      have hadd : ⟪single (0 : Cfg (n + 1) N) (1 : ℂ), u + w⟫_ℂ =
          ⟪single (0 : Cfg (n + 1) N) (1 : ℂ), u⟫_ℂ + ⟪single (0 : Cfg (n + 1) N) (1 : ℂ), w⟫_ℂ :=
        inner_add_right _ _ _
      rw [← hv_eq, hvac_v, hvac_w, add_zero] at hadd; exact hadd.symm
    let eL : Fin N := ⟨N - 1, by omega⟩
    let P := toEuclideanLin ((Hring q η N).term eL)
    have hPstar := isStarProjection_pvbsMultiRingInteraction_term q η hN eL
    have hPu_lb : δ * ‖u‖ ^ 2 ≤ ‖P u‖ ^ 2 := by
      let c (S : Finset (Fin n)) : ℂ := ⟪ψOpen q η N S, u⟫_ℂ / (pvbsPartitionFn q N S : ℂ)
      have hc0 : c ∅ = 0 := by simp [c, pvbsMultiOpenGroundState_empty_eq_vacuum, hvac_u]
      have hu_exp : u = ∑ S ∈ univ.erase ∅, c S • ψOpen q η N S := by
        have h1 : u = ∑ S : Finset (Fin n), c S • ψOpen q η N S :=
          ker_pvbsMultiOpenInteraction_expand hq0 hη (by omega) huK
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))), hc0,
          zero_smul, zero_add]
      have hu_norm : ‖u‖ ^ 2 = ∑ S ∈ univ.erase ∅, ‖c S‖ ^ 2 * pvbsPartitionFn q N S := by
        conv_lhs => rw [hu_exp]
        rw [norm_sq_sum_of_inner_eq_zero fun S₁ _ S₂ _ hne => by
          rw [inner_smul_left, inner_smul_right,
            inner_pvbsMultiOpenGroundState_eq_zero q η N hne, mul_zero, mul_zero]]
        exact Finset.sum_congr rfl fun S _ => by
          rw [norm_smul, mul_pow, norm_sq_pvbsMultiOpenGroundState q hη]
      have hPu_norm : ‖P u‖ ^ 2 =
          ∑ S ∈ univ.erase ∅, ‖c S‖ ^ 2 * ‖P (ψOpen q η N S)‖ ^ 2 := by
        have hPu_exp : P u = ∑ S ∈ univ.erase ∅, c S • P (ψOpen q η N S) := by
          conv_lhs => rw [hu_exp]
          rw [map_sum]; exact Finset.sum_congr rfl fun S _ => map_smul P (c S) _
        rw [hPu_exp, norm_sq_sum_of_inner_eq_zero fun S₁ _ S₂ _ hne => by
          rw [inner_smul_left, inner_smul_right,
            inner_closingBond_pvbsMultiOpenGroundState_eq_zero q hη hN hne,
            mul_zero, mul_zero]]
        exact Finset.sum_congr rfl fun S _ => by rw [norm_smul, mul_pow]
      rw [hu_norm, hPu_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      have hlb := hclose_lb N hN hNN₀ S
        (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS).1)
      rw [(re_inner_and_norm_le_of_isStarProjection hPstar _).1] at hlb
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hlb (sq_nonneg _)
    have hHopen_psd := Interaction.posSemidef_hamiltonian_chainTranslates
      (posSemidef_pvbsMultiLocalMatrix q η) N
    have hopen_w := ((ManyBody.isGapped_zero_iff_inner hHopen_psd).mp (hγ_open hN)).2 w hwK
    have hopen_v : (⟪v, toEuclideanLin (Hopen q η N).hamiltonian v⟫_ℂ).re =
        (⟪w, toEuclideanLin (Hopen q η N).hamiltonian w⟫_ℂ).re := by
      have hHu : toEuclideanLin (Hopen q η N).hamiltonian u = 0 := LinearMap.mem_ker.mp huK
      have huw : ⟪u, toEuclideanLin (Hopen q η N).hamiltonian w⟫_ℂ = 0 := by
        rw [← (Matrix.isPositive_toEuclideanLin_iff.mpr hHopen_psd).isSymmetric, hHu,
          inner_zero_left]
      conv_lhs => rw [hv_eq, map_add, hHu, zero_add, inner_add_left, huw, zero_add]
    have hclose_v : (‖P u‖ - ‖P w‖) ^ 2 ≤ (⟪v, P v⟫_ℂ).re := by
      rw [(re_inner_and_norm_le_of_isStarProjection hPstar _).1, hv_eq, map_add]
      have habs : |‖P u‖ - ‖P w‖| ≤ ‖P u + P w‖ := by
        simpa only [norm_neg, sub_neg_eq_add] using abs_norm_sub_norm_le (P u) (-P w)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at hsq
    have hring_v : (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re =
        (⟪v, toEuclideanLin (Hopen q η N).hamiltonian v⟫_ℂ).re + (⟪v, P v⟫_ℂ).re := by
      rw [pvbsMultiRingInteraction_hamiltonian_eq_open_add_closing q η hN, map_add,
        LinearMap.add_apply, inner_add_right, Complex.add_re]
    have hcomb := two_term_lower_bound hγ_open_pos hδ1 (norm_nonneg (P w))
      (re_inner_and_norm_le_of_isStarProjection hPstar w).2 hPu_lb
    rw [hpy, hring_v, hopen_v]; linarith
  have hsmall (N : ℕ) : ∃ κ : ℝ, 0 < κ ∧ (∀ (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (Hring q η N).hamiltonian 0 κ) := by
    by_cases hN : 2 ≤ N
    · let : NeZero N := ⟨by omega⟩
      obtain ⟨κ, hκpos, hκ⟩ := ManyBody.exists_pos_forall_hasEigenvalue
        (posSemidef_pvbsMultiRingInteraction_hamiltonian q η (N := N))
      exact ⟨κ, hκpos, fun _ =>
        ManyBody.isGapped_zero_iff.mpr
          ⟨groundSpace_pvbsMultiRingInteraction_ne_bot q hη hN, hκ⟩⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hN⟩
  choose κ hκpos hκgap using hsmall
  let S_fin : Finset ℕ := insert N₀ (Finset.Ico 2 N₀)
  let γ : ℝ := S_fin.inf' (Finset.insert_nonempty _ _) fun N => if N < N₀ then κ N else γ_tail
  refine ⟨γ, (Finset.lt_inf'_iff _).mpr fun N _ => by split_ifs; exacts [hκpos N, hγ_tail_pos],
    fun N hN => ?_⟩
  let : NeZero N := ⟨by omega⟩
  by_cases hlt : N < N₀
  · have hle : γ ≤ κ N := by
      have hmem : N ∈ S_fin := Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hN, hlt⟩)
      have h1 := Finset.inf'_le (f := fun M => if M < N₀ then κ M else γ_tail) hmem
      simpa [hlt] using h1
    exact (hκgap N hN).mono hle
  · have hle : γ ≤ γ_tail := by
      have hmem : N₀ ∈ S_fin := Finset.mem_insert_self N₀ (Finset.Ico 2 N₀)
      have h1 := Finset.inf'_le (f := fun M => if M < N₀ then κ M else γ_tail) hmem
      simpa [lt_irrefl] using h1
    exact (htail_gap N hN (not_lt.mp hlt)).mono hle

/-- **Full general `n`-species multi-particle periodic uniform spectral gap theorem.**
For every `n : ℕ`, every admissible exchange phase `η`, and every complex parameter vector
`q : Fin n → ℂ` with `∀ i, ‖q i‖ ≠ 1` (covering arbitrary mixtures of `q i = 0`, `0 < ‖q i‖ < 1`,
and `1 < ‖q i‖`), there exists `γ > 0` such that `pvbsMultiRingInteraction q η N` is gapped above
`0` with gap `γ` across all particle-number sectors for every ring length `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II; arXiv:1212.3718, Sections 2–3. -/
theorem exists_pos_isGapped_pvbsMultiRing {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ := by
  obtain ⟨_, hq0', hnorm', hη', hred⟩ := pvbsMultiRing_zeroParam_reduction q hη
  obtain ⟨γ', hγ'pos, hγ'gap⟩ :=
    exists_pos_isGapped_pvbsMultiRing_of_ne_zero hq0' (fun j => hnorm' j ▸ hq1 _) hη'
  exact ⟨min 1 γ', lt_min zero_lt_one hγ'pos, fun N hN => (hred N hN).2 (hγ'gap N hN)⟩

/-- **Complete periodic phase-diagram dichotomy for the general `n`-species PVBS model.**
For every `n : ℕ`, every admissible exchange phase `η`, and every `q : Fin n → ℂ`, the full
`(n + 1)^N`-dimensional periodic Hamiltonian `pvbsMultiRingInteraction q η N` has a uniform
positive spectral gap across all ring lengths `N ≥ 2` if and only if `∀ i : Fin n, ‖q i‖ ≠ 1`. -/
theorem exists_pos_isGapped_pvbsMultiRing_iff (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) :
    (∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ) ↔
      ∀ i : Fin n, ‖q i‖ ≠ 1 :=
  ⟨fun ⟨γ, hγ, hgap⟩ i hi =>
      not_exists_pos_uniform_gap_pvbsMultiRing_of_exists_norm_eq_one q hη ⟨i, hi⟩
        ⟨γ, hγ, 2, fun N hN _ => hgap N hN⟩,
    fun hq1 => exists_pos_isGapped_pvbsMultiRing hq1 hη⟩

/-- **Eventual periodic phase-diagram dichotomy for the general `n`-species PVBS model.**
An eventual uniform positive periodic spectral gap for all sufficiently large `N` holds if and only
if `∀ i : Fin n, ‖q i‖ ≠ 1`. -/
theorem exists_pos_eventual_isGapped_pvbsMultiRing_iff (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) :
    (∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 2 ≤ N), N₀ ≤ N →
      haveI : NeZero N := ⟨by omega⟩; ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ) ↔
      ∀ i : Fin n, ‖q i‖ ≠ 1 :=
  ⟨fun h i hi => not_exists_pos_uniform_gap_pvbsMultiRing_of_exists_norm_eq_one q hη ⟨i, hi⟩ h,
    fun hq1 => by
      obtain ⟨γ, hγ, hgap⟩ := exists_pos_isGapped_pvbsMultiRing hq1 hη
      exact ⟨γ, hγ, 2, fun N hN _ => hgap N hN⟩⟩

end MPSTensor
