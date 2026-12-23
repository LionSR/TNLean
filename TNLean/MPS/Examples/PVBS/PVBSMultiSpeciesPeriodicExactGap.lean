/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicGap
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesEdgeGapBound

/-!
# Exact Multi-Species Periodic PVBS Thermodynamic Spectral Gap

Establishes that Bachmann and Nachtergaele's conjectured thermodynamic spectral gap
`min_i (1 - ‖q i‖)² / (1 + ‖q i‖²)` (`arXiv:1112.4097` / PRB 86, 035149, Section II, following
eq. (8)) holds **exactly** on the periodic ring for every species count `n ≥ 1`, every admissible
exchange phase matrix `η`, and every noncritical parameter vector `q : Fin n → ℂ`
(`∀ i, ‖q i‖ ≠ 1`, including arbitrary mixtures of `q i = 0`, `0 < ‖q i‖ < 1`, and `1 < ‖q i‖`):

1. **Conjectured gap and contraction modulus:** defines `pvbsMultiDecayMod q hn`
   (`max_i min(‖q i‖, ‖q i‖⁻¹)`) and `pvbsMultiConjecturedGap q hn`
   (`min_i (1 - ‖q i‖)² / (1 + ‖q i‖²)`) and proves their exact identification
   `pvbsMultiConjecturedGap q hn = (1 - λ)² / (1 + λ²)`.
2. **Exact pair-projector Cauchy--Schwarz bound and cyclic binary transitions:** for `0 ≤ λ < 1`
   and `‖z‖ ≤ λ`, proves
   `((1 - λ) / (1 + λ²)) ‖x‖² - (λ(1 - λ) / (1 + λ²)) ‖y‖² ≤ ‖x - z y‖² / (1 + ‖z‖²)`.
   Combined with the cyclic transition identity `K_{0→1}(f) = K_{1→0}(f)` on `Fin N → Bool`, this
   yields `Re ⟨v, H^{ring}_{q, η, N} v⟩ ≥ pvbsMultiConjecturedGap q hn ‖v‖²` for every `N ≥ 2` on
   all configurations having at least one vacuum site and at least one occupied site.
3. **Zero-vacuum block-chopping lower bound:** on any ring `N ≥ m (n + 1)` (`m ≥ 1`), chopping
   into `m` disjoint contiguous `(n + 1)`-site open blocks (each carrying a duplicate species on
   zero-vacuum configurations by pigeonhole) and applying `exists_pos_isGapped_pvbsMultiOpen` yields
   `Re ⟨v, H^{ring}_{q, η, N} v⟩ ≥ m · γ_open · ‖v‖²` on the zero-vacuum sector.
4. **Exact periodic thermodynamic gap and finite-ring resonance attainment:** combining both sectors
   gives `IsGapped (H^{ring}_{q, η, N}) 0 (pvbsMultiConjecturedGap q hn)` for all `N ≥ N₀`, while
   the periodic one-particle Fourier dispersion yields the matching finite-ring and asymptotic upper
   bounds, exact thermodynamic gap convergence, and exact finite-ring attainment under phase
   resonance `q i₀ = 0 ∨ (q i₀ / ‖q i₀‖)^N = 1`.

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
open Equiv (swap)
open Finset (univ)
open EuclideanSpace (single)
/-- A cached instance: `map_sum` and `map_zero` for a linear equivalence otherwise repeat a slow
search for this instance at every use. -/
private local instance (priority := high) addMonoidHomClass_linearEquiv {E F : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] :
    AddMonoidHomClass (E ≃ₗ[ℂ] F) E F where
  map_add f := f.map_add
  map_zero f := f.map_zero

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "Hring" => pvbsMultiRingInteraction
local notation "Hopen" => pvbsMultiOpenInteraction
local notation "extP" => pvbsMultiExtParam
local notation "extE" => pvbsMultiExtPhase
variable {n : ℕ}

/-! ### Section 1: Conjectured gap and maximum contraction modulus -/

/-- Maximum effective contraction modulus `max_i min(‖q i‖, ‖q i‖⁻¹)` over `n > 0` species.
Zero parameters contribute `0` since `0⁻¹ = 0` in `ℝ`. -/
def pvbsMultiDecayMod (q : Fin n → ℂ) (hn : 0 < n) : ℝ :=
  univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i => min ‖q i‖ ‖q i‖⁻¹

/-- Bachmann--Nachtergaele conjectured multi-species thermodynamic spectral gap
`min_i (1 - ‖q i‖)² / (1 + ‖q i‖²)` (`arXiv:1112.4097`, Section II, following eq. (8)). -/
def pvbsMultiConjecturedGap (q : Fin n → ℂ) (hn : 0 < n) : ℝ :=
  univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i => (1 - ‖q i‖) ^ 2 / (1 + ‖q i‖ ^ 2)

private theorem min_self_inv_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ min r r⁻¹ :=
  le_min hr (inv_nonneg.mpr hr)
private theorem min_self_inv_le_one {r : ℝ} : min r r⁻¹ ≤ 1 := by
  by_cases h1 : r ≤ 1
  · exact (min_le_left _ _).trans h1
  · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ (not_le.mp h1).le)
private theorem min_self_inv_lt_one {r : ℝ} (hne : r ≠ 1) : min r r⁻¹ < 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (min_le_left _ _).trans_lt hlt
  · exact (min_le_right _ _).trans_lt (inv_lt_one_of_one_lt₀ hgt)
private theorem gapFn_min_self_inv {r : ℝ} (hr : 0 ≤ r) :
    (1 - min r r⁻¹) ^ 2 / (1 + (min r r⁻¹) ^ 2) = (1 - r) ^ 2 / (1 + r ^ 2) := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    by_cases h1 : r ≤ 1
    · rw [min_eq_left (h1.trans ((one_le_inv₀ hrp).mpr h1))]
    · have hgt : 1 < r := not_le.mp h1
      rw [min_eq_right ((inv_le_one_of_one_le₀ hgt.le).trans hgt.le)]
      have hd1 : 1 + r ^ 2 ≠ 0 := by positivity
      have hd2 : 1 + (r⁻¹) ^ 2 ≠ 0 := by positivity
      field_simp [hrp.ne', hd1, hd2]; ring
private theorem gapFn_anti {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) :
    (1 - s) ^ 2 / (1 + s ^ 2) ≤ (1 - r) ^ 2 / (1 + r ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (1 - r) ^ 2 * (1 + s ^ 2) - (1 - s) ^ 2 * (1 + r ^ 2) =
      2 * (s - r) * (1 - r * s) := by ring
  have hprod : r * s ≤ 1 := by nlinarith only [hr, hrs, hs]
  nlinarith only [hrs, hprod]

/-- The maximum effective contraction modulus is nonnegative. -/
theorem pvbsMultiDecayMod_nonneg (q : Fin n → ℂ) (hn : 0 < n) : 0 ≤ pvbsMultiDecayMod q hn :=
  (min_self_inv_nonneg (norm_nonneg (q ⟨0, hn⟩))).trans
    (Finset.le_sup' (f := fun i => min ‖q i‖ ‖q i‖⁻¹) (Finset.mem_univ ⟨0, hn⟩))
/-- The maximum effective contraction modulus is at most `1`. -/
theorem pvbsMultiDecayMod_le_one (q : Fin n → ℂ) (hn : 0 < n) : pvbsMultiDecayMod q hn ≤ 1 :=
  Finset.sup'_le _ _ fun _ _ => min_self_inv_le_one
/-- For noncritical parameters (`∀ i, ‖q i‖ ≠ 1`), `pvbsMultiDecayMod q hn < 1`. -/
theorem pvbsMultiDecayMod_lt_one {q : Fin n → ℂ} (hn : 0 < n) (hq : ∀ i, ‖q i‖ ≠ 1) :
    pvbsMultiDecayMod q hn < 1 :=
  (Finset.sup'_lt_iff _).mpr fun i _ => min_self_inv_lt_one (hq i)
/-- Identification of the conjectured multi-species gap with `(1 - λ)² / (1 + λ²)` at
`λ = pvbsMultiDecayMod q hn`. -/
theorem pvbsMultiConjecturedGap_eq_decayMod (q : Fin n → ℂ) (hn : 0 < n) :
    pvbsMultiConjecturedGap q hn =
      (1 - pvbsMultiDecayMod q hn) ^ 2 / (1 + pvbsMultiDecayMod q hn ^ 2) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i => min ‖q i‖ ‖q i‖⁻¹)
    calc pvbsMultiConjecturedGap q hn
        ≤ (1 - ‖q i₀‖) ^ 2 / (1 + ‖q i₀‖ ^ 2) :=
          Finset.inf'_le (f := fun i => (1 - ‖q i‖) ^ 2 / (1 + ‖q i‖ ^ 2)) (Finset.mem_univ i₀)
      _ = (1 - min ‖q i₀‖ ‖q i₀‖⁻¹) ^ 2 / (1 + (min ‖q i₀‖ ‖q i₀‖⁻¹) ^ 2) :=
          (gapFn_min_self_inv (norm_nonneg _)).symm
      _ = (1 - pvbsMultiDecayMod q hn) ^ 2 / (1 + pvbsMultiDecayMod q hn ^ 2) := by rw [← hi₀]; rfl
  · rw [pvbsMultiConjecturedGap, Finset.le_inf'_iff]; intro i _
    rw [← gapFn_min_self_inv (norm_nonneg (q i))]
    exact gapFn_anti (min_self_inv_nonneg (norm_nonneg _))
      (Finset.le_sup' (f := fun j => min ‖q j‖ ‖q j‖⁻¹) (Finset.mem_univ i))
      (pvbsMultiDecayMod_le_one q hn)
/-- For noncritical parameters (`∀ i, ‖q i‖ ≠ 1`), `pvbsMultiConjecturedGap q hn > 0`. -/
theorem pvbsMultiConjecturedGap_pos {q : Fin n → ℂ} (hn : 0 < n) (hq : ∀ i, ‖q i‖ ≠ 1) :
    0 < pvbsMultiConjecturedGap q hn := by
  rw [pvbsMultiConjecturedGap_eq_decayMod]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (pvbsMultiDecayMod_lt_one hn hq).ne'))
    (by positivity)
/-- `pvbsMultiConjecturedGap q hn ≤ 1` for every parameter vector `q`. -/
theorem pvbsMultiConjecturedGap_le_one (q : Fin n → ℂ) (hn : 0 < n) :
    pvbsMultiConjecturedGap q hn ≤ 1 := by
  rw [pvbsMultiConjecturedGap_eq_decayMod, div_le_one (by positivity)]
  nlinarith only [pvbsMultiDecayMod_nonneg q hn, hn]
/-- The conjectured gap is bounded above by the bulk gap of every individual species `i : Fin n`. -/
theorem pvbsMultiConjecturedGap_le_species (q : Fin n → ℂ) (hn : 0 < n) (i : Fin n) :
    pvbsMultiConjecturedGap q hn ≤ (1 - ‖q i‖) ^ 2 / (1 + ‖q i‖ ^ 2) :=
  Finset.inf'_le (f := fun j => (1 - ‖q j‖) ^ 2 / (1 + ‖q j‖ ^ 2)) (Finset.mem_univ i)
/-- Some species `i₀ : Fin n` attains `pvbsMultiConjecturedGap q hn`. -/
theorem exists_species_eq_pvbsMultiConjecturedGap (q : Fin n → ℂ) (hn : 0 < n) :
    ∃ i₀ : Fin n, (1 - ‖q i₀‖) ^ 2 / (1 + ‖q i₀‖ ^ 2) = pvbsMultiConjecturedGap q hn := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i => (1 - ‖q i‖) ^ 2 / (1 + ‖q i‖ ^ 2))
  exact ⟨i₀, hi₀.symm⟩

/-! ### Section 2: Exact pair-projector Cauchy--Schwarz bound and cyclic transitions -/

private theorem norm_sub_sq_complex (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (star u * v).re + ‖v‖ ^ 2 := by
  have h := norm_sub_sq_real u v
  have hin : @inner ℝ ℂ _ u v = (star u * v).re := by rw [Complex.inner, mul_comm]; rfl
  linarith only [h, hin]

/-- Exact pair-projector Cauchy--Schwarz lower bound: for `0 ≤ l < 1`, `‖z‖ ≤ l`, and `x, y : ℂ`,
`((1 - l) / (1 + l²)) ‖x‖² - (l(1 - l) / (1 + l²)) ‖y‖² ≤ ‖x - z y‖² / (1 + ‖z‖²)`. -/
theorem pvbsPair_cauchySchwarz_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {z : ℂ} (hz : ‖z‖ ≤ l)
    (x y : ℂ) :
    ((1 - l) / (1 + l ^ 2)) * ‖x‖ ^ 2 - (l * (1 - l) / (1 + l ^ 2)) * ‖y‖ ^ 2 ≤
      ‖x - z * y‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
  set r : ℝ := ‖z‖; have hr0 : 0 ≤ r := norm_nonneg z
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have h1l : 0 < 1 + l ^ 2 := by positivity
  by_cases hlz : l = 0
  · subst hlz; have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm hz hr0); simp [hz0, r]
  · have hlp : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hlz)
    set A : ℝ := (1 - l) / (1 + l ^ 2); set B : ℝ := l * (1 - l) / (1 + l ^ 2)
    set c₁ : ℝ := 1 - (1 + r ^ 2) * A; set c₂ : ℝ := r ^ 2 + (1 + r ^ 2) * B
    have hc₁_eq : (1 + l ^ 2) * c₁ = l * (1 + r ^ 2) + (l ^ 2 - r ^ 2) := by
      dsimp only [c₁, A]; field_simp [h1l.ne']; ring
    have hc₁_pos : 0 < c₁ := by
      have : 0 < (1 + l ^ 2) * c₁ := by rw [hc₁_eq]; nlinarith only [hl0, hz, hr0, hlp]
      nlinarith only [this]
    have hdisc_eq : (1 + l ^ 2) ^ 2 * (c₁ * c₂ - r ^ 2) =
        (1 - l ^ 2) * (l ^ 2 - r ^ 2) * (1 + r ^ 2) := by
      dsimp only [c₁, c₂, A, B]; field_simp [h1l.ne']; ring
    have hdisc : 0 ≤ c₁ * c₂ - r ^ 2 := by
      have : 0 ≤ (1 + l ^ 2) ^ 2 * (c₁ * c₂ - r ^ 2) := by
        rw [hdisc_eq]; exact mul_nonneg (mul_nonneg (by nlinarith only [hl0,
          hl1]) (by nlinarith only [hl0, hz, hr0])) h1r.le
      nlinarith only [sq_pos_of_pos h1l, h1l, this]
    have hsq : 0 ≤ ‖(c₁ : ℂ) * x - z * y‖ ^ 2 + (c₁ * c₂ - r ^ 2) * ‖y‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg _))
    have hexp : ‖(c₁ : ℂ) * x - z * y‖ ^ 2 + (c₁ * c₂ - r ^ 2) * ‖y‖ ^ 2 =
        c₁ * (c₁ * ‖x‖ ^ 2 - 2 * (star x * (z * y)).re + c₂ * ‖y‖ ^ 2) := by
      have hre : (star ((c₁ : ℂ) * x) * (z * y)).re = c₁ * (star x * (z * y)).re := by
        rw [star_mul, RCLike.star_def, Complex.conj_ofReal, mul_comm (starRingEnd ℂ x),
          mul_assoc, Complex.re_ofReal_mul]
      rw [norm_sub_sq_complex, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₁_pos.le,
        norm_mul, hre]
      change (c₁ * ‖x‖) ^ 2 - 2 * (c₁ * (star x * (z * y)).re) + (r * ‖y‖) ^ 2 +
        (c₁ * c₂ - r ^ 2) * ‖y‖ ^ 2 = _; ring
    have hquad : 0 ≤ c₁ * ‖x‖ ^ 2 - 2 * (star x * (z * y)).re + c₂ * ‖y‖ ^ 2 := by
      rw [hexp] at hsq; nlinarith only [hc₁_pos, hsq]
    rw [le_div_iff₀ h1r, norm_sub_sq_complex, norm_mul]
    change (A * ‖x‖ ^ 2 - B * ‖y‖ ^ 2) * (1 + r ^ 2) ≤
      ‖x‖ ^ 2 - 2 * (star x * (z * y)).re + (r * ‖y‖) ^ 2
    dsimp only [c₁, c₂] at hquad; nlinarith only [hquad]

/-- On any cyclic Boolean word `f : Fin N → Bool` (`N ≥ 1`), the number of `false → true` cyclic
transitions equals the number of `true → false` cyclic transitions. -/
theorem card_cyclic_false_true_eq_true_false {N : ℕ} [NeZero N] (f : Fin N → Bool) :
    (univ.filter fun k : Fin N => f k = false ∧ f (cyclicForwardSite k 1) = true).card =
      (univ.filter fun k : Fin N => f k = true ∧ f (cyclicForwardSite k 1) = false).card := by
  let g (b : Bool) : ℤ := if b then 1 else 0
  have htel : (∑ k : Fin N, (g (f (cyclicForwardSite k 1)) - g (f k))) = 0 := by
    rw [Finset.sum_sub_distrib,
      show (∑ k : Fin N, g (f (cyclicForwardSite k 1))) = ∑ k : Fin N, g (f k) by
        simpa only [cyclicSuccessorEquiv_apply] using
          Equiv.sum_comp (cyclicSuccessorEquiv N) (fun x => g (f x)), sub_self]
  have hpt (k : Fin N) : g (f (cyclicForwardSite k 1)) - g (f k) =
      (if f k = false ∧ f (cyclicForwardSite k 1) = true then (1 : ℤ) else 0) -
        (if f k = true ∧ f (cyclicForwardSite k 1) = false then (1 : ℤ) else 0) := by
    cases f k <;> cases f (cyclicForwardSite k 1) <;> rfl
  simp_rw [hpt] at htel
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at htel
  exact Int.ofNat.inj (sub_eq_zero.mp htel)

/-- Any cyclic Boolean word taking both values `true` and `false` has at least one `false → true`
cyclic transition. -/
theorem one_le_card_cyclic_false_true {N : ℕ} [NeZero N] (f : Fin N → Bool)
    (ht : ∃ x : Fin N, f x = true) (hf : ∃ y : Fin N, f y = false) :
    1 ≤ (univ.filter fun k : Fin N => f k = false ∧ f (cyclicForwardSite k 1) = true).card := by
  obtain ⟨x, hx⟩ := ht; obtain ⟨y, hy⟩ := hf; by_contra hlt
  have h0 : ∀ k : Fin N, f k = false → f (cyclicForwardSite k 1) = false := fun k hk => by
    by_contra hne
    have hpos : 0 < (univ.filter fun j : Fin N =>
        f j = false ∧ f (cyclicForwardSite j 1) = true).card :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, hk, Bool.eq_true_of_not_eq_false hne⟩⟩
    omega
  have hall : ∀ m : ℕ, f (cyclicForwardSite y m) = false := fun m => by
    induction m with
    | zero =>
      rwa [show cyclicForwardSite y 0 = y from
        Fin.ext (by simp [cyclicForwardSite, Nat.mod_eq_of_lt y.isLt])]
    | succ m ih =>
      rw [← show cyclicForwardSite (cyclicForwardSite y m) 1 = cyclicForwardSite y (m + 1) from
        Fin.ext (by simp only [cyclicForwardSite, Nat.mod_add_mod, add_assoc])]
      exact h0 _ ih
  have hreach : cyclicForwardSite y (N - y.val + x.val) = x := Fin.ext (by
    simp only [cyclicForwardSite]
    rw [show y.val + (N - y.val + x.val) = N + x.val by have := y.isLt; omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt x.isLt])
  have := hall (N - y.val + x.val); rw [hreach, hx] at this; exact Bool.false_ne_true this.symm

/-! ### Section 3: Exact binary-partition lower bound on vacuum-containing configurations -/

private theorem mul_star_norm_sq' (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
private theorem extE_conj' {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η)
    (a b : Fin (n + 1)) : extE η b a = star (extE η a b) :=
  Fin.cases (Fin.cases (by simp [pvbsMultiExtPhase]) (fun _ => by simp [pvbsMultiExtPhase]) b)
    (fun i => Fin.cases (by simp [pvbsMultiExtPhase]) (hη.conj_symm i) b) a
private theorem extE_mul_swap'' {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η)
    (a b : Fin (n + 1)) : extE η a b * extE η b a = 1 := by
  rw [extE_conj' hη a b, mul_star_norm_sq', norm_pvbsMultiExtPhase_eq_one hη]; norm_num
private theorem pvbsLocalStep_pair_norm_sq {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {a b : Fin (n + 1)} (hab : a ≠ b)
    (hqa : 0 < ‖extP q a‖) (x y : ℂ) :
    ‖pvbsLocalStep q η a b x y‖ ^ 2 + ‖pvbsLocalStep q η b a y x‖ ^ 2 =
      ‖extP q a * x - extE η b a * extP q b * y‖ ^ 2 / (‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2) := by
  have hd : 0 < ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 := by positivity
  let w := extP q a * x - extE η b a * extP q b * y
  have h1 : pvbsLocalStep q η a b x y =
      star (extP q a) * w / ((‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pvbsLocalStep, hab, ↓reduceIte, hd.ne']
    congr 1; dsimp only [w]; push_cast; linear_combination -x * mul_star_norm_sq' (extP q a)
  have h2 : pvbsLocalStep q η b a y x =
      -(extE η a b * star (extP q b) * w) / ((‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pvbsLocalStep, hab.symm, ↓reduceIte, add_comm (‖extP q b‖ ^ 2), hd.ne']
    congr 1; dsimp only [w]; push_cast
    linear_combination -y * mul_star_norm_sq' (extP q b) -
      (extP q b * star (extP q b) * y) * extE_mul_swap'' hη a b
  rw [h1, h2, norm_div, norm_div, norm_neg, norm_mul, norm_mul, norm_mul,
    norm_pvbsMultiExtPhase_eq_one hη, one_mul, norm_star, norm_star,
    Complex.norm_real, Real.norm_of_nonneg hd.le]
  field_simp [hd.ne']; rfl
private theorem pvbsLocalStep_pair_lower_bound {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    {a b : Fin (n + 1)} (hab : a ≠ b) (hqa : 0 < ‖extP q a‖)
    (hrat : ‖extP q b‖ ≤ l * ‖extP q a‖) (x y : ℂ) :
    ((1 - l) / (1 + l ^ 2)) * ‖x‖ ^ 2 - (l * (1 - l) / (1 + l ^ 2)) * ‖y‖ ^ 2 ≤
      ‖pvbsLocalStep q η a b x y‖ ^ 2 + ‖pvbsLocalStep q η b a y x‖ ^ 2 := by
  rw [pvbsLocalStep_pair_norm_sq hη hab hqa x y]
  set qa := extP q a; set qb := extP q b; have hqa0 : qa ≠ 0 := norm_pos_iff.mp hqa
  let z : ℂ := extE η b a * qb / qa
  have hz_norm : ‖z‖ = ‖qb‖ / ‖qa‖ := by simp [z, norm_pvbsMultiExtPhase_eq_one hη]
  have hz_le : ‖z‖ ≤ l := by rw [hz_norm, div_le_iff₀ hqa]; exact hrat
  have hrewrite : ‖qa * x - extE η b a * qb * y‖ ^ 2 / (‖qa‖ ^ 2 + ‖qb‖ ^ 2) =
      ‖x - z * y‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
    rw [show qa * x - extE η b a * qb * y = qa * (x - z * y) by dsimp only [z]; field_simp [hqa0],
      norm_mul, mul_pow, hz_norm, div_pow]
    have hd1 : ‖qa‖ ^ 2 + ‖qb‖ ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + ‖qb‖ ^ 2 / ‖qa‖ ^ 2 ≠ 0 := by positivity
    field_simp [hqa.ne', hd1, hd2]
  rw [hrewrite]; exact pvbsPair_cauchySchwarz_le hl0 hl1 hz_le x y
private theorem re_inner_ring_term_eq_norm_sq {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (v : MSpace n N) :
    haveI : NeZero N := ⟨by omega⟩;
    (⟪v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ).re =
      ∑ σ : Cfg (n + 1) N, ‖toEuclideanLin ((Hring q η N).term k) v σ‖ ^ 2 := by
  let : NeZero N := ⟨by omega⟩
  have hP := isStarProjection_pvbsMultiRingInteraction_term q η hN k
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isSelfAdjoint
  have hid : toEuclideanLin ((Hring q η N).term k) (toEuclideanLin ((Hring q η N).term k) v) =
      toEuclideanLin ((Hring q η N).term k) v := by
    rw [← LinearMap.comp_apply, ← Matrix.toEuclideanLin_mul, hP.isIdempotentElem.eq]
  have hinner : ⟪v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ =
      ⟪toEuclideanLin ((Hring q η N).term k) v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ :=
    (by rw [hid] : ⟪v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ =
      ⟪v, toEuclideanLin ((Hring q η N).term k)
        (toEuclideanLin ((Hring q η N).term k) v)⟫_ℂ).trans (hsym v _).symm
  rw [hinner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← PiLp.norm_sq_eq_of_L2]; norm_cast

private theorem re_inner_ring_ge_binary_partition {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    (p : Fin (n + 1) → Bool)
    (hrat : ∀ a b : Fin (n + 1), p a = false → p b = true →
      0 < ‖extP q a‖ ∧ ‖extP q b‖ ≤ l * ‖extP q a‖)
    {v : MSpace n N}
    (hsupp : ∀ σ : Cfg (n + 1) N, v σ ≠ 0 →
      (∃ x : Fin N, p (σ x) = true) ∧ (∃ y : Fin N, p (σ y) = false)) :
    haveI : NeZero N := ⟨by omega⟩;
    ((1 - l) ^ 2 / (1 + l ^ 2)) * ‖v‖ ^ 2 ≤
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
  classical
  let : NeZero N := ⟨by omega⟩
  set A : ℝ := (1 - l) / (1 + l ^ 2); set B : ℝ := l * (1 - l) / (1 + l ^ 2)
  have hterm (k : Fin N) :
      (∑ σ : Cfg (n + 1) N,
          if p (σ k) = false ∧ p (σ (cyclicForwardSite k 1)) = true then A * ‖v σ‖ ^ 2 else 0) -
        (∑ σ : Cfg (n + 1) N,
          if p (σ k) = true ∧ p (σ (cyclicForwardSite k 1)) = false then B * ‖v σ‖ ^ 2 else 0) ≤
        (⟪v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ).re := by
    let xk := cyclicForwardSite k 1; let τ : Equiv.Perm (Fin N) := swap k xk
    let φ : Cfg (n + 1) N ≃ Cfg (n + 1) N := Equiv.arrowCongr τ (Equiv.refl _)
    have hφ_k (σ : Cfg (n + 1) N) : (φ σ) k = σ xk := by simp [φ, τ]
    have hφ_xk (σ : Cfg (n + 1) N) : (φ σ) xk = σ k := by simp [φ, τ]
    have hφ_inv (σ : Cfg (n + 1) N) : φ (φ σ) = σ := funext fun x => by simp [φ, τ]
    let S₁ := univ.filter fun σ : Cfg (n + 1) N => p (σ k) = false ∧ p (σ xk) = true
    let S₂ := univ.filter fun σ : Cfg (n + 1) N => p (σ k) = true ∧ p (σ xk) = false
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun σ h1 h2 => by
      have h1' := (Finset.mem_filter.mp h1).2.1; have h2' := (Finset.mem_filter.mp h2).2.1
      rw [h1'] at h2'; exact Bool.false_ne_true h2'
    have hS₂_sum (f : Cfg (n + 1) N → ℝ) : ∑ σ ∈ S₂, f σ = ∑ σ ∈ S₁, f (φ σ) := by
      symm; refine Finset.sum_bij (fun σ _ => φ σ) ?_ (fun _ _ _ _ h => φ.injective h) ?_
        (fun _ _ => rfl)
      · intro σ hσ; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hφ_k, h2], by rw [hφ_xk, h1]⟩
      · intro σ hσ; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
        exact ⟨φ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hφ_k, h2], by rw [hφ_xk, h1]⟩,
          hφ_inv σ⟩
    have hP_ge : ∑ σ ∈ S₁, (‖toEuclideanLin ((Hring q η N).term k) v σ‖ ^ 2 +
          ‖toEuclideanLin ((Hring q η N).term k) v (φ σ)‖ ^ 2) ≤
        (⟪v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ).re := by
      rw [re_inner_ring_term_eq_norm_sq hN k v, Finset.sum_add_distrib,
        ← hS₂_sum (fun σ => ‖toEuclideanLin ((Hring q η N).term k) v σ‖ ^ 2),
        ← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hpair_le : (∑ σ ∈ S₁, A * ‖v σ‖ ^ 2) - (∑ σ ∈ S₂, B * ‖v σ‖ ^ 2) ≤
        ∑ σ ∈ S₁, (‖toEuclideanLin ((Hring q η N).term k) v σ‖ ^ 2 +
          ‖toEuclideanLin ((Hring q η N).term k) v (φ σ)‖ ^ 2) := by
      rw [hS₂_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun σ hσ => ?_
      obtain ⟨hpf, hpt⟩ := (Finset.mem_filter.mp hσ).2
      have hne : σ k ≠ σ xk := fun h => by rw [h, hpt] at hpf; exact Bool.false_ne_true hpf.symm
      obtain ⟨hqa, hle⟩ := hrat (σ k) (σ xk) hpf hpt
      rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k v σ,
        toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k v (φ σ),
        show (φ σ) k = σ xk from hφ_k σ, show (φ σ) xk = σ k from hφ_xk σ,
        show (φ σ) ∘ τ = σ from hφ_inv σ]
      exact pvbsLocalStep_pair_lower_bound hη hl0 hl1 hne hqa hle (v σ) (v (φ σ))
    rw [← Finset.sum_filter, ← Finset.sum_filter]; exact hpair_le.trans hP_ge
  have hsum : (∑ k : Fin N,
        ((∑ σ : Cfg (n + 1) N,
            if p (σ k) = false ∧ p (σ (cyclicForwardSite k 1)) = true then A * ‖v σ‖ ^ 2 else 0) -
          (∑ σ : Cfg (n + 1) N,
            if p (σ k) = true ∧ p (σ (cyclicForwardSite k 1)) = false then
              B * ‖v σ‖ ^ 2 else 0))) ≤
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
    rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_le_sum fun k _ => hterm k
  calc ((1 - l) ^ 2 / (1 + l ^ 2)) * ‖v‖ ^ 2
      ≤ ((1 - l) ^ 2 / (1 + l ^ 2)) * ∑ σ : Cfg (n + 1) N,
          ((univ.filter fun k : Fin N =>
              p (σ k) = false ∧ p (σ (cyclicForwardSite k 1)) = true).card : ℝ) * ‖v σ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun σ _ => ?_
        by_cases hv0 : v σ = 0
        · simp [hv0]
        · obtain ⟨ht, hf⟩ := hsupp σ hv0
          have h1 : (1 : ℝ) ≤ ((univ.filter fun k : Fin N =>
              p (σ k) = false ∧ p (σ (cyclicForwardSite k 1)) = true).card : ℝ) := by
            exact_mod_cast one_le_card_cyclic_false_true (fun k => p (σ k)) ht hf
          nlinarith only [sq_nonneg ‖v σ‖, h1]
    _ = _ := by
        rw [Finset.sum_sub_distrib]
        conv_rhs => rw [Finset.sum_comm]
        conv_rhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, card_cyclic_false_true_eq_true_false (fun k => p (σ k)),
          show (1 - l) ^ 2 / (1 + l ^ 2) = A - B by
            dsimp only [A, B]; field_simp [show (1 + l ^ 2 : ℝ) ≠ 0 by positivity]]
        ring
    _ ≤ _ := hsum

private theorem re_inner_ring_split_of_swap_inv {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N)
    (P : Cfg (n + 1) N → Prop) [DecidablePred P]
    (hP : ∀ (σ : Cfg (n + 1) N) (a b : Fin N), P (σ ∘ swap a b) ↔ P σ) (v : MSpace n N) :
    haveI : NeZero N := ⟨by omega⟩;
    let v₁ : MSpace n N := WithLp.toLp 2 fun σ => if P σ then v σ else 0
    let v₂ : MSpace n N := WithLp.toLp 2 fun σ => if P σ then 0 else v σ
    ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 ∧
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re =
        (⟪v₁, toEuclideanLin (Hring q η N).hamiltonian v₁⟫_ℂ).re +
          (⟪v₂, toEuclideanLin (Hring q η N).hamiltonian v₂⟫_ℂ).re := by
  let : NeZero N := ⟨by omega⟩; intro v₁ v₂
  have hv_eq : v = v₁ + v₂ := by ext σ; simp only [PiLp.add_apply, v₁, v₂]; split_ifs <;> simp
  have hnorm : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by dsimp only [v₁, v₂]; split_ifs <;> simp
  have hHv₂_zero (σ : Cfg (n + 1) N) (hσ : P σ) :
      toEuclideanLin (Hring q η N).hamiltonian v₂ σ = 0 := by
    rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k]
    simp [v₂, hσ, (hP σ k _).mpr hσ, pvbsLocalStep]
  have h12 : ⟪v₁, toEuclideanLin (Hring q η N).hamiltonian v₂⟫_ℂ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_eq_zero fun σ _ => by
      by_cases hσ : P σ
      · rw [hHv₂_zero σ hσ, zero_mul]
      · simp [v₁, hσ]
  have h21 : ⟪v₂, toEuclideanLin (Hring q η N).hamiltonian v₁⟫_ℂ = 0 := by
    rw [← (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_pvbsMultiRingInteraction_hamiltonian q η)).isSymmetric,
      ← inner_conj_symm, h12, map_zero]
  refine ⟨hnorm, ?_⟩
  conv_lhs =>
    rw [hv_eq, map_add, inner_add_left, inner_add_right, inner_add_right, h12, h21,
      add_zero, zero_add]
  exact Complex.add_re _ _

/-- **Exact binary-partition lower bound on all vacuum-containing nonvacuum configurations.**
For every `n > 0`, every admissible exchange phase `η`, every noncritical `q : Fin n → ℂ`
(`∀ i, ‖q i‖ ≠ 1`), every ring length `N ≥ 2`, and every vector `v` supported on configurations
having at least one vacuum site (`σ y = 0`) and at least one occupied site (`σ x ≠ 0`),
`pvbsMultiConjecturedGap q hn * ‖v‖² ≤ Re ⟨v, H^{ring}_{q, η, N} v⟩`. -/
theorem re_inner_pvbsMultiRing_ge_conjectured_of_hasVac_nonVac {q : Fin n → ℂ}
    {η : Fin n → Fin n → ℂ} (hn : 0 < n) (hq : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η)
    {N : ℕ} (hN : 2 ≤ N) {v : MSpace n N} (hvac : v 0 = 0)
    (hzeroVac : ∀ σ : Cfg (n + 1) N, (∀ x : Fin N, σ x ≠ 0) → v σ = 0) :
    haveI : NeZero N := ⟨by omega⟩;
    pvbsMultiConjecturedGap q hn * ‖v‖ ^ 2 ≤
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
  classical
  let : NeZero N := ⟨by omega⟩
  set l : ℝ := pvbsMultiDecayMod q hn
  have hl0 := pvbsMultiDecayMod_nonneg q hn; have hl1 := pvbsMultiDecayMod_lt_one hn hq
  let hasSlt (σ : Cfg (n + 1) N) : Prop := ∃ x : Fin N, ‖extP q (σ x)‖ < 1
  have hSlt_inv (σ : Cfg (n + 1) N) (a b : Fin N) : hasSlt (σ ∘ swap a b) ↔ hasSlt σ :=
    ⟨fun ⟨x, hx⟩ => ⟨swap a b x, hx⟩, fun ⟨x, hx⟩ => ⟨swap a b x, by simpa using hx⟩⟩
  set v₁ : MSpace n N := WithLp.toLp 2 fun σ => if hasSlt σ then v σ else 0
  set v₂ : MSpace n N := WithLp.toLp 2 fun σ => if hasSlt σ then 0 else v σ
  obtain ⟨hnorm, hsplit⟩ := re_inner_ring_split_of_swap_inv (q := q) hη hN hasSlt hSlt_inv v
  have hv₁_ge : ((1 - l) ^ 2 / (1 + l ^ 2)) * ‖v₁‖ ^ 2 ≤
      (⟪v₁, toEuclideanLin (Hring q η N).hamiltonian v₁⟫_ℂ).re := by
    let p₁ (a : Fin (n + 1)) : Bool := decide (‖extP q a‖ < 1)
    refine re_inner_ring_ge_binary_partition hη hN hl0 hl1 p₁ (fun a b ha hb => ?_) (fun σ hσ => ?_)
    · have ha1 : 1 ≤ ‖extP q a‖ := by simpa [p₁] using ha
      have hb1 : ‖extP q b‖ < 1 := by simpa [p₁] using hb
      refine ⟨lt_of_lt_of_le zero_lt_one ha1, ?_⟩
      cases b using Fin.cases with
      | zero => simp [pvbsMultiExtParam] at hb1
      | succ i =>
        simp only [pvbsMultiExtParam, Fin.cases_succ] at hb1 ⊢
        have hmin : min ‖q i‖ ‖q i‖⁻¹ = ‖q i‖ := by
          by_cases h0 : ‖q i‖ = 0
          · simp [h0]
          · exact min_eq_left (hb1.le.trans ((one_le_inv₀ (lt_of_le_of_ne (norm_nonneg _)
              (Ne.symm h0))).mpr hb1.le))
        exact (hmin ▸ Finset.le_sup' (f := fun j => min ‖q j‖ ‖q j‖⁻¹) (Finset.mem_univ i)).trans
          (le_mul_of_one_le_right hl0 ha1)
    · have h1 : hasSlt σ := by by_contra hn1; exact hσ (by simp [v₁, hn1])
      have hv_ne : v σ ≠ 0 := by simpa [v₁, h1] using hσ
      obtain ⟨x, hx⟩ := h1
      obtain ⟨y, hy⟩ : ∃ y : Fin N, σ y = 0 := by
        by_contra hall; push Not at hall; exact hv_ne (hzeroVac σ hall)
      exact ⟨⟨x, by simp [p₁, hx]⟩, ⟨y, by simp [p₁, hy, pvbsMultiExtParam]⟩⟩
  have hv₂_ge : ((1 - l) ^ 2 / (1 + l ^ 2)) * ‖v₂‖ ^ 2 ≤
      (⟪v₂, toEuclideanLin (Hring q η N).hamiltonian v₂⟫_ℂ).re := by
    let p₂ (a : Fin (n + 1)) : Bool := decide (‖extP q a‖ ≤ 1)
    refine re_inner_ring_ge_binary_partition hη hN hl0 hl1 p₂ (fun a b ha hb => ?_) (fun σ hσ => ?_)
    · have ha1 : 1 < ‖extP q a‖ := by simpa [p₂] using ha
      have hb1 : ‖extP q b‖ ≤ 1 := by simpa [p₂] using hb
      refine ⟨zero_lt_one.trans ha1, ?_⟩
      cases a using Fin.cases with
      | zero => simp [pvbsMultiExtParam] at ha1
      | succ i =>
        simp only [pvbsMultiExtParam, Fin.cases_succ] at ha1 ⊢
        have hqi0 : 0 < ‖q i‖ := zero_lt_one.trans ha1
        have hle_l : ‖q i‖⁻¹ ≤ l :=
          (min_eq_right ((inv_le_one_of_one_le₀ ha1.le).trans ha1.le)) ▸
            Finset.le_sup' (f := fun j => min ‖q j‖ ‖q j‖⁻¹) (Finset.mem_univ i)
        exact hb1.trans (by
          rw [← inv_mul_cancel₀ hqi0.ne']; exact mul_le_mul_of_nonneg_right hle_l hqi0.le)
    · have hno : ¬ hasSlt σ := fun h1 => hσ (by simp [v₂, h1])
      have hv_ne : v σ ≠ 0 := by simpa [v₂, hno] using hσ
      obtain ⟨y, hy⟩ : ∃ y : Fin N, σ y = 0 := by
        by_contra hall; push Not at hall; exact hv_ne (hzeroVac σ hall)
      obtain ⟨x, hx⟩ : ∃ x : Fin N, σ x ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne ((funext hall : σ = 0) ▸ hvac)
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx
      have hx_gt : 1 < ‖extP q (σ x)‖ := by
        rw [← hi]; simp only [pvbsMultiExtParam, Fin.cases_succ]
        exact (lt_or_gt_of_ne (hq i)).resolve_left fun hlt =>
          hno ⟨x, by rw [← hi]; simpa [pvbsMultiExtParam]⟩
      exact ⟨⟨y, by simp [p₂, hy, pvbsMultiExtParam]⟩, ⟨x, by simp [p₂, not_le.mpr hx_gt]⟩⟩
  rw [pvbsMultiConjecturedGap_eq_decayMod q hn, hnorm, hsplit, mul_add]
  exact add_le_add hv₁_ge hv₂_ge

/-! ### Section 4: Zero-vacuum block-chopping lower bound -/

private theorem exists_zero_of_noDuplicateSpecies_succ {τ : Cfg (n + 1) (n + 1)}
    (hnd : NoDuplicateSpecies τ) : ∃ j : Fin (n + 1), τ j = 0 := by
  by_contra hall; push Not at hall
  let f : Fin (n + 1) → Fin n := fun j => (τ j).pred (hall j)
  obtain ⟨j₁, j₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hτ : τ j₁ = τ j₂ := by
    rw [← Fin.succ_pred (τ j₁) (hall j₁), ← Fin.succ_pred (τ j₂) (hall j₂)]
    exact congrArg Fin.succ hfeq
  exact hne (hnd j₁ j₂ (hall j₁) hτ)

private theorem re_inner_ring_block_ge_open {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hn : 0 < n) (hη : IsPVBSExchangePhase η) {γ_open : ℝ}
    (hgap : ManyBody.IsGapped (Hopen q η (n + 1)).hamiltonian 0 γ_open)
    {N a : ℕ} (haN : a + (n + 1) ≤ N) {v : MSpace n N}
    (hzeroVac : ∀ σ : Cfg (n + 1) N, (∃ x : Fin N, σ x = 0) → v σ = 0) :
    haveI : NeZero N := ⟨by omega⟩;
    γ_open * ‖v‖ ^ 2 ≤
      ∑ j : Fin n, (⟪v, toEuclideanLin ((Hring q η N).term ⟨a + j.val, by omega⟩) v⟫_ℂ).re := by
  let : NeZero N := ⟨by omega⟩
  let B : ℕ := n + 1
  let Out := {x : Fin N // ¬ (a ≤ x.val ∧ x.val < a + B)}
  let splitCfg : Cfg (n + 1) N ≃ (Out → Fin (n + 1)) × Cfg (n + 1) B :=
    { toFun := fun σ => (fun x => σ x.val, fun j => σ ⟨a + j.val, by omega⟩)
      invFun := fun p x =>
        if hx : a ≤ x.val ∧ x.val < a + B then p.2 ⟨x.val - a, by omega⟩ else p.1 ⟨x, hx⟩
      left_inv := fun σ => funext fun x => by
        dsimp only; split_ifs with hx
        · exact congrArg σ (Fin.ext (by dsimp; omega))
        · rfl
      right_inv := fun ⟨ρ, τ⟩ => Prod.ext (funext fun x => by simp [x.property]) (funext fun j => by
        have hj : a ≤ a + j.val ∧ a + j.val < a + B := ⟨by omega, by have := j.isLt; omega⟩
        change (if hx : a ≤ a + j.val ∧ a + j.val < a + B then τ ⟨a + j.val - a, by omega⟩
          else ρ ⟨⟨a + j.val, by omega⟩, hx⟩) = τ j
        rw [dite_eq_left hj]; exact congrArg τ (Fin.ext (by dsimp; omega))) }
  have hsymm_in (ρ : Out → Fin (n + 1)) (τ : Cfg (n + 1) B) (m : Fin B) :
      splitCfg.symm (ρ, τ) ⟨a + m.val, by have := m.isLt; omega⟩ = τ m := by
    have hm : a ≤ a + m.val ∧ a + m.val < a + B := ⟨by omega, by have := m.isLt; omega⟩
    change (if hx : a ≤ a + m.val ∧ a + m.val < a + B then τ ⟨a + m.val - a, by omega⟩
      else ρ ⟨⟨a + m.val, by omega⟩, hx⟩) = τ m
    rw [dite_eq_left hm]; exact congrArg τ (Fin.ext (by dsimp; omega))
  have hsymm_out (ρ : Out → Fin (n + 1)) (τ : Cfg (n + 1) B) (x : Out) :
      splitCfg.symm (ρ, τ) x.val = ρ x := by
    change (if hx : a ≤ x.val.val ∧ x.val.val < a + B then _ else ρ ⟨x.val, hx⟩) = ρ x
    rw [dite_eq_right x.property]
  let slice (ρ : Out → Fin (n + 1)) : MSpace n B := WithLp.toLp 2 fun τ => v (splitCfg.symm (ρ, τ))
  have hnorm : ‖v‖ ^ 2 = ∑ ρ : Out → Fin (n + 1), ‖slice ρ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ρ _ => by rw [PiLp.norm_sq_eq_of_L2]
  have hemb : Function.Injective fun m : Fin B =>
      (⟨a + m.val, by have := m.isLt; omega⟩ : Fin N) := fun x y h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hswap (ρ : Out → Fin (n + 1)) (τ : Cfg (n + 1) B) (j : Fin n) :
      splitCfg.symm (ρ, τ) ∘
          swap (⟨a + j.val, by omega⟩ : Fin N) (⟨a + j.val + 1, by omega⟩ : Fin N) =
        splitCfg.symm (ρ, τ ∘
          swap (⟨j.val, by omega⟩ : Fin B) (⟨j.val + 1, by omega⟩ : Fin B)) := by
    apply splitCfg.injective; rw [Equiv.apply_symm_apply]; apply Prod.ext
    · funext x
      have hx1 : x.val ≠ ⟨a + j.val, by omega⟩ := fun h =>
        x.property ⟨by rw [h]; dsimp; omega, by rw [h]; dsimp; have := j.isLt; omega⟩
      have hx2 : x.val ≠ ⟨a + j.val + 1, by omega⟩ := fun h =>
        x.property ⟨by rw [h]; dsimp; omega, by rw [h]; dsimp; have := j.isLt; omega⟩
      change splitCfg.symm (ρ, τ) (swap _ _ x.val) = ρ x
      rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, hsymm_out]
    · funext m
      change splitCfg.symm (ρ, τ) (swap _ _ ⟨a + m.val, by omega⟩) = τ (swap _ _ m)
      rw [show swap (⟨a + j.val, by omega⟩ : Fin N) (⟨a + j.val + 1, by omega⟩ : Fin N)
          ⟨a + m.val, by omega⟩ =
          ⟨a + (swap (⟨j.val, by omega⟩ : Fin B) (⟨j.val + 1, by omega⟩ : Fin B) m).val, by
            have := (swap (⟨j.val, by omega⟩ : Fin B) ⟨j.val + 1, by omega⟩ m).isLt; omega⟩ from
        hemb.swap_apply ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ m, hsymm_in]
  have hact (ρ : Out → Fin (n + 1)) (τ : Cfg (n + 1) B) (j : Fin n) :
      toEuclideanLin ((Hring q η N).term ⟨a + j.val, by omega⟩) v (splitCfg.symm (ρ, τ)) =
        toEuclideanLin ((Hopen q η B).term ⟨j.val, by omega⟩) (slice ρ) τ := by
    have hfwd : cyclicForwardSite (⟨a + j.val, by omega⟩ : Fin N) 1 = ⟨a + j.val + 1, by omega⟩ :=
      Fin.ext (by simp only [cyclicForwardSite]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega))
    have h1 : (⟨a + j.val + 1, by omega⟩ : Fin N) =
        ⟨a + (⟨j.val + 1, by omega⟩ : Fin B).val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη (by omega : 2 ≤ N),
      toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ B), hfwd,
      hsymm_in ρ τ ⟨j.val, by omega⟩, h1, hsymm_in ρ τ ⟨j.val + 1, by omega⟩, ← h1, hswap ρ τ j]
  have hinner_eq : (∑ j : Fin n,
        (⟪v, toEuclideanLin ((Hring q η N).term ⟨a + j.val, by omega⟩) v⟫_ℂ).re) =
      ∑ ρ : Out → Fin (n + 1),
        (⟪slice ρ, toEuclideanLin (Hopen q η B).hamiltonian (slice ρ)⟫_ℂ).re := by
    rw [← Complex.re_sum, ← Complex.re_sum]; congr 1
    calc _ = ∑ j : Fin n, ∑ ρ : Out → Fin (n + 1),
            ⟪slice ρ, toEuclideanLin ((Hopen q η B).term ⟨j.val, by omega⟩) (slice ρ)⟫_ℂ :=
          Finset.sum_congr rfl fun j _ => by
            simp only [PiLp.inner_apply, RCLike.inner_apply]
            rw [← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by
              rw [hact ρ τ j]
      _ = ∑ ρ : Out → Fin (n + 1), ∑ j : Fin n,
            ⟪slice ρ, toEuclideanLin ((Hopen q η B).term ⟨j.val, by omega⟩) (slice ρ)⟫_ℂ :=
          Finset.sum_comm
      _ = ∑ ρ : Out → Fin (n + 1),
            ⟪slice ρ, toEuclideanLin (Hopen q η B).hamiltonian (slice ρ)⟫_ℂ :=
          Finset.sum_congr rfl fun ρ _ => by
            rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum]
            exact Fintype.sum_equiv (finCongr (by dsimp [B]; omega)) _ _ fun _ => rfl
  have hHopen_psd := Interaction.posSemidef_hamiltonian_chainTranslates
    (posSemidef_pvbsMultiLocalMatrix q η) B
  rw [hnorm, hinner_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ _ => ?_
  have horth : slice ρ ∈ (ker (toEuclideanLin (Hopen q η B).hamiltonian))ᗮ :=
    mem_orthogonal_ker_pvbsMultiOpen_of_support_not_noDuplicateSpecies hη fun τ hnd => by
      obtain ⟨j, hj⟩ := exists_zero_of_noDuplicateSpecies_succ hnd
      exact hzeroVac (splitCfg.symm (ρ, τ))
        ⟨⟨a + j.val, by omega⟩, (hsymm_in ρ τ j).trans hj⟩
  exact ((ManyBody.isGapped_zero_iff_inner hHopen_psd).mp hgap).2 (slice ρ) horth

/-- **Zero-vacuum block-chopping lower bound.**
Whenever `H^{open}_{q, η, n + 1}` has spectral gap `γ_open` above `0`, chopping any ring of length
`N ≥ m (n + 1)` (`n > 0`, `m ≥ 1`) into `m` disjoint contiguous `(n + 1)`-site blocks yields
`m · γ_open · ‖v‖² ≤ Re ⟨v, H^{ring}_{q, η, N} v⟩` for every vector `v` supported exclusively on
zero-vacuum configurations. -/
theorem re_inner_pvbsMultiRing_ge_mul_open_of_zeroVac {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hn : 0 < n) (hη : IsPVBSExchangePhase η) {γ_open : ℝ}
    (hgap : ManyBody.IsGapped (Hopen q η (n + 1)).hamiltonian 0 γ_open)
    {m N : ℕ} (hm : 1 ≤ m) (hN : m * (n + 1) ≤ N) {v : MSpace n N}
    (hzeroVac : ∀ σ : Cfg (n + 1) N, (∃ x : Fin N, σ x = 0) → v σ = 0) :
    haveI : NeZero N := ⟨by nlinarith only [hm, hN]⟩;
    (m : ℝ) * γ_open * ‖v‖ ^ 2 ≤
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
  classical
  have hNpos : 0 < N := by nlinarith only [hm, hN]
  let : NeZero N := ⟨by omega⟩
  let bondMap : Fin m × Fin n → Fin N := fun p =>
    ⟨p.1.val * (n + 1) + p.2.val, by
      have hb : p.1.val + 1 ≤ m := p.1.isLt; have hj : p.2.val < n := p.2.isLt;
        nlinarith only [hN, hb, hj]⟩
  have hbond_inj : Function.Injective bondMap := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq
    have hv := congrArg Fin.val heq; dsimp only [bondMap] at hv
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    have hb : b₁.val = b₂.val := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : b₁.val + 1 ≤ b₂.val := hlt; nlinarith only [hv, hj₁, hlt]
      · have : b₂.val + 1 ≤ b₁.val := hgt; nlinarith only [hv, hj₂, hgt]
    exact Prod.ext (Fin.ext hb) (Fin.ext (by nlinarith only [hv, hb]))
  have hdrop : (∑ b : Fin m, ∑ j : Fin n,
        (⟪v, toEuclideanLin ((Hring q η N).term (bondMap (b, j))) v⟫_ℂ).re) ≤
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
    rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum,
      ← Fintype.sum_prod_type', ← Finset.sum_image (f := fun k : Fin N =>
        (⟪v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ).re) (fun _ _ _ _ h => hbond_inj h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun k =>
      (Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.nonneg_iff_posSemidef.mp <|
        Interaction.translationInvariant_term_nonneg (N := N)
          (posSemidef_pvbsMultiLocalMatrix q η).nonneg k)).re_inner_nonneg_right v
  refine le_trans ?_ hdrop
  rw [show (m : ℝ) * γ_open * ‖v‖ ^ 2 = ∑ _b : Fin m, γ_open * ‖v‖ ^ 2 by simp [mul_assoc]]
  exact Finset.sum_le_sum fun b _ =>
    re_inner_ring_block_ge_open hn hη hgap (a := b.val * (n + 1))
      (by have hb : b.val + 1 ≤ m := b.isLt; nlinarith only [hN, hb]) hzeroVac

/-! ### Section 5: Exact multi-species periodic-ring thermodynamic spectral gap -/

/-- **Exact periodic-ring conjectured spectral gap lower bound for all `N ≥ N₀`.**
For every `n > 0`, every admissible exchange phase `η`, and every noncritical `q : Fin n → ℂ`
(`∀ i, ‖q i‖ ≠ 1`), there exists `N₀ ≥ n + 1` such that `pvbsMultiRingInteraction q η N` is gapped
above `0` with the exact Bachmann--Nachtergaele conjectured gap `pvbsMultiConjecturedGap q hn` for
all ring lengths `N ≥ N₀`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, following eq. (8). -/
theorem exists_threshold_isGapped_pvbsMultiRing_conjectured {q : Fin n → ℂ}
    {η : Fin n → Fin n → ℂ} (hn : 0 < n) (hq : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) :
    ∃ N₀ : ℕ, n + 1 ≤ N₀ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), N₀ ≤ N →
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (Hring q η N).hamiltonian 0 (pvbsMultiConjecturedGap q hn) := by
  classical
  obtain ⟨γ_open, hγ_open_pos, hγ_open⟩ := exists_pos_isGapped_pvbsMultiOpen hq hη
  let m : ℕ := max 1 ⌈1 / γ_open⌉₊; have hm1 : 1 ≤ m := le_max_left 1 _
  have hmγ : 1 ≤ (m : ℝ) * γ_open := by
    have hmul := mul_le_mul_of_nonneg_right ((Nat.le_ceil (1 / γ_open)).trans
      (by exact_mod_cast le_max_right 1 ⌈1 / γ_open⌉₊ : (⌈1 / γ_open⌉₊ : ℝ) ≤ m)) hγ_open_pos.le
    rwa [div_mul_cancel₀ _ hγ_open_pos.ne'] at hmul
  have hc_le : pvbsMultiConjecturedGap q hn ≤ (m : ℝ) * γ_open :=
    (pvbsMultiConjecturedGap_le_one q hn).trans hmγ
  refine ⟨m * (n + 1), by nlinarith only [hm1], fun N hN hNN₀ => ?_⟩
  let : NeZero N := ⟨by omega⟩
  rw [ManyBody.isGapped_zero_iff_inner (posSemidef_pvbsMultiRingInteraction_hamiltonian q η)]
  refine ⟨groundSpace_pvbsMultiRingInteraction_ne_bot q hη hN, fun v hv => ?_⟩
  have hv0 : v 0 = 0 := by
    simpa [EuclideanSpace.inner_single_left] using (Submodule.mem_orthogonal (𝕜 := ℂ) _ _).mp hv
      (single (0 : Cfg (n + 1) N) (1 : ℂ)) (vacuum_mem_ker_pvbsMultiRingInteraction q hη hN)
  let hasVac (σ : Cfg (n + 1) N) : Prop := ∃ x : Fin N, σ x = 0
  have hhasVac_inv (σ : Cfg (n + 1) N) (a b : Fin N) : hasVac (σ ∘ swap a b) ↔ hasVac σ :=
    ⟨fun ⟨x, hx⟩ => ⟨swap a b x, hx⟩, fun ⟨x, hx⟩ => ⟨swap a b x, by simpa using hx⟩⟩
  set v₁ : MSpace n N := WithLp.toLp 2 fun σ => if hasVac σ then v σ else 0
  set v₂ : MSpace n N := WithLp.toLp 2 fun σ => if hasVac σ then 0 else v σ
  obtain ⟨hnorm, hsplit⟩ := re_inner_ring_split_of_swap_inv (q := q) hη hN hasVac hhasVac_inv v
  have hv₁_ge : pvbsMultiConjecturedGap q hn * ‖v₁‖ ^ 2 ≤
      (⟪v₁, toEuclideanLin (Hring q η N).hamiltonian v₁⟫_ℂ).re :=
    re_inner_pvbsMultiRing_ge_conjectured_of_hasVac_nonVac hn hq hη hN (by simp [v₁, hv0])
      fun σ hall => by dsimp only [v₁]; exact ite_eq_right fun ⟨x, hx⟩ => hall x hx
  have hv₂_ge : pvbsMultiConjecturedGap q hn * ‖v₂‖ ^ 2 ≤
      (⟪v₂, toEuclideanLin (Hring q η N).hamiltonian v₂⟫_ℂ).re :=
    (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)).trans <|
      re_inner_pvbsMultiRing_ge_mul_open_of_zeroVac hn hη (hγ_open (by omega)) hm1 hNN₀
        fun σ hex => by dsimp only [v₂]; exact ite_eq_left hex
  rw [hnorm, hsplit, mul_add]; exact add_le_add hv₁_ge hv₂_ge

/-- Finite-ring one-particle dispersion upper bound: for every `N ≥ 2` and every noncritical
species `i : Fin n` (`‖q i‖ ≠ 1`), any spectral gap `γ` of `H^{ring}_{q, η, N}` satisfies
`γ ≤ pvbsPeriodicMinDispersion ‖q i‖ (q i).arg N`. -/
theorem pvbsMultiRing_gap_le_periodicMinDispersion (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) (i : Fin n) (hqi : ‖q i‖ ≠ 1) {γ : ℝ}
    (hgap : haveI : NeZero N := ⟨by omega⟩; ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ) :
    γ ≤ pvbsPeriodicMinDispersion ‖q i‖ (q i).arg N := by
  let : NeZero N := ⟨by omega⟩
  rw [pvbsPeriodicMinDispersion, dite_eq_left (by omega : 0 < N), Finset.le_inf'_iff]; intro m _
  obtain ⟨hne, heig⟩ := toEuclideanLin_pvbsMultiRingInteraction_fourierMode q hη hN i m
  have hpos : 0 < pvbsPeriodicDispersion ‖q i‖ (q i).arg N m := by
    have hc : 0 < (‖q i‖ - 1) ^ 2 / (1 + ‖q i‖ ^ 2) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hqi)) (by positivity)
    rw [show (‖q i‖ - 1) ^ 2 / (1 + ‖q i‖ ^ 2) = 1 - 2 * ‖q i‖ / (1 + ‖q i‖ ^ 2) by
      field_simp [show (1 + ‖q i‖ ^ 2 : ℝ) ≠ 0 by positivity]; ring] at hc
    rw [pvbsPeriodicDispersion]
    have ha : 0 ≤ 2 * ‖q i‖ / (1 + ‖q i‖ ^ 2) := by positivity
    nlinarith only [Real.cos_le_one (2 * Real.pi * (m.val : ℝ) / (N : ℝ) + (q i).arg), hc, ha]
  rcases hgap.2 _ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heig, hne⟩) with h0 | hle
  · exact absurd (Complex.ofReal_injective h0) hpos.ne'
  · simpa only [zero_add] using Complex.real_le_real.mp hle
/-- Explicit finite-ring cosine upper bound for every noncritical species `i : Fin n` (`N ≥ 2`):
`γ ≤ 1 - (2 ‖q i‖ / (1 + ‖q i‖²)) cos(π / N)`. -/
theorem pvbsMultiRing_gap_le_species_cos (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) (i : Fin n) (hqi : ‖q i‖ ≠ 1) {γ : ℝ}
    (hgap : haveI : NeZero N := ⟨by omega⟩; ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ) :
    γ ≤ 1 - (2 * ‖q i‖ / (1 + ‖q i‖ ^ 2)) * Real.cos (Real.pi / (N : ℝ)) :=
  (pvbsMultiRing_gap_le_periodicMinDispersion q hη hN i hqi hgap).trans
    (pvbsPeriodicMinDispersion_bounds ‖q i‖ (norm_nonneg _) (q i).arg (by omega)).2
/-- Asymptotic upper bound: any eventual uniform periodic-ring spectral gap `γ` is bounded above by
`pvbsMultiConjecturedGap q hn`. -/
theorem pvbsMultiRing_eventual_gap_le_conjectured {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hn : 0 < n) (hq : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) {γ : ℝ}
    (hgap : ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 2 ≤ N), N₀ ≤ N →
      haveI : NeZero N := ⟨by omega⟩; ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ) :
    γ ≤ pvbsMultiConjecturedGap q hn := by
  obtain ⟨N₀, hN₀⟩ := hgap; obtain ⟨i₀, hi₀⟩ := exists_species_eq_pvbsMultiConjecturedGap q hn
  rw [← hi₀, show (1 - ‖q i₀‖) ^ 2 = (‖q i₀‖ - 1) ^ 2 by ring]
  refine ge_of_tendsto (tendsto_pvbsPeriodicMinDispersion ‖q i₀‖ (norm_nonneg _) (q i₀).arg) ?_
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
  exact pvbsMultiRing_gap_le_periodicMinDispersion q hη ((le_max_right N₀ 2).trans hN) i₀ (hq i₀)
    (hN₀ N ((le_max_right N₀ 2).trans hN) ((le_max_left N₀ 2).trans hN))
/-- **Exact multi-species periodic-ring thermodynamic spectral gap theorem.**
For every `n > 0`, every admissible exchange phase `η`, every noncritical `q : Fin n → ℂ`
(`∀ i, ‖q i‖ ≠ 1`), and every `ε > 0`, there exists `N₁ ≥ n + 1` such that for all rings `N ≥ N₁`,
`H^{ring}_{q, η, N}` is gapped with `pvbsMultiConjecturedGap q hn` and fails to be gapped with
`pvbsMultiConjecturedGap q hn + ε`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, following eq. (8). -/
theorem pvbsMultiRing_thermodynamic_gap_exact {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hn : 0 < n) (hq : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ : ℕ, n + 1 ≤ N₁ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), N₁ ≤ N →
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (Hring q η N).hamiltonian 0 (pvbsMultiConjecturedGap q hn) ∧
        ¬ ManyBody.IsGapped (Hring q η N).hamiltonian 0 (pvbsMultiConjecturedGap q hn + ε) := by
  obtain ⟨N₀, hN₀ge, hN₀⟩ := exists_threshold_isGapped_pvbsMultiRing_conjectured hn hq hη
  obtain ⟨i₀, hi₀⟩ := exists_species_eq_pvbsMultiConjecturedGap q hn
  have ht : Filter.Tendsto (pvbsPeriodicMinDispersion ‖q i₀‖ (q i₀).arg) Filter.atTop
      (𝓝 (pvbsMultiConjecturedGap q hn)) := by
    rw [← hi₀, show (1 - ‖q i₀‖) ^ 2 = (‖q i₀‖ - 1) ^ 2 by ring]
    exact tendsto_pvbsPeriodicMinDispersion ‖q i₀‖ (norm_nonneg _) (q i₀).arg
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (by linarith only [hn,
      hε] : pvbsMultiConjecturedGap q hn < pvbsMultiConjecturedGap q hn + ε)))
  refine ⟨max N₀ N₂, hN₀ge.trans (le_max_left _ _), fun N hN hNN₁ => ?_⟩
  let : NeZero N := ⟨by omega⟩
  refine ⟨hN₀ N hN ((le_max_left _ _).trans hNN₁), fun hgap => ?_⟩
  linarith only [pvbsMultiRing_gap_le_periodicMinDispersion q hη hN i₀ (hq i₀) hgap,
    hN₂ N ((le_max_right _ _).trans hNN₁), hn, hq, hη, hN₂, hN, hNN₁, hgap]
/-- Finite-ring resonance upper bound: whenever species `i : Fin n` satisfies `‖q i‖ ≠ 1` and
`q i = 0 ∨ (q i / ‖q i‖)^N = 1` (`N ≥ 2`), any periodic spectral gap `γ` obeys
`γ ≤ (1 - ‖q i‖)² / (1 + ‖q i‖²)`. -/
theorem pvbsMultiRing_gap_le_of_resonance (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) (i : Fin n) (hqi : ‖q i‖ ≠ 1)
    (hres : q i = 0 ∨ (q i / (‖q i‖ : ℂ)) ^ N = 1) {γ : ℝ}
    (hgap : haveI : NeZero N := ⟨by omega⟩; ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ) :
    γ ≤ (1 - ‖q i‖) ^ 2 / (1 + ‖q i‖ ^ 2) := by
  let : NeZero N := ⟨by omega⟩
  have hmin := pvbsMultiRing_gap_le_periodicMinDispersion q hη hN i hqi hgap
  rw [pvbsPeriodicMinDispersion, dite_eq_left (by omega : 0 < N)] at hmin
  rcases hres with h0 | hpow
  · exact hmin.trans ((Finset.inf'_le _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))).trans_eq
      (by simp [pvbsPeriodicDispersion, h0]))
  · have hq0 : q i ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : N ≠ 0)] at hpow
    have hexp : Complex.exp (((N : ℝ) * (q i).arg : ℝ) * Complex.I) = 1 := by
      have hunit : q i / (‖q i‖ : ℂ) = Complex.exp (((q i).arg : ℂ) * Complex.I) := by
        nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (q i)]
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hq0).ne')
      rw [hunit, ← Complex.exp_natCast_mul] at hpow; simpa [mul_assoc] using hpow
    obtain ⟨m, hm⟩ := exists_pvbsPeriodicDispersion_eq_gap_of_exp_eq_one ‖q i‖ (q i).arg
      (by omega) hexp
    refine hmin.trans ((Finset.inf'_le _ (Finset.mem_univ m)).trans_eq ?_); rw [hm]; ring
/-- **Exact finite-ring gap attainment under phase resonance.**
There exists `N₀ ≥ n + 1` such that for every ring `N ≥ N₀` where some minimizing species `i₀`
satisfies `q i₀ = 0 ∨ (q i₀ / ‖q i₀‖)^N = 1`, the exact finite-ring spectral gap of
`H^{ring}_{q, η, N}` equals `pvbsMultiConjecturedGap q hn`. -/
theorem pvbsMultiRing_gap_exact_of_resonance {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hn : 0 < n) (hq : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) :
    ∃ N₀ : ℕ, n + 1 ≤ N₀ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), N₀ ≤ N →
      (∃ i₀ : Fin n, (1 - ‖q i₀‖) ^ 2 / (1 + ‖q i₀‖ ^ 2) = pvbsMultiConjecturedGap q hn ∧
        (q i₀ = 0 ∨ (q i₀ / (‖q i₀‖ : ℂ)) ^ N = 1)) →
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (Hring q η N).hamiltonian 0 (pvbsMultiConjecturedGap q hn) ∧
        ∀ γ : ℝ, ManyBody.IsGapped (Hring q η N).hamiltonian 0 γ →
          γ ≤ pvbsMultiConjecturedGap q hn := by
  obtain ⟨N₀, hN₀ge, hN₀⟩ := exists_threshold_isGapped_pvbsMultiRing_conjectured hn hq hη
  exact ⟨N₀, hN₀ge, fun N hN hNN₀ ⟨i₀, hi₀, hres⟩ =>
    ⟨hN₀ N hN hNN₀, fun γ hgap =>
      hi₀ ▸ pvbsMultiRing_gap_le_of_resonance q hη hN i₀ (hq i₀) hres hgap⟩⟩

end MPSTensor
