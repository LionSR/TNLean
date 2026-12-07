/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesEdgeGapBound

/-!
# General Multi-Species PVBS Neumann Spin-Wave Edge Bound States and Asymptotic Gap Collapse

Constructs, for every species count `n ≥ 2`, every admissible exchange phase `η`, every
uniform-modulus parameter vector `q : Fin n → ℂ` with `∀ i, ‖q i‖ = r` (`r > 0`), and every open
chain length `N ≥ n + 1`, the exact `n`-species Neumann spin-wave edge bound state supported on
the `n + 1` leftmost sites `{0, ..., n}` with species `0` duplicated and each remaining species
occurring once.

1. **Neumann cosine profile:** `pvbsNeumannCos n j = cos(π (j + 1/2) / (n + 1))` satisfies the
   discrete Neumann reflection boundary conditions `f(-1) = f(0)`, `f(n + 1) = f(n)` and the
   discrete Laplacian eigenrelation `2 f(j) - f(j - 1) - f(j + 1) = 2 (1 - cos(π/(n+1))) f(j)`.
2. **Exact internal eigenvector and Rayleigh energy:** multiplying the antisymmetric amplitude
   `f(x) - f(y)` (where `x < y ≤ n` are the two positions of species `0`) by the unit-modulus
   gauge phase `pvbsMultiUnitWeight q η σ = pvbsMultiWeight (fun i => q i / ‖q i‖) η σ` turns
   every internal bond `s < n` into the pure exchange Laplacian, giving:
   - exact eigenvector at `N = n + 1` with eigenvalue `1 - cos(π / (n + 1))`;
   - exact Rayleigh quotient `1 - cos(π / (n + 1)) + r² / (1 + r²)` for all `N ≥ n + 2`;
   - unified `∀ N ≥ n + 1` upper bound `1 - cos(π / (n + 1)) + r² / (1 + r²)`, and by site
     reversal `1 - cos(π / (n + 1)) + 1 / (1 + r²)` at the right edge.
3. **Asymptotic gap collapse:** for every `ε > 0`, there exist `n ≥ 2` and `r ∈ (0, 1)` where the
   Bachmann--Nachtergaele conjectured gap `(1 - r)² / (1 + r²)` exceeds `1 - ε` while the true
   open-chain spectral gap of `H^{open}_{q, η, N}` is strictly less than `ε` for every `N ≥ n + 1`,
   every admissible `η`, and every `q` with `∀ i, ‖q i‖ = r`.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097, Section II, eqs. (1)–(8).
-/

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder Topology
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Equiv (swap)
open Finset (univ)

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "Hopen" => pvbsMultiOpenInteraction
local notation "extP" => pvbsMultiExtParam
local notation "extE" => pvbsMultiExtPhase

variable {n : ℕ}

/-! ### Section 1: Discrete Neumann cosine profile -/

/-- Discrete Neumann cosine profile `cos(π (j + 1/2) / (n + 1))` on `n + 1` sites. -/
def pvbsNeumannCos (n : ℕ) (j : ℤ) : ℝ :=
  Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (n + 1 : ℝ))

private theorem pvbsNeumannCos_neg_one (n : ℕ) : pvbsNeumannCos n (-1) = pvbsNeumannCos n 0 := by
  simp only [pvbsNeumannCos, Int.cast_neg, Int.cast_one, Int.cast_zero]
  rw [show Real.pi * (-1 + 1 / 2) / (n + 1 : ℝ) = -(Real.pi * (0 + 1 / 2) / (n + 1 : ℝ)) by ring,
    Real.cos_neg]

private theorem pvbsNeumannCos_succ_n (n : ℕ) :
    pvbsNeumannCos n ((n + 1 : ℕ) : ℤ) = pvbsNeumannCos n (n : ℤ) := by
  have hm : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [pvbsNeumannCos]; push_cast
  rw [show Real.pi * ((n : ℝ) + 1 + 1 / 2) / (n + 1 : ℝ) =
        Real.pi / (2 * (n + 1 : ℝ)) + Real.pi by field_simp [hm]; ring,
    show Real.pi * ((n : ℝ) + 1 / 2) / (n + 1 : ℝ) =
        Real.pi - Real.pi / (2 * (n + 1 : ℝ)) by field_simp [hm]; ring,
    Real.cos_add_pi, Real.cos_pi_sub]

private theorem pvbsNeumannCos_laplacian (n : ℕ) (j : ℤ) :
    2 * pvbsNeumannCos n j - pvbsNeumannCos n (j - 1) - pvbsNeumannCos n (j + 1) =
      2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) * pvbsNeumannCos n j := by
  simp only [pvbsNeumannCos, Int.cast_sub, Int.cast_add, Int.cast_one]
  set θ : ℝ := Real.pi * ((j : ℝ) + 1 / 2) / (n + 1 : ℝ)
  set δ : ℝ := Real.pi / (n + 1 : ℝ)
  rw [show Real.pi * ((j : ℝ) - 1 + 1 / 2) / (n + 1 : ℝ) = θ - δ by dsimp [θ, δ]; ring,
    show Real.pi * ((j : ℝ) + 1 + 1 / 2) / (n + 1 : ℝ) = θ + δ by dsimp [θ, δ]; ring,
    Real.cos_sub, Real.cos_add]
  ring

private theorem pvbsNeumannCos_zero_sub_last (hn : 2 ≤ n) :
    0 < pvbsNeumannCos n 0 - pvbsNeumannCos n (n : ℤ) := by
  have hm : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  simp only [pvbsNeumannCos, Int.cast_zero, Int.cast_natCast]
  rw [show Real.pi * (0 + 1 / 2) / (n + 1 : ℝ) = Real.pi / (2 * (n + 1 : ℝ)) by
        field_simp [hm.ne']; ring,
    show Real.pi * ((n : ℝ) + 1 / 2) / (n + 1 : ℝ) =
        Real.pi - Real.pi / (2 * (n + 1 : ℝ)) by field_simp [hm.ne']; ring,
    Real.cos_pi_sub, sub_neg_eq_add]
  have hpos : 0 < Real.cos (Real.pi / (2 * (n + 1 : ℝ))) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * (n + 1 : ℝ)), Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  linarith

private theorem sum_swap_neumannCos {N : ℕ} (hN : n + 1 ≤ N) (z : Fin N) (hz : z.val < n + 1) :
    (∑ s : Fin n,
        (pvbsNeumannCos n z.val -
          pvbsNeumannCos n (swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩ z).val) / 2) =
      (1 - Real.cos (Real.pi / (n + 1 : ℝ))) * pvbsNeumannCos n z.val := by
  let g (s : Fin n) : ℝ :=
    (pvbsNeumannCos n z.val -
      pvbsNeumannCos n (swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩ z).val) / 2
  have hg (s : Fin n) : g s =
      (if s.val + 1 = z.val then (pvbsNeumannCos n z.val - pvbsNeumannCos n (z.val - 1)) / 2
        else 0) +
      (if s.val = z.val then (pvbsNeumannCos n z.val - pvbsNeumannCos n (z.val + 1)) / 2
        else 0) := by
    dsimp only [g]
    by_cases h1 : s.val + 1 = z.val
    · have h2 : s.val ≠ z.val := by omega
      have hsw : swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩ z = ⟨s.val, by omega⟩ := by
        simp [Equiv.swap_apply_def, Fin.ext_iff, h1.symm]
      rw [hsw, ite_eq_left h1, ite_eq_right h2, add_zero,
        show ((s.val : ℕ) : ℤ) = (z.val : ℤ) - 1 by omega]
    · by_cases h2 : s.val = z.val
      · have hsw : swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩ z =
            ⟨s.val + 1, by omega⟩ := by
          simp [Equiv.swap_apply_def, Fin.ext_iff, h2.symm]
        rw [hsw, ite_eq_right h1, ite_eq_left h2, zero_add,
          show ((s.val + 1 : ℕ) : ℤ) = (z.val : ℤ) + 1 by omega]
      · have hne0 : z ≠ ⟨s.val, by omega⟩ := fun h => h2 (congrArg Fin.val h).symm
        have hne1 : z ≠ ⟨s.val + 1, by omega⟩ := fun h => h1 (congrArg Fin.val h).symm
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, ite_eq_right h1, ite_eq_right h2]
        simp
  have hL : (∑ s : Fin n,
      if s.val + 1 = z.val then (pvbsNeumannCos n z.val - pvbsNeumannCos n (z.val - 1)) / 2
      else 0) = (pvbsNeumannCos n z.val - pvbsNeumannCos n (z.val - 1)) / 2 := by
    by_cases hz0 : z.val = 0
    · rw [Finset.sum_eq_zero fun s _ => by rw [ite_eq_right (by omega)], hz0]
      simp [pvbsNeumannCos_neg_one]
    · rw [Finset.sum_eq_single (⟨z.val - 1, by omega⟩ : Fin n)
        (fun s _ hne => ite_eq_right (fun h => hne (Fin.ext (by dsimp; omega))))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (by dsimp; omega)]
  have hR : (∑ s : Fin n,
      if s.val = z.val then (pvbsNeumannCos n z.val - pvbsNeumannCos n (z.val + 1)) / 2
      else 0) = (pvbsNeumannCos n z.val - pvbsNeumannCos n (z.val + 1)) / 2 := by
    by_cases hzn : z.val = n
    · rw [Finset.sum_eq_zero fun s _ => by rw [ite_eq_right (by omega)], hzn]
      have := pvbsNeumannCos_succ_n n; push_cast at this; linarith
    · rw [Finset.sum_eq_single (⟨z.val, by omega⟩ : Fin n)
        (fun s _ hne => ite_eq_right (fun h => hne (Fin.ext h)))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  change ∑ s : Fin n, g s = _
  simp_rw [hg]; rw [Finset.sum_add_distrib, hL, hR]
  linarith [pvbsNeumannCos_laplacian n z.val]

/-! ### Section 2: Unit-modulus gauge phase and spin-wave configuration sector -/

/-- Unit-modulus gauge phase `pvbsMultiWeight (fun i => q i / ‖q i‖) η σ` aligning every adjacent
pair exchange in the uniform-modulus `n`-species PVBS model. -/
def pvbsMultiUnitWeight {N : ℕ} (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    (σ : Cfg (n + 1) N) : ℂ :=
  pvbsMultiWeight (fun i => q i / (‖q i‖ : ℂ)) η σ

private theorem extE_norm_one' {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η)
    (a b : Fin (n + 1)) : ‖extE η a b‖ = 1 :=
  Fin.cases (by simp [pvbsMultiExtPhase])
    (fun i => Fin.cases (by simp [pvbsMultiExtPhase]) (hη.norm_eq_one i) b) a

private theorem extE_mul_swap' {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η)
    (a b : Fin (n + 1)) : extE η a b * extE η b a = 1 := by
  have hc : extE η b a = star (extE η a b) :=
    Fin.cases (Fin.cases (by simp [pvbsMultiExtPhase]) (fun _ => by simp [pvbsMultiExtPhase]) b)
      (fun i => Fin.cases (by simp [pvbsMultiExtPhase]) (hη.conj_symm i) b) a
  rw [hc, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, extE_norm_one' hη]
  norm_num

private theorem norm_pvbsMultiUnitWeight {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {N : ℕ} (σ : Cfg (n + 1) N) :
    ‖pvbsMultiUnitWeight q η σ‖ = 1 := by
  simp only [pvbsMultiUnitWeight, pvbsMultiWeight, norm_mul, norm_prod, norm_pow]
  rw [Finset.prod_eq_one fun x _ => by
      have h1 : ‖extP (fun i => q i / (‖q i‖ : ℂ)) (σ x)‖ = 1 :=
        Fin.cases (by simp [pvbsMultiExtParam])
          (fun i => by simp [pvbsMultiExtParam, norm_ne_zero_iff.mpr (hq i)]) (σ x)
      rw [h1, one_pow],
    Finset.prod_eq_one fun p _ => by split_ifs; exacts [extE_norm_one' hη _ _, norm_one], mul_one]

private theorem prod_erase_two' {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (f : ι → ℂ) : ∏ x : ι, f x = f a * (f b * ∏ x ∈ (univ.erase a).erase b, f x) := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]

private theorem pvbsMultiWeight_adjacent_swap {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (σ : Cfg (n + 1) N) {k : ℕ} (hk : k + 1 < N)
    (hne : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, hk⟩) :
    extP q (σ ⟨k, by omega⟩) * pvbsMultiWeight q η σ =
      extE η (σ ⟨k + 1, hk⟩) (σ ⟨k, by omega⟩) * extP q (σ ⟨k + 1, hk⟩) *
        pvbsMultiWeight q η (σ ∘ swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) := by
  classical
  let i0 : Fin N := ⟨k, by omega⟩; let i1 : Fin N := ⟨k + 1, hk⟩; let τ := swap i0 i1
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  have hgeom : extP q (σ i0) * (∏ x : Fin N, extP q (σ x) ^ x.val) =
      extP q (σ i1) * (∏ x : Fin N, extP q (σ (τ x)) ^ x.val) := by
    rw [prod_erase_two' hi01 (fun x : Fin N => extP q (σ x) ^ x.val),
      prod_erase_two' hi01 (fun x : Fin N => extP q (σ (τ x)) ^ x.val),
      show (∏ x ∈ (univ.erase i0).erase i1, extP q (σ (τ x)) ^ x.val) =
        ∏ x ∈ (univ.erase i0).erase i1, extP q (σ x) ^ x.val from Finset.prod_congr rfl fun x hx =>
        by dsimp only [τ]; rw [Equiv.swap_apply_of_ne_of_ne
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1]]
    simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, i0, i1, pow_succ]; ring
  let invF (ρ : Cfg (n + 1) N) (p : Fin N × Fin N) : ℂ :=
    if p.1 < p.2 ∧ ρ p.2 < ρ p.1 then extE η (ρ p.2) (ρ p.1) else 1
  have hinv : (∏ p : Fin N × Fin N, invF σ p) =
      extE η (σ i1) (σ i0) * ∏ p : Fin N × Fin N, invF (σ ∘ τ) p := by
    have hpne : (i0, i1) ≠ (i1, i0) := fun h => hi01 (congrArg Prod.fst h)
    have h10 (ρ : Cfg (n + 1) N) : invF ρ (i1, i0) = 1 :=
      ite_eq_right fun h => absurd h.1 (not_lt.mpr (by simp [Fin.le_def, i0, i1]))
    rw [← Fintype.prod_equiv (Equiv.prodCongr τ τ) (fun p => invF (σ ∘ τ) (τ p.1, τ p.2))
      (invF (σ ∘ τ)) (fun _ => rfl), prod_erase_two' hpne (invF σ), prod_erase_two' hpne,
      show ∏ p ∈ (univ.erase (i0, i1)).erase (i1, i0), invF σ p =
        ∏ p ∈ (univ.erase (i0, i1)).erase (i1, i0), invF (σ ∘ τ) (τ p.1, τ p.2) from
        Finset.prod_congr rfl fun p hp => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
          have hlt : p.1 < p.2 ↔ τ p.1 < τ p.2 := by
            simp only [τ, Equiv.swap_apply_def, Fin.lt_def]
            split_ifs <;> simp_all [Fin.ext_iff, Prod.ext_iff, i0, i1] <;> omega
          simp [invF, τ, hlt]]
    simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, h10, one_mul]
    rw [show invF σ (i0, i1) = extE η (σ i1) (σ i0) * invF (σ ∘ τ) (i0, i1) by
      simp only [invF, Function.comp_apply, τ, Equiv.swap_apply_left, Equiv.swap_apply_right,
        show i0 < i1 by simp [Fin.lt_def, i0, i1], true_and]
      rcases lt_or_gt_of_ne hne with hab | hba
      · rw [ite_eq_right (not_lt.mpr hab.le), ite_eq_left hab]; exact (extE_mul_swap' hη _ _).symm
      · rw [ite_eq_left hba, ite_eq_right (not_lt.mpr hba.le), mul_one]]; ring
  change extP q (σ i0) * ((∏ x, extP q (σ x) ^ x.val) * ∏ p, invF σ p) = extE η (σ i1) (σ i0) *
    extP q (σ i1) * ((∏ x, extP q (σ (τ x)) ^ x.val) * ∏ p, invF (σ ∘ τ) p)
  rw [hinv]; linear_combination (extE η (σ i1) (σ i0) * ∏ p, invF (σ ∘ τ) p) * hgeom

private theorem pvbsLocalStep_unitWeight {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {r : ℝ} (hr : 0 < r) (hq : ∀ i, ‖q i‖ = r) {N : ℕ}
    (σ : Cfg (n + 1) N) {k : ℕ} (hk : k + 1 < N) (ha0 : σ ⟨k, by omega⟩ ≠ 0)
    (hb0 : σ ⟨k + 1, hk⟩ ≠ 0) (hne : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, hk⟩) (c₁ c₂ : ℂ) :
    pvbsLocalStep q η (σ ⟨k, by omega⟩) (σ ⟨k + 1, hk⟩)
        (c₁ * pvbsMultiUnitWeight q η σ)
        (c₂ * pvbsMultiUnitWeight q η (σ ∘ swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) =
      ((c₁ - c₂) / 2) * pvbsMultiUnitWeight q η σ := by
  obtain ⟨ia, hia⟩ := Fin.exists_succ_eq.mpr ha0
  obtain ⟨ib, hib⟩ := Fin.exists_succ_eq.mpr hb0
  have hqa : extP q (σ ⟨k, by omega⟩) = q ia := by rw [← hia]; rfl
  have hqb : extP q (σ ⟨k + 1, hk⟩) = q ib := by rw [← hib]; rfl
  have hqhat_a : extP (fun i => q i / (‖q i‖ : ℂ)) (σ ⟨k, by omega⟩) = q ia / (r : ℂ) := by
    rw [← hia]; simp [pvbsMultiExtParam, hq]
  have hqhat_b : extP (fun i => q i / (‖q i‖ : ℂ)) (σ ⟨k + 1, hk⟩) = q ib / (r : ℂ) := by
    rw [← hib]; simp [pvbsMultiExtParam, hq]
  have hsw := pvbsMultiWeight_adjacent_swap (q := fun i => q i / (‖q i‖ : ℂ)) hη σ hk hne
  change extP (fun i => q i / (‖q i‖ : ℂ)) (σ ⟨k, by omega⟩) * pvbsMultiUnitWeight q η σ =
    extE η (σ ⟨k + 1, hk⟩) (σ ⟨k, by omega⟩) *
      extP (fun i => q i / (‖q i‖ : ℂ)) (σ ⟨k + 1, hk⟩) *
      pvbsMultiUnitWeight q η (σ ∘ swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) at hsw
  rw [hqhat_a, hqhat_b] at hsw
  have hrel : extE η (σ ⟨k + 1, hk⟩) (σ ⟨k, by omega⟩) * star (q ia) * q ib *
      pvbsMultiUnitWeight q η (σ ∘ swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      (r : ℂ) ^ 2 * pvbsMultiUnitWeight q η σ := by
    have hmul : star (q ia) * q ia = (r : ℂ) ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hq ia]
      push_cast; rfl
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hsw' : q ia * pvbsMultiUnitWeight q η σ = extE η (σ ⟨k + 1, hk⟩) (σ ⟨k, by omega⟩) *
        q ib * pvbsMultiUnitWeight q η (σ ∘ swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) := by
      have := congrArg ((r : ℂ) * ·) hsw
      simp only [← mul_assoc] at this; field_simp [hrc] at this; linear_combination this
    linear_combination -star (q ia) * hsw' + pvbsMultiUnitWeight q η σ * hmul
  have hd : r ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hdc : ((r : ℂ) ^ 2 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  simp only [pvbsLocalStep, hne, ↓reduceIte, hqa, hqb, hq ia, hq ib, hd]
  push_cast; field_simp [hdc]; linear_combination -2 * c₂ * hrel

private def IsSpinWaveCfg {N : ℕ} (hn : 2 ≤ n) (σ : Cfg (n + 1) N) : Prop :=
  (∀ s : Fin N, n + 1 ≤ s.val → σ s = 0) ∧
    (univ.filter fun s : Fin N => σ s = (⟨0, by omega⟩ : Fin n).succ).card = 2 ∧
    (∀ k : Fin n, k.val ≠ 0 → (univ.filter fun s : Fin N => σ s = k.succ).card = 1)

private theorem isSpinWaveCfg_ne_zero_of_lt {N : ℕ} (hn : 2 ≤ n) (hN : n + 1 ≤ N)
    {σ : Cfg (n + 1) N} (hσ : IsSpinWaveCfg hn σ) {s : Fin N} (hs : s.val < n + 1) : σ s ≠ 0 := by
  let S : Finset (Fin N) := univ.filter fun x : Fin N => x.val < n + 1
  let F (i : Fin n) : Finset (Fin N) := univ.filter fun x : Fin N => σ x = i.succ
  have hsub : univ.biUnion F ⊆ S := fun x hx => by
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    have hxi' : σ x = i.succ := (Finset.mem_filter.mp hxi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge; exact Fin.succ_ne_zero i (hxi'.symm.trans (hσ.1 x (by omega)))
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) F := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun x hxi hxj =>
      hij (Fin.succ_injective n ((Finset.mem_filter.mp hxi).2.symm.trans
        (Finset.mem_filter.mp hxj).2))
  have hScard : S.card = n + 1 := by
    refine (Finset.card_bij (fun x _ => (⟨x.val, by
        have := (Finset.mem_filter.mp ‹_›).2; omega⟩ : Fin (n + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩,
        Fin.ext rfl⟩)).trans (by simp)
  have hUcard : (univ.biUnion F).card = n + 1 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj trivial trivial hij)]
    let sp0 : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sp0),
      show (F sp0).card = 2 from hσ.2.1,
      Finset.sum_congr rfl fun k hk => hσ.2.2 k (fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)),
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ sp0),
      Finset.card_univ, Fintype.card_fin]; omega
  have heq : univ.biUnion F = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hs_mem : s ∈ univ.biUnion F := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp hs_mem
  rw [(Finset.mem_filter.mp hsi).2]; exact Fin.succ_ne_zero i

private theorem isSpinWaveCfg_swap_iff {N : ℕ} (hn : 2 ≤ n) (σ : Cfg (n + 1) N) {s₁ s₂ : Fin N}
    (hs₁ : s₁.val < n + 1) (hs₂ : s₂.val < n + 1) :
    IsSpinWaveCfg hn (σ ∘ swap s₁ s₂) ↔ IsSpinWaveCfg hn σ := by
  have hcard (c : Fin (n + 1)) :
      (univ.filter fun x : Fin N => (σ ∘ swap s₁ s₂) x = c).card =
        (univ.filter fun x : Fin N => σ x = c).card :=
    Finset.card_bij (fun x _ => swap s₁ s₂ x) (fun _ hx => by simpa using hx)
      (fun _ _ _ _ h => (swap s₁ s₂).injective h)
      (fun y hy => ⟨swap s₁ s₂ y, by simpa using hy, by simp⟩)
  have htail : (∀ s : Fin N, n + 1 ≤ s.val → (σ ∘ swap s₁ s₂) s = 0) ↔
      (∀ s : Fin N, n + 1 ≤ s.val → σ s = 0) :=
    forall_congr' fun s => imp_congr_right fun hs => by
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
  simp only [IsSpinWaveCfg, htail, hcard]

private theorem not_isSpinWaveCfg_swap_boundary {N : ℕ} (hn : 2 ≤ n) (hN : n + 2 ≤ N)
    {σ : Cfg (n + 1) N} (hσ : IsSpinWaveCfg hn σ) :
    ¬ IsSpinWaveCfg hn (σ ∘ swap (⟨n, by omega⟩ : Fin N) ⟨n + 1, by omega⟩) := fun hsw => by
  have h0 := hsw.1 ⟨n + 1, by omega⟩ le_rfl
  simp only [Function.comp_apply, Equiv.swap_apply_right] at h0
  exact isSpinWaveCfg_ne_zero_of_lt hn (by omega) hσ (s := ⟨n, by omega⟩) (by dsimp; omega) h0

private theorem not_noDuplicateSpecies_of_isSpinWaveCfg {N : ℕ} (hn : 2 ≤ n) {σ : Cfg (n + 1) N}
    (hσ : IsSpinWaveCfg hn σ) : ¬ NoDuplicateSpecies σ := fun hnd => by
  have hgt : 1 < (univ.filter fun s : Fin N => σ s = (⟨0, by omega⟩ : Fin n).succ).card := by
    rw [hσ.2.1]; norm_num
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
  exact hxy (hnd x y (hx' ▸ Fin.succ_ne_zero _) (hx'.trans hy'.symm))

open Classical in
private def pvbsSpinWaveAmp {N : ℕ} (hn : 2 ≤ n) (σ : Cfg (n + 1) N) : ℝ :=
  let F := univ.filter fun s : Fin N => σ s = (⟨0, by omega⟩ : Fin n).succ
  if hne : F.Nonempty then
    pvbsNeumannCos n (F.min' hne).val - pvbsNeumannCos n (F.max' hne).val
  else 0

private theorem pvbsSpinWaveAmp_eq_of_nonempty {N : ℕ} (hn : 2 ≤ n) (σ : Cfg (n + 1) N)
    (hne : (univ.filter fun s : Fin N => σ s = (⟨0, by omega⟩ : Fin n).succ).Nonempty) :
    pvbsSpinWaveAmp hn σ =
      pvbsNeumannCos n ((univ.filter fun s : Fin N => σ s = (⟨0, by omega⟩ : Fin n).succ).min'
          hne).val -
        pvbsNeumannCos n ((univ.filter fun s : Fin N => σ s = (⟨0, by omega⟩ : Fin n).succ).max'
          hne).val := by
  classical
  rw [pvbsSpinWaveAmp]; exact dite_eq_left hne

open Classical in
/-- General `n`-species Neumann spin-wave left-edge bound state on `N ≥ n + 1` sites (`n ≥ 2`). -/
def pvbsMultiLeftEdgeSpinWave (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N : ℕ) (hn : 2 ≤ n)
    (_hN : n + 1 ≤ N) : MSpace n N :=
  WithLp.toLp 2 fun σ =>
    if IsSpinWaveCfg hn σ then (pvbsSpinWaveAmp hn σ : ℂ) * pvbsMultiUnitWeight q η σ else 0

private theorem spinWave_min_max_pair {N : ℕ} (hn : 2 ≤ n) {σ : Cfg (n + 1) N}
    (hσ : IsSpinWaveCfg hn σ) :
    let F := univ.filter fun s : Fin N => σ s = (⟨0, by omega⟩ : Fin n).succ
    ∃ (hne : F.Nonempty), let x := F.min' hne; let y := F.max' hne
      x < y ∧ x.val < n + 1 ∧ y.val < n + 1 ∧ F = {x, y} := by
  intro F
  have hcard : F.card = 2 := hσ.2.1
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.mp hcard
  have hlt : F.min' hne < F.max' hne := by
    refine lt_of_le_of_ne (Finset.min'_le F (F.max' hne) (Finset.max'_mem F hne)) fun heq => hab ?_
    have ha : a ∈ F := hFab ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ F := hFab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    exact le_antisymm ((Finset.le_max' F a ha).trans (heq.symm.trans_le (Finset.min'_le F b hb)))
      ((Finset.le_max' F b hb).trans (heq.symm.trans_le (Finset.min'_le F a ha)))
  have hlt_n (z : Fin N) (hz : z ∈ F) : z.val < n + 1 := by
    by_contra hge
    exact Fin.succ_ne_zero _ ((Finset.mem_filter.mp hz).2.symm.trans (hσ.1 z (by omega)))
  have hsub : {F.min' hne, F.max' hne} ⊆ F := Finset.insert_subset (Finset.min'_mem F hne)
    (Finset.singleton_subset_iff.mpr (Finset.max'_mem F hne))
  have h2 : ({F.min' hne, F.max' hne} : Finset (Fin N)).card = 2 := Finset.card_pair hlt.ne
  exact ⟨hne, hlt, hlt_n _ (Finset.min'_mem F hne), hlt_n _ (Finset.max'_mem F hne),
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

private theorem pvbsSpinWaveAmp_swap_adj {N : ℕ} (hn : 2 ≤ n) {σ : Cfg (n + 1) N}
    (hσ : IsSpinWaveCfg hn σ) {s : ℕ} (hsN : s + 1 < N)
    (hne_ab : σ ⟨s, by omega⟩ ≠ σ ⟨s + 1, hsN⟩)
    (hne : (univ.filter fun z : Fin N => σ z = (⟨0, by omega⟩ : Fin n).succ).Nonempty) :
    let F := univ.filter fun z : Fin N => σ z = (⟨0, by omega⟩ : Fin n).succ
    pvbsSpinWaveAmp hn (σ ∘ swap ⟨s, by omega⟩ ⟨s + 1, hsN⟩) =
      pvbsNeumannCos n (swap (⟨s, by omega⟩ : Fin N) ⟨s + 1, hsN⟩ (F.min' hne)).val -
        pvbsNeumannCos n (swap (⟨s, by omega⟩ : Fin N) ⟨s + 1, hsN⟩ (F.max' hne)).val := by
  intro F
  obtain ⟨hne', hxy, _, _, hF⟩ := spinWave_min_max_pair hn hσ
  have hxy' : F.min' hne < F.max' hne := hxy
  have hF_eq : F = {F.min' hne, F.max' hne} := hF
  set x := F.min' hne; set y := F.max' hne
  let i0 : Fin N := ⟨s, by omega⟩; let i1 : Fin N := ⟨s + 1, hsN⟩; let τ := swap i0 i1
  let F' := univ.filter fun z : Fin N => (σ ∘ τ) z = (⟨0, by omega⟩ : Fin n).succ
  have hF' : F' = {τ x, τ y} := by
    ext z
    simp only [F', Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_insert, Finset.mem_singleton]
    have hmem : τ z ∈ F ↔ z = τ x ∨ z = τ y := by
      rw [hF_eq, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.elim (fun h1 => Or.inl (by rw [← h1, Equiv.swap_apply_self]))
          (fun h2 => Or.inr (by rw [← h2, Equiv.swap_apply_self])),
        fun h => h.elim (fun h1 => Or.inl (by rw [h1, Equiv.swap_apply_self]))
          (fun h2 => Or.inr (by rw [h2, Equiv.swap_apply_self]))⟩
    simpa [F] using hmem
  have hnot_pair : ¬ (x = i0 ∧ y = i1) := fun ⟨hx0, hy1⟩ => by
    have hxF : σ x = (⟨0, by omega⟩ : Fin n).succ :=
      (Finset.mem_filter.mp (Finset.min'_mem F hne)).2
    have hyF : σ y = (⟨0, by omega⟩ : Fin n).succ :=
      (Finset.mem_filter.mp (Finset.max'_mem F hne)).2
    exact hne_ab (show σ i0 = σ i1 by rw [← hx0, ← hy1, hxF, hyF])
  have hlt' : τ x < τ y := by
    have hlt_val : x.val < y.val := Fin.lt_def.mp hxy'
    have hnot : ¬ (x.val = s ∧ y.val = s + 1) := fun ⟨hx, hy⟩ =>
      hnot_pair ⟨Fin.ext hx, Fin.ext hy⟩
    have hi0v : i0.val = s := rfl; have hi1v : i1.val = s + 1 := rfl
    rw [Fin.lt_def]; simp only [τ, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> omega
  have hneF' : F'.Nonempty := by rw [hF']; exact Finset.insert_nonempty _ _
  have hmin' : F'.min' hneF' = τ x := by
    refine le_antisymm (Finset.min'_le _ _ (by rw [hF']; simp))
      (Finset.le_min' _ _ _ fun z hz => ?_)
    rw [hF', Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exacts [le_rfl, hlt'.le]
  have hmax' : F'.max' hneF' = τ y := by
    refine le_antisymm (Finset.max'_le _ _ _ fun z hz => ?_)
      (Finset.le_max' _ _ (by rw [hF']; simp))
    rw [hF', Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exacts [hlt'.le, le_rfl]
  rw [pvbsSpinWaveAmp_eq_of_nonempty hn _ hneF', hmin', hmax']

/-! ### Section 3: Nonvanishing, orthogonality, exact eigenvector, and Rayleigh energy -/

section SpinWaveTheorems
variable {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}

/-- `pvbsMultiLeftEdgeSpinWave` is nonzero whenever `n ≥ 2`, `N ≥ n + 1`, `∀ i, q i ≠ 0`, and `η`
is admissible. -/
theorem pvbsMultiLeftEdgeSpinWave_ne_zero (hn : 2 ≤ n) {N : ℕ} (hN : n + 1 ≤ N)
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) :
    pvbsMultiLeftEdgeSpinWave q η N hn hN ≠ 0 := by
  let sp0 : Fin n := ⟨0, by omega⟩
  let σ₀ : Cfg (n + 1) N := fun j =>
    if j.val = 0 then sp0.succ
    else if hj : j.val < n then (⟨j.val, hj⟩ : Fin n).succ
    else if j.val = n then sp0.succ else 0
  have hF0 : (univ.filter fun s : Fin N => σ₀ s = sp0.succ) =
      {⟨0, by omega⟩, ⟨n, by omega⟩} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, σ₀]
    split_ifs with h0 hlt hn_eq
    · simp [Fin.ext_iff, h0]
    · simp only [Fin.ext_iff, Fin.val_succ, sp0]; omega
    · simp [Fin.ext_iff, hn_eq]
    · exact ⟨fun h => absurd h (Fin.succ_ne_zero _).symm,
        fun h => by rcases h with rfl | rfl <;> simp at h0 hn_eq⟩
  have hσ₀ : IsSpinWaveCfg hn σ₀ := by
    refine ⟨fun s hs => by simp [σ₀, show s.val ≠ 0 by omega, show ¬ s.val < n by omega,
        show s.val ≠ n by omega], ?_, fun k hk => ?_⟩
    · rw [hF0, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
    · rw [show (univ.filter fun s : Fin N => σ₀ s = k.succ) = {⟨k.val, by omega⟩} by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, σ₀]
        split_ifs with h0 hlt hn_eq
        · exact ⟨fun h => absurd (congrArg Fin.val (Fin.succ_injective n h)).symm hk,
            fun h => absurd (congrArg Fin.val h ▸ h0) hk⟩
        · simp only [Fin.ext_iff, Fin.val_succ]; omega
        · exact ⟨fun h => absurd (congrArg Fin.val (Fin.succ_injective n h)).symm hk,
            fun h => by have := k.isLt; have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨fun h => absurd h (Fin.succ_ne_zero _).symm,
            fun h => by have := k.isLt; have := congrArg Fin.val h; dsimp at this; omega⟩]
      exact Finset.card_singleton _
  have hne0 : (univ.filter fun s : Fin N => σ₀ s = sp0.succ).Nonempty := by
    rw [hF0]; exact Finset.insert_nonempty _ _
  have hmin0 : (univ.filter fun s : Fin N => σ₀ s = sp0.succ).min' hne0 = ⟨0, by omega⟩ := by
    refine le_antisymm (Finset.min'_le _ _ (by rw [hF0]; simp))
      (Finset.le_min' _ _ _ fun z hz => by
        rw [hF0, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [Fin.le_def])
  have hmax0 : (univ.filter fun s : Fin N => σ₀ s = sp0.succ).max' hne0 = ⟨n, by omega⟩ := by
    refine le_antisymm (Finset.max'_le _ _ _ fun z hz => by
        rw [hF0, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [Fin.le_def])
      (Finset.le_max' _ _ (by rw [hF0]; simp))
  intro hzero
  have hval := congrArg (fun v : MSpace n N => v σ₀) hzero
  simp only [pvbsMultiLeftEdgeSpinWave, WithLp.ofLp_toLp, hσ₀, ↓reduceIte, PiLp.zero_apply] at hval
  rw [pvbsSpinWaveAmp_eq_of_nonempty hn σ₀ hne0, hmin0, hmax0] at hval
  simp only [Nat.cast_zero] at hval
  have hamp : (pvbsNeumannCos n 0 - pvbsNeumannCos n (n : ℤ) : ℝ) ≠ 0 :=
    (pvbsNeumannCos_zero_sub_last hn).ne'
  have hu : pvbsMultiUnitWeight q η σ₀ ≠ 0 :=
    norm_pos_iff.mp (by rw [norm_pvbsMultiUnitWeight hq hη]; exact zero_lt_one)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hamp) hu hval

/-- `pvbsMultiLeftEdgeSpinWave` is orthogonal to `ker H^{open}_{q, η, N}`. -/
theorem pvbsMultiLeftEdgeSpinWave_mem_orthogonal_ker (hn : 2 ≤ n) {N : ℕ} (hN : n + 1 ≤ N)
    (hη : IsPVBSExchangePhase η) :
    pvbsMultiLeftEdgeSpinWave q η N hn hN ∈ (ker (toEuclideanLin (Hopen q η N).hamiltonian))ᗮ :=
  mem_orthogonal_ker_pvbsMultiOpen_of_support_not_noDuplicateSpecies hη fun σ hnd => by
    simp only [pvbsMultiLeftEdgeSpinWave, WithLp.ofLp_toLp]
    exact ite_eq_right fun hσ => absurd hnd (not_noDuplicateSpecies_of_isSpinWaveCfg hn hσ)

private theorem sum_internal_bonds_leftEdgeSpinWave (hn : 2 ≤ n) {N : ℕ} (hN : n + 1 ≤ N)
    (hη : IsPVBSExchangePhase η) {r : ℝ} (hr : 0 < r) (hq : ∀ i, ‖q i‖ = r)
    (σ : Cfg (n + 1) N) :
    (∑ s : Fin n,
        toEuclideanLin ((Hopen q η N).term ⟨s.val, by omega⟩)
          (pvbsMultiLeftEdgeSpinWave q η N hn hN) σ) =
      ((1 - Real.cos (Real.pi / (n + 1 : ℝ)) : ℝ) : ℂ) *
        pvbsMultiLeftEdgeSpinWave q η N hn hN σ := by
  let Ψ := pvbsMultiLeftEdgeSpinWave q η N hn hN
  by_cases hσ : IsSpinWaveCfg hn σ
  · obtain ⟨hne, hxy, hxlt, hylt, hF⟩ := spinWave_min_max_pair hn hσ
    set F := univ.filter fun s : Fin N => σ s = (⟨0, by omega⟩ : Fin n).succ
    have hF_eq : F = {F.min' hne, F.max' hne} := hF
    set x := F.min' hne; set y := F.max' hne
    have hampσ : pvbsSpinWaveAmp hn σ = pvbsNeumannCos n x.val - pvbsNeumannCos n y.val :=
      pvbsSpinWaveAmp_eq_of_nonempty hn σ hne
    have hterm (s : Fin n) :
        toEuclideanLin ((Hopen q η N).term ⟨s.val, by omega⟩) Ψ σ =
          ((((pvbsNeumannCos n x.val -
              pvbsNeumannCos n (swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩ x).val) / 2
            - (pvbsNeumannCos n y.val -
              pvbsNeumannCos n (swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩ y).val) / 2
            : ℝ) : ℂ)) * pvbsMultiUnitWeight q η σ := by
      rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ N)]
      have hsw_cfg : IsSpinWaveCfg hn
          (σ ∘ swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩) :=
        (isSpinWaveCfg_swap_iff hn σ (by dsimp; omega) (by dsimp; omega)).mpr hσ
      have hΨ1 : Ψ σ = (pvbsSpinWaveAmp hn σ : ℂ) * pvbsMultiUnitWeight q η σ := by
        simp [Ψ, pvbsMultiLeftEdgeSpinWave, hσ]
      have hΨ2 : Ψ (σ ∘ swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩) =
          (pvbsSpinWaveAmp hn (σ ∘ swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩) : ℂ) *
            pvbsMultiUnitWeight q η (σ ∘ swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩) :=
        by simp [Ψ, pvbsMultiLeftEdgeSpinWave, hsw_cfg]
      rw [hΨ1, hΨ2]
      have ha0 : σ ⟨s.val, by omega⟩ ≠ 0 :=
        isSpinWaveCfg_ne_zero_of_lt hn hN hσ (by dsimp; omega)
      have hb0 : σ ⟨s.val + 1, by omega⟩ ≠ 0 :=
        isSpinWaveCfg_ne_zero_of_lt hn hN hσ (by dsimp; omega)
      by_cases hab : σ ⟨s.val, by omega⟩ = σ ⟨s.val + 1, by omega⟩
      · have hsp0 : σ ⟨s.val, by omega⟩ = (⟨0, by omega⟩ : Fin n).succ := by
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr ha0
          by_cases hk0 : k.val = 0
          · rw [← hk, show k = ⟨0, by omega⟩ from Fin.ext hk0]
          · exfalso
            have hc1 := hσ.2.2 k hk0
            have h1 : (⟨s.val, by omega⟩ : Fin N) ∈ univ.filter fun z : Fin N => σ z = k.succ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩
            have h2 : (⟨s.val + 1, by omega⟩ : Fin N) ∈
                univ.filter fun z : Fin N => σ z = k.succ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm.trans hk.symm⟩
            have hne_s : (⟨s.val, by omega⟩ : Fin N) ≠ ⟨s.val + 1, by omega⟩ :=
              Fin.ne_of_val_ne (by dsimp; omega)
            have hge2 : 2 ≤ (univ.filter fun z : Fin N => σ z = k.succ).card := by
              rw [← Finset.card_pair hne_s]
              exact Finset.card_le_card
                (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
            omega
        have hs0 : (⟨s.val, by omega⟩ : Fin N) ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp0⟩
        have hs1 : (⟨s.val + 1, by omega⟩ : Fin N) ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm.trans hsp0⟩
        rw [hF_eq, Finset.mem_insert, Finset.mem_singleton] at hs0 hs1
        have hx_eq : x = ⟨s.val, by omega⟩ := by
          rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1
          · exact absurd (h0.trans h1.symm) (Fin.ne_of_val_ne (by dsimp; omega))
          · exact h0.symm
          · exfalso; have := congrArg Fin.val h0; have := congrArg Fin.val h1
            have := Fin.lt_def.mp hxy; dsimp at *; omega
          · exact absurd (h0.trans h1.symm) (Fin.ne_of_val_ne (by dsimp; omega))
        have hy_eq : y = ⟨s.val + 1, by omega⟩ := by
          rcases hs1 with h1 | h1
          · exfalso; have := congrArg Fin.val (h1.trans hx_eq); dsimp at this; omega
          · exact h1.symm
        simp only [pvbsLocalStep, hab, ↓reduceIte, hb0]
        rw [hampσ, hx_eq, hy_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
        push_cast; ring
      · rw [pvbsLocalStep_unitWeight hη hr hq σ (by omega) ha0 hb0 hab,
          pvbsSpinWaveAmp_swap_adj hn hσ (by omega) hab hne, hampσ]
        push_cast; ring
    change (∑ s : Fin n, toEuclideanLin ((Hopen q η N).term ⟨s.val, by omega⟩) Ψ σ) =
      ((1 - Real.cos (Real.pi / (n + 1 : ℝ)) : ℝ) : ℂ) * Ψ σ
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_sub_distrib,
      sum_swap_neumannCos hN x hxlt, sum_swap_neumannCos hN y hylt]
    have hΨσ : Ψ σ = ((pvbsNeumannCos n x.val - pvbsNeumannCos n y.val : ℝ) : ℂ) *
        pvbsMultiUnitWeight q η σ := by
      dsimp only [Ψ, pvbsMultiLeftEdgeSpinWave]; rw [ite_eq_left hσ, hampσ]
    rw [hΨσ]; push_cast; ring
  · have hΨ0 : Ψ σ = 0 := by simp [Ψ, pvbsMultiLeftEdgeSpinWave, hσ]
    rw [hΨ0, mul_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ N)]
    have hsw : ¬ IsSpinWaveCfg hn
        (σ ∘ swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩) :=
      fun h => hσ ((isSpinWaveCfg_swap_iff hn σ (by dsimp; omega) (by dsimp; omega)).mp h)
    have hΨsw : Ψ (σ ∘ swap (⟨s.val, by omega⟩ : Fin N) ⟨s.val + 1, by omega⟩) = 0 := by
      simp [Ψ, pvbsMultiLeftEdgeSpinWave, hsw]
    rw [hΨ0, hΨsw]; simp [pvbsLocalStep]

/-- At `N = n + 1`, `pvbsMultiLeftEdgeSpinWave` is an exact eigenvector of `H^{open}_{q, η, n + 1}`
with eigenvalue `1 - cos(π / (n + 1))`. -/
theorem toEuclideanLin_pvbsMultiOpen_leftEdgeSpinWave_exact_eigenvector (hn : 2 ≤ n)
    (hη : IsPVBSExchangePhase η) {r : ℝ} (hr : 0 < r) (hq : ∀ i, ‖q i‖ = r) :
    toEuclideanLin (Hopen q η (n + 1)).hamiltonian
        (pvbsMultiLeftEdgeSpinWave q η (n + 1) hn le_rfl) =
      ((1 - Real.cos (Real.pi / (n + 1 : ℝ)) : ℝ) : ℂ) •
        pvbsMultiLeftEdgeSpinWave q η (n + 1) hn le_rfl := by
  ext σ
  simp only [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show (∑ x : Fin (n + 1 + 1 - 2),
      toEuclideanLin ((Hopen q η (n + 1)).term x)
        (pvbsMultiLeftEdgeSpinWave q η (n + 1) hn le_rfl) σ) =
      ∑ s : Fin n, toEuclideanLin ((Hopen q η (n + 1)).term ⟨s.val, by omega⟩)
        (pvbsMultiLeftEdgeSpinWave q η (n + 1) hn le_rfl) σ from
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl]
  exact sum_internal_bonds_leftEdgeSpinWave hn le_rfl hη hr hq σ

/-- Exact Rayleigh energy at `N = n + 1`:
`Re ⟨Ψ_sw, H^{open}_{n+1} Ψ_sw⟩ = (1 - cos(π / (n + 1))) ‖Ψ_sw‖²`. -/
theorem re_inner_pvbsMultiOpen_leftEdgeSpinWave_eq_succ (hn : 2 ≤ n) (hη : IsPVBSExchangePhase η)
    {r : ℝ} (hr : 0 < r) (hq : ∀ i, ‖q i‖ = r) :
    let Ψ := pvbsMultiLeftEdgeSpinWave q η (n + 1) hn le_rfl
    (⟪Ψ, toEuclideanLin (Hopen q η (n + 1)).hamiltonian Ψ⟫_ℂ).re =
      (1 - Real.cos (Real.pi / (n + 1 : ℝ))) * ‖Ψ‖ ^ 2 := by
  intro Ψ
  rw [toEuclideanLin_pvbsMultiOpen_leftEdgeSpinWave_exact_eigenvector hn hη hr hq,
    inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact Rayleigh energy for every `N ≥ n + 2`:
`Re ⟨Ψ_sw, H^{open}_N Ψ_sw⟩ = (1 - cos(π / (n + 1)) + r² / (1 + r²)) ‖Ψ_sw‖²`. -/
theorem re_inner_pvbsMultiOpen_leftEdgeSpinWave_of_add_two_le (hn : 2 ≤ n) {N : ℕ}
    (hN : n + 2 ≤ N) (hη : IsPVBSExchangePhase η) {r : ℝ} (hr : 0 < r) (hq : ∀ i, ‖q i‖ = r) :
    let Ψ := pvbsMultiLeftEdgeSpinWave q η N hn (by omega)
    (⟪Ψ, toEuclideanLin (Hopen q η N).hamiltonian Ψ⟫_ℂ).re =
      (1 - Real.cos (Real.pi / (n + 1 : ℝ)) + r ^ 2 / (1 + r ^ 2)) * ‖Ψ‖ ^ 2 := by
  intro Ψ
  have hnorm_eq : (∑ σ : Cfg (n + 1) N, star (Ψ σ) * Ψ σ) = ((‖Ψ‖ ^ 2 : ℝ) : ℂ) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Ψ
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def] at h
    exact (Finset.sum_congr rfl fun σ _ => mul_comm (star (Ψ σ)) (Ψ σ)).trans
      (h.trans (by push_cast; rfl))
  have hInt : (∑ s : Fin n, ⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨s.val, by omega⟩) Ψ⟫_ℂ) =
      ((1 - Real.cos (Real.pi / (n + 1 : ℝ)) : ℝ) : ℂ) * ((‖Ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_sum]
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, WithLp.ofLp_sum,
      Finset.sum_apply]
    rw [← hnorm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [sum_internal_bonds_leftEdgeSpinWave hn (by omega) hη hr hq σ]; ring
  have hBdy : ⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨n, by omega⟩) Ψ⟫_ℂ =
      ((r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * ((‖Ψ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
    rw [← hnorm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : IsSpinWaveCfg hn σ
    · rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ N)]
      have hne0 : σ ⟨n, by omega⟩ ≠ 0 :=
        isSpinWaveCfg_ne_zero_of_lt hn (by omega) hσ (by dsimp; omega)
      have hz : σ ⟨n + 1, by omega⟩ = 0 := hσ.1 ⟨n + 1, by omega⟩ le_rfl
      have hsw0 : Ψ (σ ∘ swap (⟨n, by omega⟩ : Fin N) ⟨n + 1, by omega⟩) = 0 := by
        simp [Ψ, pvbsMultiLeftEdgeSpinWave, not_isSpinWaveCfg_swap_boundary hn hN hσ]
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hne0
      have hd : r ^ 2 + 1 ≠ 0 := by positivity
      have hstep : pvbsLocalStep q η (σ ⟨n, by omega⟩) (σ ⟨n + 1, by omega⟩) (Ψ σ) 0 =
          ((r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * Ψ σ := by
        rw [hz, ← hi]
        simp only [pvbsLocalStep, Fin.succ_ne_zero, ↓reduceIte, pvbsMultiExtParam, Fin.cases_succ,
          Fin.cases_zero, hq i, norm_one, one_pow, hd, mul_zero, sub_zero]
        push_cast; rw [add_comm ((r : ℂ) ^ 2) 1, mul_div_right_comm]
      rw [hsw0, hstep]; ring
    · have h0 : Ψ σ = 0 := by simp [Ψ, pvbsMultiLeftEdgeSpinWave, hσ]
      simp [h0]
  have hVac (k : Fin (N + 1 - 2)) (hk : n + 1 ≤ k.val) :
      ⟪Ψ, toEuclideanLin ((Hopen q η N).term k) Ψ⟫_ℂ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hσ : IsSpinWaveCfg hn σ
    · rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ N),
        hσ.1 ⟨k.val, by omega⟩ hk, hσ.1 ⟨k.val + 1, by have := k.isLt; omega⟩ (by dsimp; omega)]
      simp [pvbsLocalStep]
    · simp [Ψ, pvbsMultiLeftEdgeSpinWave, hσ]
  let S_int : Finset (Fin (N + 1 - 2)) := univ.filter fun k => k.val < n
  let kn : Fin (N + 1 - 2) := ⟨n, by omega⟩
  have hdisj : kn ∉ S_int := by simp [S_int, kn]
  have htot : (∑ k : Fin (N + 1 - 2), ⟪Ψ, toEuclideanLin ((Hopen q η N).term k) Ψ⟫_ℂ) =
      (∑ s : Fin n, ⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨s.val, by omega⟩) Ψ⟫_ℂ) +
        ⟪Ψ, toEuclideanLin ((Hopen q η N).term kn) Ψ⟫_ℂ := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert kn S_int)) (fun k _ hk => by
        simp only [Finset.mem_insert, S_int, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hk
        exact hVac k (by have : k.val ≠ n := fun h => hk.1 (Fin.ext h); omega)),
      Finset.sum_insert hdisj, add_comm]
    congr 1
    exact Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun s _ => ⟨⟨s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩,
        Fin.ext rfl⟩)
      (fun k _ => rfl)
  rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum, htot, hInt, hBdy,
    ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Unified `∀ N ≥ n + 1` Rayleigh quotient upper bound for `pvbsMultiLeftEdgeSpinWave`:
`Re ⟨Ψ_sw, H^{open}_N Ψ_sw⟩ ≤ (1 - cos(π / (n + 1)) + r² / (1 + r²)) ‖Ψ_sw‖²`. -/
theorem re_inner_pvbsMultiOpen_leftEdgeSpinWave_le (hn : 2 ≤ n) {N : ℕ} (hN : n + 1 ≤ N)
    (hη : IsPVBSExchangePhase η) {r : ℝ} (hr : 0 < r) (hq : ∀ i, ‖q i‖ = r) :
    let Ψ := pvbsMultiLeftEdgeSpinWave q η N hn hN
    (⟪Ψ, toEuclideanLin (Hopen q η N).hamiltonian Ψ⟫_ℂ).re ≤
      (1 - Real.cos (Real.pi / (n + 1 : ℝ)) + r ^ 2 / (1 + r ^ 2)) * ‖Ψ‖ ^ 2 := by
  by_cases h2 : n + 2 ≤ N
  · exact le_of_eq (re_inner_pvbsMultiOpen_leftEdgeSpinWave_of_add_two_le hn h2 hη hr hq)
  · have hEq : N = n + 1 := by omega
    subst hEq; dsimp only
    rw [re_inner_pvbsMultiOpen_leftEdgeSpinWave_eq_succ hn hη hr hq]
    have hnn : 0 ≤ (r ^ 2 / (1 + r ^ 2)) * ‖pvbsMultiLeftEdgeSpinWave q η (n + 1) hn le_rfl‖ ^ 2 :=
      by positivity
    linarith

/-! ### Section 4: Spin-wave gap upper bounds and asymptotic gap collapse -/

/-- Left-edge spin-wave gap upper bound: for `n ≥ 2`, `N ≥ n + 1`, admissible `η`, and uniform
modulus `‖q i‖ = r > 0`, any `γ > 1 - cos(π/(n+1)) + r²/(1+r²)` is not a spectral gap of
`H^{open}_{q, η, N}`. -/
theorem not_isGapped_pvbsMultiOpen_leftEdgeSpinWave (hn : 2 ≤ n) {N : ℕ} (hN : n + 1 ≤ N)
    (hη : IsPVBSExchangePhase η) {r γ : ℝ} (hr : 0 < r) (hq : ∀ i, ‖q i‖ = r)
    (hγ : 1 - Real.cos (Real.pi / (n + 1 : ℝ)) + r ^ 2 / (1 + r ^ 2) < γ) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ := by
  refine not_isGapped_pvbsMultiOpen_of_rayleigh_lt
    (pvbsMultiLeftEdgeSpinWave_mem_orthogonal_ker hn hN hη) ?_
  have hne := pvbsMultiLeftEdgeSpinWave_ne_zero hn hN (fun i => norm_pos_iff.mp (hq i ▸ hr)) hη
  have hnorm : 0 < ‖pvbsMultiLeftEdgeSpinWave q η N hn hN‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact (re_inner_pvbsMultiOpen_leftEdgeSpinWave_le hn hN hη hr hq).trans_lt
    (mul_lt_mul_of_pos_right hγ hnorm)

/-- Right-edge spin-wave gap upper bound via site reversal: for `n ≥ 2`, `N ≥ n + 1`, admissible
`η`, and uniform modulus `‖q i‖ = r > 0`, any `γ > 1 - cos(π/(n+1)) + 1/(1+r²)` is not a spectral
gap of `H^{open}_{q, η, N}`. -/
theorem not_isGapped_pvbsMultiOpen_rightEdgeSpinWave (hn : 2 ≤ n) {N : ℕ} (hN : n + 1 ≤ N)
    (hη : IsPVBSExchangePhase η) {r γ : ℝ} (hr : 0 < r) (hq : ∀ i, ‖q i‖ = r)
    (hγ : 1 - Real.cos (Real.pi / (n + 1 : ℝ)) + 1 / (1 + r ^ 2) < γ) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ := by
  rw [isGapped_pvbsMultiOpen_inv_iff (fun i => norm_pos_iff.mp (hq i ▸ hr)) hη N]
  refine not_isGapped_pvbsMultiOpen_leftEdgeSpinWave hn hN (isPVBSExchangePhase_transpose hη)
    (inv_pos.mpr hr) (fun i => by simp [hq i]) ?_
  have hr2 : 1 + r ^ 2 ≠ 0 := by positivity
  simpa only [show r⁻¹ ^ 2 / (1 + r⁻¹ ^ 2) = 1 / (1 + r ^ 2) by field_simp [hr.ne', hr2]; ring]
    using hγ

/-- **Asymptotic open-chain gap collapse near the conjectured gap `1`:** for every `ε > 0`, there
exist a species count `n ≥ 2` and a parameter modulus `r ∈ (0, 1)` such that the conjectured
single-particle gap `(1 - r)² / (1 + r²)` exceeds `1 - ε`, yet for EVERY uniform-modulus `q` with
`∀ i, ‖q i‖ = r`, EVERY admissible exchange phase `η`, and EVERY open chain length `N ≥ n + 1`,
the open-chain Hamiltonian `H^{open}_{q, η, N}` fails to be gapped with gap `ε`. -/
theorem exists_pvbsMultiOpen_gap_collapse_near_one (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1, 1 - ε < (1 - r) ^ 2 / (1 + r ^ 2) ∧
      ∀ (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ), (∀ i, ‖q i‖ = r) → IsPVBSExchangePhase η →
        ∀ N : ℕ, n + 1 ≤ N → ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 ε := by
  have ht : Filter.Tendsto (fun k : ℕ => 1 - Real.cos (Real.pi / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 0) := by
    have hdiv : Filter.Tendsto (fun k : ℕ => Real.pi / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.cos_zero, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_cos.tendsto 0).comp hdiv)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  let n := max 2 N₀
  have hn : 2 ≤ n := le_max_left 2 N₀
  have hcos : 1 - Real.cos (Real.pi / (n + 1 : ℝ)) < ε / 2 := hN₀ n (le_max_right 2 N₀)
  let r : ℝ := min (1 / 4) (ε / 4)
  have hr0 : 0 < r := lt_min (by norm_num) (by linarith)
  have hr_le4 : r ≤ 1 / 4 := min_le_left _ _
  have hr_leε : r ≤ ε / 4 := min_le_right _ _
  have hr_lt1 : r < 1 := by linarith
  have hconj : 1 - ε < (1 - r) ^ 2 / (1 + r ^ 2) := by
    have hden : 0 < 1 + r ^ 2 := by positivity
    rw [lt_div_iff₀ hden]; nlinarith
  have hr2 : r ^ 2 / (1 + r ^ 2) < ε / 2 := by
    have hden : 0 < 1 + r ^ 2 := by positivity
    rw [div_lt_iff₀ hden]; nlinarith
  refine ⟨n, hn, r, ⟨hr0, hr_lt1⟩, hconj, fun q η hq hη N hN =>
    not_isGapped_pvbsMultiOpen_leftEdgeSpinWave hn hN hη hr0 hq (by linarith)⟩

end SpinWaveTheorems
end MPSTensor
