/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds
import QICLean.Analysis.Parameter.PolynomialFilterParameters

/-!
# Half-scale scalar parameters for the printed `D s²` node bound

ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1818, bounds every node of the merge tree
under Assumption (DG) by `D s²`. To eliminate the odd-round and `c = 1` factor-`D` overhead of a
`D²`-sized improving family, this module constructs a coupled pair of scales `(ℓ, D)` and
`(ℓ', D')` with `2 ℓ' ≤ ℓ ≤ 3 ℓ'`, `D'² ≤ D`, and `D⁶ Δ' ≤ 10⁻⁵`, together with the shared
Chebyshev-filter, truncation-threshold, and round-count arithmetic used by the deterministic and
probabilistic printed-node trees in `DGPrintedNodeTree`.
-/

namespace TNLean.MPS.AreaLaw.ALVV

/-- Scalar parameter coupling between the outer scale `(ℓ, D)` and the half-scale `(ℓ', D')`:
with `C = 2 A₀ + 2` built from `Real.exists_dg_scalar_parameters 36 Maug`, we obtain
`2 ℓ' ≤ ℓ ≤ 3 ℓ'`, `D'² ≤ D`, `D⁶ Δ' ≤ 10⁻⁵`, the truncation tail bound at `ℓ'`, and the standard
logarithmic upper bound on `D`. -/
theorem exists_dg_half_scale_scalar_parameters :
    let Ctail : ℝ := 288 * Real.exp (11 / 8)
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (g : ℝ), 50 ≤ m → 0 < g → g ≤ 1 →
      let v : ℝ := 1 + Real.log (m : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * v ^ 2 / g⌉₊
      let D : ℕ := (m * ell ^ 2) ^ (22 * ell)
      ∃ ell' : ℕ,
        let D' : ℕ := (m * ell' ^ 2) ^ (22 * ell')
        21 ≤ ell' ∧ 21 ≤ ell ∧ 2 * ell' ≤ ell ∧ 2 ≤ D ∧ D' ^ 2 ≤ D ∧
        Real.log (D : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * v ^ 3 ∧
        (∀ R : ℝ, 0 < R → R ≤ 8 * (ell' : ℝ) →
          (D : ℝ) ^ 6 *
            (4 * Real.exp (-(4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R)))) ≤
              1 / 100000) ∧
        Ctail * Real.exp (-((ell' : ℝ) - g) / 8) ≤ (1 / (m : ℝ)) * g / 1000000 := by
  intro Ctail
  let Mtail : ℝ := 8 * (max 0 (Real.log (Ctail * 1000000)) + 2)
  obtain ⟨A₀, hA₀1, hA₀21, hA₀M, _hA₀log, hall⟩ :=
    Real.exists_dg_scalar_parameters 36 Mtail (by norm_num)
  refine ⟨2 * A₀ + 2, by linarith only [hA₀1], ?_⟩
  intro m g hm hg hg1 v ell D
  have hm2 : 2 ≤ m := by omega
  have hmR : (50 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hmR]
  have hm1 : (1 : ℝ) ≤ m := by linarith only [hmR]
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 hg1)
  have hv1 : 1 ≤ v := by dsimp only [v]; linarith only [hlogm, hlogg]
  have hv2g : 1 ≤ v ^ 2 / g := by
    rw [le_div_iff₀ hg]
    nlinarith only [hv1, hg, hg1]
  obtain ⟨hlower', hupper', hscale', _hcount', _hlogD', htrade', _htail'⟩ :=
    hall m g hm2 hg hg1
  let ell' : ℕ := ⌈A₀ * v ^ 2 / g⌉₊
  let D' : ℕ := (m * ell' ^ 2) ^ (22 * ell')
  refine ⟨ell', ?_⟩
  have hell'21 : 21 ≤ ell' := by
    exact_mod_cast (hA₀21.trans hscale' : (21 : ℝ) ≤ (ell' : ℝ))
  have hellLower : (2 * A₀ + 2) * v ^ 2 / g ≤ (ell : ℝ) := Nat.le_ceil _
  have h2ell'R : (2 * ell' : ℝ) ≤ (ell : ℝ) := by
    calc (2 * ell' : ℝ) ≤ 2 * ((A₀ + 1) * v ^ 2 / g) := by
            linarith only [hupper']
      _ = (2 * A₀ + 2) * v ^ 2 / g := by ring
      _ ≤ (ell : ℝ) := hellLower
  have h2ell' : 2 * ell' ≤ ell := by exact_mod_cast h2ell'R
  have hell21 : 21 ≤ ell := by omega
  have hellUpper : (ell : ℝ) ≤ ((2 * A₀ + 2) + 1) * v ^ 2 / g := by
    have hlt : (ell : ℝ) < (2 * A₀ + 2) * v ^ 2 / g + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsplit : ((2 * A₀ + 2) + 1) * v ^ 2 / g = (2 * A₀ + 2) * v ^ 2 / g + v ^ 2 / g := by
      ring
    linarith only [hlt, hv2g, hsplit]
  have hell3R : (ell : ℝ) ≤ 3 * (ell' : ℝ) := by
    calc (ell : ℝ) ≤ ((2 * A₀ + 2) + 1) * v ^ 2 / g := hellUpper
      _ ≤ (3 * A₀) * v ^ 2 / g := by
            apply div_le_div_of_nonneg_right _ hg.le
            nlinarith only [hA₀21, hv1]
      _ = 3 * (A₀ * v ^ 2 / g) := by ring
      _ ≤ 3 * (ell' : ℝ) := by linarith only [hlower']
  have hell3 : ell ≤ 3 * ell' := by exact_mod_cast hell3R
  have hbase' : 2 ≤ m * ell' ^ 2 := by
    have : 1 ≤ ell' ^ 2 := Nat.one_le_pow 2 ell' (by omega)
    nlinarith only [hm, this]
  have hbase : 2 ≤ m * ell ^ 2 := by
    have : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    nlinarith only [hm, this]
  have hD2 : 2 ≤ D := Nat.one_lt_pow (by omega : 22 * ell ≠ 0) (by omega)
  have hD'sq : D' ^ 2 ≤ D := by
    calc D' ^ 2 = (m * ell' ^ 2) ^ (22 * ell' * 2) := by
            dsimp only [D']
            rw [← pow_mul]
      _ ≤ (m * ell ^ 2) ^ (22 * ell' * 2) :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left m (Nat.pow_le_pow_left (by omega) 2)) _
      _ ≤ (m * ell ^ 2) ^ (22 * ell) :=
            Nat.pow_le_pow_right (by omega) (by omega)
  have hD6 : D ^ 6 ≤ D' ^ 36 := by
    have h9 : m * ell ^ 2 ≤ (m * ell' ^ 2) ^ 2 := by
      have hellsq : ell ^ 2 ≤ 9 * ell' ^ 2 := by nlinarith only [hell3]
      have hmell : 9 ≤ m * ell' ^ 2 := by
        have : 1 ≤ ell' ^ 2 := Nat.one_le_pow 2 ell' (by omega)
        nlinarith only [hm, this]
      calc m * ell ^ 2 ≤ m * (9 * ell' ^ 2) := Nat.mul_le_mul_left m hellsq
        _ = 9 * (m * ell' ^ 2) := by ring
        _ ≤ (m * ell' ^ 2) * (m * ell' ^ 2) := Nat.mul_le_mul_right _ hmell
        _ = (m * ell' ^ 2) ^ 2 := by ring
    calc D ^ 6 = (m * ell ^ 2) ^ (22 * ell * 6) := by
            dsimp only [D]
            rw [← pow_mul]
      _ ≤ ((m * ell' ^ 2) ^ 2) ^ (22 * ell * 6) := Nat.pow_le_pow_left h9 _
      _ = (m * ell' ^ 2) ^ (2 * (22 * ell * 6)) := by rw [← pow_mul]
      _ ≤ (m * ell' ^ 2) ^ (22 * ell' * 36) :=
            Nat.pow_le_pow_right (by omega) (by omega)
      _ = D' ^ 36 := by dsimp only [D']; rw [pow_mul]
  -- Logarithmic upper bound on `D`.
  have hlogD : Real.log (D : ℝ) ≤
      22 * ((2 * A₀ + 2) + 1) * (6 + 2 * Real.log ((2 * A₀ + 2) + 1)) / g * v ^ 3 := by
    set C : ℝ := 2 * A₀ + 2
    have hC1 : 1 ≤ C + 1 := by linarith only [hA₀1]
    have hCpos : 0 < C + 1 := by linarith only [hC1]
    have hellpos : (0 : ℝ) < ell := by exact_mod_cast (show 0 < ell by omega)
    have hlogv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos (by linarith only [hv1])
    have hlogell : Real.log (ell : ℝ) ≤ Real.log (C + 1) + 2 * Real.log v + Real.log (1 / g) := by
      calc Real.log (ell : ℝ) ≤ Real.log ((C + 1) * v ^ 2 / g) :=
              Real.log_le_log hellpos hellUpper
        _ = Real.log ((C + 1) * v ^ 2 * (1 / g)) := by rw [div_eq_mul_one_div]
        _ = Real.log (C + 1) + 2 * Real.log v + Real.log (1 / g) := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul hCpos.ne' (by positivity), Real.log_pow]
              ring
    have hlogbase : Real.log ((m : ℝ) * (ell : ℝ) ^ 2) ≤ (6 + 2 * Real.log (C + 1)) * v := by
      have hlogC0 : 0 ≤ Real.log (C + 1) := Real.log_nonneg hC1
      rw [Real.log_mul hm0.ne' (by positivity), Real.log_pow]
      push_cast
      have hsum : Real.log (m : ℝ) + 2 * Real.log (ell : ℝ) ≤
          2 * Real.log (C + 1) + 6 * v - 4 := by
        have h1 : Real.log (m : ℝ) + 2 * Real.log (1 / g) ≤ 2 * v := by
          dsimp only [v]; linarith only [hlogm, hlogg]
        linarith only [hlogell, hlogv, h1]
      nlinarith only [hsum, hlogC0, hv1]
    have hlogD_eq : Real.log (D : ℝ) = (22 * (ell : ℝ)) * Real.log ((m : ℝ) * (ell : ℝ) ^ 2) := by
      dsimp only [D]
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    rw [hlogD_eq]
    have hnonneg : 0 ≤ 6 + 2 * Real.log (C + 1) := by
      have hlogC : 0 ≤ Real.log (C + 1) := Real.log_nonneg hC1
      linarith only [hlogC]
    calc (22 * (ell : ℝ)) * Real.log ((m : ℝ) * (ell : ℝ) ^ 2)
        ≤ (22 * ((C + 1) * v ^ 2 / g)) * ((6 + 2 * Real.log (C + 1)) * v) :=
            mul_le_mul (by linarith only [hellUpper]) hlogbase
              (Real.log_nonneg (by
                have : (1 : ℝ) ≤ (ell : ℝ) ^ 2 := by
                  have : (1 : ℝ) ≤ ell := by exact_mod_cast (show 1 ≤ ell by omega)
                  nlinarith only [this]
                nlinarith only [hm1, this]))
              (by positivity)
      _ = 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * v ^ 3 := by ring
  -- Stronger Chebyshev budget `D⁶ · Δ' ≤ 10⁻⁵` from `htrade'` at `9 R ≤ 72 ℓ'`.
  have hbudget : ∀ R : ℝ, 0 < R → R ≤ 8 * (ell' : ℝ) →
      (D : ℝ) ^ 6 * (4 * Real.exp (-(4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R)))) ≤
        1 / 100000 := by
    intro R hR hR8
    have hR9pos : 0 < 9 * R := by linarith only [hR]
    have hR9le : 9 * R ≤ 2 * (36 : ℝ) * (ell' : ℝ) := by linarith only [hR8]
    have htr := htrade' (9 * R) hR9pos hR9le
    have hsqrt : Real.sqrt ((4 * g / 5) / R) = 3 * Real.sqrt ((4 * g / 5) / (9 * R)) := by
      have hdiv : (4 * g / 5) / R = 9 * ((4 * g / 5) / (9 * R)) := by
        field_simp [hR.ne']
      rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
        show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    set E' : ℝ := 4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / (9 * R))
    have hexp : 4 * Real.exp (-(4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ≤
        (4 * Real.exp (-E')) ^ 3 := by
      have harg : -(4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R)) = 3 * (-E') := by
        rw [hsqrt]; dsimp only [E']; ring
      rw [harg, mul_pow, ← Real.exp_nat_mul]
      push_cast
      have : (0 : ℝ) < Real.exp (3 * -E') := Real.exp_pos _
      linarith only [this]
    have hD6R : (D : ℝ) ^ 6 ≤ ((D' : ℝ) ^ 12) ^ 3 := by
      have hcast : ((D ^ 6 : ℕ) : ℝ) ≤ ((D' ^ 36 : ℕ) : ℝ) := by exact_mod_cast hD6
      push_cast at hcast
      calc (D : ℝ) ^ 6 ≤ (D' : ℝ) ^ 36 := hcast
        _ = ((D' : ℝ) ^ 12) ^ 3 := by rw [← pow_mul]
    calc (D : ℝ) ^ 6 *
            (4 * Real.exp (-(4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))))
        ≤ ((D' : ℝ) ^ 12) ^ 3 * (4 * Real.exp (-E')) ^ 3 :=
            mul_le_mul hD6R hexp (by positivity) (by positivity)
      _ = ((D' : ℝ) ^ 12 * (4 * Real.exp (-E'))) ^ 3 := (mul_pow _ _ 3).symm
      _ ≤ (1 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) htr 3
      _ ≤ 1 / 100000 := by norm_num
  -- Truncation tail bound at `ℓ'` with the `1 / m` factor.
  have htail : Ctail * Real.exp (-((ell' : ℝ) - g) / 8) ≤ (1 / (m : ℝ)) * g / 1000000 := by
    have hCtail : 0 < Ctail := by dsimp only [Ctail]; positivity
    have hA₀v : A₀ * v ≤ (ell' : ℝ) := by
      calc A₀ * v ≤ A₀ * v ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith only [hv1]) (by linarith only [hA₀1])
        _ ≤ (ell' : ℝ) * g := (div_le_iff₀ hg).mp hlower'
        _ ≤ (ell' : ℝ) := by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left hg1 (Nat.cast_nonneg ell')
    have hMv : Mtail * v ≤ (ell' : ℝ) :=
      (mul_le_mul_of_nonneg_right hA₀M (by linarith only [hv1])).trans hA₀v
    have hMlog : Real.log (Ctail * 1000000) + Real.log ((m : ℝ) / g) ≤
        ((ell' : ℝ) - g) / 8 := by
      have hlogmg : Real.log ((m : ℝ) / g) ≤ v - 1 := by
        dsimp only [v]
        rw [Real.log_div hm0.ne' hg.ne', one_div, Real.log_inv]
        linarith only []
      have hmax : Real.log (Ctail * 1000000) ≤ max 0 (Real.log (Ctail * 1000000)) :=
        le_max_right _ _
      have hmax0 : 0 ≤ max 0 (Real.log (Ctail * 1000000)) := le_max_left _ _
      have hM8 : 8 * (max 0 (Real.log (Ctail * 1000000)) + 2) * v ≤ (ell' : ℝ) := hMv
      have hv_ge : 1 ≤ v := hv1
      nlinarith only [hmax, hmax0, hM8, hlogmg, hv_ge, hg1]
    have hexp_le : Real.exp (-((ell' : ℝ) - g) / 8) ≤
        (1 / (Ctail * 1000000)) * (g / (m : ℝ)) := by
      calc Real.exp (-((ell' : ℝ) - g) / 8)
          = Real.exp (-(((ell' : ℝ) - g) / 8)) := by ring_nf
        _ ≤ Real.exp (-(Real.log (Ctail * 1000000) + Real.log ((m : ℝ) / g))) :=
              Real.exp_le_exp.mpr (by linarith only [hMlog])
        _ = Real.exp (-Real.log (Ctail * 1000000)) * Real.exp (-Real.log ((m : ℝ) / g)) := by
              rw [neg_add, Real.exp_add]
        _ = (1 / (Ctail * 1000000)) * (g / (m : ℝ)) := by
              rw [Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
                Real.exp_log (by positivity)]
              field_simp [hCtail.ne', hm0.ne', hg.ne']
    calc Ctail * Real.exp (-((ell' : ℝ) - g) / 8)
        ≤ Ctail * ((1 / (Ctail * 1000000)) * (g / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le hCtail.le
      _ = (1 / (m : ℝ)) * g / 1000000 := by field_simp [hCtail.ne', hm0.ne']
  exact ⟨hell'21, hell21, h2ell', hD2, hD'sq, hlogD, hbudget, htail⟩

/-- Shared half-scale Chebyshev filter and truncation-threshold bounds used by both the
deterministic and probabilistic printed-node tree theorems. -/
theorem dg_half_scale_filter_and_xiMax {L D ell' Dref : ℕ} {g : ℝ}
    (hD : 2 ≤ D) (hDref : 1 ≤ Dref)
    (htrade : ∀ R : ℝ, 0 < R → R ≤ 8 * (ell' : ℝ) →
      (D : ℝ) ^ 6 * (4 * Real.exp (-(4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R)))) ≤
        1 / 100000) :
    let Delta : ℝ := (1 / 100000) / (D : ℝ) ^ 6
    (D : ℝ) ^ 6 * Delta = 1 / 100000 ∧
      (∀ R : ℝ, 0 < R → R ≤ 3 * (ell' : ℝ) + 4 * (ell' : ℝ) →
        (2 * Real.exp (-2 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ^ 2 ≤ Delta) ∧
      1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) ≤ 1 := by
  intro Delta
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hpow6 : 0 < (D : ℝ) ^ 6 := pow_pos hDR 6
  refine ⟨by dsimp only [Delta]; field_simp, ?_, ?_⟩
  · intro R hR hRbudget
    have hsq : (2 * Real.exp (-2 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ^ 2 =
        4 * Real.exp (-4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R)) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      congr 1
      congr 1
      push_cast
      ring
    rw [hsq]
    apply (le_div_iff₀ hpow6).2
    have hR8 : R ≤ 8 * (ell' : ℝ) := by
      linarith only [hRbudget, (Nat.cast_nonneg ell' : (0 : ℝ) ≤ (ell' : ℝ))]
    have hsmall : (D : ℝ) ^ 6 *
        (4 * Real.exp (-4 * (ell' : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ≤ 1 / 100000 := by
      simpa only [neg_mul] using htrade R hR hR8
    nlinarith only [hsmall]
  · have hDrefR : (1 : ℝ) ≤ Dref := by exact_mod_cast hDref
    have hroot : 1 ≤ Real.sqrt ((L : ℝ) + 1) := Real.one_le_sqrt.mpr
      (by linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))])
    have hprod := one_le_mul_of_one_le_of_one_le hDrefR hroot
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hprod]

/-- Shared printed-node round and leaf-dimension arithmetic for `c = ⌈log_D s⌉` and
`count = D^c * s`. -/
theorem dg_printed_node_round_bounds {q m ell rG : ℕ} {beta : ℝ}
    (hq : 1 ≤ q) (hqm : q ≤ m) (hell : 21 ≤ ell) (hrG : 1 ≤ rG)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) :
    let D := (m * ell ^ 2) ^ (22 * ell)
    let A := 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
    let s := Nat.ceil (4096 * (rG : ℝ) * A)
    let c := Nat.clog D s
    let count := D ^ c * s
    2 ≤ D → 1 ≤ c ∧ s ≤ D ^ c ∧ count ≤ D * s ^ 2 ∧
      count * count ≤ D ^ 12 * s ^ 6 ∧ q ^ (4 * ell) ≤ count := by
  intro D A s c count hD
  have hs2 : 2 ≤ s := by
    have hlogr : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG)
    have hlogD0 : 0 ≤ Real.log (D : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
    have hlogb : 0 ≤ Real.log (1 / beta) :=
      Real.log_nonneg ((one_le_div hbeta).2 hbeta1.le)
    have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG
    have hA : 1 ≤ A := by dsimp only [A]; linarith only [hlogr, hlogD0, hlogb]
    have hceil : 4096 * (rG : ℝ) * A ≤ (s : ℝ) := Nat.le_ceil _
    have hs2R : (2 : ℝ) ≤ s := by nlinarith only [hrGR, hA, hceil]
    exact_mod_cast hs2R
  obtain ⟨hc1, hsc, hcD⟩ := merge_single_base_rounds_bounds hD hs2
  have hcountPrinted : count ≤ D * s ^ 2 := by
    calc count = D ^ c * s := rfl
      _ ≤ (D * s) * s := Nat.mul_le_mul_right s hcD
      _ = D * s ^ 2 := by ring
  have hcountsq : count * count ≤ D ^ 12 * s ^ 6 := by
    calc count * count ≤ (D * s ^ 2) * (D * s ^ 2) := Nat.mul_le_mul hcountPrinted hcountPrinted
      _ = D ^ 2 * s ^ 4 := by ring
      _ ≤ D ^ 12 * s ^ 6 := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) (by decide))
          (Nat.pow_le_pow_right (by omega) (by decide))
  have hleaf : q ^ (4 * ell) ≤ count := by
    have hell2 : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    have hqD : q ^ (4 * ell) ≤ D :=
      calc q ^ (4 * ell) ≤ q ^ (22 * ell) := Nat.pow_le_pow_right hq (by omega)
        _ ≤ (m * ell ^ 2) ^ (22 * ell) := Nat.pow_le_pow_left
          (hqm.trans (by simpa only [mul_one] using Nat.mul_le_mul_left m hell2)) _
    calc q ^ (4 * ell) ≤ D := hqD
      _ ≤ D ^ c := Nat.le_self_pow (by omega) D
      _ ≤ D ^ c * s := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨hc1, hsc, hcountPrinted, hcountsq, hleaf⟩

end TNLean.MPS.AreaLaw.ALVV
