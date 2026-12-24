/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ConstantCutBondGrowth
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.TheoremOne

/-!
# The exponent `2 ^ O(log³ d / ε)` of Theorem 1

Theorem 1 of Landau, Vazirani and Vidick bounds the running time by `n ^ c(d, ε) poly(n / η)`
with `c(d, ε) = 2 ^ O(log³ d / ε)`. This module proves that exponent for the declared cost of the
ground-state program.

Two classes of functions carry the argument. A function of the local dimension and the gap is
*of exponent size* when it is at most `exp (K log³ q / Δ)` for a universal `K`. A function that
depends in addition on the length is *of cost size* when it is at most `(N + 1) ^ g` with `g` of
exponent size. Exponent size is closed under sums and products and contains the constants, `q`
and `1/Δ`. Cost size contains exponent size, its exponential, and the length, and is closed under
sums, products, and powers with exponents of exponent size. The cost budget is assembled from
such operations. Only two entries need an estimate:

* the constant bond dimension at accuracy `(Δ/169)²` is of exponent size, since its accuracy
  costs `√(1/Δ) log (1/Δ) = O(1/Δ)`;
* the rank of the Gaussian filters is `q` to a power linear in the filter time and in the
  logarithm of the inverse precision, and the exponential of that power is of cost size.

The cost model is the one of `QueryProgram.TheoremOne`: declared costs of the queries, for every
valid oracle.

## Main results

* `TNLean.MPS.AreaLaw.isCostSize_groundStateCostBound`: the cost budget is at most
  `(N + 1) ^ exp (K log³ q / Δ)`.
* `TNLean.MPS.AreaLaw.exists_theorem_one_exponent_of_valid`: Theorem 1 with cost at most
  `(n / η) ^ c(d, ε)`, `c(d, ε) = exp (K log³ d / ε)`, and `K` universal.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, lines 213--216 (Theorem 1). The degree of `1/η`
is recorded in `docs/paper-gaps/lvv13_cost_model.tex`.
-/

@[expose] public section

open ManyBody (IsGapped groundSpace)

open Matrix Cslib
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-! ## Functions of the local dimension and the gap -/

/-- A nonnegative function of the local dimension `q ≥ 2` and the gap `0 < Δ ≤ 1` bounded by
`exp (K log³ q / Δ)` with a universal constant `K`. -/
def IsExponentSize (g : ℕ → ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) (Δ : ℝ), 2 ≤ q → 0 < Δ → Δ ≤ 1 →
    0 ≤ g q Δ ∧ g q Δ ≤ Real.exp (K * (Real.log q ^ 3 / Δ))

/-- The scale `log³ q / Δ` is bounded below by a positive constant. -/
theorem log_two_cube_le {q : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    Real.log 2 ^ 3 ≤ Real.log q ^ 3 / Δ := by
  have ht : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  rw [le_div_iff₀ hΔ]
  calc Real.log 2 ^ 3 * Δ ≤ Real.log 2 ^ 3 * 1 := by gcongr
    _ ≤ Real.log q ^ 3 := by rw [mul_one]; gcongr

namespace IsExponentSize

variable {f g : ℕ → ℝ → ℝ}

/-- The exponential of a constant multiple of `log³ q / Δ` has exponent size. -/
theorem of_le_exp {K : ℝ} (hK : 0 ≤ K) (h : ∀ (q : ℕ) (Δ : ℝ), 2 ≤ q → 0 < Δ → Δ ≤ 1 →
    0 ≤ g q Δ ∧ g q Δ ≤ Real.exp (K * (Real.log q ^ 3 / Δ))) : IsExponentSize g :=
  ⟨K, hK, h⟩

theorem of_le (hg : IsExponentSize g) (h : ∀ (q : ℕ) (Δ : ℝ), 2 ≤ q → 0 < Δ → Δ ≤ 1 →
    0 ≤ f q Δ ∧ f q Δ ≤ g q Δ) : IsExponentSize f := by
  obtain ⟨K, hK, hg⟩ := hg
  exact ⟨K, hK, fun q Δ hq hΔ hΔ1 ↦
    ⟨(h q Δ hq hΔ hΔ1).1, (h q Δ hq hΔ hΔ1).2.trans (hg q Δ hq hΔ hΔ1).2⟩⟩

theorem const {c : ℝ} (hc : 0 ≤ c) : IsExponentSize fun _ _ ↦ c := by
  have ht : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c / Real.log 2 ^ 3, by positivity, fun q Δ hq hΔ hΔ1 ↦ ⟨hc, ?_⟩⟩
  calc c = c / Real.log 2 ^ 3 * Real.log 2 ^ 3 := by field_simp
    _ ≤ c / Real.log 2 ^ 3 * (Real.log q ^ 3 / Δ) := by
        gcongr
        exact log_two_cube_le hq hΔ hΔ1
    _ ≤ _ := by linarith [Real.add_one_le_exp (c / Real.log 2 ^ 3 * (Real.log q ^ 3 / Δ))]

theorem mul (hf : IsExponentSize f) (hg : IsExponentSize g) :
    IsExponentSize fun q Δ ↦ f q Δ * g q Δ := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨M, hM, hg⟩ := hg
  refine ⟨K + M, add_nonneg hK hM, fun q Δ hq hΔ hΔ1 ↦ ?_⟩
  obtain ⟨hf0, hf⟩ := hf q Δ hq hΔ hΔ1
  obtain ⟨hg0, hg⟩ := hg q Δ hq hΔ hΔ1
  refine ⟨mul_nonneg hf0 hg0, ?_⟩
  rw [add_mul, Real.exp_add]
  exact mul_le_mul hf hg hg0 (Real.exp_pos _).le

theorem add (hf : IsExponentSize f) (hg : IsExponentSize g) :
    IsExponentSize fun q Δ ↦ f q Δ + g q Δ := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨M, hM, hg⟩ := hg
  have hsum : IsExponentSize fun (q : ℕ) (Δ : ℝ) ↦ Real.exp ((K + M) * (Real.log q ^ 3 / Δ)) :=
    ⟨K + M, add_nonneg hK hM, fun _ _ _ _ _ ↦ ⟨(Real.exp_pos _).le, le_rfl⟩⟩
  refine ((const zero_le_two).mul hsum).of_le fun q Δ hq hΔ hΔ1 ↦ ?_
  obtain ⟨hf0, hf⟩ := hf q Δ hq hΔ hΔ1
  obtain ⟨hg0, hg⟩ := hg q Δ hq hΔ hΔ1
  have hx : 0 ≤ Real.log q ^ 3 / Δ :=
    (pow_nonneg (Real.log_nonneg one_le_two) 3).trans (log_two_cube_le hq hΔ hΔ1)
  refine ⟨add_nonneg hf0 hg0, ?_⟩
  have h1 : Real.exp (K * (Real.log q ^ 3 / Δ)) ≤
      Real.exp ((K + M) * (Real.log q ^ 3 / Δ)) := by gcongr; linarith
  have h2 : Real.exp (M * (Real.log q ^ 3 / Δ)) ≤
      Real.exp ((K + M) * (Real.log q ^ 3 / Δ)) := by gcongr; linarith
  linarith

theorem pow (hf : IsExponentSize f) (k : ℕ) : IsExponentSize fun q Δ ↦ f q Δ ^ k := by
  induction k with
  | zero => simpa using const zero_le_one
  | succ k ih => simpa only [pow_succ] using ih.mul hf

/-- The local dimension has exponent size. -/
theorem localDimension : IsExponentSize fun q _ ↦ (q : ℝ) := by
  have ht : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / Real.log 2 ^ 2, by positivity, fun q Δ hq hΔ hΔ1 ↦ ⟨Nat.cast_nonneg _, ?_⟩⟩
  have hl : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  have hl0 : 0 < Real.log (q : ℝ) := ht.trans_le hl
  have h : Real.log q ≤ 1 / Real.log 2 ^ 2 * (Real.log q ^ 3 / Δ) := by
    calc Real.log q = 1 / Real.log 2 ^ 2 * (Real.log q * Real.log 2 ^ 2) := by field_simp
      _ ≤ 1 / Real.log 2 ^ 2 * (Real.log q * Real.log q ^ 2) := by gcongr
      _ = 1 / Real.log 2 ^ 2 * Real.log q ^ 3 := by ring
      _ ≤ _ := by
          gcongr
          exact le_div_self (by positivity) hΔ hΔ1
  calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log (by positivity)).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

/-- The inverse gap has exponent size. -/
theorem one_div_gap : IsExponentSize fun _ Δ ↦ 1 / Δ := by
  have ht : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / Real.log 2 ^ 3, by positivity, fun q Δ hq hΔ hΔ1 ↦ ⟨by positivity, ?_⟩⟩
  have hl : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  have h : 1 / Δ ≤ 1 / Real.log 2 ^ 3 * (Real.log q ^ 3 / Δ) := by
    calc 1 / Δ = 1 / Real.log 2 ^ 3 * (Real.log 2 ^ 3 / Δ) := by field_simp
      _ ≤ _ := by gcongr
  linarith [Real.add_one_le_exp (1 / Real.log 2 ^ 3 * (Real.log q ^ 3 / Δ))]

/-- The logarithm of the local dimension has exponent size. -/
theorem log_localDimension : IsExponentSize fun q _ ↦ Real.log q :=
  localDimension.of_le fun q _ _ _ _ ↦
    ⟨Real.log_natCast_nonneg q, Real.log_le_self (Nat.cast_nonneg q)⟩

end IsExponentSize

/-! ## Functions of the length as well -/

/-- A nonnegative function of the local dimension `q ≥ 2`, the gap `0 < Δ ≤ 1` and the length
`N ≥ 1` bounded by `(N + 1) ^ g` with an exponent `g` of exponent size. -/
def IsCostSize (f : ℕ → ℝ → ℕ → ℝ) : Prop :=
  ∃ g : ℕ → ℝ → ℝ, IsExponentSize g ∧ ∀ (q : ℕ) (Δ : ℝ) (N : ℕ), 2 ≤ q → 0 < Δ → Δ ≤ 1 → 1 ≤ N →
    0 ≤ f q Δ N ∧ f q Δ N ≤ ((N : ℝ) + 1) ^ g q Δ

namespace IsCostSize

variable {f h : ℕ → ℝ → ℕ → ℝ} {g : ℕ → ℝ → ℝ}

theorem of_le (hh : IsCostSize h) (hle : ∀ (q : ℕ) (Δ : ℝ) (N : ℕ), 2 ≤ q → 0 < Δ → Δ ≤ 1 →
    1 ≤ N → 0 ≤ f q Δ N ∧ f q Δ N ≤ h q Δ N) : IsCostSize f := by
  obtain ⟨g, hg, hh⟩ := hh
  exact ⟨g, hg, fun q Δ N hq hΔ hΔ1 hN ↦ ⟨(hle q Δ N hq hΔ hΔ1 hN).1,
    (hle q Δ N hq hΔ hΔ1 hN).2.trans (hh q Δ N hq hΔ hΔ1 hN).2⟩⟩

/-- The exponential of a function of exponent size has cost size. -/
theorem exp (hg : IsExponentSize g) : IsCostSize fun q Δ _ ↦ Real.exp (g q Δ) := by
  refine ⟨fun q Δ ↦ 2 * g q Δ, (IsExponentSize.const zero_le_two).mul hg,
    fun q Δ N hq hΔ hΔ1 hN ↦ ⟨(Real.exp_pos _).le, ?_⟩⟩
  obtain ⟨K, -, hK⟩ := hg
  have hg0 := (hK q Δ hq hΔ hΔ1).1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 ≤ Real.log ((N : ℝ) + 1) * 2 := by
    have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ N + 1)
    linarith [Real.log_two_gt_d9]
  rw [Real.rpow_def_of_pos (by linarith)]
  refine Real.exp_le_exp.mpr ?_
  nlinarith only [hg0, hlog]

/-- A function of exponent size has cost size. -/
theorem of_exponent (hg : IsExponentSize g) : IsCostSize fun q Δ _ ↦ g q Δ := by
  refine (exp hg).of_le fun q Δ N hq hΔ hΔ1 _ ↦ ?_
  obtain ⟨K, -, hK⟩ := hg
  exact ⟨(hK q Δ hq hΔ hΔ1).1, by linarith [Real.add_one_le_exp (g q Δ)]⟩

theorem const {c : ℝ} (hc : 0 ≤ c) : IsCostSize fun _ _ _ ↦ c :=
  of_exponent (IsExponentSize.const hc)

/-- The length has cost size. -/
theorem length : IsCostSize fun _ _ N ↦ (N : ℝ) :=
  ⟨fun _ _ ↦ 1, IsExponentSize.const zero_le_one, fun _ _ N _ _ _ _ ↦
    ⟨Nat.cast_nonneg N, by rw [Real.rpow_one]; linarith⟩⟩

theorem mul (hf : IsCostSize f) (hh : IsCostSize h) :
    IsCostSize fun q Δ N ↦ f q Δ N * h q Δ N := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hh⟩ := hh
  refine ⟨_, ha.add hb, fun q Δ N hq hΔ hΔ1 hN ↦ ?_⟩
  obtain ⟨hf0, hf⟩ := hf q Δ N hq hΔ hΔ1 hN
  obtain ⟨hh0, hh⟩ := hh q Δ N hq hΔ hΔ1 hN
  refine ⟨mul_nonneg hf0 hh0, ?_⟩
  rw [Real.rpow_add (by positivity)]
  exact mul_le_mul hf hh hh0 (by positivity)

theorem add (hf : IsCostSize f) (hh : IsCostSize h) :
    IsCostSize fun q Δ N ↦ f q Δ N + h q Δ N := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hh⟩ := hh
  refine ⟨_, (ha.add hb).add (IsExponentSize.const zero_le_one), fun q Δ N hq hΔ hΔ1 hN ↦ ?_⟩
  obtain ⟨hf0, hf⟩ := hf q Δ N hq hΔ hΔ1 hN
  obtain ⟨hh0, hh⟩ := hh q Δ N hq hΔ hΔ1 hN
  refine ⟨add_nonneg hf0 hh0, ?_⟩
  obtain ⟨_, -, ha⟩ := ha
  obtain ⟨_, -, hb⟩ := hb
  have ha0 := (ha q Δ hq hΔ hΔ1).1
  have hb0 := (hb q Δ hq hΔ hΔ1).1
  have hN' : (2 : ℝ) ≤ N + 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hone : (1 : ℝ) ≤ N + 1 := by linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le hone (le_add_of_nonneg_right (a := a q Δ) hb0)
  have h2 := Real.rpow_le_rpow_of_exponent_le hone (le_add_of_nonneg_left (a := b q Δ) ha0)
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  calc f q Δ N + h q Δ N ≤ ((N : ℝ) + 1) ^ (a q Δ + b q Δ) * 2 := by linarith
    _ ≤ _ := by gcongr

/-- Cost size is closed under powers whose exponent has exponent size. -/
theorem rpow (hf : IsCostSize f) (hg : IsExponentSize g) :
    IsCostSize fun q Δ N ↦ f q Δ N ^ g q Δ := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨_, ha.mul hg, fun q Δ N hq hΔ hΔ1 hN ↦ ?_⟩
  obtain ⟨hf0, hf⟩ := hf q Δ N hq hΔ hΔ1 hN
  obtain ⟨_, -, hg⟩ := hg
  refine ⟨Real.rpow_nonneg hf0 _, ?_⟩
  rw [Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow hf0 hf (hg q Δ hq hΔ hΔ1).1

/-- Cost size is closed under powers with a natural exponent of exponent size. -/
theorem pow_exponent (hf : IsCostSize f) {n : ℕ → ℝ → ℕ}
    (hn : IsExponentSize fun q Δ ↦ (n q Δ : ℝ)) :
    IsCostSize fun q Δ N ↦ f q Δ N ^ n q Δ := by
  simpa only [Real.rpow_natCast] using hf.rpow hn

theorem pow (hf : IsCostSize f) (k : ℕ) : IsCostSize fun q Δ N ↦ f q Δ N ^ k :=
  hf.pow_exponent (n := fun _ _ ↦ k) (IsExponentSize.const (Nat.cast_nonneg k))

theorem ceil (hf : IsCostSize f) : IsCostSize fun q Δ N ↦ (⌈f q Δ N⌉₊ : ℝ) := by
  refine (hf.add (const zero_le_one)).of_le fun q Δ N hq hΔ hΔ1 hN ↦
    ⟨Nat.cast_nonneg _, ?_⟩
  obtain ⟨_, -, hf⟩ := hf
  exact (Nat.ceil_lt_add_one (hf q Δ N hq hΔ hΔ1 hN).1).le

theorem max_one (hf : IsCostSize f) : IsCostSize fun q Δ N ↦ max 1 (f q Δ N) := by
  refine ((const zero_le_one).add hf).of_le fun q Δ N hq hΔ hΔ1 hN ↦
    ⟨zero_le_one.trans (le_max_left _ _), ?_⟩
  obtain ⟨_, -, hf⟩ := hf
  have := (hf q Δ N hq hΔ hΔ1 hN).1
  exact max_le (by linarith) (by linarith)

/-- The local dimension has cost size. -/
theorem localDimension : IsCostSize fun q _ _ ↦ (q : ℝ) := of_exponent .localDimension

/-- The inverse gap has cost size. -/
theorem one_div_gap : IsCostSize fun _ Δ _ ↦ 1 / Δ := of_exponent .one_div_gap

end IsCostSize

/-! ## The constant bond dimension and the size-trimming budget -/

/-- **The constant bond dimension at accuracy `(Δ/169)²` has exponent size**: it is at most
`2 ^ O(log³ d / ε)`. The accuracy contributes `√(1 + 1/Δ) log (169/Δ)`, which is `O(1/Δ)`. -/
theorem isExponentSize_constantCutBond : IsExponentSize fun q Δ ↦
    (constantCutBond q 1 1 Δ (lvvSuccessiveError Δ) : ℝ) := by
  obtain ⟨K, hK, hgrowth⟩ := exists_log_constantCutBond_le_add 1
  have ht : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K * (2 + 676 * 2 / Real.log 2 ^ 2), by positivity, fun q Δ hq hΔ hΔ1 ↦
    ⟨Nat.cast_nonneg _, ?_⟩⟩
  dsimp only
  rcases (constantCutBond q 1 1 Δ (lvvSuccessiveError Δ)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero]
    exact (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp (by exact_mod_cast h)]
  have hδ := lvvSuccessiveError_pos hΔ
  have hδ2 : lvvSuccessiveError Δ ≤ 1 / 2 := by
    unfold lvvSuccessiveError
    nlinarith only [hΔ, hΔ1]
  refine (hgrowth q 1 Δ _ hq zero_le_one hΔ hδ hδ2).trans ?_
  have hl : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  have hl0 : 0 < Real.log (q : ℝ) := ht.trans_le hl
  have hinv : 1 + 1 / Δ ≤ 2 / Δ := by
    rw [le_div_iff₀ hΔ, add_mul, div_mul_cancel₀ _ hΔ.ne']
    linarith
  have hroot : 0 < √(1 / Δ) := Real.sqrt_pos.mpr (by positivity)
  have hrootsq : √(1 / Δ) * √(1 / Δ) = 1 / Δ := Real.mul_self_sqrt (by positivity)
  -- The logarithm of the accuracy is at most a multiple of the root of the inverse gap.
  have hy : Real.log (1 / lvvSuccessiveError Δ) ≤ 676 * √(1 / Δ) := by
    have h1 : 1 / lvvSuccessiveError Δ = ((169 : ℝ) * √(1 / Δ) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), lvvSuccessiveError]
      field_simp
    have h2 : (1 / lvvSuccessiveError Δ : ℝ) = (13 * √(1 / Δ)) ^ 4 := by rw [h1]; ring
    rw [h2, Real.log_pow]
    have h3 := Real.log_le_self (by positivity : 0 ≤ 13 * √(1 / Δ))
    push_cast
    linarith
  have hx : √(1 + 1 / Δ) ≤ 2 * √(1 / Δ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    calc 1 + 1 / Δ ≤ 2 / Δ := hinv
      _ ≤ 2 ^ 2 * (1 / Δ) := by
        rw [mul_one_div]
        gcongr
        norm_num
  have hy0 : 0 ≤ Real.log (1 / lvvSuccessiveError Δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hsecond : √(1 + 1 / Δ) * Real.log q * Real.log (1 / lvvSuccessiveError Δ) ≤
      676 * 2 / Real.log 2 ^ 2 * (Real.log q ^ 3 / Δ) := by
    calc √(1 + 1 / Δ) * Real.log q * Real.log (1 / lvvSuccessiveError Δ) ≤
          2 * √(1 / Δ) * Real.log q * (676 * √(1 / Δ)) := by gcongr
      _ = 676 * 2 * Real.log q * (√(1 / Δ) * √(1 / Δ)) := by ring
      _ = 676 * 2 / Real.log 2 ^ 2 * (Real.log q * Real.log 2 ^ 2 / Δ) := by
          rw [hrootsq]
          field_simp
      _ ≤ 676 * 2 / Real.log 2 ^ 2 * (Real.log q * Real.log q ^ 2 / Δ) := by gcongr
      _ = _ := by ring
  have hfirst : (1 + 1 / Δ) * Real.log q ^ 3 ≤ 2 * (Real.log q ^ 3 / Δ) := by
    calc (1 + 1 / Δ) * Real.log q ^ 3 ≤ 2 / Δ * Real.log q ^ 3 := by gcongr
      _ = _ := by ring
  calc K * ((1 + 1 / Δ) * Real.log q ^ 3 +
        √(1 + 1 / Δ) * Real.log q * Real.log (1 / lvvSuccessiveError Δ)) ≤
        K * (2 * (Real.log q ^ 3 / Δ) +
          676 * 2 / Real.log 2 ^ 2 * (Real.log q ^ 3 / Δ)) := by gcongr
    _ = _ := by ring

/-- The inverse accuracy of the sweep has exponent size. -/
theorem isExponentSize_one_div_lvvSuccessiveError :
    IsExponentSize fun _ Δ ↦ 1 / lvvSuccessiveError Δ :=
  ((IsExponentSize.const (by norm_num : (0 : ℝ) ≤ 169 ^ 2)).mul
    (IsExponentSize.one_div_gap.pow 2)).of_le fun _ Δ _ hΔ _ ↦
      ⟨(one_div_pos.mpr (lvvSuccessiveError_pos hΔ)).le, le_of_eq (by
        unfold lvvSuccessiveError
        field_simp)⟩

/-- The exponent `2 (q D)²` of the net bound has exponent size. -/
theorem isExponentSize_lvvSizeTrimmingDegree :
    IsExponentSize fun q Δ ↦ (lvvSizeTrimmingDegree q Δ : ℝ) := by
  simp only [lvvSizeTrimmingDegree, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact (IsExponentSize.const zero_le_two).mul
    ((IsExponentSize.localDimension.mul isExponentSize_constantCutBond).pow 2)

theorem isCostSize_constantCutBond : IsCostSize fun q Δ _ ↦
    (constantCutBond q 1 1 Δ (lvvSuccessiveError Δ) : ℝ) :=
  .of_exponent isExponentSize_constantCutBond

theorem isCostSize_lvvSizeTrimmingCoefficient :
    IsCostSize fun q Δ _ ↦ (lvvSizeTrimmingCoefficient q Δ : ℝ) := by
  have hD := isCostSize_constantCutBond
  have hA : IsCostSize fun q Δ _ ↦ (⌈2 * ((q * constantCutBond q 1 1 Δ (lvvSuccessiveError Δ) : ℕ)
      : ℝ) ^ 2 / lvvSuccessiveError Δ⌉₊ : ℝ) := by
    refine IsCostSize.ceil ?_
    simpa only [Nat.cast_mul, mul_one_div] using
      ((IsCostSize.const zero_le_two).mul ((IsCostSize.localDimension.mul hD).pow 2)).mul
        (.of_exponent isExponentSize_one_div_lvvSuccessiveError)
  simp only [lvvSizeTrimmingCoefficient, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat] at hA ⊢
  exact ((hD.add (.const zero_le_one)).mul hD).mul
    ((((IsCostSize.const zero_le_two).mul hA).add (.const zero_le_one)).pow_exponent
      isExponentSize_lvvSizeTrimmingDegree)

/-! ## The reference bond -/

/-- The width `√((1 + 1/Δ) b)` of the area-law tail has exponent size. -/
theorem isExponentSize_sqrt_budget :
    IsExponentSize fun q Δ ↦ √((1 + 1 / Δ) * ManyBody.chainBudgetConst q 1) := by
  have ht : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb0 : 0 ≤ ManyBody.chainBudgetConst 2 1 / Real.log 2 ^ 2 :=
    div_nonneg (zero_le_one.trans (ManyBody.one_le_chainBudgetConst 2 1)) (by positivity)
  refine (((IsExponentSize.const zero_le_one).add .one_div_gap).mul
    ((IsExponentSize.const hb0).mul (IsExponentSize.log_localDimension.pow 2))).of_le
      fun q Δ hq hΔ hΔ1 ↦ ⟨Real.sqrt_nonneg _, ?_⟩
  have hb := ManyBody.one_le_chainBudgetConst q 1
  have hx : 1 ≤ 1 + 1 / Δ := le_add_of_nonneg_right (by positivity)
  have h1 : 1 ≤ (1 + 1 / Δ) * ManyBody.chainBudgetConst q 1 := one_le_mul_of_one_le_of_one_le hx hb
  calc √((1 + 1 / Δ) * ManyBody.chainBudgetConst q 1) ≤
        (1 + 1 / Δ) * ManyBody.chainBudgetConst q 1 :=
          Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ h1 two_ne_zero⟩
    _ ≤ _ := by
        gcongr
        exact ManyBody.chainBudgetConst_le_mul_log_sq hq

/-- The interval entropy bound of the area law has exponent size. -/
theorem isExponentSize_chainIntervalEntropyBound :
    IsExponentSize fun q Δ ↦ chainIntervalEntropyBound q 1 1 Δ := by
  refine (((IsExponentSize.const (abs_nonneg (chainLogCubeConst 1))).mul
    (IsExponentSize.log_localDimension.pow 3)).mul
      ((IsExponentSize.const zero_le_one).add .one_div_gap)).of_le fun q Δ hq hΔ _ ↦
        ⟨chainIntervalEntropyBound_nonneg (by omega) zero_le_one hΔ, ?_⟩
  refine (chainIntervalEntropyBound_le (by omega) zero_le_one hΔ).trans
    (mul_le_mul_of_nonneg_right ((chainAreaLawConst_le_mul_log_cube hq).trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Real.log_natCast_nonneg q) 3)

theorem isCostSize_bondTrimmingRadius : IsCostSize fun q Δ N ↦
    (bondTrimmingRadius N (lvvReferenceBond q Δ N) : ℝ) := by
  have hs (c : ℝ) (hc : 0 ≤ c) := (IsExponentSize.const hc).mul isExponentSize_sqrt_budget
  refine (((IsCostSize.exp isExponentSize_chainIntervalEntropyBound).mul
    ((IsCostSize.const (by linarith [tailPrefactorRoot_pos] : 0 ≤ 2 * tailPrefactorRoot)).rpow
      (hs 64 (by norm_num)))).mul
    (((IsCostSize.const (by norm_num : (0 : ℝ) ≤ 48)).mul .length).rpow
      ((hs 128 (by norm_num)).add (.const zero_le_two)))).of_le fun q Δ N _ _ _ hN ↦
        ⟨Nat.cast_nonneg _, bondTrimmingRadius_lvvReferenceBond_le_mul_rpow hN⟩

/-! ## The Gaussian filters -/

/-- The inverse precision of the filter has cost size. -/
theorem isCostSize_one_div_huangFilterEta :
    IsCostSize fun _ Δ N ↦ 1 / huangFilterEta (lvvSuccessiveError Δ) N := by
  refine ((IsCostSize.const (by norm_num : (0 : ℝ) ≤ 64)).mul ((IsCostSize.const zero_le_one).add
    ((IsCostSize.length.add (.const zero_le_one)).mul
      (.of_exponent isExponentSize_one_div_lvvSuccessiveError)))).of_le fun _ Δ N _ hΔ _ _ ↦ ?_
  have hc := lvvSuccessiveError_pos hΔ
  refine ⟨(one_div_pos.mpr (huangFilterEta_bounds hc N).1).le, le_of_eq ?_⟩
  unfold huangFilterEta
  field_simp
  ring

/-- The exponential of the spectral scale of the filter has cost size: the scale is a multiple of
the logarithm of the inverse precision. -/
theorem isCostSize_exp_huangFilterScale :
    IsCostSize fun _ Δ N ↦ Real.exp (huangFilterScale (lvvSuccessiveError Δ) N) := by
  refine ((isCostSize_one_div_huangFilterEta.pow 8).mul
    (IsCostSize.const (Real.exp_pos 8).le)).of_le fun _ Δ N _ hΔ _ _ ↦
      ⟨(Real.exp_pos _).le, le_of_eq ?_⟩
  have hη := (huangFilterEta_bounds (lvvSuccessiveError_pos hΔ) N).1
  rw [huangFilterScale, Real.exp_add, mul_comm (8 : ℝ), ← Real.rpow_def_of_pos (by positivity)]
  norm_cast

/-- The exponential of the time cutoff of the filter has cost size. -/
theorem isCostSize_exp_huangFilterTime :
    IsCostSize fun _ Δ N ↦ Real.exp (huangFilterTime (lvvSuccessiveError Δ) Δ N) := by
  refine (((isCostSize_exp_huangFilterScale.rpow (IsExponentSize.one_div_gap.pow 2)).mul
    ((IsCostSize.const zero_le_two).mul isCostSize_one_div_huangFilterEta)).mul
      (IsCostSize.const (Real.exp_pos 1).le)).of_le fun _ Δ N _ hΔ _ _ ↦
        ⟨(Real.exp_pos _).le, le_of_eq ?_⟩
  have hc := lvvSuccessiveError_pos hΔ
  have hη := (huangFilterEta_bounds hc N).1
  rw [huangFilterTime, huangFilterVariance_coe hc, Real.exp_add, Real.exp_add,
    Real.exp_log (by positivity), ← Real.exp_mul]
  congr 2
  · congr 1
    field_simp
  · ring

theorem isCostSize_huangEnergyCount :
    IsCostSize fun _ Δ N ↦ (huangEnergyCount (lvvSuccessiveError Δ) Δ N : ℝ) := by
  refine ((((IsCostSize.const zero_le_two).mul .length).mul
    (isCostSize_exp_huangFilterScale.mul .one_div_gap)).add (.const zero_le_two)).of_le
      fun _ Δ N _ hΔ _ _ ↦ ⟨Nat.cast_nonneg _, ?_⟩
  have hc := lvvSuccessiveError_pos hΔ
  refine (GaussianFilter.timeMeshCount_le (Nat.cast_nonneg N)
    (huangEnergyMesh_bounds hc hΔ N).1).trans ?_
  have hscale := huangFilterScale_ge_eight hc N
  gcongr
  calc 2 * (N : ℝ) / huangEnergyMesh (lvvSuccessiveError Δ) Δ N =
        2 * N * ((huangFilterScale (lvvSuccessiveError Δ) N + 1) * (1 / Δ)) := by
          rw [huangEnergyMesh]
          field_simp
    _ ≤ _ := by
        gcongr
        exact Real.add_one_le_exp _

theorem isCostSize_huangFilterSampleCount :
    IsCostSize fun _ Δ N ↦ (huangFilterSampleCount (lvvSuccessiveError Δ) Δ N : ℝ) := by
  unfold huangFilterSampleCount
  refine IsCostSize.ceil (((((IsCostSize.const zero_le_two).mul
    isCostSize_exp_huangFilterTime).mul (((IsCostSize.const zero_le_two).mul .length).add
      (.const zero_le_one))).mul isCostSize_one_div_huangFilterEta).add
        (.const zero_le_two) |>.of_le fun _ Δ N _ hΔ _ _ ↦ ?_)
  have hc := lvvSuccessiveError_pos hΔ
  have hη := (huangFilterEta_bounds hc N).1
  have hT := huangFilterTime_pos hc hΔ N
  refine ⟨by positivity, ?_⟩
  rw [div_eq_mul_one_div]
  gcongr
  linarith [Real.add_one_le_exp (huangFilterTime (lvvSuccessiveError Δ) Δ N)]

/-- **The simultaneous rank of the filters has cost size.** The width of the rank bound is linear
in the time cutoff and in the logarithms of the length and of the inverse precision, so its
exponential has cost size; the rank is that exponential raised to the power `log q`. -/
theorem isCostSize_huangFilterRankBound :
    IsCostSize fun q Δ N ↦ (huangFilterRankBound q (lvvSuccessiveError Δ) Δ N : ℝ) := by
  have hv : 0 ≤ 16 * (chainGridLRVelocity + 1) := by unfold chainGridLRVelocity; positivity
  have hwidth : IsCostSize fun _ Δ N ↦ Real.exp
      ((8 * chainPropagationRadius N (huangFilterTime (lvvSuccessiveError Δ) Δ N)
        (huangFilterEta (lvvSuccessiveError Δ) N) + 8 : ℕ) : ℝ) := by
    refine (((isCostSize_exp_huangFilterTime.rpow (.const hv)).mul
      ((IsCostSize.length.add (.const zero_le_one)).pow 16)).mul
        ((isCostSize_one_div_huangFilterEta.pow 16).mul (IsCostSize.const
          (Real.exp_pos (16 * |Real.log chainGridLRPrefactor| + 16)).le))).of_le
            fun _ Δ N _ hΔ _ _ ↦ ⟨(Real.exp_pos _).le, ?_⟩
    have hc := lvvSuccessiveError_pos hΔ
    have hη := huangFilterEta_bounds hc N
    have hηpos := hη.1
    have hw := chainPropagationRadius_width_le N (huangFilterTime_pos hc hΔ N).le hη.1
    rw [min_eq_left (by linarith [hη.2])] at hw
    push_cast at hw ⊢
    refine (Real.exp_le_exp.mpr (by linarith only [hw] :
      _ ≤ huangFilterTime (lvvSuccessiveError Δ) Δ N * (16 * (chainGridLRVelocity + 1)) +
        Real.log ((N : ℝ) + 1) * (16 : ℕ) +
          (Real.log (1 / huangFilterEta (lvvSuccessiveError Δ) N) * (16 : ℕ) +
            (16 * |Real.log chainGridLRPrefactor| + 16)))).trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_add, Real.exp_add _ (16 * |Real.log chainGridLRPrefactor| + 16),
      Real.exp_mul, ← Real.rpow_def_of_pos (by positivity), ← Real.rpow_def_of_pos (by positivity),
      Real.rpow_natCast, Real.rpow_natCast]
  refine (isCostSize_huangFilterSampleCount.mul
    (hwidth.rpow .log_localDimension)).of_le fun q Δ N hq _ _ _ ↦
      ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
  rw [huangFilterRankBound, Nat.cast_mul, Nat.cast_pow, ← Real.exp_mul,
    mul_comm _ (Real.log (q : ℝ)), ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast]

/-! ## The cost budget -/

theorem isCostSize_lvvSuccessiveCardBound :
    IsCostSize fun q Δ N ↦ (lvvSuccessiveCardBound q Δ N : ℝ) := by
  simp only [lvvSuccessiveCardBound, Nat.cast_mul, Nat.cast_pow]
  exact ((isCostSize_lvvSizeTrimmingCoefficient.mul
    (IsCostSize.length.pow_exponent isExponentSize_lvvSizeTrimmingDegree)).mul
      isCostSize_huangEnergyCount).mul isCostSize_huangFilterRankBound

theorem isCostSize_lvvSuccessiveBondBound :
    IsCostSize fun q Δ N ↦ (lvvSuccessiveBondBound q Δ N : ℝ) := by
  simp only [lvvSuccessiveBondBound, Nat.cast_mul, Nat.cast_max, Nat.cast_one]
  exact isCostSize_huangFilterRankBound.mul isCostSize_bondTrimmingRadius.max_one

/-- The cost budget of one step of the sweep has cost size. -/
theorem isCostSize_sweepStepCostBound : IsCostSize fun q Δ N ↦
    (sweepStepCostBound q Δ N (max 1 (lvvSuccessiveCardBound q Δ N)) : ℝ) := by
  have hone := IsCostSize.const zero_le_one
  have htwo := IsCostSize.const zero_le_two
  have hq := IsCostSize.localDimension
  have hL := IsCostSize.length
  have hD := isCostSize_constantCutBond
  have hE := isCostSize_huangEnergyCount
  have hR := isCostSize_huangFilterRankBound
  have hb := isCostSize_lvvSuccessiveBondBound
  have hs := isCostSize_lvvSuccessiveCardBound.max_one
  have hm := isCostSize_bondTrimmingRadius.max_one
  have hsize := isCostSize_lvvSizeTrimmingCoefficient.mul
    (hL.pow_exponent isExponentSize_lvvSizeTrimmingDegree)
  have hbase : IsCostSize fun q Δ N ↦
      (⌈((q : ℝ) * constantCutBond q 1 1 Δ (lvvSuccessiveError Δ)) ^ 2 /
        (lvvSuccessiveError Δ / (2 * N))⌉₊ : ℝ) := by
    refine IsCostSize.ceil ((((hq.mul hD).pow 2).mul ((htwo.mul hL).mul
      (.of_exponent isExponentSize_one_div_lvvSuccessiveError))).of_le fun q Δ N _ hΔ _ _ ↦ ?_)
    have hc := lvvSuccessiveError_pos hΔ
    exact ⟨by positivity, le_of_eq (by field_simp)⟩
  have hK := ((htwo.mul hbase).add hone).pow_exponent isExponentSize_lvvSizeTrimmingDegree
  simp only [lvvSizeTrimmingDegree] at hK hsize
  simp only [sweepStepCostBound, stepCostBound, extensionCost, netCost, convexProgramCost,
    schmidtTrimCost, filterFactorsCost, applyFactorCost, lvvSizeTrimmingDegree, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_max, Nat.cast_one, Nat.cast_ofNat]
  exact (hs.mul (hq.mul (hone.add (hq.mul (hb.pow 2))))).add
    (((hD.add hone).mul ((hone.add (((hq.mul hD).pow 2).mul hK)).add (hK.mul (htwo.mul
      (hone.add (((hL.mul hq).mul (hb.pow 2)).mul (((hq.mul hs).mul hD).pow 3))))))).add
    ((hsize.mul (hone.add ((hL.mul hq).mul (((hq.mul hs).mul hb.max_one).pow 3)))).add
      ((hone.add (((hE.mul hR).mul hL).mul (hq.pow 2))).add
        ((hE.mul hR).mul (hsize.mul
          (hone.add (((hL.mul (hq.pow 2)).mul (hR.pow 2)).mul (hm.pow 2))))))))

/-- **The cost budget of the ground-state program on `N` sites is at most
`(N + 1) ^ (2 ^ O(log³ q / Δ))`**, for `q ≥ 2` and `0 < Δ ≤ 1`. -/
theorem isCostSize_groundStateCostBound :
    IsCostSize fun q Δ N ↦ (groundStateCostBound q Δ N : ℝ) := by
  have hone := IsCostSize.const zero_le_one
  have hL := IsCostSize.length
  refine ((hL.mul isCostSize_sweepStepCostBound).add (hone.add
    (((hL.mul .localDimension).mul (isCostSize_lvvSuccessiveBondBound.pow 2)).mul
      (isCostSize_lvvSuccessiveCardBound.max_one.pow 3)))).of_le fun q Δ N _ _ hΔ1 _ ↦
        ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
  simp only [groundStateCostBound, energyMinimizerCost, min_eq_left hΔ1, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_max, Nat.cast_one]

/-! ## Theorem 1 -/

/-- On the padded chain of `n + 2 R²` sites at accuracy `η`, a function of cost size is at most
`(n / η) ^ exp (K log³ q / Δ)` with a universal constant `K`. The padded length is at most
`(22/Δ) (n/η)`, and since `n/η ≥ 2` the factor `22/Δ` is at most `(n/η) ^ (44/Δ)`. -/
theorem IsCostSize.exists_padded_le {f : ℕ → ℝ → ℕ → ℝ} (hf : IsCostSize f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) (Δ : ℝ) (n : ℕ) (η : ℝ), 2 ≤ q → 0 < Δ → Δ ≤ 1 → 2 ≤ n →
      0 < η → η ≤ 1 → f q Δ (n + 2 * lvvAccuracyParameter n Δ η ^ 2) ≤
        ((n : ℝ) / η) ^ Real.exp (K * (Real.log q ^ 3 / Δ)) := by
  obtain ⟨g, hg, hf⟩ := hf
  obtain ⟨K, hK, hexp⟩ := (((IsExponentSize.const (by norm_num : (0 : ℝ) ≤ 44)).mul
    .one_div_gap).add (.const zero_le_one)).mul hg
  refine ⟨K, hK, fun q Δ n η hq hΔ hΔ1 hn hη hη1 ↦ ?_⟩
  obtain ⟨_, -, hg⟩ := hg
  have hg0 := (hg q Δ hq hΔ hΔ1).1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 2 ≤ (n : ℝ) / η := by
    rw [le_div_iff₀ hη]
    linarith
  have hΔη : Δ * η ≤ 1 := by nlinarith only [hΔ, hΔ1, hη, hη1]
  have hlen := padded_length_lvvAccuracyParameter_le (by omega : 1 ≤ n) hΔ hη hΔη
  have hlen' : ((n + 2 * lvvAccuracyParameter n Δ η ^ 2 : ℕ) : ℝ) + 1 ≤
      22 / Δ * ((n : ℝ) / η) := by
    calc ((n + 2 * lvvAccuracyParameter n Δ η ^ 2 : ℕ) : ℝ) + 1 ≤
          17 * n / (Δ * η) + 5 * n := by exact_mod_cast hlen
      _ ≤ 17 * n / (Δ * η) + 5 * n / (Δ * η) := by
          gcongr
          exact le_div_self (by positivity) (by positivity) hΔη
      _ = _ := by field_simp; ring
  have hfactor : 22 / Δ ≤ ((n : ℝ) / η) ^ (44 * (1 / Δ)) := by
    have hlog : 1 ≤ Real.log ((n : ℝ) / η) * 2 := by
      have := Real.log_le_log two_pos hx
      linarith [Real.log_two_gt_d9]
    have hpos : 0 < 22 / Δ := by positivity
    rw [Real.rpow_def_of_pos (by linarith)]
    calc 22 / Δ ≤ Real.exp (22 / Δ) := by linarith [Real.add_one_le_exp (22 / Δ)]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          calc 22 / Δ = 1 * (22 / Δ) := (one_mul _).symm
            _ ≤ Real.log ((n : ℝ) / η) * 2 * (22 / Δ) := by gcongr
            _ = _ := by ring
  calc f q Δ (n + 2 * lvvAccuracyParameter n Δ η ^ 2) ≤
        (((n + 2 * lvvAccuracyParameter n Δ η ^ 2 : ℕ) : ℝ) + 1) ^ g q Δ :=
          (hf q Δ _ hq hΔ hΔ1 (by omega)).2
    _ ≤ (((n : ℝ) / η) ^ (44 * (1 / Δ) + 1)) ^ g q Δ := by
        refine Real.rpow_le_rpow (by positivity) (hlen'.trans ?_) hg0
        rw [Real.rpow_add (by linarith), Real.rpow_one]
        gcongr
    _ = ((n : ℝ) / η) ^ ((44 * (1 / Δ) + 1) * g q Δ) := by
        rw [Real.rpow_mul (by linarith)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (hexp q Δ hq hΔ hΔ1).2

/-- **Theorem 1 of Landau, Vazirani and Vidick, with its exponent**, in the declared cost model
and for every valid oracle. There is a universal constant `K` such that, for every local dimension
`d ≥ 2`, every nearest-neighbour Hamiltonian `0 ≤ H_i ≤ 1` on `n ≥ 2` sites with a unique ground
state `Γ` and gap `ε > 0`, and every `0 < η ≤ 1`, the ground-state program outputs a unit vector
`ψ` with `|⟨Γ, ψ⟩| ≥ 1 - η`, given as a matrix product state, at declared cost at most
`(n / η) ^ c(d, ε)` with `c(d, ε) = exp (K log³ d / ε)`. The exponent does not involve the ground
energy, and the output is deterministic in the answers of the oracle.
LVV13, arXiv:1307.5143v1, `algo53.tex`, lines 213--216. -/
theorem exists_theorem_one_exponent_of_valid :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (hd : 2 ≤ d) (ε : ℝ), 0 < ε →
      ∀ (o : {ι : Type} → LinearAlgebraQuery d ι → ι), LinearAlgebraQuery.IsValidOracle o →
      ∀ (n : ℕ), 2 ≤ n → ∀ (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (Φ : ManyBody.BondInteraction n d)
        (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
        (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin n → Fin d)), ‖Γ‖ = 1 →
        IsGapped Φ.hamiltonian E₀ ε →
        groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} →
      let program := groundStateProgram hd Φ h0 h1 ε (lvvAccuracyParameter n ε η)
      let ψ := FreeM.eval o program
      let c := Real.exp (K * (Real.log d ^ 3 / ε))
      ‖ψ‖ = 1 ∧ 1 - η ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧
        (∃ D : ℕ, (D : ℝ) ≤ ((n : ℝ) / η) ^ c ∧ IsOpenMPS n d D (fun x ↦ ψ x)) ∧
        ((FreeM.cost o LinearAlgebraQuery.queryCost program : ℕ) : ℝ) ≤
          ((n : ℝ) / η) ^ c := by
  obtain ⟨K₁, hK₁, hcost⟩ := isCostSize_groundStateCostBound.exists_padded_le
  obtain ⟨K₂, hK₂, hbond⟩ := (isCostSize_lvvSuccessiveCardBound.mul
    isCostSize_lvvSuccessiveBondBound.max_one).exists_padded_le
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, ?_⟩
  intro d hd ε hε o hv n hn η hη hη1 Φ h0 h1 E₀ Γ hΓ hgap hspan program ψ c
  have hε1 : ε ≤ 1 := Φ.gap_le_one_of_nonneg_of_le_one (by omega) hd h0 h1 hΓ hgap hspan
  have hx : 1 ≤ (n : ℝ) / η := by
    rw [le_div_iff₀ hη]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hscale : 0 ≤ Real.log d ^ 3 / ε :=
    div_nonneg (pow_nonneg (Real.log_natCast_nonneg d) 3) hε.le
  have hmono {M : ℝ} (hM : M ≤ K₁ + K₂) :
      ((n : ℝ) / η) ^ Real.exp (M * (Real.log d ^ 3 / ε)) ≤ ((n : ℝ) / η) ^ c :=
    Real.rpow_le_rpow_of_exponent_le hx
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM hscale))
  obtain ⟨hψ, hover, hmps⟩ := groundStateProgram_spec_of_valid hv (by omega) hd Φ h0 h1 hε
    (one_le_lvvAccuracyParameter n ε η) E₀ Γ hΓ hgap hspan
  refine ⟨hψ, le_trans ?_ hover, ⟨_, ?_, hmps⟩, ?_⟩
  · linarith [four_mul_div_lvvAccuracyParameter_le (L := n) hε hη]
  · rw [min_eq_left hε1]
    push_cast
    exact (hbond d ε n η hd hε hε1 hn hη hη1).trans (hmono (by linarith))
  · refine le_trans ?_ ((hcost d ε n η hd hε hε1 hn hη hη1).trans (hmono (by linarith)))
    exact_mod_cast cost_groundStateProgram_le_of_valid hv (by omega) hd Φ h0 h1 hε _

end TNLean.MPS.AreaLaw
