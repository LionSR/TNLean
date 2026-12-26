/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitCost
public import TNLean.PEPS.ParentHamiltonian.Filtered.ReflectionStep

/-!
# Schedules of blocks of filters

The preparation of Ge, Molnár and Cirac, arXiv:1508.00570v2, Eqs. (7)–(9), switches on the filters
in an order. Here the filters are divided into `K` blocks, which are switched on in an order of a
colouring: blocks of the same colour have disjoint light cones and are switched on in parallel. If
all blocks are switched in `J` steps with the gap `g`, and `s` sweeps are used for each reflection,
then the filtered state is prepared up to the error `16 K J θ^s`. For `χ` colours the depth is
`O(χ J s)`, up to a logarithm for a quantum walk, and the number of gates is `O(J s B)`, where `B`
is the number of parent terms in the light cones, summed over all blocks.

## Main results

* `CommutingFilters.exists_circuit_of_schedule` — the circuits of the blocks and their cost.
* `CommutingFilters.exists_preparation_of_schedule` — the preparation of the filtered state.
* `CommutingFilters.exists_sweeps` — the number of sweeps for a given error.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.PEPS.CommutingFilters

/-! ### The number of sweeps for a given error -/

/-- The rate per sweep at which the error decreases, as a function of the gap `δ`: the gap itself,
or its square root for a quantum walk. -/
def ReflectionMethod.rate : ReflectionMethod → ℝ → ℝ
  | .direct, δ => δ
  | .walk, δ => √δ

/-- The logarithmic factor in the depth of a quantum walk, for `x` sweeps. It comes from the test
of a register of measurement results in each step of the walk. -/
def ReflectionMethod.testFactor : ReflectionMethod → ℝ → ℝ
  | .direct, _ => 1
  | .walk, x => 1 + Real.log x

theorem ReflectionMethod.rate_pos (m : ReflectionMethod) {δ : ℝ} (hδ : 0 < δ) : 0 < m.rate δ := by
  cases m
  · exact hδ
  · exact Real.sqrt_pos.mpr hδ

theorem ReflectionMethod.rate_le_one (m : ReflectionMethod) {δ : ℝ} (hδ1 : δ ≤ 1) :
    m.rate δ ≤ 1 := by
  cases m
  · exact hδ1
  · exact Real.sqrt_le_one.mpr hδ1

theorem ReflectionMethod.le_rate (m : ReflectionMethod) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ≤ m.rate δ := by
  cases m
  · exact le_rfl
  · exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem ReflectionMethod.one_le_testFactor (m : ReflectionMethod) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ m.testFactor x := by
  cases m
  · exact le_rfl
  · exact le_add_of_nonneg_right (Real.log_nonneg hx)

theorem ReflectionMethod.testFactor_le (m : ReflectionMethod) {x y C : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hC : 1 ≤ C) (h : y ≤ C * x) :
    m.testFactor y ≤ (1 + Real.log C) * m.testFactor x := by
  have h1 := Real.log_nonneg hC
  have h2 := Real.log_nonneg hx
  cases m
  · change (1 : ℝ) ≤ (1 + Real.log C) * 1; linarith
  · change 1 + Real.log y ≤ (1 + Real.log C) * (1 + Real.log x)
    have h3 := Real.log_le_log (by linarith) h
    rw [Real.log_mul (by positivity) (by positivity)] at h3
    nlinarith [mul_nonneg h1 h2]

theorem ReflectionMethod.testFactor_four_le (m : ReflectionMethod) {x y : ℝ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) (h : y ≤ 4 * x) : m.testFactor y ≤ 3 * m.testFactor x := by
  refine (m.testFactor_le hx hy (by norm_num) h).trans ?_
  have h1 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  gcongr
  · linarith [m.one_le_testFactor hx]
  · linarith

/-- One sweep contracts by a factor `e^{-c δ}`, and one step of the walk by `e^{-c √δ}`. -/
theorem exists_sweepFactor_le (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (κ : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      sweepFactor m q₀ (q₀ ^ 2 * δ) κ ≤ Real.exp (-(c * m.rate δ)) := by
  set τ := (q₀⁻¹ ^ κ) ^ 2
  have hτ : 1 ≤ τ := one_le_pow₀ (one_le_pow₀ ((one_le_inv₀ hq0).mpr hq))
  set B := ((κ * κ : ℕ) : ℝ) + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (Nat.cast_nonneg _)
  set c := q₀ ^ 2 / τ / B ^ 2
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 :=
    div_le_one_of_le₀ ((div_le_one_of_le₀ ((pow_le_one₀ hq0.le hq).trans hτ) (by positivity)).trans
      (one_le_pow₀ hB)) (by positivity)
  have hcon : ∀ δ, sweepContraction q₀ (q₀ ^ 2 * δ) κ = (1 + c * δ)⁻¹ := fun δ ↦ by
    rw [sweepContraction]; congr 2; simp only [c, B, τ]; ring
  have hx1 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → c * δ ≤ 1 := fun hδ hδ1 ↦
    (mul_le_of_le_one_left hδ.le hc1).trans hδ1
  have h1 : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → c * δ / 2 ≤ 1 - (1 + c * δ)⁻¹ := fun {δ} hδ hδ1 ↦ by
    have hx0 : 0 < c * δ := by positivity
    have e : 1 - (1 + c * δ)⁻¹ = c * δ / (1 + c * δ) := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left hx0.le (by positivity) (by linarith [hx1 hδ hδ1])
  cases m with
  | direct =>
    refine ⟨c / 2, by positivity, by linarith, fun {δ} hδ hδ1 ↦ ?_⟩
    change sweepContraction q₀ (q₀ ^ 2 * δ) κ ≤ Real.exp (-(c / 2 * δ))
    have hx0 : 0 < c * δ := by positivity
    rw [hcon, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (by positivity)).mp ?_)
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    linarith [h1 hδ hδ1]
  | walk =>
    have hsc : √c ≤ 1 := Real.sqrt_le_one.mpr hc1
    have hsc0 : 0 < √c := Real.sqrt_pos.mpr hc
    refine ⟨√c / 24, by positivity, by linarith, fun {δ} hδ hδ1 ↦ ?_⟩
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    set γ := 1 - sweepContraction q₀ (q₀ ^ 2 * δ) κ with hγ
    have hγ1 : c * δ / 2 ≤ γ := by rw [hγ, hcon]; exact h1 hδ hδ1
    have hγ0 : 0 < √γ := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hγ1)
    have hγ2 : √γ ≤ 1 := Real.sqrt_le_one.mpr (by
      rw [hγ]; linarith [sweepContraction_pos (q₀ := q₀) (g := q₀ ^ 2 * δ) (by positivity) κ])
    set w := walkExponent q₀ (q₀ ^ 2 * δ) κ with hw
    have h2 : (2 : ℝ) ^ w ≤ 6 / √γ := by
      have hn : 1 ≤ ⌈2 / √γ⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
      have h3 : 2 ^ w ≤ 2 * ⌈2 / √γ⌉₊ := by
        rcases hn.eq_or_lt with h | h
        · rw [hw, walkExponent, ← hγ, ← h]; simp
        · have h4 := Nat.pow_pred_clog_lt_self 2 h
          have h5 : 0 < w := Nat.clog_pos one_lt_two h
          rw [← hγ] at *
          calc 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ', Nat.sub_add_cancel h5]
            _ ≤ _ := Nat.mul_le_mul_left 2 h4.le
      have h4 := (Nat.ceil_lt_add_one (show 0 ≤ 2 / √γ by positivity)).le
      have h5 : 1 ≤ 1 / √γ := (one_le_div hγ0).mpr hγ2
      calc (2 : ℝ) ^ w ≤ 2 * ⌈2 / √γ⌉₊ := by exact_mod_cast h3
        _ ≤ 2 * (2 / √γ + 1 / √γ) := by linarith
        _ = 6 / √γ := by ring
    have h3 : √c * √δ / 2 ≤ √γ := by
      rw [← Real.sqrt_mul hc.le]
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_pos hc hδ]
    calc √c / 24 * √δ = (√c * √δ / 2) / 12 := by ring
      _ ≤ √γ / 12 := by gcongr
      _ = 1 / 2 / (6 / √γ) := by field_simp; norm_num
      _ ≤ Real.log 2 / 2 ^ w := by
        gcongr
        linarith [Real.log_two_gt_d9]

/-- The number of sweeps for the error `ε` is proportional to `1 + log(N/ε)`, divided by the
rate. -/
theorem exists_sweeps (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (κ : ℕ) {J : ℕ}
    (hJ : 1 ≤ J) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {N : ℕ}, 1 ≤ N →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ s : ℕ, 1 ≤ s ∧
        N * (J * (16 * sweepFactor m q₀ (q₀ ^ 2 * δ) κ ^ s)) ≤ ε ∧
        (s + 1 : ℝ) ≤ C * ((1 + Real.log (N / ε)) / m.rate δ) := by
  obtain ⟨c, hc, hc1, hθc⟩ := exists_sweepFactor_le m hq0 hq κ
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hlJ : 0 ≤ Real.log (16 * J) := Real.log_nonneg (by linarith)
  refine ⟨1 / c * (Real.log (16 * J) + 1) + 3, by
    have : 0 ≤ 1 / c * (Real.log (16 * J) + 1) := by positivity
    linarith, ?_⟩
  intro δ hδ hδ1 N hN ε hε hε1
  have hr := m.rate_pos hδ
  have hr1 := m.rate_le_one hδ1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log (N / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hN'))
  set x := c * m.rate δ with hx
  have hx0 : 0 < x := by positivity
  have hθ : sweepFactor m q₀ (q₀ ^ 2 * δ) κ ≤ Real.exp (-x) := hθc hδ hδ1
  have hθ0 : 0 ≤ sweepFactor m q₀ (q₀ ^ 2 * δ) κ := sweepFactor_nonneg _ _ (by positivity) _
  set y := 1 / x * (Real.log (16 * J) + Real.log (N / ε)) with hy
  have hy0 : 0 ≤ y := by positivity
  refine ⟨⌈y⌉₊ + 1, Nat.le_add_left 1 _, ?_, ?_⟩
  · have h1 : sweepFactor m q₀ (q₀ ^ 2 * δ) κ ^ (⌈y⌉₊ + 1) ≤
        Real.exp (-(Real.log (16 * J) + Real.log (N / ε))) := by
      refine (pow_le_pow_left₀ hθ0 hθ _).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil y) (hx0.le)
      have h3 : y * x = Real.log (16 * J) + Real.log (N / ε) := by rw [hy]; field_simp
      push_cast
      linarith
    calc (N : ℝ) * (J * (16 * sweepFactor m q₀ (q₀ ^ 2 * δ) κ ^ (⌈y⌉₊ + 1)))
        ≤ N * (J * (16 * Real.exp (-(Real.log (16 * J) + Real.log (N / ε))))) := by gcongr
      _ = ε := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
          Real.exp_log (by positivity)]
        field_simp
  · have h1 := (Nat.ceil_lt_add_one hy0).le
    have h2 : 1 ≤ (1 + Real.log (N / ε)) / m.rate δ := (one_le_div hr).mpr (by linarith)
    have h3 : y ≤ 1 / c * (Real.log (16 * J) + 1) * ((1 + Real.log (N / ε)) / m.rate δ) := by
      have e : 1 / c * (Real.log (16 * J) + 1) * ((1 + Real.log (N / ε)) / m.rate δ) =
          1 / x * ((Real.log (16 * J) + 1) * (1 + Real.log (N / ε))) := by rw [hx]; field_simp
      rw [e, hy]
      gcongr
      nlinarith [mul_nonneg hlJ hl]
    push_cast
    rw [add_mul]
    linarith

/-! ### The cost of a reflection -/

/-- Registers of polynomial size have a logarithmic number of levels, and one reflection has a depth
proportional to the number of sweeps, up to the logarithmic factor of the walk. -/
theorem exists_reflectionDepth_le (m : ReflectionMethod) (d κ D c : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ s : ℕ, ∃ L : ℕ, (∀ M ≤ c * (s + 1) ^ D, registerSize m s M ≤ 2 ^ L) ∧
      (reflectionDepth m d κ s L : ℝ) ≤ C * ((s + 1) * m.testFactor (s + 1)) := by
  set e := Nat.clog 2 (c + 1)
  set K := letterCost d κ
  refine ⟨10 * (κ * κ + 2 + e + 2 * (D + 1)) * K + 1, by
    have : (0 : ℝ) ≤ 10 * (κ * κ + 2 + e + 2 * (D + 1)) * K := by positivity
    linarith, fun s ↦ ⟨e + Nat.clog 2 (s + 1) * (D + 1), fun M hM ↦ ?_, ?_⟩⟩
  · have h1 : registerSize m s M ≤ (c + 1) * (s + 1) ^ (D + 1) := by
      have h2 : 1 ≤ (s + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos s)
      have h3 : s + 1 ≤ (s + 1) ^ (D + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ h2
      cases m
      · calc s * M + 1 ≤ (s + 1) * (c * (s + 1) ^ D) + (s + 1) ^ (D + 1) :=
              Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ s) hM) (by omega)
          _ = _ := by ring
      · calc M + s ≤ c * (s + 1) ^ (D + 1) + (s + 1) ^ (D + 1) :=
              Nat.add_le_add (hM.trans (by gcongr; omega)) (by omega)
          _ = _ := by ring
    rw [pow_add, pow_mul]
    exact h1.trans (Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _)
      (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _))
  · have hs1 : (1 : ℝ) ≤ s + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hl := Real.log_nonneg hs1
    have hr : (Nat.clog 2 (s + 1) : ℝ) ≤ 2 * (1 + Real.log (s + 1)) := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp
      · have h1 := Nat.pow_pred_clog_lt_self 2 (show 1 < s + 1 by omega)
        have h2 : 0 < Nat.clog 2 (s + 1) := Nat.clog_pos one_lt_two (by omega)
        have h3 : (2 : ℝ) ^ (Nat.clog 2 (s + 1) - 1) ≤ s + 1 := by exact_mod_cast h1.le
        have h4 := Real.log_le_log (by positivity) h3
        rw [Real.log_pow, Nat.cast_sub h2, Nat.cast_one] at h4
        have h5 : (0 : ℝ) ≤ (Nat.clog 2 (s + 1) : ℝ) - 1 :=
          sub_nonneg.mpr (by exact_mod_cast h2)
        nlinarith [Real.log_two_gt_d9]
    have hc : (Nat.clog 2 (s + 1) : ℝ) ≤ s + 1 := by
      exact_mod_cast Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    set r := (Nat.clog 2 (s + 1) : ℝ)
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have hk : (0 : ℝ) ≤ κ * κ := by positivity
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    cases m
    · change ((10 * (s * (κ * κ + 1) + (e + Nat.clog 2 (s + 1) * (D + 1)) + 1) * K : ℕ) : ℝ) ≤
        _ * ((s + 1) * 1)
      push_cast
      have h1 : s * (κ * κ + 1) + (e + r * (D + 1)) + 1 ≤
          (κ * κ + 2 + e + 2 * (D + 1)) * ((s : ℝ) + 1) := by
        nlinarith [mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ D + 1 by positivity),
          mul_nonneg he hs0]
      calc _ ≤ 10 * ((κ * κ + 2 + e + 2 * (D + 1)) * ((s : ℝ) + 1)) * K := by gcongr
        _ ≤ _ := by linarith
    · change ((10 * s * (κ * κ + 1 + (e + Nat.clog 2 (s + 1) * (D + 1)) + 1) * K : ℕ) : ℝ) ≤
        _ * ((s + 1) * (1 + Real.log (s + 1)))
      push_cast
      set ℓ := Real.log ((s : ℝ) + 1)
      have h1 : κ * κ + 1 + (e + r * (D + 1)) + 1 ≤
          (κ * κ + 2 + e + 2 * (D + 1)) * (1 + ℓ) := by
        nlinarith [mul_le_mul_of_nonneg_right hr (show (0 : ℝ) ≤ D + 1 by positivity),
          mul_nonneg he hl, mul_nonneg hk hl]
      calc _ ≤ 10 * ((s : ℝ) + 1) * ((κ * κ + 2 + e + 2 * (D + 1)) * (1 + ℓ)) * K := by
            gcongr; linarith
        _ ≤ _ := by
            have : 0 ≤ ((s : ℝ) + 1) * (1 + ℓ) := by positivity
            linarith

/-! ### Schedules -/

section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N K : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

/-- The union of the supports of the filters in the block `k`. -/
def blockSupport (S : Fin N → Finset V) (b : Fin N → Fin K) (k : Fin K) : Finset V :=
  (Finset.univ.filter fun i ↦ b i = k).biUnion S

/-- The parameters with the first `k` blocks on and the others off. -/
def blockStage (b : Fin N → Fin K) (k : ℕ) : Fin N → unitInterval :=
  fun i ↦ if (b i : ℕ) < k then 1 else 0

omit [Fintype V] in
theorem subset_blockSupport (b : Fin N → Fin K) (i : Fin N) : S i ⊆ blockSupport S b (b i) :=
  Finset.subset_biUnion_of_mem S (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

omit [Fintype V] in
theorem blockStage_succ_eq {b : Fin N → Fin K} {k : Fin K} {i : Fin N}
    (h : ¬ S i ⊆ blockSupport S b k) : blockStage b k i = blockStage b (k + 1) i := by
  have h1 : (b i : ℕ) ≠ k := fun h2 ↦ h (by
    have := subset_blockSupport (S := S) b i
    rwa [Fin.ext h2] at this)
  simp only [blockStage]
  congr 1
  exact propext (by omega)

theorem stateAt_blockStage_zero (Q : CommutingFilters X S) (b : Fin N → Fin K)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) : stateAt Q Ω (blockStage b 0) = Ω := by
  have h1 : Q.interpolate (blockStage b 0) = Q.interpolate fun _ ↦ 0 := by
    congr 1
  have h2 : (Q.interpolate fun _ ↦ 0).product Finset.univ = 1 :=
    (Finset.noncommProd_congr rfl (fun i _ ↦ Q.interpolateTerm_zero i) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ rfl).trans (one_pow _))
  simp only [stateAt, h1, filteredState, h2, map_one, one_apply_eq_self, hΩ]
  simp

theorem stateAt_blockStage_self (Q : CommutingFilters X S) (b : Fin N → Fin K)
    (Ω : EuclideanSpace ℂ (Config X)) : stateAt Q Ω (blockStage b K) = Q.filteredState Ω := by
  have h1 : Q.interpolate (blockStage b K) = Q := ext_term fun i ↦ by
    change Q.interpolateTerm i (blockStage b K i) = _
    rw [blockStage, ite_eq_left (b i).isLt, Q.interpolateTerm_one]
  rw [stateAt, h1]

/-- **A schedule.** The blocks `k` of filters are switched on in the order of `k` in `J` steps with
the gap `g`. The light cone of `s` sweeps around the block `k` has at most `M k` parent terms. The
blocks are ordered by a colouring with `χ` colours, and the light cones of blocks of the same colour
are disjoint. -/
structure IsSchedule (Q : CommutingFilters X S) (P : Interaction X T)
    (Ω : EuclideanSpace ℂ (Config X)) (G : SimpleGraph V) (κ : ℕ) (g : ℝ) (J : ℕ)
    (b : Fin N → Fin K) (M : Fin K → ℕ) (s χ : ℕ) (col : Fin K → ℕ) : Prop where
  switch : ∀ k : Fin K,
    IsSwitch Q P Ω g J (blockSupport S b k) (blockStage b k) (blockStage b (k + 1))
  one_le : ∀ k, 1 ≤ M k
  card_nearTerms : ∀ k, (nearTerms G T (blockSupport S b k) (sweepRadius κ s)).card ≤ M k
  monotone : Monotone col
  lt : ∀ k, col k < χ
  disjoint : ∀ k l, k ≠ l → col k = col l →
    Disjoint (nearRegion G S T (blockSupport S b k) (sweepRadius κ s))
      (nearRegion G S T (blockSupport S b l) (sweepRadius κ s))

/-- The number of ancilla qubits for `K` blocks with `B` parent terms in the light cones of `x`
sweeps, summed over all blocks: the qubits are used once for each sweep, or, in a quantum walk, for
all sweeps together. -/
def ReflectionMethod.qubits : ReflectionMethod → ℝ → ℝ → ℝ → ℝ
  | .direct, x, B, _ => x * B
  | .walk, x, B, K => B + x * K

/-- **The circuits of a schedule.** The number `s` of sweeps is at most of the order `Λ`, the light
cones have at most `c (s + 1)^D` parent terms each and at most `B` in total. The blocks are switched
on by circuits on disjoint sets of qubits with a total depth `O(χ J Λ)`, up to the logarithmic
factor of the walk, and `O(J Λ B)` two-site gates. -/
theorem exists_circuit_of_schedule (m : ReflectionMethod) {q₀ : ℝ} (hq : q₀ ≤ 1) (κ D c : ℕ)
    {d : ℕ} (hd : 1 ≤ d) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N K : ℕ} {S : Fin N → Finset V} {T : E → Finset V} {G : SimpleGraph V}
      (_ : BoundedGeometry G S T κ) (_ : ∀ v, Fintype.card (X v) ≤ d)
      {Q : CommutingFilters X S} (_ : Q.IsBounded q₀)
      {P : Interaction X T} (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      {Ω : EuclideanSpace ℂ (Config X)} (_ : Ω ≠ 0)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {g : ℝ} (_ : 0 < g) {J : ℕ}
      {b : Fin N → Fin K} {M : Fin K → ℕ} {s χ : ℕ} {col : Fin K → ℕ}
      (_ : IsSchedule Q P Ω G κ g J b M s χ col) (_ : 1 ≤ s) (_ : ∀ k, M k ≤ c * (s + 1) ^ D)
      {Λ : ℝ} (_ : 1 ≤ Λ) (_ : (s : ℝ) + 1 ≤ C₁ * Λ) {B : ℝ} (_ : ((∑ k, M k : ℕ) : ℝ) ≤ B),
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (own : A → Fin K) (t l : ℕ)
        (U : Fin K → Matrix (Config (WithQubits X A)) (Config (WithQubits X A)) ℂ),
        (Fintype.card A : ℝ) ≤ C * m.qubits Λ B K ∧
        (t : ℝ) ≤ C * (χ * (J * (Λ * m.testFactor Λ))) ∧ (l : ℝ) ≤ C * (J * (Λ * B)) ∧
        IsUnitaryCircuitWithin (Geometry.sitesAndPairs (V ⊕ A) 1 1) Finset.univ t l
          (stepProduct U K) ∧
        ∀ k, U k ∈ unitaryGroup _ ℂ ∧ U k ∈ supportedOperators (WithQubits X A)
          ((nearRegion G S T (blockSupport S b k) (sweepRadius κ s)).disjSum
            (Finset.univ.filter fun a ↦ own a = k)) ∧
          ∃ μ : ℂ, ‖μ‖ = 1 ∧
            ‖toEuclideanCLM (𝕜 := ℂ) (U k) (addZeros X _ (stateAt Q Ω (blockStage b k))) -
              μ • addZeros X _ (stateAt Q Ω (blockStage b (k + 1)))‖ ≤
                J * (16 * sweepFactor m q₀ g κ ^ s) := by
  obtain ⟨C₂, hC₂, hdep⟩ := exists_reflectionDepth_le m d κ D c
  have hlC := Real.log_nonneg hC₁
  set lc := letterCost d κ
  refine ⟨4 * C₁ + C₂ * (2 * C₁ * (1 + Real.log C₁)) + 60 * lc * C₁, by positivity, ?_⟩
  intro V E _ _ _ X _ _ N K S T G hG hX Q hQ P hP hP1 Ω hΩ hker g hg J b M s χ col hsch hs hM Λ hΛ
    hsΛ B hB
  obtain ⟨L, hL, hdep⟩ := hdep s
  let A := Σ k : Fin K, Fin (2 * registerSize m s (M k))
  have hW : ∀ k : Fin K, (Finset.univ.filter fun a : A ↦ a.1 = k).card =
      2 * registerSize m s (M k) := fun k ↦ by
    have e : (Finset.univ.filter fun a : A ↦ a.1 = k) =
        Finset.univ.map (Function.Embedding.sigmaMk k) := by
      ext ⟨j, a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro rfl; exact ⟨a, rfl⟩
      · rintro ⟨a', h⟩; exact (congrArg Sigma.fst h).symm
    rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hstage := fun k : Fin K ↦ exists_switch_circuit (A := A)
    (W := Finset.univ.filter fun a : A ↦ a.1 = k) hQ hq m hG hd hX hP hP1 hΩ hker hg
    (hsch.switch k) hs (hsch.one_le k) (hL _ (hM k)) (hsch.card_nearTerms k) (hW k).ge
  choose U hU μ hμ hUx using hstage
  have hcirc := isUnitaryCircuitWithin_stepProduct (Y := WithQubits X A) U _ _ col hU
    hsch.monotone hsch.lt fun k l hkl h ↦ by
      refine Finset.disjoint_left.mpr fun s h3 h4 ↦ ?_
      rcases s with v | a
      · exact Finset.disjoint_left.mp (hsch.disjoint k l hkl h) (Finset.inl_mem_disjSum.mp h3)
          (Finset.inl_mem_disjSum.mp h4)
      · exact hkl ((Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp h3)).2.symm.trans
          (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp h4)).2)
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans hB
  have hKB : (K : ℝ) ≤ B := by
    refine le_trans ?_ hB
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) ↦ hsch.one_le k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hC₂0 : 0 ≤ C₂ * (2 * C₁ * (1 + Real.log C₁)) := by positivity
  have hlc : (0 : ℝ) ≤ 60 * lc * C₁ := by positivity
  refine ⟨A, inferInstance, inferInstance, Sigma.fst, _, _, U, ?_, ?_, ?_, hcirc, fun k ↦
    ⟨(hU k).mem_unitaryGroup, (hU k).mem_supportedOperators, μ k, hμ k, hUx k⟩⟩
  · have hq0 : 0 ≤ m.qubits Λ B K := by
      cases m
      · exact mul_nonneg (by linarith) hB0
      · exact add_nonneg hB0 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 4 * C₁ ≤ _ by linarith) hq0)
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    cases m
    · have e : ∑ k, 2 * registerSize .direct s (M k) = 2 * (s * ∑ k, M k + K) := by
        simp only [registerSize, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [e]
      change _ ≤ 4 * C₁ * (Λ * B)
      push_cast at hB ⊢
      calc 2 * (s * (∑ k, (M k : ℝ)) + K) ≤ 2 * (s * B + B) := by gcongr
        _ = 2 * ((s + 1) * B) := by ring
        _ ≤ 2 * ((C₁ * Λ) * B) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hC₁)
            (zero_le_one.trans hΛ)) hB0]
    · have e : ∑ k, 2 * registerSize .walk s (M k) = 2 * (∑ k, M k + K * s) := by
        simp only [registerSize, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [e]
      change _ ≤ 4 * C₁ * (B + Λ * K)
      push_cast at hB ⊢
      have h1 : (K : ℝ) * s ≤ K * (C₁ * Λ) := by gcongr; linarith
      have h2 : B ≤ C₁ * B := le_mul_of_one_le_left hB0 hC₁
      have h3 : 0 ≤ C₁ * B := by positivity
      have h4 : (0 : ℝ) ≤ K * (C₁ * Λ) := by positivity
      linarith
  · have ht : m.testFactor (s + 1) ≤ (1 + Real.log C₁) * m.testFactor Λ :=
      m.testFactor_le hΛ (by linarith) hC₁ hsΛ
    have ht0 : 0 ≤ m.testFactor Λ := zero_le_one.trans (m.one_le_testFactor hΛ)
    have ht1 : 0 ≤ m.testFactor (s + 1) :=
      zero_le_one.trans (m.one_le_testFactor (by linarith))
    push_cast
    calc (χ : ℝ) * (J * (2 * reflectionDepth m d κ s L))
        ≤ χ * (J * (2 * (C₂ * ((C₁ * Λ) * ((1 + Real.log C₁) * m.testFactor Λ))))) := by
          gcongr
          exact hdep.trans (by gcongr)
      _ = C₂ * (2 * C₁ * (1 + Real.log C₁)) * (χ * (J * (Λ * m.testFactor Λ))) := by ring
      _ ≤ _ := by gcongr; linarith
  · have e : ∑ k, J * (2 * reflectionGates d κ s (M k)) = J * (60 * lc * (s * ∑ k, M k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [reflectionGates]; ring
    rw [e]
    push_cast at hB ⊢
    calc (J : ℝ) * (60 * lc * (s * ∑ k, (M k : ℝ))) ≤ J * (60 * lc * ((C₁ * Λ) * B)) := by
          gcongr; linarith
      _ = 60 * lc * C₁ * (J * (Λ * B)) := by ring
      _ ≤ _ := by gcongr; linarith

/-- **The composed circuit.** If `16 K J θ^s ≤ ε`, the circuits of a schedule prepare the filtered
state from `Ω` within the error `ε`. -/
theorem exists_preparation_of_schedule (m : ReflectionMethod) {q₀ : ℝ} (hq : q₀ ≤ 1) (κ D c : ℕ)
    {d : ℕ} (hd : 1 ≤ d) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N K : ℕ} {S : Fin N → Finset V} {T : E → Finset V} {G : SimpleGraph V}
      (_ : BoundedGeometry G S T κ) (_ : ∀ v, Fintype.card (X v) ≤ d)
      {Q : CommutingFilters X S} (_ : Q.IsBounded q₀)
      {P : Interaction X T} (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      {Ω : EuclideanSpace ℂ (Config X)} (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {g : ℝ} (_ : 0 < g) {J : ℕ}
      {b : Fin N → Fin K} {M : Fin K → ℕ} {s χ : ℕ} {col : Fin K → ℕ}
      (_ : IsSchedule Q P Ω G κ g J b M s χ col) (_ : 1 ≤ s) (_ : ∀ k, M k ≤ c * (s + 1) ^ D)
      {Λ : ℝ} (_ : 1 ≤ Λ) (_ : (s : ℝ) + 1 ≤ C₁ * Λ) {B : ℝ} (_ : ((∑ k, M k : ℕ) : ℝ) ≤ B)
      {ε : ℝ} (_ : K * (J * (16 * sweepFactor m q₀ g κ ^ s)) ≤ ε),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (C * m.qubits Λ B K)
        (C * (χ * (J * (Λ * m.testFactor Λ)))) (C * (J * (Λ * B))) := by
  obtain ⟨C, hC, h⟩ := exists_circuit_of_schedule m hq κ D c hd hC₁
  refine ⟨C, hC, ?_⟩
  intro V E _ _ _ X _ _ N K S T G hG hX Q hQ P hP hP1 Ω hΩ hker g hg J b M s χ col hsch hs hM Λ hΛ
    hsΛ B hB ε hε
  have hΩ0 : Ω ≠ 0 := by rintro rfl; simp at hΩ
  obtain ⟨A, _, _, own, t, l, U, h1, h2, h3, hcirc, hU⟩ :=
    h hG hX hQ hP hP1 hΩ0 hker hg hsch hs hM hΛ hsΛ hB
  choose hU1 _ μ hμ hUx using hU
  let ψ : ℕ → EuclideanSpace ℂ (Config X) := fun k ↦ stateAt Q Ω (blockStage b k)
  let ν : ℕ → ℂ := fun k ↦ ∏ i ∈ Finset.range k, if h : i < K then μ ⟨i, h⟩ else 1
  have hν : ∀ k, ‖ν k‖ = 1 := fun k ↦ by
    rw [norm_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    split_ifs
    · exact hμ _
    · exact norm_one
  have herr := norm_stepProduct_sub_le U hU1 (fun k ↦ ν k • addZeros X A (ψ k))
    (η := J * (16 * sweepFactor m q₀ g κ ^ s)) (fun n ↦ by
      have e : ν (n + 1) = ν n * μ n := by
        simp only [ν, Finset.prod_range_succ, n.isLt, dite_true, Fin.eta]
      rw [e, map_smul, mul_smul, ← smul_sub, norm_smul, hν, one_mul]
      exact hUx n) K le_rfl
  have hψ0 : ψ 0 = Ω := stateAt_blockStage_zero Q b hΩ
  have hψK : ψ K = Q.filteredState Ω := stateAt_blockStage_self Q b Ω
  have hν0 : ν 0 = 1 := by simp [ν]
  rw [hν0, one_smul, hψ0, hψK] at herr
  refine ⟨A, inferInstance, inferInstance, t, l, stepProduct U K, h1, h2, h3, hcirc, (ν K).arg, ?_⟩
  have h4 : Complex.exp ((ν K).arg * Complex.I) = ν K := by
    have := Complex.norm_mul_exp_arg_mul_I (ν K)
    rwa [hν, Complex.ofReal_one, one_mul] at this
  rw [h4]
  exact herr.trans hε

end

end TNLean.PEPS.CommutingFilters
