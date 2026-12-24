/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitCost
public import TNLean.PEPS.ParentHamiltonian.Filtered.ReflectionStep

/-!
# Preparation of filtered states with explicit exponents

Ge, Molnár and Cirac, arXiv:1508.00570v2, Eqs. (1) and (2), prepare a filtered state with `N`
filters on a `D`-dimensional lattice with a gap `δ` by a circuit of `O(N polylog(N/ε))` gates and
depth `O(polylog(N/ε))`, for a fixed gap. With phase reflections in place of the adiabatic evolution
the exponents are explicit, also in the gap. Let `Λ = (1 + log(N/ε)) / δ`. Then

* the number of two-site gates is `O(N Λ^{D+1})`;
* the depth is `O(Λ^{D+1})` if all sets of filters have the gap `δ`, and `O(N Λ)` if only the
  prefixes of one order of the filters have it.

The constants depend on the lower bound of the filters, the geometry and the local dimension. These
statements strengthen those of the source and are not stated there.

## Main results

* `CommutingFilters.exists_reflection_preparation_gateCount`
* `CommutingFilters.exists_reflection_preparation_depth`
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.CommutingFilters

/-! ### The parameters as functions of the number of sweeps -/

/-- The radius of the light cone of `s` sweeps. -/
def sweepRadius (κ s : ℕ) : ℕ := 1 + 2 * κ * (s * (κ * κ + 1))

/-- A bound of the number of projections in the light cone, over all sweeps. -/
def sweepLetters (κ D s : ℕ) : ℕ := s * (κ * (κ * (sweepRadius κ s + 1) ^ D * κ))

/-- A bound of the logarithm of the number of projections. -/
def sweepLevel (κ D s : ℕ) : ℕ :=
  (κ * κ * κ + 1) + (2 + 2 * κ * (κ * κ + 1)) * D + s * (D + 1)

/-- The depth for one filter. -/
def sweepDepth (J d κ D s : ℕ) : ℕ :=
  J * (2 * ((2 * (s * (κ * κ + 1)) + 2 * sweepLevel κ D s + 1) * letterCost d κ))

/-- The number of gates for one filter. -/
def sweepGates (J d κ D s : ℕ) : ℕ :=
  J * (2 * (5 * (sweepLetters κ D s + 1) * letterCost d κ))

theorem sweepLetters_succ_le (κ D s : ℕ) : sweepLetters κ D s + 1 ≤
    ((κ * κ * κ + 1) * (2 + 2 * κ * (κ * κ + 1)) ^ D) * (s + 1) ^ (D + 1) := by
  have h1 : sweepRadius κ s + 1 ≤ (2 + 2 * κ * (κ * κ + 1)) * (s + 1) := by
    rw [sweepRadius]; nlinarith [Nat.zero_le (κ * (κ * κ + 1))]
  have h2 : 1 ≤ ((2 + 2 * κ * (κ * κ + 1)) * (s + 1)) ^ D :=
    Nat.one_le_pow _ _ (by positivity)
  calc sweepLetters κ D s + 1
      ≤ s * (κ * (κ * ((2 + 2 * κ * (κ * κ + 1)) * (s + 1)) ^ D * κ)) + 1 := by
        rw [sweepLetters]; gcongr
    _ = s * (κ * κ * κ) * ((2 + 2 * κ * (κ * κ + 1)) * (s + 1)) ^ D + 1 := by ring
    _ ≤ (s + 1) * (κ * κ * κ + 1) * ((2 + 2 * κ * (κ * κ + 1)) * (s + 1)) ^ D := by
        set Y := ((2 + 2 * κ * (κ * κ + 1)) * (s + 1)) ^ D
        have e : (s + 1) * (κ * κ * κ + 1) * Y =
          s * (κ * κ * κ) * Y + (s + κ * κ * κ) * Y + Y := by ring
        rw [e]; omega
    _ = _ := by rw [mul_pow, pow_succ]; ring

theorem sweepLetters_succ_le_two_pow (κ D s : ℕ) :
    sweepLetters κ D s + 1 ≤ 2 ^ sweepLevel κ D s := by
  refine (sweepLetters_succ_le κ D s).trans ?_
  have h : ∀ n : ℕ, n ≤ 2 ^ n := fun n ↦ Nat.lt_two_pow_self.le
  have e : 2 ^ sweepLevel κ D s = (2 ^ (κ * κ * κ + 1) * (2 ^ (2 + 2 * κ * (κ * κ + 1))) ^ D) *
      (2 ^ s) ^ (D + 1) := by
    rw [sweepLevel, pow_add 2 (_ + _), pow_add 2 (κ * κ * κ + 1), pow_mul, pow_mul]
  rw [e]
  gcongr
  · exact h _
  · exact h _
  · exact Nat.lt_two_pow_self

theorem filteredState_prefixStage_zero {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {N : ℕ} {S : Fin N → Finset V}
    (Q : CommutingFilters X S) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) :
    (Q.interpolate (prefixStage N 0)).filteredState Ω = Ω := by
  have h1 : Q.interpolate (prefixStage N 0) = Q.interpolate fun _ ↦ 0 := by
    congr 1
  have h2 : (Q.interpolate fun _ ↦ 0).product Finset.univ = 1 :=
    (Finset.noncommProd_congr rfl (fun i _ ↦ Q.interpolateTerm_zero i) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ rfl).trans (one_pow _))
  simp only [h1, filteredState, h2, map_one, one_apply_eq_self, hΩ]
  simp

theorem filteredState_prefixStage_self {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {N : ℕ} {S : Fin N → Finset V}
    (Q : CommutingFilters X S) (Ω : EuclideanSpace ℂ (Config X)) :
    (Q.interpolate (prefixStage N N)).filteredState Ω = Q.filteredState Ω := by
  have h1 : Q.interpolate (prefixStage N N) = Q := by
    rw [prefixStage_self]; exact ext_term fun i ↦ Q.interpolateTerm_one i
  rw [h1]

/-- The circuit for the filter `n` with `s` sweeps for each reflection, with its depth and number of
gates as functions of `s` on a lattice of dimension `D`. -/
theorem exists_stage_sweeps {q₀ δ : ℝ} (hq : q₀ ≤ 1) (hδ : 0 ≤ δ) {κ D d : ℕ} (hd : 1 ≤ d)
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
    {G : SimpleGraph V} (hG : BoundedGeometry G S T κ) (hG' : PolynomialGeometry G S κ D)
    (hX : ∀ v, Fintype.card (X v) ≤ d) {Q : CommutingFilters X S} (hQ : Q.IsBounded q₀)
    {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef) (hP1 : ∀ e, ‖P.term e‖ ≤ 1)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {J : ℕ} (hJ : 3 / q₀ ≤ J) (s : ℕ)
    (n : Fin N) (hgap : IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ) :
    ∃ U, IsUnitaryCircuitWithin
        (X := WithQubits X (Fin N × (Fin (sweepLetters κ D s + 1) ⊕ Fin (sweepLetters κ D s))))
        (Geometry.sitesAndPairs _ 1 1)
        ((stageRegion G S T n (sweepRadius κ s)).disjSum ({n} ×ˢ Finset.univ))
        (sweepDepth J d κ D s) (sweepGates J d κ D s) U ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧
        ‖toEuclideanCLM (𝕜 := ℂ) U
          (addZeros X _ ((Q.interpolate (prefixStage N n)).filteredState Ω)) -
          μ • addZeros X _ ((Q.interpolate (prefixStage N (n + 1))).filteredState Ω)‖ ≤
            J * (8 * sweepFactor q₀ δ κ ^ s) := by
  have hρ : (1 : ℝ) + 2 * κ * (s * (κ * κ + 1) : ℕ) = (sweepRadius κ s : ℕ) := by
    rw [sweepRadius]; push_cast; ring
  have h := exists_stage_reflection_circuit hQ hq hG hd hX hP hP1 hΩ hker hδ n
    hgap hJ s (M := sweepLetters κ D s) (sweepLetters_succ_le_two_pow κ D s) (by
      refine le_trans (Nat.mul_le_mul_left s ?_) (Nat.le_succ _)
      rw [hρ]
      exact card_localTerms_le hG hG' n le_rfl)
  rwa [hρ] at h

/-- **The composed circuit.** Let `s` sweeps be used for each reflection, with `N J · 8 θ^s ≤ ε`,
where `J ≥ 3/q₀` and `θ` is the contraction factor of a sweep. The `N` filters are ordered by a
colouring with `χ` colours such that equal colours have disjoint light cones. Then the filtered
state is prepared from `Ω` within the error `ε`. -/
theorem isPreparedWithin_of_sweeps {q₀ δ : ℝ} (hq : q₀ ≤ 1) (hδ : 0 ≤ δ) {κ D d : ℕ} (hd : 1 ≤ d)
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
    {G : SimpleGraph V} (hG : BoundedGeometry G S T κ) (hG' : PolynomialGeometry G S κ D)
    (hX : ∀ v, Fintype.card (X v) ≤ d) {Q : CommutingFilters X S} (hQ : Q.IsBounded q₀)
    {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef) (hP1 : ∀ e, ‖P.term e‖ ≤ 1)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
    (hgap : ∀ n < N, IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
    {J : ℕ} (hJ : 3 / q₀ ≤ J) {s : ℕ} {ε : ℝ}
    (hε : N * (J * (8 * sweepFactor q₀ δ κ ^ s)) ≤ ε) {χ : ℕ} {col : Fin N → ℕ}
    (hcol : Monotone col) (hcolχ : ∀ n, col n < χ)
    (hdisj : ∀ m n, m ≠ n → col m = col n →
      Disjoint (stageRegion G S T m (sweepRadius κ s)) (stageRegion G S T n (sweepRadius κ s))) :
    IsPreparedWithin Ω (Q.filteredState Ω) ε (N * (2 * sweepLetters κ D s + 1 : ℕ))
      (χ * sweepDepth J d κ D s : ℕ) (N * sweepGates J d κ D s : ℕ) := by
  have hΩ0 : Ω ≠ 0 := by rintro rfl; simp at hΩ
  set M := sweepLetters κ D s
  have hstage := fun n : Fin N ↦ exists_stage_sweeps hq hδ hd hG hG' hX hQ hP hP1 hΩ0 hker hJ s n
    (hgap n n.isLt)
  choose U hU μ hμ hUx using hstage
  let A := Fin N × (Fin (M + 1) ⊕ Fin M)
  let ψ : ℕ → EuclideanSpace ℂ (Config X) := fun k ↦
    (Q.interpolate (prefixStage N k)).filteredState Ω
  let ν : ℕ → ℂ := fun k ↦ ∏ i ∈ Finset.range k, if h : i < N then μ ⟨i, h⟩ else 1
  have hν : ∀ k, ‖ν k‖ = 1 := fun k ↦ by
    rw [norm_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    split_ifs
    · exact hμ _
    · exact norm_one
  have hcirc := isUnitaryCircuitWithin_stepProduct (Y := WithQubits X A) U
    (fun n ↦ (stageRegion G S T n (sweepRadius κ s)).disjSum ({n} ×ˢ Finset.univ)) col hU hcol hcolχ
    fun m n hmn h ↦ by
      refine Finset.disjoint_left.mpr fun s h3 h4 ↦ ?_
      rcases s with v | a
      · exact Finset.disjoint_left.mp (hdisj m n hmn h) (Finset.inl_mem_disjSum.mp h3)
          (Finset.inl_mem_disjSum.mp h4)
      · have h5 := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp h3)
        have h6 := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp h4)
        exact hmn ((Finset.mem_singleton.mp h5.1).symm.trans (Finset.mem_singleton.mp h6.1))
  have herr := norm_stepProduct_sub_le U (fun n ↦ (hU n).mem_unitaryGroup)
    (fun k ↦ ν k • addZeros X A (ψ k)) (η := J * (8 * sweepFactor q₀ δ κ ^ s)) (fun n ↦ by
      have e : ν (n + 1) = ν n * μ n := by
        simp only [ν, Finset.prod_range_succ, n.isLt, dite_true, Fin.eta]
      rw [e, map_smul, mul_smul, ← smul_sub, norm_smul, hν, one_mul]
      exact hUx n) N le_rfl
  have hψ0 : ψ 0 = Ω := Q.filteredState_prefixStage_zero hΩ
  have hψN : ψ N = Q.filteredState Ω := Q.filteredState_prefixStage_self Ω
  have hν0 : ν 0 = 1 := by simp [ν]
  rw [hν0, one_smul, hψ0, hψN] at herr
  refine ⟨A, inferInstance, inferInstance, χ * sweepDepth J d κ D s, N * sweepGates J d κ D s,
    stepProduct U N, ?_, le_rfl, le_rfl, hcirc, (ν N).arg, ?_⟩
  · simp only [A, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact le_of_eq (by push_cast; ring)
  · have h1 : Complex.exp ((ν N).arg * Complex.I) = ν N := by
      have := Complex.norm_mul_exp_arg_mul_I (ν N)
      rwa [hν, Complex.ofReal_one, one_mul] at this
    rw [h1]
    exact herr.trans hε

/-- One sweep contracts by a factor `e^{-c δ}`. -/
theorem exists_sweepFactor_le {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (κ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      sweepFactor q₀ δ κ ≤ Real.exp (-(c * δ)) := by
  set τ := (q₀⁻¹ ^ κ) ^ 2
  have hτ : 1 ≤ τ := one_le_pow₀ (one_le_pow₀ ((one_le_inv₀ hq0).mpr hq))
  set B := ((κ * κ : ℕ) : ℝ) + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (Nat.cast_nonneg _)
  set c := q₀ ^ 2 / τ / B ^ 2
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 :=
    div_le_one_of_le₀ ((div_le_one_of_le₀ ((pow_le_one₀ hq0.le hq).trans hτ) (by positivity)).trans
      (one_le_pow₀ hB)) (by positivity)
  refine ⟨c / 4, by positivity, by linarith, fun {δ} hδ hδ1 ↦ ?_⟩
  set x := c * δ with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := (mul_le_of_le_one_left hδ.le hc1).trans hδ1
  have hfac : sweepFactor q₀ δ κ = (√(1 + x))⁻¹ := by
    rw [sweepFactor]; congr 3; simp only [hx, c, B, τ]; ring
  have e : c / 4 * δ = x / 4 := by rw [hx]; ring
  rw [hfac, e, Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) (Real.le_sqrt_of_sq_le ?_)
  rw [← Real.exp_natCast_mul, ← Real.le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [h1, le_div_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- The number of sweeps for the error `ε` is proportional to `(1 + log(N/ε)) / δ`. -/
theorem exists_sweeps {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (κ : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {N : ℕ}, 1 ≤ N → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ s : ℕ, N * (J * (8 * sweepFactor q₀ δ κ ^ s)) ≤ ε ∧
        (s + 1 : ℝ) ≤ C * ((1 + Real.log (N / ε)) / δ) := by
  obtain ⟨c, hc, hc1, hθc⟩ := exists_sweepFactor_le hq0 hq κ
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hlJ : 0 ≤ Real.log (8 * J) := Real.log_nonneg (by linarith)
  refine ⟨1 / c * (Real.log (8 * J) + 1) + 2, by
    have : 0 ≤ 1 / c * (Real.log (8 * J) + 1) := by positivity
    linarith, ?_⟩
  intro δ hδ hδ1 N hN ε hε hε1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log (N / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hN'))
  set x := c * δ with hx
  have hx0 : 0 < x := by positivity
  have hθ : sweepFactor q₀ δ κ ≤ Real.exp (-x) := hθc hδ hδ1
  set y := 1 / x * (Real.log (8 * J) + Real.log (N / ε)) with hy
  have hy0 : 0 ≤ y := by positivity
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · have h1 : sweepFactor q₀ δ κ ^ ⌈y⌉₊ ≤
        Real.exp (-(Real.log (8 * J) + Real.log (N / ε))) := by
      refine (pow_le_pow_left₀ (sweepFactor_nonneg _ _ _) hθ _).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil y) (hx0.le)
      have h3 : y * x = Real.log (8 * J) + Real.log (N / ε) := by rw [hy]; field_simp
      linarith
    calc (N : ℝ) * (J * (8 * sweepFactor q₀ δ κ ^ ⌈y⌉₊))
        ≤ N * (J * (8 * Real.exp (-(Real.log (8 * J) + Real.log (N / ε))))) := by gcongr
      _ = ε := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
          Real.exp_log (by positivity)]
        field_simp
  · have h1 := (Nat.ceil_lt_add_one hy0).le
    have h2 : 1 ≤ (1 + Real.log (N / ε)) / δ := (one_le_div hδ).mpr (by linarith)
    have h3 : y ≤ 1 / c * (Real.log (8 * J) + 1) * ((1 + Real.log (N / ε)) / δ) := by
      have e : 1 / c * (Real.log (8 * J) + 1) * ((1 + Real.log (N / ε)) / δ) =
          1 / x * ((Real.log (8 * J) + 1) * (1 + Real.log (N / ε))) := by rw [hx]; field_simp
      rw [e, hy]
      gcongr
      nlinarith [mul_nonneg hlJ hl]
    rw [add_mul]
    linarith

/-- The bounds of the parameters by powers of the number of sweeps. -/
theorem exists_sweepCost (J d κ D : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ s : ℕ,
    2 * sweepLetters κ D s + 1 ≤ C * (s + 1) ^ (D + 1) ∧
    sweepGates J d κ D s ≤ C * (s + 1) ^ (D + 1) ∧ sweepDepth J d κ D s ≤ C * (s + 1) ∧
    κ * (κ * (2 * (sweepRadius κ s + κ) + 1) ^ D * κ) + 1 ≤ C * (s + 1) ^ D := by
  set K := letterCost d κ
  set a := (κ * κ * κ + 1) * (2 + 2 * κ * (κ * κ + 1)) ^ D
  set b := (κ * κ * κ + 1) + (2 + 2 * κ * (κ * κ + 1)) * D
  set e := 2 * (1 + 2 * κ * (κ * κ + 1) + κ) + 1
  have hl := sweepLetters_succ_le κ D
  refine ⟨2 * a + J * (2 * (5 * a * K)) +
    J * (2 * ((2 * (κ * κ + 1) + 2 * (b + (D + 1)) + 1) * K)) + (κ * κ * κ + 1) * e ^ D + 1,
    by omega, fun s ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · calc 2 * sweepLetters κ D s + 1 ≤ 2 * (sweepLetters κ D s + 1) := by omega
      _ ≤ 2 * (a * (s + 1) ^ (D + 1)) := Nat.mul_le_mul_left 2 (hl s)
      _ = 2 * a * (s + 1) ^ (D + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · calc sweepGates J d κ D s ≤ J * (2 * (5 * (a * (s + 1) ^ (D + 1)) * K)) := by
          rw [sweepGates]; gcongr; exact hl s
      _ = J * (2 * (5 * a * K)) * (s + 1) ^ (D + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · calc sweepDepth J d κ D s
        ≤ J * (2 * (((2 * (κ * κ + 1) + 2 * (b + (D + 1)) + 1) * (s + 1)) * K)) := by
          rw [sweepDepth]
          gcongr
          have h1 : sweepLevel κ D s = b + s * (D + 1) := rfl
          rw [h1]
          nlinarith [Nat.zero_le (b * s), Nat.zero_le (κ * κ)]
      _ = J * (2 * ((2 * (κ * κ + 1) + 2 * (b + (D + 1)) + 1) * K)) * (s + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have h1 : 2 * (sweepRadius κ s + κ) + 1 ≤ e * (s + 1) := by
      have : e * (s + 1) = 2 * (sweepRadius κ s + κ) + 1 +
          (2 * (1 + κ) * s + s + 4 * κ * (κ * κ + 1)) := by
        simp only [e, sweepRadius]; ring
      omega
    have h2 : 1 ≤ (e * (s + 1)) ^ D := Nat.one_le_pow _ _ (by positivity)
    calc κ * (κ * (2 * (sweepRadius κ s + κ) + 1) ^ D * κ) + 1
        ≤ κ * (κ * (e * (s + 1)) ^ D * κ) + (e * (s + 1)) ^ D := by gcongr
      _ = (κ * κ * κ + 1) * e ^ D * (s + 1) ^ D := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- **Gate count with an explicit exponent.** Let the parent Hamiltonians of the first `n` filters
have the gap `δ ≤ 1` for all `n < N`. The filtered state is prepared from `Ω` within the error `ε`
by `O(N Λ^{D+1})` two-site gates in depth `O(N Λ)`, where `Λ = (1 + log(N/ε)) / δ`. The constant `C`
depends only on the lower bound `q₀` of the filters, the geometry `κ`, `D` and the bound `d` of the
local dimensions. This strengthens Eq. (1) of arXiv:1508.00570v2, where the exponent of the
logarithm and the dependence on the gap are not specified. -/
theorem exists_reflection_preparation_gateCount {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ n < N, IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (C * N * ((1 + Real.log (N / ε)) / δ) ^ (D + 1))
        (C * N * ((1 + Real.log (N / ε)) / δ))
        (C * N * ((1 + Real.log (N / ε)) / δ) ^ (D + 1)) := by
  set J := ⌈3 / q₀⌉₊
  have hJ1 : 1 ≤ J := Nat.one_le_ceil_iff.mpr (by positivity)
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps hq0 hq κ hJ1
  obtain ⟨C₂, hC₂, hc⟩ := exists_sweepCost J d κ D
  have hC₂' : (1 : ℝ) ≤ C₂ := by exact_mod_cast hC₂
  refine ⟨C₂ * C₁ ^ (D + 1), by positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG hG' hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap ε hε hε1
  obtain ⟨s, hsε, hsΛ⟩ := hs hδ hδ1 hN hε hε1
  obtain ⟨h1, h2, h3, -⟩ := hc s
  set Λ := (1 + Real.log (N / ε)) / δ
  have h := isPreparedWithin_of_sweeps hq hδ.le hd hG hG' hX hQ hP hP1 hΩ hker hgap
    (Nat.le_ceil (3 / q₀)) hsε (col := fun n ↦ (n : ℕ)) (fun _ _ h ↦ h) (fun n ↦ n.isLt)
    fun m n hmn h ↦ absurd (Fin.ext h) hmn
  have hpow : ((s : ℝ) + 1) ^ (D + 1) ≤ C₁ ^ (D + 1) * Λ ^ (D + 1) := by
    rw [← mul_pow]; gcongr
  have key : ∀ {a : ℕ}, a ≤ C₂ * (s + 1) ^ (D + 1) →
      (N : ℝ) * a ≤ C₂ * C₁ ^ (D + 1) * N * Λ ^ (D + 1) := fun {a} ha ↦ by
    have ha' : (a : ℝ) ≤ C₂ * ((s : ℝ) + 1) ^ (D + 1) := by exact_mod_cast ha
    calc (N : ℝ) * a ≤ N * (C₂ * (C₁ ^ (D + 1) * Λ ^ (D + 1))) := by
          gcongr; exact ha'.trans (by gcongr)
      _ = _ := by ring
  refine h.mono (key h1) ?_ (by push_cast; exact key h2)
  have h3' : (sweepDepth J d κ D s : ℝ) ≤ C₂ * ((s : ℝ) + 1) := by exact_mod_cast h3
  have hC : C₁ ≤ C₁ ^ (D + 1) := le_self_pow₀ hC₁ (Nat.succ_ne_zero _)
  have hΛ : 0 ≤ Λ := by
    have : 0 < (s : ℝ) + 1 := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  push_cast
  calc (N : ℝ) * sweepDepth J d κ D s ≤ N * (C₂ * (C₁ * Λ)) := by
        gcongr; exact h3'.trans (by gcongr)
    _ ≤ N * (C₂ * (C₁ ^ (D + 1) * Λ)) := by gcongr
    _ = _ := by ring

/-- **Gate count and depth with explicit exponents.** Let the parent Hamiltonian of every set of
filters have the gap `δ ≤ 1`. The filtered state is prepared from `Ω` within the error `ε` in depth
`O(Λ^{D+1})` with `O(N Λ^{D+1})` two-site gates, where `Λ = (1 + log(N/ε)) / δ`. The constant `C`
depends only on the lower bound `q₀` of the filters, the geometry `κ`, `D` and the bound `d` of the
local dimensions. This strengthens Eqs. (1) and (2) of arXiv:1508.00570v2, where the exponents and
the dependence on the gap are not specified. -/
theorem exists_reflection_preparation_depth {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (C * N * ((1 + Real.log (N / ε)) / δ) ^ (D + 1))
        (C * ((1 + Real.log (N / ε)) / δ) ^ (D + 1))
        (C * N * ((1 + Real.log (N / ε)) / δ) ^ (D + 1)) := by
  set J := ⌈3 / q₀⌉₊
  have hJ1 : 1 ≤ J := Nat.one_le_ceil_iff.mpr (by positivity)
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps hq0 hq κ hJ1
  obtain ⟨C₂, hC₂, hc⟩ := exists_sweepCost J d κ D
  have hC₂' : (1 : ℝ) ≤ C₂ := by exact_mod_cast hC₂
  refine ⟨C₂ * C₂ * C₁ ^ (D + 1), by positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG hG' hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap ε hε hε1
  obtain ⟨s, hsε, hsΛ⟩ := hs hδ hδ1 hN hε hε1
  obtain ⟨h1, h2, h3, h4⟩ := hc s
  set Λ := (1 + Real.log (N / ε)) / δ
  set c := κ * (κ * (2 * (sweepRadius κ s + κ) + 1) ^ D * κ) + 1
  obtain ⟨col⟩ := conflictGraph_colorable (ρ := (sweepRadius κ s : ℕ)) hG hG' le_rfl
  let col' : Fin N → Fin c := col
  let σ := Tuple.sort col'
  have h := isPreparedWithin_of_sweeps (Q := Q.reindex σ) hq hδ.le hd hG.reindex hG'.reindex hX
    ⟨hQ.pos, fun i ↦ hQ.le_one (σ i), fun i ↦ hQ.ge (σ i)⟩ hP hP1 hΩ hker
    (fun n _ ↦ isGapped_reindex hgap n) (Nat.le_ceil (3 / q₀)) hsε (χ := c)
    (col := fun n ↦ col' (σ n)) (fun _ _ hmn ↦ Tuple.monotone_sort col' hmn)
    (fun n ↦ (col' (σ n)).isLt) (fun m n hmn hcol ↦ by
      rw [stageRegion_reindex, stageRegion_reindex]
      by_contra hd
      exact col.valid (v := σ m) (w := σ n) ⟨σ.injective.ne hmn, hd⟩ (Fin.ext hcol))
  rw [filteredState_reindex] at h
  have hpow : ((s : ℝ) + 1) ^ (D + 1) ≤ C₁ ^ (D + 1) * Λ ^ (D + 1) := by
    rw [← mul_pow]; gcongr
  have key : ∀ {a : ℕ}, a ≤ C₂ * (s + 1) ^ (D + 1) →
      (N : ℝ) * a ≤ C₂ * C₂ * C₁ ^ (D + 1) * N * Λ ^ (D + 1) := fun {a} ha ↦ by
    have ha' : (a : ℝ) ≤ C₂ * ((s : ℝ) + 1) ^ (D + 1) := by exact_mod_cast ha
    calc (N : ℝ) * a ≤ N * ((C₂ * C₂) * (C₁ ^ (D + 1) * Λ ^ (D + 1))) := by
          gcongr
          exact ha'.trans (mul_le_mul (le_mul_of_one_le_left (by positivity) hC₂') hpow
            (by positivity) (by positivity))
      _ = _ := by ring
  refine h.mono (key h1) ?_ (by push_cast; exact key h2)
  have h5 : ((c * sweepDepth J d κ D s : ℕ) : ℝ) ≤ (C₂ * ((s : ℝ) + 1) ^ D) * (C₂ * (s + 1)) := by
    exact_mod_cast Nat.mul_le_mul h4 h3
  calc _ ≤ _ := h5
    _ = C₂ * C₂ * ((s : ℝ) + 1) ^ (D + 1) := by ring
    _ ≤ C₂ * C₂ * (C₁ ^ (D + 1) * Λ ^ (D + 1)) := by gcongr
    _ = _ := by ring

end TNLean.PEPS.CommutingFilters
