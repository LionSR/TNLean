/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.LocalDependence
public import TNLean.PEPS.ParentHamiltonian.Filtered.ReflectionStates

/-!
# Local expectation values in a depth independent of the system size

The circuits of Ge, Molnár and Cirac, arXiv:1508.00570v2, Eq. (2), have a depth that grows with
`log(N/ε)`, since the whole state is approximated in norm. If only the expectation values of
observables on at most `m` sites are needed, the depth does not depend on the number `N` of filters.
Let `Λ = (1 + log(m/(δ ε))) / δ`. Then one circuit of depth `O(Λ^{D+1})` with `O(N Λ^{D+1})` gates
gives all these expectation values within the error `ε ‖O‖`. The parent Hamiltonian of every set of
filters is assumed to have the gap `δ`, as in the source. This statement is not contained in the
source.

The error of a local expectation value has contributions from all steps of the circuit. The steps
near the backward light cone of the observable contribute their own errors. A step at distance `r`
from it contributes at most the influence of its filter on observables at distance `r`, which
decreases exponentially in `r`. The number of filters at distance `r` grows polynomially, so that
the sum is bounded independently of `N`.

## Main results

* `CommutingFilters.exists_local_dependence` — a local expectation value is determined up to `ε` by
  the filters at distance `O(Λ)`.
* `CommutingFilters.exists_local_preparation` — filtered states.
* `VertexBell.exists_local_preparation`, `Gibbs.exists_local_preparation` — injective PEPS and Gibbs
  states of commuting Hamiltonians.
* `Gibbs.exists_local_preparation_highTemperature` — no gap is assumed.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.PEPS

namespace CommutingFilters

/-- A circuit of one- and two-site unitaries on arbitrary pairs of sites, with at most `a` ancilla
qubits, depth at most `T` and at most `K` two-site gates, takes `φ₀ ⊗ |0 ⋯ 0⟩` to a state in which
every observable `O` on at most `m` sites of the system has the same expectation value as in `φ`, up
to an error `ε ‖O‖`. -/
def IsLocallyPreparedWithin {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (φ₀ φ : EuclideanSpace ℂ (Config X)) (m : ℕ)
    (ε a T K : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (T' K' : ℕ)
    (U : Matrix (Config (WithQubits X A)) (Config (WithQubits X A)) ℂ),
    (Fintype.card A : ℝ) ≤ a ∧ (T' : ℝ) ≤ T ∧ (K' : ℝ) ≤ K ∧
    IsUnitaryCircuitWithin (Geometry.sitesAndPairs (V ⊕ A) 1 1) Finset.univ T' K' U ∧
    ∀ R : Finset V, R.card ≤ m → ∀ O ∈ supportedOperators X R,
      ‖⟪toEuclideanCLM (𝕜 := ℂ) U (addZeros X A φ₀), toEuclideanCLM (𝕜 := ℂ) (withIdentity A O)
          (toEuclideanCLM (𝕜 := ℂ) U (addZeros X A φ₀))⟫_ℂ -
        ⟪φ, toEuclideanCLM (𝕜 := ℂ) O φ⟫_ℂ‖ ≤ ε * ‖O‖

theorem IsLocallyPreparedWithin.mono {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {φ₀ φ : EuclideanSpace ℂ (Config X)} {m : ℕ}
    {ε a T K a' T' K' : ℝ} (h : IsLocallyPreparedWithin φ₀ φ m ε a T K) (ha : a ≤ a')
    (hT : T ≤ T') (hK : K ≤ K') : IsLocallyPreparedWithin φ₀ φ m ε a' T' K' :=
  let ⟨A, i₁, i₂, t, k, U, h1, h2, h3, h4⟩ := h
  ⟨A, i₁, i₂, t, k, U, h1.trans ha, h2.trans hT, h3.trans hK, h4⟩

/-! ### The number of sweeps -/

/-- Polynomials against exponentials: `y^P ≤ P! (4/x)^P e^{x y / 4}`. -/
private theorem pow_le_factorial_mul_exp (P : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    y ^ P ≤ P.factorial * (4 / x) ^ P * Real.exp (x * y / 4) := by
  have h := Real.pow_div_factorial_le_exp (x * y / 4) (by positivity) P
  rw [div_le_iff₀ (by positivity)] at h
  calc y ^ P = (4 / x) ^ P * (x * y / 4) ^ P := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ (4 / x) ^ P * (Real.exp (x * y / 4) * P.factorial) := by gcongr
    _ = _ := by ring

private theorem exp_quarter_le {x : ℝ} (hx1 : x ≤ 1) : Real.exp (x / 4) ≤ 2 :=
  (Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])).trans (Real.exp_log two_pos).le

/-- The tail of `∑ (t + 1)^D θ^t` for `θ ≤ e^{-x}`. -/
private theorem sum_pow_mul_le (D : ℕ) {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hθ : 0 ≤ θ)
    (hθx : θ ≤ Real.exp (-x)) (s L : ℕ) :
    ∑ t ∈ Finset.Ico s L, ((t : ℝ) + 1) ^ D * θ ^ t ≤
      D.factorial * 4 ^ D * 8 * (1 / x) ^ (D + 1) * Real.exp (-(3 * x * s / 4)) := by
  set r := Real.exp (-(3 * x / 4)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : x / 4 ≤ 1 - r := by
    have h2 : r ≤ 1 / (1 + 3 * x / 4) := by
      rw [hr, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (3 * x / 4)])
    have h3 : 1 / (1 + 3 * x / 4) ≤ 1 - x / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hterm : ∀ t : ℕ, ((t : ℝ) + 1) ^ D * θ ^ t ≤ D.factorial * (4 / x) ^ D * 2 * r ^ t := by
    intro t
    have h1 : θ ^ t ≤ Real.exp (-(x * t)) := by
      refine (pow_le_pow_left₀ hθ hθx t).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul]; congr 1; ring
    calc ((t : ℝ) + 1) ^ D * θ ^ t
        ≤ (D.factorial * (4 / x) ^ D * Real.exp (x * (t + 1) / 4)) * Real.exp (-(x * t)) := by
          gcongr; exact pow_le_factorial_mul_exp D hx (by positivity)
      _ = D.factorial * (4 / x) ^ D * Real.exp (x / 4) * r ^ t := by
          rw [hr, ← Real.exp_natCast_mul, mul_assoc, mul_assoc _ (Real.exp _) (Real.exp _),
            ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ _ := by gcongr; exact exp_quarter_le hx1
  have hs : r ^ s = Real.exp (-(3 * x * s / 4)) := by
    rw [hr, ← Real.exp_natCast_mul]; congr 1; ring
  calc _ ≤ ∑ t ∈ Finset.Ico s L, D.factorial * (4 / x) ^ D * 2 * r ^ t :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = D.factorial * (4 / x) ^ D * 2 * ∑ t ∈ Finset.Ico s L, r ^ t := by rw [Finset.mul_sum]
    _ ≤ D.factorial * (4 / x) ^ D * 2 * (r ^ s / (x / 4)) := by
        gcongr
        refine (geom_sum_Ico_le_of_lt_one hr0.le (by linarith)).trans ?_
        gcongr
    _ = _ := by rw [hs, div_pow, pow_succ, one_div, inv_pow]; field_simp; ring

/-- The number of sweeps for an error `ε` of the expectation values on `m` sites is proportional to
`(1 + log(m/(δ ε))) / δ`. -/
private theorem exists_sweeps_local {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (κ D P : ℕ) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {m : ℕ}, 1 ≤ m →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ s : ℕ,
        (∀ L, C₀ * m * ((s : ℝ) + 1) ^ P *
          ∑ t ∈ Finset.Ico s L, ((t : ℝ) + 1) ^ D * sweepFactor q₀ δ κ ^ t ≤ ε) ∧
        (s + 1 : ℝ) ≤ C * ((1 + Real.log (m / (δ * ε))) / δ) := by
  obtain ⟨c, hc, hc1, hθc⟩ := exists_sweepFactor_le hq0 hq κ
  set Q := P + (D + 1)
  set K := C₀ * (P.factorial * 4 ^ P * 2) * (D.factorial * 4 ^ D * 8) * (1 / c) ^ Q + 1 with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨2 / c * (Real.log K + (Q + 1)) + 2, by
    have : 0 ≤ 2 / c * (Real.log K + (Q + 1)) := by positivity
    linarith, ?_⟩
  intro δ hδ hδ1 m hm ε hε hε1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl1 : 0 ≤ Real.log (m / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hm'))
  have hl2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hl : Real.log (m / (δ * ε)) = Real.log (m / ε) + Real.log (1 / δ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  set x := c * δ with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := (mul_le_of_le_one_left hδ.le hc1).trans hδ1
  set y := 2 / x * (Real.log K + Real.log (m / ε) + Q * Real.log (1 / δ)) with hy
  have hy0 : 0 ≤ y := by positivity
  refine ⟨⌈y⌉₊, fun L ↦ ?_, ?_⟩
  · set s := ⌈y⌉₊
    have h1 : ((s : ℝ) + 1) ^ P ≤ P.factorial * (4 / x) ^ P * (2 * Real.exp (x * s / 4)) := by
      refine (pow_le_factorial_mul_exp P hx0 (by positivity)).trans ?_
      have e : x * ((s : ℝ) + 1) / 4 = x / 4 + x * s / 4 := by ring
      rw [e, Real.exp_add]
      gcongr
      exact exp_quarter_le hx1
    have h2 := sum_pow_mul_le D hx0 hx1 (sweepFactor_nonneg q₀ δ κ) (hθc hδ hδ1) s L
    have h3 : Real.exp (-(x * s / 2)) ≤ ε / (K * m * (1 / δ) ^ Q) := by
      rw [← Real.le_log_iff_exp_le (by positivity)]
      have e : Real.log (ε / (K * m * (1 / δ) ^ Q)) =
          -(Real.log K + Real.log (m / ε) + Q * Real.log (1 / δ)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_div (x := (m : ℝ)) (by positivity) hε.ne', Real.log_div one_ne_zero hδ.ne']
        ring
      have h4 := mul_le_mul_of_nonneg_right (Nat.le_ceil y) (show 0 ≤ x / 2 by positivity)
      have h5 : y * (x / 2) = Real.log K + Real.log (m / ε) + Q * Real.log (1 / δ) := by
        rw [hy]; field_simp
      rw [e]
      linarith
    have hsum0 : 0 ≤ ∑ t ∈ Finset.Ico s L, ((t : ℝ) + 1) ^ D * sweepFactor q₀ δ κ ^ t :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity)
        (pow_nonneg (sweepFactor_nonneg _ _ _) _)
    calc _ ≤ C₀ * m * (P.factorial * (4 / x) ^ P * (2 * Real.exp (x * s / 4))) *
          (D.factorial * 4 ^ D * 8 * (1 / x) ^ (D + 1) * Real.exp (-(3 * x * s / 4))) := by
          gcongr
      _ = C₀ * (P.factorial * 4 ^ P * 2) * (D.factorial * 4 ^ D * 8) * (1 / c) ^ Q *
          (m * (1 / δ) ^ Q * Real.exp (-(x * s / 2))) := by
          have e1 : Real.exp (-(x * s / 2)) =
              Real.exp (x * s / 4) * Real.exp (-(3 * x * s / 4)) := by
            rw [← Real.exp_add]; congr 1; ring
          have e2 : (1 / c) ^ Q * (1 / δ) ^ Q = (1 / x) ^ P * (1 / x) ^ (D + 1) := by
            rw [← mul_pow, ← pow_add, hx]; congr 1; field_simp
          have e3 : (4 / x) ^ P = 4 ^ P * (1 / x) ^ P := by rw [← mul_pow]; congr 1; ring
          rw [e1, e3]
          linear_combination (-(C₀ * (P.factorial * 4 ^ P * 2) * (D.factorial * 4 ^ D * 8) * m *
            (Real.exp (x * s / 4) * Real.exp (-(3 * x * s / 4))))) * e2
      _ ≤ K * (m * (1 / δ) ^ Q * (ε / (K * m * (1 / δ) ^ Q))) := by
          gcongr
          rw [hK]; linarith
      _ = ε := by field_simp
  · have h1 := (Nat.ceil_lt_add_one hy0).le
    rw [hl]
    set ℓ := Real.log (m / ε) + Real.log (1 / δ)
    have hℓ : 0 ≤ ℓ := add_nonneg hl1 hl2
    have h2 : 1 ≤ (1 + ℓ) / δ := (one_le_div hδ).mpr (by linarith)
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have h3 : y ≤ 2 / c * (Real.log K + (Q + 1)) * ((1 + ℓ) / δ) := by
      have e : 2 / c * (Real.log K + (Q + 1)) * ((1 + ℓ) / δ) =
          2 / x * ((Real.log K + (Q + 1)) * (1 + ℓ)) := by rw [hx]; field_simp
      rw [e, hy]
      gcongr
      have h4 : Real.log (m / ε) + Q * Real.log (1 / δ) ≤ (Q + 1) * ℓ := by
        simp only [ℓ]; nlinarith [mul_nonneg hQ0 hl1]
      nlinarith [mul_nonneg hlK hℓ]
    rw [add_mul]
    linarith

/-! ### Counting distant filters -/

section Counting

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {N : ℕ} {S : Fin N → Finset V}
  {T : E → Finset V} {G : SimpleGraph V} {κ D : ℕ}

theorem card_neighbourhood_le (hG' : PolynomialGeometry G S κ D) (R : Finset V) (r : ℕ) :
    (neighbourhood G R r).card ≤ R.card * (κ * (r + 1) ^ D) := by
  classical
  have h : neighbourhood G R r ⊆ R.biUnion fun v ↦ ball G v r := fun v hv ↦ by
    obtain ⟨w, hw, h⟩ := mem_neighbourhood.mp hv
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  exact (Finset.card_le_card h).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ hG'.card_ball v r)

/-- The number of filters whose light cone of radius `r` meets a given set of sites. -/
theorem card_meeting_le (hG : BoundedGeometry G S T κ) (hG' : PolynomialGeometry G S κ D)
    (Y : Finset V) (r : ℕ) :
    (Finset.univ.filter fun n ↦ ¬ Disjoint (stageRegion G S T n (r : ℝ)) Y).card ≤
      Y.card * (κ * (r + κ + 1) ^ D * κ) := by
  classical
  have h : (Finset.univ.filter fun n ↦ ¬ Disjoint (stageRegion G S T n (r : ℝ)) Y) ⊆
      Y.biUnion fun x ↦ (ball G x (r + κ)).biUnion fun y ↦ Finset.univ.filter fun n ↦ y ∈ S n := by
    intro n hn
    obtain ⟨x, hx, hxY⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hn).2
    obtain ⟨y, hy, h1⟩ := exists_edist_le_of_mem_stageRegion hG le_rfl hx
    refine Finset.mem_biUnion.mpr ⟨x, hxY, Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simpa using hy⟩⟩
    rwa [SimpleGraph.edist_comm]
  exact (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦
    (Finset.card_biUnion_le_card_mul _ _ κ fun y _ ↦ hG'.card_filters y).trans
      (Nat.mul_le_mul_right _ (hG'.card_ball x _)))

/-- The number `2 + 4κ(κ² + 1) + κ`, by which the radius of the light cone of `τ + 1` sweeps grows
with `τ + 1`. -/
def radiusRate (κ : ℕ) : ℕ := 2 + 4 * κ * (κ * κ + 1) + κ

variable (G S T κ) in
/-- A bound of the influence of the filter `n` on observables on the set `Z`: the influence at each
number `τ` of sweeps for which the light cone of `τ + 1` sweeps meets `Z`, and that at `L`. -/
def farInfluence (J : ℕ) (q₀ δ : ℝ) (Z : Finset V) (s L : ℕ) (n : Fin N) : ℝ :=
  (∑ τ ∈ (Finset.Ico s L).filter fun τ ↦
    ¬ Disjoint (stageRegion G S T n (sweepRadius κ (τ + 1))) Z, influence J q₀ δ κ τ) +
      influence J q₀ δ κ L

omit [Fintype V] in
theorem farInfluence_nonneg (J : ℕ) (q₀ δ : ℝ) (Z : Finset V) (s L : ℕ) (n : Fin N) :
    0 ≤ farInfluence S T G κ J q₀ δ Z s L n :=
  add_nonneg (Finset.sum_nonneg fun τ _ ↦ influence_nonneg J q₀ δ κ τ) (influence_nonneg _ _ _ _ _)

omit [Fintype V] in
/-- There is a number `τ ≥ s` of sweeps whose light cone does not meet `Z`, unless `τ = s`, with an
influence of at most `farInfluence`. -/
theorem exists_influence_le (J : ℕ) (q₀ δ : ℝ) (Z : Finset V) {s L : ℕ} (hsL : s < L)
    (n : Fin N) : ∃ τ, s ≤ τ ∧ (τ = s ∨ Disjoint (stageRegion G S T n (sweepRadius κ τ)) Z) ∧
      influence J q₀ δ κ τ ≤ farInfluence S T G κ J q₀ δ Z s L n := by
  classical
  have hinf := influence_nonneg J q₀ δ κ
  by_cases h : ∃ τ, τ ∈ (Finset.Ico s L).filter fun τ ↦
      ¬ Disjoint (stageRegion G S T n (sweepRadius κ (τ + 1))) Z
  · have hτ := Nat.find_spec h
    obtain ⟨hsτ, hτL⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hτ).1
    refine ⟨Nat.find h, hsτ, or_iff_not_imp_left.mpr fun h5 ↦ ?_,
      (Finset.single_le_sum (fun τ _ ↦ hinf τ) hτ).trans (le_add_of_nonneg_right (hinf L))⟩
    by_contra h7
    refine Nat.find_min h (m := Nat.find h - 1) (by omega)
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩)
    rwa [Nat.sub_add_cancel (by omega)]
  · refine ⟨L, hsL.le, .inr ?_, le_add_of_nonneg_left (Finset.sum_nonneg fun τ _ ↦ hinf τ)⟩
    by_contra h7
    refine h ⟨L - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rwa [Nat.sub_add_cancel (by omega)]

/-- The influence of all filters on observables on `Z`. -/
theorem sum_farInfluence_le (hG : BoundedGeometry G S T κ) (hG' : PolynomialGeometry G S κ D)
    (J : ℕ) (q₀ δ : ℝ) (Z : Finset V) (s L : ℕ) :
    ∑ n, farInfluence S T G κ J q₀ δ Z s L n ≤
      ((16 * J * (κ * radiusRate κ ^ D * κ) * Z.card : ℕ) : ℝ) *
        ∑ τ ∈ Finset.Ico s L, ((τ : ℝ) + 1) ^ D * sweepFactor q₀ δ κ ^ τ +
      N * influence J q₀ δ κ L := by
  have hcount : ∀ τ, (Finset.univ.filter fun n ↦
      ¬ Disjoint (stageRegion G S T n (sweepRadius κ (τ + 1))) Z).card ≤
        (κ * radiusRate κ ^ D * κ) * Z.card * (τ + 1) ^ D := fun τ ↦ by
    refine (card_meeting_le hG hG' Z _).trans ?_
    have h5 : sweepRadius κ (τ + 1) + κ + 1 ≤ radiusRate κ * (τ + 1) := by
      have : radiusRate κ * (τ + 1) = sweepRadius κ (τ + 1) + κ + 1 +
          (2 * κ * (κ * κ + 1) * (τ + 1) + κ * τ + 2 * τ) := by
        simp only [radiusRate, sweepRadius]; ring
      omega
    calc _ ≤ Z.card * (κ * (radiusRate κ * (τ + 1)) ^ D * κ) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  calc ∑ n, farInfluence S T G κ J q₀ δ Z s L n =
        (∑ τ ∈ Finset.Ico s L, ((Finset.univ.filter fun n ↦
          ¬ Disjoint (stageRegion G S T n (sweepRadius κ (τ + 1))) Z).card : ℝ) *
            influence J q₀ δ κ τ) + N * influence J q₀ δ κ L := by
        simp only [farInfluence, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ τ ∈ Finset.Ico s L, (((κ * radiusRate κ ^ D * κ) * Z.card * (τ + 1) ^ D : ℕ) : ℝ) *
          influence J q₀ δ κ τ) + N * influence J q₀ δ κ L := by
        gcongr with τ _
        · exact influence_nonneg _ _ _ _ _
        · exact hcount τ
    _ = _ := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [influence]; push_cast; ring

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The influence at a large number of sweeps is negligible. -/
theorem exists_mul_influence_le {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (J κ N s : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ L, s < L ∧ N * influence J q₀ δ κ L ≤ ε := by
  obtain ⟨c, hc, -, hθc⟩ := exists_sweepFactor_le hq0 hq κ
  have hθ1 : sweepFactor q₀ δ κ < 1 :=
    (hθc hδ hδ1).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc hδ)))
  have h5 : Filter.Tendsto (fun L ↦ N * influence J q₀ δ κ L) Filter.atTop (nhds 0) := by
    have h6 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sweepFactor_nonneg q₀ δ κ) hθ1).const_mul
      (N * (16 * J) : ℝ)
    rw [mul_zero] at h6
    refine h6.congr fun L ↦ ?_
    rw [influence]; ring
  obtain ⟨L, h6, h7⟩ := ((h5.eventually (gt_mem_nhds hε)).and
    (Filter.eventually_gt_atTop s)).exists
  exact ⟨L, h7, h6.le⟩

omit [Fintype V] in
theorem stageRegion_sweepRadius_mono {τ τ' : ℕ} (h : τ ≤ τ') (n : Fin N) :
    stageRegion G S T n (sweepRadius κ τ) ⊆ stageRegion G S T n (sweepRadius κ τ') :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (localTerms_mono n (by
    have : sweepRadius κ τ ≤ sweepRadius κ τ' := by unfold sweepRadius; gcongr
    exact_mod_cast this))

end Counting

/-- There is an order of the filters in which those in `F` come first. -/
private theorem exists_order {N : ℕ} (F : Finset (Fin N)) :
    ∃ (σ : Equiv.Perm (Fin N)) (k : ℕ), k ≤ N ∧ ∀ n : Fin N, σ n ∈ F ↔ (n : ℕ) < k := by
  classical
  let f : Fin N → ℕ := fun n ↦ if n ∈ F then 0 else 1
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have h : ∃ k, ∀ n : Fin N, k ≤ (n : ℕ) → σ n ∉ F :=
    ⟨N, fun n hn ↦ absurd n.isLt (not_lt.mpr hn)⟩
  refine ⟨σ, Nat.find h, Nat.find_min' h fun n hn ↦ absurd n.isLt (not_lt.mpr hn), fun n ↦
    ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩⟩
  · by_contra h1
    exact Nat.find_spec h n (not_lt.mp h1) hn
  · have h1 := Nat.find_min h hn
    push Not at h1
    obtain ⟨n', hn', h2⟩ := h1
    have h3 := hmono (Fin.le_def.mpr hn')
    by_contra h4
    simp [f, h2, h4] at h3

private theorem norm_sub_le_sum {N : ℕ} {a : ℕ → ℂ} {b : Fin N → ℝ} (hb : ∀ n, 0 ≤ b n) {k : ℕ}
    (hstep : ∀ n : Fin N, k ≤ n → ‖a n - a (n + 1)‖ ≤ b n) (hkN : k ≤ N) :
    ‖a k - a N‖ ≤ ∑ n, b n := by
  have htel : ∀ i, k ≤ i → i ≤ N → ‖a k - a i‖ ≤
        ∑ n ∈ Finset.univ.filter fun n : Fin N ↦ (n : ℕ) < i, b n := by
    intro i hki
    induction i, hki using Nat.le_induction with
    | base =>
      intro _
      rw [sub_self, norm_zero]
      exact Finset.sum_nonneg fun n _ ↦ hb n
    | succ i hki ih =>
      intro hi
      let n : Fin N := ⟨i, hi⟩
      have e : (Finset.univ.filter fun m : Fin N ↦ (m : ℕ) < i + 1) =
          insert n (Finset.univ.filter fun m : Fin N ↦ (m : ℕ) < i) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, n, Fin.ext_iff]
        omega
      rw [e, Finset.sum_insert (by simp [n]), add_comm (b n)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (ih (Nat.le_of_succ_le hi)) (hstep n hki))
  exact (htel N hkN le_rfl).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦ hb n)

/-- **Local expectation values depend on nearby filters only.** Let the parent Hamiltonian of every
set of filters have the gap `δ ≤ 1`, and let `O` be an observable on a set `R` of at most `m` sites.
If the set `F` contains all filters at distance at most `C Λ` from `R`, where
`Λ = (1 + log(m/(δ ε))) / δ`, then the expectation value of `O` in the filtered state agrees up to
`ε ‖O‖` with that in the state in which only the filters in `F` are used. The bound does not depend
on the number of filters, and this statement is not contained in arXiv:1508.00570v2. -/
theorem exists_local_dependence {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (κ D : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : Ω ≠ 0)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (R : Finset V) (_ : R.card ≤ m) (F : Finset (Fin N))
      (_ : ∀ n, ∀ x ∈ R, ∀ y ∈ S n, ∀ r : ℕ, G.edist x y ≤ r →
        (r : ℝ) ≤ C * ((1 + Real.log (m / (δ * ε))) / δ) → n ∈ F),
      ∀ O ∈ supportedOperators X R,
        ‖⟪(Q.interpolate (onFilters F)).filteredState Ω, toEuclideanCLM (𝕜 := ℂ) O
            ((Q.interpolate (onFilters F)).filteredState Ω)⟫_ℂ -
          ⟪Q.filteredState Ω, toEuclideanCLM (𝕜 := ℂ) O (Q.filteredState Ω)⟫_ℂ‖ ≤ ε * ‖O‖ := by
  set J := ⌈3 / q₀⌉₊
  have hJ := Nat.le_ceil (3 / q₀)
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps_local hq0 hq κ D 0
    (C₀ := 2 * (16 * J * (κ * radiusRate κ ^ D * κ) : ℕ)) (by positivity)
  refine ⟨radiusRate κ * C₁, by unfold radiusRate; positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T G hG hG' Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap m hm ε hε hε1
    R hR F hF O hO
  obtain ⟨s, hsε, hsΛ⟩ := hs hδ hδ1 hm hε hε1
  obtain ⟨L, hsL, hL⟩ := exists_mul_influence_le hq0 hq hδ hδ1 J κ N s (half_pos hε)
  obtain ⟨σ, k, hkN, hk⟩ := exists_order F
  set Q' := Q.reindex σ
  have hQ' : Q'.IsBounded q₀ := ⟨hQ.pos, fun i ↦ hQ.le_one (σ i), fun i ↦ hQ.ge (σ i)⟩
  have hGσ : BoundedGeometry G (S ∘ σ) T κ := hG.reindex
  have hGσ' : PolynomialGeometry G (S ∘ σ) κ D := hG'.reindex
  let ψ : ℕ → EuclideanSpace ℂ (Config X) := fun k ↦
    (Q'.interpolate (prefixStage N k)).filteredState Ω
  have hψN : ψ N = Q.filteredState Ω :=
    (Q'.filteredState_prefixStage_self Ω).trans (filteredState_reindex Q Ω)
  have hψk : ψ k = (Q.interpolate (onFilters F)).filteredState Ω := by
    have h1 : Q'.interpolate (prefixStage N k) = (Q.interpolate (onFilters F)).reindex σ := by
      refine ext_term fun i ↦ ?_
      change Q'.interpolateTerm i (prefixStage N k i) = Q.interpolateTerm (σ i) (onFilters F (σ i))
      have h2 : prefixStage N k i = onFilters F (σ i) := by
        simp only [prefixStage, onFilters, hk]
      rw [h2]; rfl
    simp only [ψ, h1]
    exact filteredState_reindex _ Ω
  set t := farInfluence (S ∘ σ) T G κ J q₀ δ R s L
  have ht0 : ∀ n, 0 ≤ t n := farInfluence_nonneg J q₀ δ R s L
  have hstep : ∀ n : Fin N, k ≤ n → ‖⟪ψ n, toEuclideanCLM (𝕜 := ℂ) O (ψ n)⟫_ℂ -
      ⟪ψ (n + 1), toEuclideanCLM (𝕜 := ℂ) O (ψ (n + 1))⟫_ℂ‖ ≤ t n * ‖O‖ := by
    intro n hn
    obtain ⟨τ, hsτ, hd, hle⟩ := exists_influence_le (G := G) (S := S ∘ σ) (T := T) (κ := κ)
      J q₀ δ R hsL n
    have hd' : Disjoint (stageRegion G (S ∘ σ) T n (sweepRadius κ τ)) R := by
      refine hd.elim (fun h ↦ ?_) id
      rw [h]
      by_contra h1
      obtain ⟨x, hx, hxR⟩ := Finset.not_disjoint_iff.mp h1
      obtain ⟨y, hy, h2⟩ := exists_edist_le_of_mem_stageRegion hGσ le_rfl hx
      refine absurd ((hk n).mp (hF (σ n) x hxR y hy (sweepRadius κ s + κ)
        (by rwa [SimpleGraph.edist_comm]) ?_)) (not_lt.mpr hn)
      have h3 : sweepRadius κ s + κ ≤ radiusRate κ * (s + 1) := by
        have : radiusRate κ * (s + 1) = sweepRadius κ s + κ +
            (2 * κ * (κ * κ + 1) * s + 4 * κ * (κ * κ + 1) + κ * s + 2 * s + 1) := by
          simp only [radiusRate, sweepRadius]; ring
        omega
      calc ((sweepRadius κ s + κ : ℕ) : ℝ) ≤ radiusRate κ * (s + 1) := by exact_mod_cast h3
        _ ≤ radiusRate κ * (C₁ * ((1 + Real.log (m / (δ * ε))) / δ)) := by gcongr
        _ = _ := by ring
    exact (norm_expectation_stage_sub_le hQ' hq hGσ hP hP1 hΩ hker hδ.le n
      (isGapped_reindex hgap n) hJ τ hd' hO).trans (by gcongr)
  have h := norm_sub_le_sum (a := fun n ↦ ⟪ψ n, toEuclideanCLM (𝕜 := ℂ) O (ψ n)⟫_ℂ)
    (b := fun n ↦ t n * ‖O‖) (fun n ↦ mul_nonneg (ht0 n) (norm_nonneg _)) hstep hkN
  simp only [← Finset.sum_mul] at h
  rw [hψN, hψk] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hsum0 : 0 ≤ ∑ τ ∈ Finset.Ico s L, ((τ : ℝ) + 1) ^ D * sweepFactor q₀ δ κ ^ τ :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity) (pow_nonneg (sweepFactor_nonneg _ _ _) _)
  calc _ ≤ _ := sum_farInfluence_le hGσ hGσ' J q₀ δ R s L
    _ ≤ (2 * (16 * J * (κ * radiusRate κ ^ D * κ) : ℕ) * m * ((s : ℝ) + 1) ^ 0 *
          ∑ τ ∈ Finset.Ico s L, ((τ : ℝ) + 1) ^ D * sweepFactor q₀ δ κ ^ τ) / 2 + ε / 2 := by
        refine add_le_add ?_ hL
        have h1 : ((16 * J * (κ * radiusRate κ ^ D * κ) * R.card : ℕ) : ℝ) ≤
            (16 * J * (κ * radiusRate κ ^ D * κ) : ℕ) * m := by
          exact_mod_cast Nat.mul_le_mul_left _ hR
        refine (mul_le_mul_of_nonneg_right h1 hsum0).trans (le_of_eq ?_)
        ring
    _ ≤ ε / 2 + ε / 2 := by have := hsε L; linarith
    _ = ε := add_halves ε

/-- **Local expectation values in a depth independent of the system size.** Let the filters have
range at most `κ`, and let the parent Hamiltonian of every set of filters have the gap `δ ≤ 1`. One
circuit of depth `O(Λ^{D+1})` with `O(N Λ^{D+1})` two-site gates, where
`Λ = (1 + log(m/(δ ε))) / δ`, takes `Ω` to a state in which the expectation value of every
observable `O` on at most `m` sites agrees with that in the filtered state up to `ε ‖O‖`. The
constant `C` depends only on the lower bound `q₀` of the filters, the geometry `κ`, `D` and the
bound `d` of the local dimensions. In particular the depth does not depend on `N`. This extends
arXiv:1508.00570v2, Eq. (2), and is not stated there. -/
theorem exists_local_preparation {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      IsLocallyPreparedWithin Ω (Q.filteredState Ω) m ε
        (C * N * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1))
        (C * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1))
        (C * N * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1)) := by
  set J := ⌈3 / q₀⌉₊
  obtain ⟨C₂, hC₂, hc⟩ := exists_sweepCost J d κ D
  have hC₂' : (1 : ℝ) ≤ C₂ := by exact_mod_cast hC₂
  set e₃ := 2 * (1 + 2 * κ * (κ * κ + 1) + κ) + κ
  set c₀ := (κ * (C₂ * e₃ + 1) ^ D) * (κ * radiusRate κ ^ D * κ)
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps_local hq0 hq κ D ((D + 1) * D)
    (C₀ := 2 * (16 * J * c₀ : ℕ)) (by positivity)
  refine ⟨C₂ * C₂ * C₁ ^ (D + 1), by positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T G hG hG' hS hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap m hm ε hε hε1
  have hΩ0 : Ω ≠ 0 := by rintro rfl; simp at hΩ
  obtain ⟨s, hsε, hsΛ⟩ := hs hδ hδ1 hm hε hε1
  obtain ⟨h1, h2, h3, h4⟩ := hc s
  set Λ := (1 + Real.log (m / (δ * ε))) / δ
  set χ := κ * (κ * (2 * (sweepRadius κ s + κ) + 1) ^ D * κ) + 1
  obtain ⟨col⟩ := conflictGraph_colorable (ρ := (sweepRadius κ s : ℕ)) hG hG' le_rfl
  let col' : Fin N → Fin χ := col
  let σ := Tuple.sort col'
  set Q' := Q.reindex σ
  have hQ' : Q'.IsBounded q₀ := ⟨hQ.pos, fun i ↦ hQ.le_one (σ i), fun i ↦ hQ.ge (σ i)⟩
  have hGσ : BoundedGeometry G (S ∘ σ) T κ := hG.reindex
  have hGσ' : PolynomialGeometry G (S ∘ σ) κ D := hG'.reindex
  have hJ := Nat.le_ceil (3 / q₀)
  have hstage := fun n : Fin N ↦ exists_stage_sweeps hq hδ.le hd hGσ hGσ' hX hQ' hP hP1 hΩ0 hker
    hJ s n (isGapped_reindex hgap n)
  choose U hU μ hμ hUx using hstage
  let M := sweepLetters κ D s
  let Y : Fin N → Finset V := fun n ↦ stageRegion G (S ∘ σ) T n (sweepRadius κ s)
  have hdisj : ∀ m n, m ≠ n → (col' (σ m) : ℕ) = col' (σ n) → Disjoint (Y m) (Y n) :=
    fun m n hmn hcol ↦ by
      simp only [Y, stageRegion_reindex]
      by_contra hd
      exact col.valid (v := σ m) (w := σ n) ⟨σ.injective.ne hmn, hd⟩ (Fin.ext hcol)
  have hmono : Monotone fun n ↦ (col' (σ n) : ℕ) := fun _ _ hmn ↦ Tuple.monotone_sort col' hmn
  have hlt : ∀ n, (col' (σ n) : ℕ) < χ := fun n ↦ (col' (σ n)).isLt
  have hcirc := isUnitaryCircuitWithin_stepProduct
    (Y := WithQubits X (Fin N × (Fin (M + 1) ⊕ Fin M))) U
    (fun n ↦ (Y n).disjSum ({n} ×ˢ Finset.univ)) (fun n ↦ (col' (σ n) : ℕ)) hU hmono hlt
    fun m n hmn h ↦ by
      refine Finset.disjoint_left.mpr fun s h3 h4 ↦ ?_
      rcases s with v | a
      · exact Finset.disjoint_left.mp (hdisj m n hmn h) (Finset.inl_mem_disjSum.mp h3)
          (Finset.inl_mem_disjSum.mp h4)
      · have h5 := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp h3)
        have h6 := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp h4)
        exact hmn ((Finset.mem_singleton.mp h5.1).symm.trans (Finset.mem_singleton.mp h6.1))
  -- the diameter of the regions
  set a := 2 * (sweepRadius κ s + κ) + κ with ha
  have hdiam : ∀ n, ∀ x ∈ Y n, ∀ y ∈ Y n, G.edist x y ≤ a := fun n x hx y hy ↦ by
    obtain ⟨u, hu, hux⟩ := exists_edist_le_of_mem_stageRegion hGσ le_rfl hx
    obtain ⟨w, hw, hwy⟩ := exists_edist_le_of_mem_stageRegion hGσ le_rfl hy
    have h5 : G.edist x y ≤ (sweepRadius κ s + κ : ℕ) + ((κ : ℕ) + (sweepRadius κ s + κ : ℕ)) :=
      (G.edist_triangle (v := u)).trans (add_le_add (by rwa [SimpleGraph.edist_comm])
        ((G.edist_triangle (v := w)).trans (add_le_add (hS _ u hu w hw) hwy)))
    refine h5.trans (by rw [ha]; exact_mod_cast (by omega))
  let ψ : ℕ → EuclideanSpace ℂ (Config X) := fun k ↦
    (Q'.interpolate (prefixStage N k)).filteredState Ω
  have hψ0 : ψ 0 = Ω := Q'.filteredState_prefixStage_zero hΩ
  have hψN : ψ N = Q.filteredState Ω :=
    (Q'.filteredState_prefixStage_self Ω).trans (filteredState_reindex Q Ω)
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
  refine ⟨Fin N × (Fin (M + 1) ⊕ Fin M), inferInstance, inferInstance, χ * sweepDepth J d κ D s,
    N * sweepGates J d κ D s, stepProduct U N, ?_, ?_, by push_cast; exact key h2, hcirc, ?_⟩
  · refine le_trans (le_of_eq ?_) (key h1)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast; ring
  · have h5 : ((χ * sweepDepth J d κ D s : ℕ) : ℝ) ≤
        (C₂ * ((s : ℝ) + 1) ^ D) * (C₂ * (s + 1)) := by exact_mod_cast Nat.mul_le_mul h4 h3
    calc _ ≤ _ := h5
      _ = C₂ * C₂ * ((s : ℝ) + 1) ^ (D + 1) := by ring
      _ ≤ C₂ * C₂ * (C₁ ^ (D + 1) * Λ ^ (D + 1)) := by gcongr
      _ = _ := by ring
  -- the error
  intro R hR O hO
  obtain ⟨L, hsL, hL⟩ := exists_mul_influence_le hq0 hq hδ hδ1 J κ N s (half_pos hε)
  set Z := neighbourhood G R (χ * a)
  set t := farInfluence (S ∘ σ) T G κ J q₀ δ Z s L
  have ht : ∀ n, (∃ μ : ℂ, ‖μ‖ = 1 ∧
        2 * ‖toEuclideanCLM (𝕜 := ℂ) (U n) (addZeros X _ (ψ n)) -
          μ • addZeros X _ (ψ (n + 1))‖ ≤ t n) ∨
      (Disjoint (Y n) Z ∧ ∀ O ∈ supportedOperators X Z,
          ‖⟪ψ n, toEuclideanCLM (𝕜 := ℂ) O (ψ n)⟫_ℂ -
            ⟪ψ (n + 1), toEuclideanCLM (𝕜 := ℂ) O (ψ (n + 1))⟫_ℂ‖ ≤ t n * ‖O‖) := by
    intro n
    obtain ⟨τ, hsτ, h | hd, hle⟩ := exists_influence_le (G := G) (S := S ∘ σ) (T := T) (κ := κ)
      J q₀ δ Z hsL n
    · refine .inl ⟨μ n, hμ n, (mul_le_mul_of_nonneg_left (hUx n) zero_le_two).trans ?_⟩
      rw [h] at hle
      exact hle
    · exact .inr ⟨hd.mono_left (stageRegion_sweepRadius_mono hsτ n), fun O hO ↦
        (norm_expectation_stage_sub_le hQ' hq hGσ hP hP1 hΩ0 hker hδ.le n (isGapped_reindex hgap n)
          hJ τ hd hO).trans (by gcongr)⟩
  have herr := norm_expectation_stepProduct_sub_le hdiam hmono hlt hdisj
    (fun n ↦ (hU n).mem_unitaryGroup) (fun n ↦ (hU n).mem_supportedOperators)
    (ψ := ψ) (fun k ↦ filteredState_norm _ hΩ0) (R := R) (t := t)
    (farInfluence_nonneg J q₀ δ Z s L) ht hO
  rw [hψ0, hψN] at herr
  refine herr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  -- the sum of the errors
  have hZ : Z.card ≤ m * (κ * ((C₂ * e₃ + 1) * (s + 1) ^ (D + 1)) ^ D) := by
    refine (card_neighbourhood_le hG' R _).trans (Nat.mul_le_mul hR ?_)
    gcongr
    have h5 : a ≤ e₃ * (s + 1) := by
      have : e₃ * (s + 1) = a + (2 * (1 + κ) * s + κ * s + 4 * κ * (κ * κ + 1)) := by
        simp only [ha, e₃, sweepRadius]; ring
      omega
    calc χ * a + 1 ≤ (C₂ * (s + 1) ^ D) * (e₃ * (s + 1)) + (s + 1) ^ (D + 1) :=
          Nat.add_le_add (Nat.mul_le_mul h4 h5) (Nat.one_le_pow _ _ (Nat.succ_pos s))
      _ = _ := by ring
  have hsum0 : 0 ≤ ∑ τ ∈ Finset.Ico s L, ((τ : ℝ) + 1) ^ D * sweepFactor q₀ δ κ ^ τ :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity) (pow_nonneg (sweepFactor_nonneg _ _ _) _)
  calc ∑ n, t n ≤ _ := sum_farInfluence_le hGσ hGσ' J q₀ δ Z s L
    _ ≤ (2 * (16 * J * c₀ : ℕ) * m * ((s : ℝ) + 1) ^ ((D + 1) * D) *
          ∑ τ ∈ Finset.Ico s L, ((τ : ℝ) + 1) ^ D * sweepFactor q₀ δ κ ^ τ) / 2 + ε / 2 := by
        refine add_le_add ?_ hL
        have h5 : ((16 * J * (κ * radiusRate κ ^ D * κ) * Z.card : ℕ) : ℝ) ≤
            (16 * J * c₀ : ℕ) * m * ((s : ℝ) + 1) ^ ((D + 1) * D) := by
          have h6 : 16 * J * (κ * radiusRate κ ^ D * κ) * Z.card ≤
              16 * J * c₀ * m * (s + 1) ^ ((D + 1) * D) :=
            (Nat.mul_le_mul_left _ hZ).trans (le_of_eq (by
              simp only [c₀, mul_pow, ← pow_mul]; ring))
          exact_mod_cast h6
        refine (mul_le_mul_of_nonneg_right h5 hsum0).trans (le_of_eq ?_)
        ring
    _ ≤ ε / 2 + ε / 2 := by have := hsε L; linarith
    _ = ε := add_halves ε

open Bell in
/-- **Local expectation values for filtered Bell pairs** in depth `O(Λ^{D+1})`,
`Λ = (1 + log(m/(δ ε))) / δ`, if the parent Hamiltonians of all nonempty sets of filters have the
gap `δ`. The depth does not depend on the number of filters. -/
theorem exists_local_bell_preparation {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)}
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D)
      (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped
        ((Q.interpolate (onFilters s)).parent (constraints E Empty d)).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      IsLocallyPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) m ε
        (C * N * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1))
        (C * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1))
        (C * N * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_local_preparation hq0 hq κ D
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro E _ _ N S G hG hG' hS Q hQ δ hδ hδ1 hgap m hm ε hε hε1
  refine h G hG hG' hS (fun _ ↦ (Fintype.card_fin d).le) Q hQ (constraints E Empty d)
    constraints_positive constraints_norm_le (bellState E d) bellState_norm
    constraints_kernel_eq_span δ hδ hδ1 (fun s ↦ ?_) m hm ε hε hε1
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [onFilters_empty]
    exact Q.bell_isGapped_unfiltered.mono hδ1
  · exact hgap s hs

end CommutingFilters

namespace VertexBell

open CommutingFilters

/-- **Local expectation values for injective PEPS** in depth `O(Λ^{D+1})`,
`Λ = (1 + log(m/(δ ε))) / δ`, if the parent Hamiltonians of all nonempty sets of filters have the
gap `δ`. The depth does not depend on the number of vertices. -/
theorem exists_local_preparation {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ ≤ 1)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
      (_ : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) (A : Tensor Γ d)
      (hA : IsVertexInjective A) (_ : ∀ e, 0 < A.bondDim e)
      (_ : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) {N : ℕ} (σ : Fin N ≃ V)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped (((filters A hA σ).interpolate
        (onFilters s)).parent (constraints A)).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, embedding A φ = ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A ∧
        IsLocallyPreparedWithin (bellState A) φ m ε
          (C * N * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1))
          (C * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1))
          (C * N * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := CommutingFilters.exists_local_preparation hq0 hq1
    (κ * 2 ^ D + 2) D (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro V _ _ Γ _ hball A hA hD hq N σ δ hδ hδ1 hgap m hm ε hε hε1
  refine ⟨_, embedding_filteredState A hA σ hD, h Γ (boundedGeometry σ hball)
    (polynomialGeometry σ hball) (fun n x hx y hy ↦ by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, SimpleGraph.edist_self]
      exact zero_le) (Polar.virtual_dimension_le A hA) _
    (filters_isBounded A hA σ hq0 hq) (constraints A) (constraints_positive A)
    (constraints_norm_le A) (bellState A) (bellState_norm A hD) (constraints_kernel_eq_span A hD)
    δ hδ hδ1 (fun s ↦ ?_) m hm ε hε hε1⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h1 : (((filters A hA σ).interpolate (onFilters ∅)).parent
        (constraints A)).hamiltonian = (constraints A).hamiltonian := by
      rw [onFilters_empty]
      exact Finset.sum_congr rfl fun e _ ↦ parent_prefixStage_zero _ _ e
    rw [h1]
    exact (isGapped_sum A hD).mono hδ1
  · exact hgap s hs

end VertexBell

namespace Gibbs

open CommutingFilters Bell

/-- **Local expectation values for Gibbs states** of commuting Hamiltonians in depth `O(Λ^{D+1})`,
`Λ = (1 + log(m/(δ ε))) / δ`, if the parent Hamiltonians of all nonempty sets of filters have the
gap `δ`. The depth does not depend on the number of terms. -/
theorem exists_local_preparation {β : ℝ} (hβ : 0 ≤ β) (κ D : ℕ) {d : ℕ}
    [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V}
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (_ : ∀ n, ∀ x ∈ (S n).map (systemSite V), ∀ y ∈ (S n).map (systemSite V), G.edist x y ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped (((filters β Φ hΦ hc).interpolate
        (onFilters s)).parent (constraints V Empty d)).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsLocallyPreparedWithin (bellState V d) φ m ε
          (C * N * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1))
          (C * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1))
          (C * N * ((1 + Real.log (m / (δ * ε))) / δ) ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_local_bell_preparation (Real.exp_pos (-β))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)) κ D (d := d)
  refine ⟨C, hC, ?_⟩
  intro V _ _ N S G hG hG' hS Φ hΦ hΦ1 hc δ hδ hδ1 hgap m hm ε hε hε1
  exact ⟨_, systemMarginal_filteredState hΦ hc,
    h G hG hG' hS _ (filters_isBounded hΦ hc hβ hΦ1) δ hδ hδ1 hgap m hm ε hε hε1⟩

/-- **Local expectation values for Gibbs states at high temperature.** If `β` is below a constant
that depends only on the geometry, one circuit of depth `O((1 + log(m/ε))^{D+1})` gives the
expectation values of all observables on at most `m` sites in a purification of the Gibbs state up
to `ε ‖O‖`. No gap is assumed, and the depth does not depend on the number `N` of terms. -/
theorem exists_local_preparation_highTemperature (κ D : ℕ) {d : ℕ} [NeZero d] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, 0 ≤ β → β ≤ β₀ → ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V}
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (_ : ∀ n, ∀ x ∈ (S n).map (systemSite V), ∀ y ∈ (S n).map (systemSite V), G.edist x y ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (_ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (_ : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsLocallyPreparedWithin (bellState V d) φ m ε
          (C * N * (1 + Real.log (m / ε)) ^ (D + 1)) (C * (1 + Real.log (m / ε)) ^ (D + 1))
          (C * N * (1 + Real.log (m / ε)) ^ (D + 1)) := by
  obtain ⟨β₀, hβ₀, hgap⟩ := exists_isGapped κ D (d := d)
  refine ⟨β₀, hβ₀, fun {β} hβ hβ1 ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := exists_local_preparation hβ κ D (d := d)
  refine ⟨C * 4 ^ (D + 1), by positivity, ?_⟩
  intro V _ _ N S G hG hG' hS Φ hΦ hΦ1 hc m hm ε hε hε1
  obtain ⟨φ, hφ, hp⟩ := h G hG hG' hS Φ hΦ hΦ1 hc (1 / 2) one_half_pos (by norm_num)
    (fun s _ ↦ hgap G hG hG' Φ hΦ hΦ1 hc hβ hβ1 s) m hm ε hε hε1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 ≤ Real.log (m / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hm'))
  have e : ((1 + Real.log (m / (1 / 2 * ε))) / (1 / 2)) ^ (D + 1) ≤
      4 ^ (D + 1) * (1 + Real.log (m / ε)) ^ (D + 1) := by
    have h1 : Real.log (m / (1 / 2 * ε)) = Real.log 2 + Real.log (m / ε) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; field_simp
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [← mul_pow, h1]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ one_half_pos]; linarith
  refine ⟨φ, hφ, hp.mono ?_ ?_ ?_⟩
  · calc _ ≤ C * N * (4 ^ (D + 1) * (1 + Real.log (m / ε)) ^ (D + 1)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ C * (4 ^ (D + 1) * (1 + Real.log (m / ε)) ^ (D + 1)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ C * N * (4 ^ (D + 1) * (1 + Real.log (m / ε)) ^ (D + 1)) := by gcongr
      _ = _ := by ring

end Gibbs

end TNLean.PEPS
