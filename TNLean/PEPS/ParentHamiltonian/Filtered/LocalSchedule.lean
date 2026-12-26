/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import TNLean.PEPS.ParentHamiltonian.Filtered.LocalDependence
public import TNLean.PEPS.ParentHamiltonian.Filtered.Schedule

/-!
# Local expectation values for a schedule of blocks

A schedule switches on blocks of filters, blocks of one colour in parallel. For the expectation
value of an observable on a small set only the blocks in its backward light cone need to be prepared
accurately. The light cone has a radius bounded by the number of colours times the diameter of the
circuits, and blocks at a large distance have an exponentially small influence. The number of sweeps
is therefore independent of the number of filters. These statements extend arXiv:1508.00570v2,
Eq. (2), and are not contained in it.

## Main results

* `CommutingFilters.IsLocallyPreparedWithin` — the preparation of all local expectation values.
* `CommutingFilters.exists_sweeps_local` — the number of sweeps.
* `CommutingFilters.exists_local_preparation_of_schedule` — the circuits of a schedule give all
  local expectation values.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.PEPS.CommutingFilters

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
`1 + log(m/(δ ε))`, divided by the rate. -/
theorem exists_sweeps_local (μ : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (κ D P : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {m : ℕ}, 1 ≤ m → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ s : ℕ, 1 ≤ s ∧
        (∀ L, C₀ * m * (1 / δ) * ((s : ℝ) + 1) ^ P *
          ∑ t ∈ Finset.Ico s L, ((t : ℝ) + 1) ^ D * sweepFactor μ q₀ (q₀ ^ 2 * δ) κ ^ t ≤ ε) ∧
        (s + 1 : ℝ) ≤ C * ((1 + Real.log (m / (δ * ε))) / μ.rate δ) := by
  obtain ⟨c, hc, hc1, hθc⟩ := exists_sweepFactor_le μ hq0 hq κ
  set Q := P + (D + 1) + 2
  set K := C₀ * (P.factorial * 4 ^ P * 2) * (D.factorial * 4 ^ D * 8) *
    (1 / c) ^ (P + (D + 1)) + 1 with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨2 / c * (Real.log K + (Q + 1)) + 3, by
    have : 0 ≤ 2 / c * (Real.log K + (Q + 1)) := by positivity
    linarith, ?_⟩
  intro δ hδ hδ1 m hm ε hε hε1
  set r := μ.rate δ
  have hr : 0 < r := μ.rate_pos hδ
  have hr1 : r ≤ 1 := μ.rate_le_one hδ1
  have hrδ : δ ≤ r := μ.le_rate hδ.le hδ1
  have hrδ2 : 1 / δ ≤ (1 / r) ^ 2 := by
    rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    cases μ
    · change δ ^ 2 ≤ δ; nlinarith
    · exact (Real.sq_sqrt hδ.le).le
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl1 : 0 ≤ Real.log (m / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hm'))
  have hl2 : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr).mpr hr1)
  have hl3 : Real.log (1 / r) ≤ Real.log (1 / δ) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδ hrδ)
  have hl : Real.log (m / (δ * ε)) = Real.log (m / ε) + Real.log (1 / δ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  set x := c * r with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := (mul_le_of_le_one_left hr.le hc1).trans hr1
  set y := 2 / x * (Real.log K + Real.log (m / ε) + Q * Real.log (1 / r)) with hy
  have hy0 : 0 ≤ y := by positivity
  refine ⟨⌈y⌉₊ + 1, Nat.le_add_left 1 _, fun L ↦ ?_, ?_⟩
  · set s := ⌈y⌉₊ + 1 with hs
    have hys : y ≤ s := (Nat.le_ceil y).trans (by rw [hs]; push_cast; linarith)
    have hθ0 : 0 ≤ sweepFactor μ q₀ (q₀ ^ 2 * δ) κ := sweepFactor_nonneg _ _ (by positivity) _
    have h1 : ((s : ℝ) + 1) ^ P ≤ P.factorial * (4 / x) ^ P * (2 * Real.exp (x * s / 4)) := by
      refine (pow_le_factorial_mul_exp P hx0 (by positivity)).trans ?_
      have e : x * ((s : ℝ) + 1) / 4 = x / 4 + x * s / 4 := by ring
      rw [e, Real.exp_add]
      gcongr
      exact exp_quarter_le hx1
    have h2 := sum_pow_mul_le D hx0 hx1 hθ0 (hθc hδ hδ1) s L
    have h3 : Real.exp (-(x * s / 2)) ≤ ε / (K * m * (1 / r) ^ Q) := by
      rw [← Real.le_log_iff_exp_le (by positivity)]
      have e : Real.log (ε / (K * m * (1 / r) ^ Q)) =
          -(Real.log K + Real.log (m / ε) + Q * Real.log (1 / r)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_div (x := (m : ℝ)) (by positivity) hε.ne', Real.log_div one_ne_zero hr.ne']
        ring
      have h4 := mul_le_mul_of_nonneg_right hys (show 0 ≤ x / 2 by positivity)
      have h5 : y * (x / 2) = Real.log K + Real.log (m / ε) + Q * Real.log (1 / r) := by
        rw [hy]; field_simp
      rw [e]
      linarith
    have hsum0 : 0 ≤ ∑ t ∈ Finset.Ico s L, ((t : ℝ) + 1) ^ D *
        sweepFactor μ q₀ (q₀ ^ 2 * δ) κ ^ t :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity)
        (pow_nonneg (hθ0) _)
    calc _ ≤ C₀ * m * (1 / r) ^ 2 * (P.factorial * (4 / x) ^ P * (2 * Real.exp (x * s / 4))) *
          (D.factorial * 4 ^ D * 8 * (1 / x) ^ (D + 1) * Real.exp (-(3 * x * s / 4))) := by
          gcongr
      _ = C₀ * (P.factorial * 4 ^ P * 2) * (D.factorial * 4 ^ D * 8) * (1 / c) ^ (P + (D + 1)) *
          (m * (1 / r) ^ Q * Real.exp (-(x * s / 2))) := by
          have e1 : Real.exp (-(x * s / 2)) =
              Real.exp (x * s / 4) * Real.exp (-(3 * x * s / 4)) := by
            rw [← Real.exp_add]; congr 1; ring
          have e2 : (1 / c) ^ (P + (D + 1)) * (1 / r) ^ Q =
              (1 / r) ^ 2 * ((1 / x) ^ P * (1 / x) ^ (D + 1)) := by
            have e4 : 1 / x = 1 / c * (1 / r) := by rw [hx]; field_simp
            rw [e4]; simp only [Q]; ring
          have e3 : (4 / x) ^ P = 4 ^ P * (1 / x) ^ P := by rw [← mul_pow]; congr 1; ring
          rw [e1, e3]
          linear_combination (-(C₀ * (P.factorial * 4 ^ P * 2) * (D.factorial * 4 ^ D * 8) * m *
            (Real.exp (x * s / 4) * Real.exp (-(3 * x * s / 4))))) * e2
      _ ≤ K * (m * (1 / r) ^ Q * (ε / (K * m * (1 / r) ^ Q))) := by
          gcongr
          rw [hK]; linarith
      _ = ε := by field_simp
  · have h1 := (Nat.ceil_lt_add_one hy0).le
    rw [hl]
    set ℓ := Real.log (m / ε) + Real.log (1 / δ)
    have hℓ : 0 ≤ ℓ := add_nonneg hl1 (hl2.trans hl3)
    have h2 : 1 ≤ (1 + ℓ) / r := (one_le_div hr).mpr (by linarith [hr1])
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have h3 : y ≤ 2 / c * (Real.log K + (Q + 1)) * ((1 + ℓ) / r) := by
      have e : 2 / c * (Real.log K + (Q + 1)) * ((1 + ℓ) / r) =
          2 / x * ((Real.log K + (Q + 1)) * (1 + ℓ)) := by rw [hx]; field_simp
      rw [e, hy]
      gcongr
      have h4 : Real.log (m / ε) + Q * Real.log (1 / r) ≤ (Q + 1) * ℓ := by
        simp only [ℓ]
        nlinarith [mul_nonneg hQ0 hl1, mul_le_mul_of_nonneg_left hl3 hQ0]
      nlinarith [mul_nonneg hlK hℓ]
    push_cast
    rw [add_mul]
    linarith

/-! ### Counting distant filters -/

section Counting

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {N K : ℕ} {S : Fin N → Finset V}
  {T : E → Finset V} {G : SimpleGraph V} {κ D : ℕ} {b : Fin N → Fin K}

omit [Fintype V] in
/-- The support of the terms near a set is near this set. -/
theorem exists_edist_le_of_mem_nearRegion (hG : BoundedGeometry G S T κ) {Z : Finset V} {ρ : ℝ}
    {r : ℕ} (hr : ρ ≤ r) {x : V} (hx : x ∈ nearRegion G S T Z ρ) :
    ∃ y ∈ Z, G.edist y x ≤ (r + κ : ℕ) := by
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  simp only [nearTerms, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨x', hx', y, hy, k, hk, hkρ⟩ := he
  have hkr : k ≤ r := by exact_mod_cast (hkρ.trans_le hr).le
  refine ⟨y, hy, (G.edist_triangle (v := x')).trans ?_⟩
  push_cast
  refine add_le_add ?_ (hG.diam_region e x' (Finset.mem_union_left _ hx') x hxe)
  rw [SimpleGraph.edist_comm]
  exact hk.trans (by exact_mod_cast hkr)

theorem card_neighbourhood_le (hG' : PolynomialGeometry G S κ D) (R : Finset V) (r : ℕ) :
    (neighbourhood G R r).card ≤ R.card * (κ * (r + 1) ^ D) := by
  classical
  have h : neighbourhood G R r ⊆ R.biUnion fun v ↦ ball G v r := fun v hv ↦ by
    obtain ⟨w, hw, h⟩ := mem_neighbourhood.mp hv
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  exact (Finset.card_le_card h).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ hG'.card_ball v r)

/-- The number of blocks whose light cone of radius `r` meets a given set of sites. -/
theorem card_meeting_le (hG : BoundedGeometry G S T κ) (hG' : PolynomialGeometry G S κ D)
    (Y : Finset V) (r : ℕ) :
    (Finset.univ.filter fun k ↦ ¬ Disjoint (nearRegion G S T (blockSupport S b k) (r : ℝ)) Y).card ≤
      Y.card * (κ * (r + κ + 1) ^ D * κ) := by
  classical
  have h : (Finset.univ.filter fun k ↦
      ¬ Disjoint (nearRegion G S T (blockSupport S b k) (r : ℝ)) Y) ⊆
      Y.biUnion fun x ↦ (ball G x (r + κ)).biUnion fun y ↦
        (Finset.univ.filter fun n ↦ y ∈ S n).image b := by
    intro k hk
    obtain ⟨x, hx, hxY⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hk).2
    obtain ⟨y, hy, h1⟩ := exists_edist_le_of_mem_nearRegion hG le_rfl hx
    obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hy
    refine Finset.mem_biUnion.mpr ⟨x, hxY, Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩,
        (Finset.mem_filter.mp hi).2⟩⟩⟩
    rwa [SimpleGraph.edist_comm]
  exact (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦
    (Finset.card_biUnion_le_card_mul _ _ κ fun y _ ↦
      Finset.card_image_le.trans (hG'.card_filters y)).trans
      (Nat.mul_le_mul_right _ (hG'.card_ball x _)))

/-- The number `2 + 4κ(κ² + 1) + κ`, by which the radius of the light cone of `τ + 1` sweeps grows
with `τ + 1`. -/
def radiusRate (κ : ℕ) : ℕ := 2 + 4 * κ * (κ * κ + 1) + κ

variable (G S T κ b) in
/-- A bound of the influence of the block `k` on observables on the set `Z`: the influence at each
number `τ` of sweeps for which the light cone of `τ + 1` sweeps meets `Z`, and that at `L`. -/
def farInfluence (μ : ReflectionMethod) (J : ℕ) (q₀ g : ℝ) (Z : Finset V) (s L : ℕ)
    (k : Fin K) : ℝ :=
  (∑ τ ∈ (Finset.Ico s L).filter fun τ ↦
    ¬ Disjoint (nearRegion G S T (blockSupport S b k) (sweepRadius κ (τ + 1))) Z,
      influence μ J q₀ g κ τ) +
      influence μ J q₀ g κ L

omit [Fintype V] in
theorem farInfluence_nonneg (μ : ReflectionMethod) (J : ℕ) (q₀ : ℝ) {g : ℝ} (hg : 0 ≤ g)
    (Z : Finset V) (s L : ℕ) (k : Fin K) : 0 ≤ farInfluence S T G κ b μ J q₀ g Z s L k :=
  add_nonneg (Finset.sum_nonneg fun τ _ ↦ influence_nonneg μ J q₀ hg κ τ)
    (influence_nonneg _ _ _ hg _ _)

omit [Fintype V] in
/-- There is a number `τ ≥ s` of sweeps whose light cone does not meet `Z`, unless `τ = s`, with an
influence of at most `farInfluence`. -/
theorem exists_influence_le (μ : ReflectionMethod) (J : ℕ) (q₀ : ℝ) {g : ℝ} (hg : 0 ≤ g)
    (Z : Finset V) {s L : ℕ} (hsL : s < L) (k : Fin K) : ∃ τ, s ≤ τ ∧
      (τ = s ∨ Disjoint (nearRegion G S T (blockSupport S b k) (sweepRadius κ τ)) Z) ∧
      influence μ J q₀ g κ τ ≤ farInfluence S T G κ b μ J q₀ g Z s L k := by
  classical
  have hinf := influence_nonneg μ J q₀ hg κ
  by_cases h : ∃ τ, τ ∈ (Finset.Ico s L).filter fun τ ↦
      ¬ Disjoint (nearRegion G S T (blockSupport S b k) (sweepRadius κ (τ + 1))) Z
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

/-- The influence of all blocks on observables on `Z`. -/
theorem sum_farInfluence_le (hG : BoundedGeometry G S T κ) (hG' : PolynomialGeometry G S κ D)
    (μ : ReflectionMethod) (J : ℕ) (q₀ : ℝ) {g : ℝ} (hg : 0 ≤ g) (Z : Finset V) (s L : ℕ) :
    ∑ k, farInfluence S T G κ b μ J q₀ g Z s L k ≤
      ((32 * J * (κ * radiusRate κ ^ D * κ) * Z.card : ℕ) : ℝ) *
        ∑ τ ∈ Finset.Ico s L, ((τ : ℝ) + 1) ^ D * sweepFactor μ q₀ g κ ^ τ +
      K * influence μ J q₀ g κ L := by
  have hcount : ∀ τ, (Finset.univ.filter fun k ↦
      ¬ Disjoint (nearRegion G S T (blockSupport S b k) (sweepRadius κ (τ + 1))) Z).card ≤
        (κ * radiusRate κ ^ D * κ) * Z.card * (τ + 1) ^ D := fun τ ↦ by
    refine (card_meeting_le hG hG' Z _).trans ?_
    have h5 : sweepRadius κ (τ + 1) + κ + 1 ≤ radiusRate κ * (τ + 1) := by
      have : radiusRate κ * (τ + 1) = sweepRadius κ (τ + 1) + κ + 1 +
          (κ * τ + 2 * τ) := by
        simp only [radiusRate, sweepRadius]; ring
      omega
    calc _ ≤ Z.card * (κ * (radiusRate κ * (τ + 1)) ^ D * κ) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  calc ∑ k, farInfluence S T G κ b μ J q₀ g Z s L k =
        (∑ τ ∈ Finset.Ico s L, ((Finset.univ.filter fun k ↦
          ¬ Disjoint (nearRegion G S T (blockSupport S b k) (sweepRadius κ (τ + 1))) Z).card : ℝ) *
            influence μ J q₀ g κ τ) + K * influence μ J q₀ g κ L := by
        simp only [farInfluence, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ τ ∈ Finset.Ico s L, (((κ * radiusRate κ ^ D * κ) * Z.card * (τ + 1) ^ D : ℕ) : ℝ) *
          influence μ J q₀ g κ τ) + K * influence μ J q₀ g κ L := by
        gcongr with τ _
        · exact influence_nonneg _ _ _ hg _ _
        · exact hcount τ
    _ = _ := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [influence]; push_cast; ring

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The influence at a large number of sweeps is negligible. -/
theorem exists_mul_influence_le (μ : ReflectionMethod) {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (J κ K s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, s < L ∧ K * influence μ J q₀ (q₀ ^ 2 * δ) κ L ≤ ε := by
  obtain ⟨c, hc, -, hθc⟩ := exists_sweepFactor_le μ hq0 hq κ
  have hθ1 : sweepFactor μ q₀ (q₀ ^ 2 * δ) κ < 1 :=
    (hθc hδ hδ1).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc (μ.rate_pos hδ))))
  have h5 : Filter.Tendsto (fun L ↦ K * influence μ J q₀ (q₀ ^ 2 * δ) κ L) Filter.atTop
      (nhds 0) := by
    have h6 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sweepFactor_nonneg μ q₀ (g := q₀ ^ 2 * δ) (by positivity) κ) hθ1).const_mul
      (K * (32 * J) : ℝ)
    rw [mul_zero] at h6
    refine h6.congr fun L ↦ ?_
    rw [influence]; ring
  obtain ⟨L, h6, h7⟩ := ((h5.eventually (gt_mem_nhds hε)).and
    (Filter.eventually_gt_atTop s)).exists
  exact ⟨L, h7, h6.le⟩

omit [Fintype V] in
theorem nearRegion_sweepRadius_mono {τ τ' : ℕ} (h : τ ≤ τ') (Z : Finset V) :
    nearRegion G S T Z (sweepRadius κ τ) ⊆ nearRegion G S T Z (sweepRadius κ τ') :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (nearTerms_mono Z (by
    have : sweepRadius κ τ ≤ sweepRadius κ τ' := by unfold sweepRadius; gcongr
    exact_mod_cast this))

end Counting

/-- **The local expectation values of a schedule.** Let the light cones of the blocks have diameter
at most `a`. The observables on `n` sites have backward light cones of radius `χ a`. If the
influence of all blocks on these light cones is at most `ε`, the circuits of the schedule give all
expectation values on `n` sites up to `ε`. -/
theorem exists_local_preparation_of_schedule (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) (κ D c : ℕ) {d : ℕ} (hd : 1 ≤ d) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N K : ℕ} {S : Fin N → Finset V} {T : E → Finset V} {G : SimpleGraph V}
      (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ v, Fintype.card (X v) ≤ d)
      {Q : CommutingFilters X S} (_ : Q.IsBounded q₀)
      {P : Interaction X T} (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      {Ω : EuclideanSpace ℂ (Config X)} (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      {δ : ℝ} (_ : 0 < δ) (_ : δ ≤ 1) {J : ℕ}
      {b : Fin N → Fin K} {M : Fin K → ℕ} {s χ : ℕ} {col : Fin K → ℕ}
      (_ : IsSchedule Q P Ω G κ (q₀ ^ 2 * δ) J b M s χ col) (_ : 1 ≤ s)
      (_ : ∀ k, M k ≤ c * (s + 1) ^ D)
      {Λ : ℝ} (_ : 1 ≤ Λ) (_ : (s : ℝ) + 1 ≤ C₁ * Λ) {B : ℝ} (_ : ((∑ k, M k : ℕ) : ℝ) ≤ B)
      {a : ℕ} (_ : ∀ k, ∀ x ∈ nearRegion G S T (blockSupport S b k) (sweepRadius κ s),
        ∀ y ∈ nearRegion G S T (blockSupport S b k) (sweepRadius κ s), G.edist x y ≤ a)
      {n : ℕ} {ε : ℝ} (_ : 0 < ε)
      (_ : ∀ L, 2 * ((32 * J * (κ * radiusRate κ ^ D * κ) *
          (n * (κ * (χ * a + 1) ^ D)) : ℕ) : ℝ) *
        ∑ t ∈ Finset.Ico s L, ((t : ℝ) + 1) ^ D * sweepFactor m q₀ (q₀ ^ 2 * δ) κ ^ t ≤ ε),
      IsLocallyPreparedWithin Ω (Q.filteredState Ω) n ε (C * m.qubits Λ B K)
        (C * (χ * (J * (Λ * m.testFactor Λ)))) (C * (J * (Λ * B))) := by
  obtain ⟨C, hC, h⟩ := exists_circuit_of_schedule m hq κ D c hd hC₁
  refine ⟨C, hC, ?_⟩
  intro V E _ _ _ X _ _ N K S T G hG hG' hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 J b M s χ col hsch hs
    hM Λ hΛ hsΛ B hB a hdiam n ε hε hsmall
  have hΩ0 : Ω ≠ 0 := by rintro rfl; simp at hΩ
  have hg : 0 < q₀ ^ 2 * δ := by positivity
  obtain ⟨A, _, _, own, t, l, U, h1, h2, h3, hcirc, hU⟩ :=
    h hG hX hQ hP hP1 hΩ0 hker hg hsch hs hM hΛ hsΛ hB
  choose hU1 hU2 μ hμ hUx using hU
  refine ⟨A, inferInstance, inferInstance, t, l, stepProduct U K, h1, h2, h3, hcirc, ?_⟩
  intro R hR O hO
  let ψ : ℕ → EuclideanSpace ℂ (Config X) := fun k ↦ stateAt Q Ω (blockStage b k)
  have hψ0 : ψ 0 = Ω := stateAt_blockStage_zero Q b hΩ
  have hψK : ψ K = Q.filteredState Ω := stateAt_blockStage_self Q b Ω
  obtain ⟨L, hsL, hL⟩ := exists_mul_influence_le m hq0 hq hδ hδ1 J κ K s (half_pos hε)
  set Z := neighbourhood G R (χ * a)
  set f := farInfluence S T G κ b m J q₀ (q₀ ^ 2 * δ) Z s L
  have hf : ∀ k : Fin K, (∃ μ : ℂ, ‖μ‖ = 1 ∧
        2 * ‖toEuclideanCLM (𝕜 := ℂ) (U k) (addZeros X _ (ψ k)) -
          μ • addZeros X _ (ψ (k + 1))‖ ≤ f k) ∨
      (Disjoint (nearRegion G S T (blockSupport S b k) (sweepRadius κ s)) Z ∧
        ∀ O ∈ supportedOperators X Z,
          ‖⟪ψ k, toEuclideanCLM (𝕜 := ℂ) O (ψ k)⟫_ℂ -
            ⟪ψ (k + 1), toEuclideanCLM (𝕜 := ℂ) O (ψ (k + 1))⟫_ℂ‖ ≤ f k * ‖O‖) := by
    intro k
    obtain ⟨τ, hsτ, h | hd, hle⟩ := exists_influence_le (G := G) (S := S) (T := T) (κ := κ) (b := b)
      m J q₀ hg.le Z hsL k
    · refine .inl ⟨μ k, hμ k, (mul_le_mul_of_nonneg_left (hUx k) zero_le_two).trans ?_⟩
      rw [h] at hle
      exact hle
    · exact .inr ⟨hd.mono_left (nearRegion_sweepRadius_mono hsτ _), fun O hO ↦
        (norm_expectation_switch_sub_le hQ hq m hG hP hP1 hΩ0 hker hg (hsch.switch k)
          (hs.trans hsτ) hd hO).trans (by gcongr)⟩
  have herr := norm_expectation_stepProduct_sub_le hdiam hsch.monotone hsch.lt hsch.disjoint own
    hU1 hU2 (ψ := ψ) (fun k ↦ filteredState_norm _ hΩ0) (R := R) (t := f)
    (farInfluence_nonneg m J q₀ hg.le Z s L) hf hO
  rw [hψ0, hψK] at herr
  refine herr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hZ : Z.card ≤ n * (κ * (χ * a + 1) ^ D) :=
    (card_neighbourhood_le hG' R _).trans (Nat.mul_le_mul_right _ hR)
  have hsum0 : 0 ≤ ∑ τ ∈ Finset.Ico s L,
      ((τ : ℝ) + 1) ^ D * sweepFactor m q₀ (q₀ ^ 2 * δ) κ ^ τ :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity)
      (pow_nonneg (sweepFactor_nonneg _ _ hg.le _) _)
  have h5 : ((32 * J * (κ * radiusRate κ ^ D * κ) * Z.card : ℕ) : ℝ) ≤
      (32 * J * (κ * radiusRate κ ^ D * κ) * (n * (κ * (χ * a + 1) ^ D)) : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left _ hZ
  have h6 := mul_le_mul_of_nonneg_right h5 hsum0
  have h7 := hsmall L
  have h8 := sum_farInfluence_le hG hG' (b := b) m J q₀ hg.le Z s L
  linarith

end TNLean.PEPS.CommutingFilters
