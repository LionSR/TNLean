/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.BlockPreparation
public import TNLean.PEPS.ParentHamiltonian.Filtered.LocalPreparation

/-!
# Injective PEPS and Gibbs states by blocks

The preparation by blocks of the size of the light cone for the states of Ge, Molnár and Cirac,
arXiv:1508.00570v2: filtered Bell pairs, injective PEPS, and Gibbs states of commuting Hamiltonians.
If the parent Hamiltonians for all values of the filters have the gap `δ`, the depth is
`O(√(Λ^D/δ) Λ)` in place of `O(Λ^{D+1})`, both for the state and, with `Λ` independent of the number
of filters, for all expectation values on a given number of sites. For filters near the identity,
and thus for Gibbs states at high temperature, no gap is assumed and the depth is `O(Λ^{D/2+1})`,
where `Λ` is the logarithm of the number of terms divided by the error. These statements extend the
source and are not contained in it.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS

namespace CommutingFilters

open Bell

/-- The costs for the gap `1/2`. -/
private theorem exists_costs_half (m : ReflectionMethod) (D : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {Λ : ℝ},
      Λ = 1 + Real.log (n / ε) → ∀ N : ℕ,
      let y := (1 + Real.log (n / (1 / 2 * ε))) / m.rate (1 / 2)
      C * N * y ≤ C' * N * Λ ∧
      C * √(y ^ D / (1 / 2)) * y * m.testFactor y ≤ C' * √(Λ ^ D) * Λ * m.testFactor Λ ∧
      C * N * √(y ^ D / (1 / 2)) * y ≤ C' * N * √(Λ ^ D) * Λ := by
  set r := √(2 * 4 ^ D)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr
    (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by norm_num)))
  refine ⟨C * r * 12, by positivity, ?_⟩
  intro n hn ε hε hε1 Λ hΛ N y
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (n / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hn'))
  have hΛ1 : 1 ≤ Λ := by linarith
  have hr0 := m.rate_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have hr2 := m.le_rate (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hr1 := m.rate_le_one (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have h0 : Real.log (n / (1 / 2 * ε)) = Real.log 2 + Real.log (n / ε) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; field_simp
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hl3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h1 : 1 ≤ y := (one_le_div hr0).mpr (by linarith)
  have h2 : y ≤ 4 * Λ := by rw [div_le_iff₀ hr0]; nlinarith
  have ht := m.one_le_testFactor hΛ1
  have ht1 := m.testFactor_four_le hΛ1 h1 h2
  have ht0 := zero_le_one.trans (m.one_le_testFactor h1)
  have hs : √(y ^ D / (1 / 2)) ≤ r * √(Λ ^ D) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc y ^ D / (1 / 2) = 2 * y ^ D := by ring
      _ ≤ 2 * (4 * Λ) ^ D := by gcongr
      _ = _ := by rw [mul_pow]; ring
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ C * N * (4 * Λ) := by gcongr
      _ = C * 1 * 4 * N * Λ := by ring
      _ ≤ _ := by gcongr; norm_num
  · calc _ ≤ C * (r * √(Λ ^ D)) * (4 * Λ) * (3 * m.testFactor Λ) := by gcongr
      _ = _ := by ring
  · calc _ ≤ C * N * (r * √(Λ ^ D)) * (4 * Λ) := by gcongr
      _ = C * r * 4 * N * √(Λ ^ D) * Λ := by ring
      _ ≤ _ := by gcongr; norm_num

/-- **Filtered Bell pairs by blocks**: depth `O(√(Λ^D/δ) Λ)` with `O(N √(Λ^D/δ) Λ)` gates and `O(N
Λ)` ancilla qubits, `Λ = (1 + log(N/(δ ε))) / r(δ)`, up to the factor `1 + log Λ` in the depth for a
quantum walk, with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent Hamiltonians for
all values of the filters have the gap `δ`. -/
theorem exists_block_bell_preparation (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)} (_ : 1 ≤ N)
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D) (_ : IsDoubling G κ)
      (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ u, IsGapped
        ((Q.interpolate u).parent (constraints E Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (N / (δ * ε))) / m.rate δ),
      IsPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) ε (C * N * Λ)
        (C * √(Λ ^ D / δ) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D / δ) * Λ) := by
  obtain ⟨C, hC, h⟩ := exists_block_preparation m hq0 hq κ D
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro E _ _ N S hN G hG hG' hκ hS Q hQ δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  exact h hN G hG hG' hκ hS (fun _ ↦ (Fintype.card_fin d).le) Q hQ (constraints E Empty d)
    constraints_positive constraints_norm_le (bellState E d) bellState_norm
    constraints_kernel_eq_span δ hδ hδ1 hgap ε hε hε1 Λ hΛ

/-- **Local expectation values for filtered Bell pairs by blocks**: all expectation values on at
most `n` sites up to `ε ‖O‖` in a depth independent of the number of filters, `Λ = (1 + log(n/(δ
ε))) / r(δ)`, with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent Hamiltonians for
all values of the filters have the gap `δ`. -/
theorem exists_local_block_bell_preparation (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)}
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D) (_ : IsDoubling G κ)
      (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ u, IsGapped
        ((Q.interpolate u).parent (constraints E Empty d)).hamiltonian 0 δ)
      (n : ℕ) (_ : 1 ≤ n) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (n / (δ * ε))) / m.rate δ),
      IsLocallyPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) n ε (C * N * Λ)
        (C * √(Λ ^ D / δ) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D / δ) * Λ) := by
  obtain ⟨C, hC, h⟩ := exists_local_block_preparation m hq0 hq κ D
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro E _ _ N S G hG hG' hκ hS Q hQ δ hδ hδ1 hgap n hn ε hε hε1 Λ hΛ
  exact h G hG hG' hκ hS (fun _ ↦ (Fintype.card_fin d).le) Q hQ (constraints E Empty d)
    constraints_positive constraints_norm_le (bellState E d) bellState_norm
    constraints_kernel_eq_span δ hδ hδ1 hgap n hn ε hε hε1 Λ hΛ

/-- **Filters near the identity.** There is a bound `q₁ < 1` that depends only on the geometry, such
that Bell pairs with commuting filters `q₁ ≤ Q_i ≤ 1` are prepared in depth `O(Λ^{D/2+1})` with `O(N
Λ^{D/2+1})` gates and `O(N Λ)` ancilla qubits, `Λ = 1 + log(N/ε)`, up to the factor `1 + log Λ` in
the depth for a quantum walk. No gap is assumed. -/
theorem exists_block_bell_preparation_near_one (κ D : ℕ) {d : ℕ} [NeZero d] :
    ∃ q₁ : ℝ, 0 < q₁ ∧ q₁ < 1 ∧ ∀ m : ReflectionMethod, ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)} (_ : 1 ≤ N)
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D) (_ : IsDoubling G κ)
      (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₁)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = 1 + Real.log (N / ε)),
      IsPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) ε (C * N * Λ)
        (C * √(Λ ^ D) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D) * Λ) := by
  obtain ⟨q₁, hq₁, hq₁1, hgap⟩ := exists_isGapped_of_isBounded κ D (d := d)
  refine ⟨q₁, hq₁, hq₁1, fun m ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := exists_block_bell_preparation m hq₁ hq₁1.le κ D (d := d)
  obtain ⟨C', hC', hcost⟩ := exists_costs_half m D hC
  refine ⟨C', hC', ?_⟩
  intro E _ _ N S hN G hG hG' hκ hS Q hQ ε hε hε1 Λ hΛ
  obtain ⟨h1, h2, h3⟩ := hcost hN hε hε1 hΛ N
  exact (h hN G hG hG' hκ hS Q hQ (1 / 2) one_half_pos (by norm_num) (hgap G hG hG' Q hQ)
    ε hε hε1 _ rfl).mono h1 h2 h3

/-- **Local expectation values for filters near the identity.** For commuting filters `q₁ ≤ Q_i ≤ 1`
as in the preparation of the state, one circuit of depth `O(Λ^{D/2+1})`, `Λ = 1 + log(n/ε)`, up to
the factor `1 + log Λ` for a quantum walk, gives all expectation values on at most `n` sites up to
`ε ‖O‖`. No gap is assumed, and the depth does not depend on the number of filters. -/
theorem exists_local_block_bell_preparation_near_one (κ D : ℕ) {d : ℕ} [NeZero d] :
    ∃ q₁ : ℝ, 0 < q₁ ∧ q₁ < 1 ∧ ∀ m : ReflectionMethod, ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)}
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D) (_ : IsDoubling G κ)
      (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₁)
      (n : ℕ) (_ : 1 ≤ n) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = 1 + Real.log (n / ε)),
      IsLocallyPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) n ε (C * N * Λ)
        (C * √(Λ ^ D) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D) * Λ) := by
  obtain ⟨q₁, hq₁, hq₁1, hgap⟩ := exists_isGapped_of_isBounded κ D (d := d)
  refine ⟨q₁, hq₁, hq₁1, fun m ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := exists_local_block_bell_preparation m hq₁ hq₁1.le κ D (d := d)
  obtain ⟨C', hC', hcost⟩ := exists_costs_half m D hC
  refine ⟨C', hC', ?_⟩
  intro E _ _ N S G hG hG' hκ hS Q hQ n hn ε hε hε1 Λ hΛ
  obtain ⟨h1, h2, h3⟩ := hcost hn hε hε1 hΛ N
  exact (h G hG hG' hκ hS Q hQ (1 / 2) one_half_pos (by norm_num) (hgap G hG hG' Q hQ)
    n hn ε hε hε1 _ rfl).mono h1 h2 h3

end CommutingFilters

namespace VertexBell

open CommutingFilters

/-- **Injective PEPS by blocks**: depth `O(√(Λ^D/δ) Λ)` with `O(N √(Λ^D/δ) Λ)` gates and `O(N Λ)`
ancilla qubits, `Λ = (1 + log(N/(δ ε))) / r(δ)`, up to the factor `1 + log Λ` in the depth for a
quantum walk, with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent Hamiltonians for
all values of the filters have the gap `δ`. This extends Eqs. (1) and (2) of arXiv:1508.00570v2. -/
theorem exists_block_preparation (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq1 : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
      (_ : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) (_ : IsDoubling Γ κ) (A : Tensor Γ d)
      (hA : IsVertexInjective A) (_ : ∀ e, 0 < A.bondDim e)
      (_ : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) {N : ℕ} (_ : 1 ≤ N) (σ : Fin N ≃ V)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ u, IsGapped (((filters A hA σ).interpolate u).parent
        (constraints A)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (N / (δ * ε))) / m.rate δ),
      ∃ φ, embedding A φ = ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A ∧
        IsPreparedWithin (bellState A) φ ε (C * N * Λ)
          (C * √(Λ ^ D / δ) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D / δ) * Λ) := by
  obtain ⟨C, hC, h⟩ := CommutingFilters.exists_block_preparation m hq0 hq1
    (κ * 2 ^ D + 2) D (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro V _ _ Γ _ hball hκ A hA hD hq N hN σ δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  exact ⟨_, embedding_filteredState A hA σ hD, h hN Γ (boundedGeometry σ hball)
    (polynomialGeometry σ hball) (hκ.mono ((Nat.le_mul_of_pos_right κ (by positivity)).trans
      (Nat.le_add_right _ _))) (fun n x hx y hy ↦ by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, SimpleGraph.edist_self]
      exact zero_le) (Polar.virtual_dimension_le A hA) _
    (filters_isBounded A hA σ hq0 hq) (constraints A) (constraints_positive A)
    (constraints_norm_le A) (bellState A) (bellState_norm A hD) (constraints_kernel_eq_span A hD)
    δ hδ hδ1 hgap ε hε hε1 Λ hΛ⟩

/-- **Local expectation values for injective PEPS by blocks**: all expectation values on at most `n`
sites up to `ε ‖O‖` in a depth independent of the number of vertices, `Λ = (1 + log(n/(δ ε))) /
r(δ)`, with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent Hamiltonians for all
values of the filters have the gap `δ`. -/
theorem exists_local_block_preparation (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq1 : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
      (_ : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) (_ : IsDoubling Γ κ) (A : Tensor Γ d)
      (hA : IsVertexInjective A) (_ : ∀ e, 0 < A.bondDim e)
      (_ : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) {N : ℕ} (σ : Fin N ≃ V)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ u, IsGapped (((filters A hA σ).interpolate u).parent
        (constraints A)).hamiltonian 0 δ)
      (n : ℕ) (_ : 1 ≤ n) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (n / (δ * ε))) / m.rate δ),
      ∃ φ, embedding A φ = ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A ∧
        IsLocallyPreparedWithin (bellState A) φ n ε (C * N * Λ)
          (C * √(Λ ^ D / δ) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D / δ) * Λ) := by
  obtain ⟨C, hC, h⟩ := CommutingFilters.exists_local_block_preparation m hq0 hq1
    (κ * 2 ^ D + 2) D (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro V _ _ Γ _ hball hκ A hA hD hq N σ δ hδ hδ1 hgap n hn ε hε hε1 Λ hΛ
  exact ⟨_, embedding_filteredState A hA σ hD, h Γ (boundedGeometry σ hball)
    (polynomialGeometry σ hball) (hκ.mono ((Nat.le_mul_of_pos_right κ (by positivity)).trans
      (Nat.le_add_right _ _))) (fun n x hx y hy ↦ by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, SimpleGraph.edist_self]
      exact zero_le) (Polar.virtual_dimension_le A hA) _
    (filters_isBounded A hA σ hq0 hq) (constraints A) (constraints_positive A)
    (constraints_norm_le A) (bellState A) (bellState_norm A hD) (constraints_kernel_eq_span A hD)
    δ hδ hδ1 hgap n hn ε hε hε1 Λ hΛ⟩

end VertexBell

namespace Gibbs

open CommutingFilters Bell

/-- **Gibbs states of commuting Hamiltonians by blocks**: depth `O(√(Λ^D/δ) Λ)` with `O(N √(Λ^D/δ)
Λ)` gates and `O(N Λ)` ancilla qubits, `Λ = (1 + log(N/(δ ε))) / r(δ)`, up to the factor `1 + log Λ`
in the depth for a quantum walk, with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent
Hamiltonians for all values of the filters have the gap `δ`. This extends Eqs. (1) and (2) of
arXiv:1508.00570v2. -/
theorem exists_block_preparation (m : ReflectionMethod) {β : ℝ} (hβ : 0 ≤ β)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D) (_ : IsDoubling G κ)
      (_ : ∀ n, ∀ x ∈ (S n).map (systemSite V), ∀ y ∈ (S n).map (systemSite V), G.edist x y ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ u, IsGapped (((filters β Φ hΦ hc).interpolate u).parent
        (constraints V Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (N / (δ * ε))) / m.rate δ),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε (C * N * Λ)
          (C * √(Λ ^ D / δ) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D / δ) * Λ) := by
  obtain ⟨C, hC, h⟩ := exists_block_bell_preparation m (Real.exp_pos (-β))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)) κ D (d := d)
  refine ⟨C, hC, ?_⟩
  intro V _ _ N S hN G hG hG' hκ hS Φ hΦ hΦ1 hc δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  exact ⟨_, systemMarginal_filteredState hΦ hc, h hN G hG hG' hκ hS _
    (filters_isBounded hΦ hc hβ hΦ1) δ hδ hδ1 hgap ε hε hε1 Λ hΛ⟩

/-- **Local expectation values for Gibbs states by blocks**: all expectation values on at most `n`
sites up to `ε ‖O‖` in a depth independent of the number of terms, `Λ = (1 + log(n/(δ ε))) / r(δ)`,
with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent Hamiltonians for all values of
the filters have the gap `δ`. -/
theorem exists_local_block_preparation (m : ReflectionMethod) {β : ℝ} (hβ : 0 ≤ β)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V}
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D) (_ : IsDoubling G κ)
      (_ : ∀ n, ∀ x ∈ (S n).map (systemSite V), ∀ y ∈ (S n).map (systemSite V), G.edist x y ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ u, IsGapped (((filters β Φ hΦ hc).interpolate u).parent
        (constraints V Empty d)).hamiltonian 0 δ)
      (n : ℕ) (_ : 1 ≤ n) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (n / (δ * ε))) / m.rate δ),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsLocallyPreparedWithin (bellState V d) φ n ε (C * N * Λ)
          (C * √(Λ ^ D / δ) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D / δ) * Λ) := by
  obtain ⟨C, hC, h⟩ := exists_local_block_bell_preparation m (Real.exp_pos (-β))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)) κ D (d := d)
  refine ⟨C, hC, ?_⟩
  intro V _ _ N S G hG hG' hκ hS Φ hΦ hΦ1 hc δ hδ hδ1 hgap n hn ε hε hε1 Λ hΛ
  exact ⟨_, systemMarginal_filteredState hΦ hc, h G hG hG' hκ hS _
    (filters_isBounded hΦ hc hβ hΦ1) δ hδ hδ1 hgap n hn ε hε hε1 Λ hΛ⟩

/-- **Gibbs states at high temperature by blocks.** If `β` is below a constant that depends only on
the geometry, a purification of the Gibbs state of `N` commuting terms of norm at most `1` is
prepared in depth `O(Λ^{D/2+1})` with `O(N Λ^{D/2+1})` gates and `O(N Λ)` ancilla qubits, `Λ = 1 +
log(N/ε)`, up to the factor `1 + log Λ` in the depth for a quantum walk. No gap is assumed. This
strengthens the footnote on thermal states of arXiv:1508.00570v2. -/
theorem exists_block_preparation_highTemperature (κ D : ℕ) {d : ℕ} [NeZero d] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ m : ReflectionMethod, ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D) (_ : IsDoubling G κ)
      (_ : ∀ n, ∀ x ∈ (S n).map (systemSite V), ∀ y ∈ (S n).map (systemSite V), G.edist x y ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (_ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (_ : ∀ i j, Commute (Φ.term i) (Φ.term j))
      {β : ℝ} (_ : 0 ≤ β) (_ : β ≤ β₀)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = 1 + Real.log (N / ε)),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε (C * N * Λ)
          (C * √(Λ ^ D) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D) * Λ) := by
  obtain ⟨q₁, hq₁, hq₁1, h⟩ := exists_block_bell_preparation_near_one κ D (d := d)
  refine ⟨-Real.log q₁, neg_pos.mpr (Real.log_neg hq₁ hq₁1), fun m ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h m
  refine ⟨C, hC, ?_⟩
  intro V _ _ N S hN G hG hG' hκ hS Φ hΦ hΦ1 hc β hβ hβ0 ε hε hε1 Λ hΛ
  refine ⟨_, systemMarginal_filteredState hΦ hc, h hN G hG hG' hκ hS _
    ((filters_isBounded hΦ hc hβ hΦ1).of_le hq₁ ?_) ε hε hε1 Λ hΛ⟩
  rw [← Real.log_le_iff_le_exp hq₁]; linarith

/-- **Local expectation values at high temperature by blocks.** If `β` is below a constant that
depends only on the geometry, one circuit of depth `O(Λ^{D/2+1})`, `Λ = 1 + log(n/ε)`, up to the
factor `1 + log Λ` for a quantum walk, gives all expectation values on at most `n` sites in a
purification of the Gibbs state up to `ε ‖O‖`. No gap is assumed, and neither the depth nor the
constants depend on the number of terms. -/
theorem exists_local_block_preparation_highTemperature (κ D : ℕ) {d : ℕ} [NeZero d] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ m : ReflectionMethod, ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V}
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D) (_ : IsDoubling G κ)
      (_ : ∀ n, ∀ x ∈ (S n).map (systemSite V), ∀ y ∈ (S n).map (systemSite V), G.edist x y ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (_ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (_ : ∀ i j, Commute (Φ.term i) (Φ.term j))
      {β : ℝ} (_ : 0 ≤ β) (_ : β ≤ β₀)
      (n : ℕ) (_ : 1 ≤ n) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = 1 + Real.log (n / ε)),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsLocallyPreparedWithin (bellState V d) φ n ε (C * N * Λ)
          (C * √(Λ ^ D) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D) * Λ) := by
  obtain ⟨q₁, hq₁, hq₁1, h⟩ := exists_local_block_bell_preparation_near_one κ D (d := d)
  refine ⟨-Real.log q₁, neg_pos.mpr (Real.log_neg hq₁ hq₁1), fun m ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h m
  refine ⟨C, hC, ?_⟩
  intro V _ _ N S G hG hG' hκ hS Φ hΦ hΦ1 hc β hβ hβ0 n hn ε hε hε1 Λ hΛ
  refine ⟨_, systemMarginal_filteredState hΦ hc, h G hG hG' hκ hS _
    ((filters_isBounded hΦ hc hβ hΦ1).of_le hq₁ ?_) n hn ε hε hε1 Λ hΛ⟩
  rw [← Real.log_le_iff_le_exp hq₁]; linarith

end Gibbs

end TNLean.PEPS
