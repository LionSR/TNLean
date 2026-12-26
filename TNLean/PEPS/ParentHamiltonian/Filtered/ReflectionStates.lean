/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitInjective
public import TNLean.PEPS.ParentHamiltonian.Filtered.HighTemperature
public import TNLean.PEPS.ParentHamiltonian.Filtered.ReflectionPreparation

/-!
# Injective PEPS and Gibbs states with explicit exponents

The bounds of `ReflectionPreparation.lean` for the states of Ge, Molnár and Cirac,
arXiv:1508.00570v2: filtered Bell pairs (Eq. (3)), injective PEPS, and Gibbs states of commuting
Hamiltonians (Eq. (4)). With `Λ = (1 + log(N/ε)) / δ` the number of gates is `O(N Λ^{D+1})` and the
depth is `O(Λ^{D+1})`. If the reflections are done by a quantum walk, the same bounds hold with
`Λ = (1 + log(N/ε)) / √δ`, up to a factor `1 + log Λ` in the depth. For Gibbs states at high
temperature no gap is assumed and `Λ = 1 + log(N/ε)`. These statements strengthen those of the
source and are not stated there.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS

namespace CommutingFilters

open Bell

/-- **Gate count for filtered Bell pairs with an explicit exponent**: `O(N Λ^{D+1})` gates in depth
`O(N Λ)`, `Λ = (1 + log(N/ε)) / r(δ)` with the rate `r(δ) = δ` or `√δ` of the reflections, if the
parent Hamiltonians of the first `n` filters have the gap `δ` for `1 ≤ n < N`. This strengthens Eq.
(1) of arXiv:1508.00570v2. -/
theorem exists_reflection_bell_preparation_gateCount (m : ReflectionMethod) {q₀ : ℝ}
    (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)} (_ : 1 ≤ N)
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ n, 1 ≤ n → n < N → IsGapped
        ((Q.interpolate (prefixStage N n)).parent (constraints E Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = (1 + Real.log (N / ε)) / m.rate δ),
      IsPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) ε
        (C * N * Λ ^ m.qubitExponent D) (C * N * Λ * m.testFactor Λ)
        (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_reflection_preparation_gateCount m hq0 hq κ D
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro E _ _ N S hN G hG hG' Q hQ δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  refine h hN G hG hG' (fun _ ↦ (Fintype.card_fin d).le) Q hQ (constraints E Empty d)
    constraints_positive constraints_norm_le (bellState E d) bellState_norm
    constraints_kernel_eq_span δ hδ hδ1 (fun n hn ↦ ?_) ε hε hε1 Λ hΛ
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact Q.bell_isGapped_unfiltered.mono hδ1
  · exact hgap n hn0 hn

/-- **Gate count and depth for filtered Bell pairs with explicit exponents**: depth `O(Λ^{D+1})`
with `O(N Λ^{D+1})` gates, `Λ = (1 + log(N/ε)) / r(δ)` with the rate `r(δ) = δ` or `√δ` of the
reflections, if the parent Hamiltonians of all nonempty sets of filters have the gap `δ`. This
strengthens Eqs. (1) and (2) of arXiv:1508.00570v2. -/
theorem exists_reflection_bell_preparation_depth (m : ReflectionMethod) {q₀ : ℝ}
    (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)} (_ : 1 ≤ N)
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped
        ((Q.interpolate (onFilters s)).parent (constraints E Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = (1 + Real.log (N / ε)) / m.rate δ),
      IsPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) ε
        (C * N * Λ ^ m.qubitExponent D) (C * Λ ^ (D + 1) * m.testFactor Λ)
        (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_reflection_preparation_depth m hq0 hq κ D
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro E _ _ N S hN G hG hG' Q hQ δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  refine h hN G hG hG' (fun _ ↦ (Fintype.card_fin d).le) Q hQ (constraints E Empty d)
    constraints_positive constraints_norm_le (bellState E d) bellState_norm
    constraints_kernel_eq_span δ hδ hδ1 (fun s ↦ ?_) ε hε hε1 Λ hΛ
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [onFilters_empty]
    exact Q.bell_isGapped_unfiltered.mono hδ1
  · exact hgap s hs

end CommutingFilters

namespace VertexBell

open CommutingFilters

/-- **Gate count for injective PEPS with an explicit exponent**: `O(N Λ^{D+1})` gates in depth `O(N
Λ)`, `Λ = (1 + log(N/ε)) / r(δ)` with the rate `r(δ) = δ` or `√δ` of the reflections. This
strengthens Eq. (1) of arXiv:1508.00570v2. -/
theorem exists_reflection_preparation_gateCount (m : ReflectionMethod) {q₀ : ℝ}
    (hq0 : 0 < q₀) (hq1 : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
      (_ : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) (A : Tensor Γ d)
      (hA : IsVertexInjective A) (_ : ∀ e, 0 < A.bondDim e)
      (_ : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) {N : ℕ} (_ : 1 ≤ N) (σ : Fin N ≃ V)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ n, 1 ≤ n → n < N → IsGapped (((filters A hA σ).interpolate
        (prefixStage N n)).parent (constraints A)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = (1 + Real.log (N / ε)) / m.rate δ),
      ∃ φ, embedding A φ = ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A ∧
        IsPreparedWithin (bellState A) φ ε
          (C * N * Λ ^ m.qubitExponent D) (C * N * Λ * m.testFactor Λ)
          (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := CommutingFilters.exists_reflection_preparation_gateCount m hq0 hq1
    (κ * 2 ^ D + 2) D (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro V _ _ Γ _ hball A hA hD hq N hN σ δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  refine ⟨_, embedding_filteredState A hA σ hD, h hN Γ (boundedGeometry σ hball)
    (polynomialGeometry σ hball) (Polar.virtual_dimension_le A hA) _
    (filters_isBounded A hA σ hq0 hq) (constraints A) (constraints_positive A)
    (constraints_norm_le A) (bellState A) (bellState_norm A hD) (constraints_kernel_eq_span A hD)
    δ hδ hδ1 (fun n hn ↦ ?_) ε hε hε1 Λ hΛ⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have h1 : (((filters A hA σ).interpolate (prefixStage N 0)).parent
        (constraints A)).hamiltonian = (constraints A).hamiltonian :=
      Finset.sum_congr rfl fun e _ ↦ parent_prefixStage_zero _ _ e
    rw [h1]
    exact (isGapped_sum A hD).mono hδ1
  · exact hgap n hn0 hn

/-- **Gate count and depth for injective PEPS with explicit exponents**: depth `O(Λ^{D+1})` with
`O(N Λ^{D+1})` gates, `Λ = (1 + log(N/ε)) / r(δ)` with the rate `r(δ) = δ` or `√δ` of the
reflections. This strengthens Eqs. (1) and (2) of arXiv:1508.00570v2. -/
theorem exists_reflection_preparation_depth (m : ReflectionMethod) {q₀ : ℝ}
    (hq0 : 0 < q₀) (hq1 : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
      (_ : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) (A : Tensor Γ d)
      (hA : IsVertexInjective A) (_ : ∀ e, 0 < A.bondDim e)
      (_ : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) {N : ℕ} (_ : 1 ≤ N) (σ : Fin N ≃ V)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped (((filters A hA σ).interpolate
        (onFilters s)).parent (constraints A)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = (1 + Real.log (N / ε)) / m.rate δ),
      ∃ φ, embedding A φ = ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A ∧
        IsPreparedWithin (bellState A) φ ε
          (C * N * Λ ^ m.qubitExponent D) (C * Λ ^ (D + 1) * m.testFactor Λ)
          (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := CommutingFilters.exists_reflection_preparation_depth m hq0 hq1
    (κ * 2 ^ D + 2) D (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro V _ _ Γ _ hball A hA hD hq N hN σ δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  refine ⟨_, embedding_filteredState A hA σ hD, h hN Γ (boundedGeometry σ hball)
    (polynomialGeometry σ hball) (Polar.virtual_dimension_le A hA) _
    (filters_isBounded A hA σ hq0 hq) (constraints A) (constraints_positive A)
    (constraints_norm_le A) (bellState A) (bellState_norm A hD) (constraints_kernel_eq_span A hD)
    δ hδ hδ1 (fun s ↦ ?_) ε hε hε1 Λ hΛ⟩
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

/-- **Gate count for Gibbs states with an explicit exponent**: `O(N Λ^{D+1})` gates in depth `O(N
Λ)`, `Λ = (1 + log(N/ε)) / r(δ)` with the rate `r(δ) = δ` or `√δ` of the reflections. This
strengthens Eq. (1) of arXiv:1508.00570v2. -/
theorem exists_reflection_preparation_gateCount (m : ReflectionMethod) {β : ℝ}
    (hβ : 0 ≤ β) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ n, 1 ≤ n → n < N → IsGapped (((filters β Φ hΦ hc).interpolate
        (prefixStage N n)).parent (constraints V Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = (1 + Real.log (N / ε)) / m.rate δ),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε
          (C * N * Λ ^ m.qubitExponent D) (C * N * Λ * m.testFactor Λ)
          (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_reflection_bell_preparation_gateCount m (Real.exp_pos (-β))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)) κ D (d := d)
  refine ⟨C, hC, ?_⟩
  intro V _ _ N S hN G hG hG' Φ hΦ hΦ1 hc δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  exact ⟨_, systemMarginal_filteredState hΦ hc,
    h hN G hG hG' _ (filters_isBounded hΦ hc hβ hΦ1) δ hδ hδ1 hgap ε hε hε1 Λ hΛ⟩

/-- **Gate count and depth for Gibbs states with explicit exponents**: depth `O(Λ^{D+1})` with `O(N
Λ^{D+1})` gates, `Λ = (1 + log(N/ε)) / r(δ)` with the rate `r(δ) = δ` or `√δ` of the reflections.
This strengthens Eqs. (1) and (2) of arXiv:1508.00570v2. -/
theorem exists_reflection_preparation_depth (m : ReflectionMethod) {β : ℝ}
    (hβ : 0 ≤ β) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped (((filters β Φ hΦ hc).interpolate
        (onFilters s)).parent (constraints V Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = (1 + Real.log (N / ε)) / m.rate δ),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε
          (C * N * Λ ^ m.qubitExponent D) (C * Λ ^ (D + 1) * m.testFactor Λ)
          (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_reflection_bell_preparation_depth m (Real.exp_pos (-β))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)) κ D (d := d)
  refine ⟨C, hC, ?_⟩
  intro V _ _ N S hN G hG hG' Φ hΦ hΦ1 hc δ hδ hδ1 hgap ε hε hε1 Λ hΛ
  exact ⟨_, systemMarginal_filteredState hΦ hc,
    h hN G hG hG' _ (filters_isBounded hΦ hc hβ hΦ1) δ hδ hδ1 hgap ε hε hε1 Λ hΛ⟩

/-- **Gibbs states at high temperature with explicit exponents.** If `β` is below a constant that
depends only on the geometry, a purification of the Gibbs state of `N` commuting terms of norm at
most `1` is prepared within the error `ε` with `O(N Λ^{D+1})` gates and depth `O(Λ^{D+1})`, where
`Λ = 1 + log(N/ε)`. With reflections by a quantum walk the depth has the additional factor
`1 + log Λ`, and the number of ancilla qubits is `O(N Λ^{max(D, 1)})`. This strengthens the footnote
on thermal states of arXiv:1508.00570v2, where the exponent is not specified. -/
theorem exists_reflection_preparation_highTemperature (κ D : ℕ) {d : ℕ} [NeZero d] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (m : ReflectionMethod) {β : ℝ}, 0 ≤ β → β ≤ β₀ → ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (_ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (_ : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = 1 + Real.log (N / ε)),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε
          (C * N * Λ ^ m.qubitExponent D) (C * Λ ^ (D + 1) * m.testFactor Λ)
          (C * N * Λ ^ (D + 1)) := by
  obtain ⟨β₀, hβ₀, hgap⟩ := exists_isGapped κ D (d := d)
  refine ⟨β₀, hβ₀, fun m {β} hβ hβ1 ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := exists_reflection_preparation_depth m hβ κ D (d := d)
  refine ⟨C * 4 ^ m.qubitExponent D + 3 * C * 4 ^ (D + 1), by positivity, ?_⟩
  intro V _ _ N S hN G hG hG' Φ hΦ hΦ1 hc ε hε hε1 Λ hΛ
  obtain ⟨φ, hφ, hp⟩ := h hN G hG hG' Φ hΦ hΦ1 hc (1 / 2) one_half_pos (by norm_num)
    (fun s _ ↦ hgap G hG hG' Φ hΦ hΦ1 hc hβ hβ1 (onFilters s)) ε hε hε1 _ rfl
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]
    linarith [Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hN'))]
  have hr0 := m.rate_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have hr := m.le_rate (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hr1 := m.rate_le_one (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  rw [← hΛ] at hp
  have h1 : 1 ≤ Λ / m.rate (1 / 2) := (one_le_div hr0).mpr (hr1.trans hΛ1)
  have h2 : Λ / m.rate (1 / 2) ≤ 4 * Λ := by rw [div_le_iff₀ hr0]; nlinarith
  have ht := m.one_le_testFactor hΛ1
  refine ⟨φ, hφ, hp.mono ?_ ?_ ?_⟩
  · calc _ ≤ C * N * (4 * Λ) ^ m.qubitExponent D := by gcongr
      _ = C * 4 ^ m.qubitExponent D * N * Λ ^ m.qubitExponent D := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ C * (4 * Λ) ^ (D + 1) * (3 * m.testFactor Λ) := by
          gcongr ?_ * ?_
          · exact zero_le_one.trans (m.one_le_testFactor h1)
          · gcongr
          · exact m.testFactor_four_le hΛ1 h1 h2
      _ = 3 * C * 4 ^ (D + 1) * Λ ^ (D + 1) * m.testFactor Λ := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · calc _ ≤ C * N * (4 * Λ) ^ (D + 1) := by gcongr
      _ = C * 4 ^ (D + 1) * N * Λ ^ (D + 1) := by rw [mul_pow]; ring
      _ ≤ _ := by
        gcongr
        have h3 : 0 ≤ C * 4 ^ m.qubitExponent D := by positivity
        have h4 : 0 ≤ C * 4 ^ (D + 1) := by positivity
        linarith

end Gibbs

end TNLean.PEPS
