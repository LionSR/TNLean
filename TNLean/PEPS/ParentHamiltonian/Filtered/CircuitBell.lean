/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.BellPreparation
public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitCost

/-!
# Gate count and depth of the preparation of filtered Bell pairs

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Eqs. (1), (2) for the
states `∏ Q_λ ⨂ |φ⁺⟩` of Eq. (3). The algorithm starts, as in the source, from the product
`|φ(0)⟩ = ⨂ |φ⁺⟩` of normalized Bell pairs. The gap of the Hamiltonian without filters is `1`
(`bell_isGapped_unfiltered`), so only the gap with filters is assumed.

## Main results

* `CommutingFilters.exists_bell_preparation_gateCount` — Eq. (1).
* `CommutingFilters.exists_bell_preparation_depth` — Eqs. (1) and (2).
-/

@[expose] public section

open Matrix ManyBody TNLean.PEPS.Bell
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.CommutingFilters

theorem onFilters_empty (N : ℕ) : onFilters (∅ : Finset (Fin N)) = prefixStage N 0 := by
  funext m; simp [onFilters, prefixStage]

/-- **Gate count for filtered Bell pairs**, Eq. (1) of arXiv:1508.00570v2: `O(N polylog(N/ε))` gates
if the parent Hamiltonians of the first `n` filters have the gap `δ` for `1 ≤ n < N`. -/
theorem exists_bell_preparation_gateCount {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (hδ : 0 < δ)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)} (_ : 1 ≤ N)
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (_ : ∀ n, 1 ≤ n → n < N → IsGapped
        ((Q.interpolate (prefixStage N n)).parent (constraints E Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      IsPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) ε
        (C * N * (1 + Real.log (N / ε)) ^ k) (C * N * (1 + Real.log (N / ε)) ^ k)
        (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨C, k, hC, h⟩ := exists_preparation_gateCount hq0 hq (lt_min hδ one_pos) κ D
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, k, hC, ?_⟩
  intro E _ _ N S hN G hG hG' Q hQ hgap ε hε hε1
  refine h hN G hG hG' (fun _ ↦ (Fintype.card_fin d).le) Q hQ (constraints E Empty d)
    constraints_positive constraints_norm_le (bellState E d) bellState_norm
    constraints_kernel_eq_span (fun n hn ↦ ?_) ε hε hε1
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact Q.bell_isGapped_unfiltered.mono (min_le_right _ _)
  · exact (hgap n hn0 hn).mono (min_le_left _ _)

/-- **Gate count and depth for filtered Bell pairs**, Eqs. (1), (2) of arXiv:1508.00570v2: depth
`O(polylog(N/ε))` with `O(N polylog(N/ε))` gates if the parent Hamiltonians of all nonempty sets of
filters have the gap `δ`. -/
theorem exists_bell_preparation_depth {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (hδ : 0 < δ)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)} (_ : 1 ≤ N)
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped
        ((Q.interpolate (onFilters s)).parent (constraints E Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      IsPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) ε
        (C * N * (1 + Real.log (N / ε)) ^ k) (C * (1 + Real.log (N / ε)) ^ k)
        (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨C, k, hC, h⟩ := exists_preparation_depth hq0 hq (lt_min hδ one_pos) κ D
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, k, hC, ?_⟩
  intro E _ _ N S hN G hG hG' Q hQ hgap ε hε hε1
  refine h hN G hG hG' (fun _ ↦ (Fintype.card_fin d).le) Q hQ (constraints E Empty d)
    constraints_positive constraints_norm_le (bellState E d) bellState_norm
    constraints_kernel_eq_span (fun s ↦ ?_) ε hε hε1
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [onFilters_empty]
    exact Q.bell_isGapped_unfiltered.mono (min_le_right _ _)
  · exact (hgap s hs).mono (min_le_left _ _)

end TNLean.PEPS.CommutingFilters
