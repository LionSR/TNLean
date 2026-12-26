/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousSequence
import TNLean.MPS.Preparation.Inhomogeneous.PartialIsometryPreparation
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation

/-!
# Inhomogeneous sequences on blocks of at least `2 ⌈log_d D⌉` sites

A sequence of inhomogeneous chains whose positive-part states are approximated by pair products
with errors tending to zero, on blocks of length `O(log N)`, is prepared in depth `O(log N)`
(arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS"). The blocks need at least
`2 ⌈log_d D⌉` sites for all large `N`, the length at which a block holds its two bond indices in
disjoint registers. The finitely many other rings are prepared exactly.

## Main results

* `MPSPreparation.exists_isPreparedInDepth_inhomogeneous_of_two_clog` — every positive ring length.
* `MPSPreparation.exists_isPreparedInDepth_inhomogeneous_sequence_le_log_of_two_clog` — sequences,
  with no assumed rate.

## References

* arXiv:2307.01696, eq. (10) and paragraph "Inhomogeneous short-range correlated MPS";
  `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.
-/

@[expose] public section

open Matrix MPSTensor
open scoped BigOperators InnerProductSpace
open QuantumCircuit

namespace MPSPreparation

open VaryingBondChain in
/-- **All positive ring lengths at the optimal threshold `2 ⌈log_d D⌉`.** For every `d` and `D`,
there is `C` depending only on `d` and `D` such that on every positive ring of `N` sites cut into
blocks of lengths at most `L`—with every block having length at least `2 ⌈log_d D⌉` whenever
`N ≥ 2 ⌈log_d D⌉`—pair approximability with error `δ` gives a unit state prepared in depth
`T ≤ C L` with error at most `δ`. On the finitely many rings `N < 2 ⌈log_d D⌉`, the normalized
target state is prepared exactly.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS". -/
theorem exists_isPreparedInDepth_inhomogeneous_of_two_clog (d D : ℕ) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : VaryingBondChain d D N) (L : ℕ) (δ : ℝ),
      (2 * Nat.clog d D ≤ N → ∀ k, 2 * Nat.clog d D ≤ ℓ k) →
      (∀ k, ℓ k ≤ L) → IsPairApproximable A hN δ →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ T ≤ C * L ∧
        IsPreparedInDepth (Geometry.ring N) T (fun s => ψ s) ∧
        1 - ‖⟪ψ, (‖state A‖ : ℂ)⁻¹ • state A⟫_ℂ‖ ≤ δ ∧
        (N < 2 * Nat.clog d D → ψ = (‖state A‖ : ℂ)⁻¹ • state A) := by
  classical
  obtain ⟨Cb, hCb⟩ := exists_isPreparedInDepth_of_isPairApproximable d D
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨Cb, fun ℓ N _ hN A L δ hlower hL hA => ?_⟩
    have hclog : Nat.clog 0 D = 0 := Nat.clog_of_left_le_one (by omega) D
    obtain ⟨ψ, hψ, hprep, herr⟩ := hCb ℓ hN A L δ (hlower (by omega)) hL hA
    exact ⟨ψ, Cb * L, hψ, le_rfl, hprep, herr, fun h => by omega⟩
  · obtain ⟨K, hK⟩ := exists_isPreparedInDepth_of_norm_eq_one hd (2 * Nat.clog d D)
    refine ⟨max Cb K, fun ℓ N _ hN A L δ hlower hL hA => ?_⟩
    have hLpos : 0 < L := by
      by_contra h
      have hzero : ∀ k, ℓ k = 0 := fun k => Nat.eq_zero_of_le_zero (by have := hL k; omega)
      simp only [hzero, Finset.sum_const_zero] at hN
      exact NeZero.ne N hN.symm
    by_cases hshort : N < 2 * Nat.clog d D
    · obtain ⟨hunit, herr⟩ := normalizedState_of_isPairApproximable hA
      by_cases hN1 : N = 1
      · subst hN1
        refine ⟨_, 0, hunit, Nat.zero_le _, ?_, herr, fun _ => rfl⟩
        exact isPreparedInDepth_zero_one_site (d := d)
          (fun s => ((‖state A‖ : ℂ)⁻¹ • state A) s)
      · refine ⟨_, K, hunit, ?_, hK N (by have := NeZero.ne N; omega) hshort.le _ hunit,
          herr, fun _ => rfl⟩
        exact (le_max_right Cb K).trans (Nat.le_mul_of_pos_right _ hLpos)
    · obtain ⟨ψ, hψ, hprep, herr⟩ := hCb ℓ hN A L δ (hlower (by omega)) hL hA
      exact ⟨ψ, Cb * L, hψ, Nat.mul_le_mul_right L (le_max_left Cb K), hprep, herr,
        fun h => (hshort h).elim⟩

open VaryingBondChain in
/-- **Qualitative approximation suffices for logarithmic depth.** For every physical dimension
`d` and bond bound `D`, let `A n` be inhomogeneous chains on `N = n + 1` sites cut into blocks of
lengths `ℓ n k ≤ L n` with `L n = O(log N)`, eventually at least `2 ⌈log_d D⌉`. If the
positive-part states are approximable by unit pairs with error `δ n → 0`, then there are unit
states `ψ n` prepared on the ring in depths `T n ≤ C L n = O(log N)` with error at most `δ n`.
Rings with `N < 2 ⌈log_d D⌉` are prepared exactly, and so are the finitely many other rings with
shorter blocks. Blocks of logarithmic length `c log N ≤ ℓ n k`, `c > 0`, satisfy the lower bound.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS"; see
`docs/paper-gaps/mswc24_inhomogeneous_scope.tex`. -/
theorem exists_isPreparedInDepth_inhomogeneous_sequence_le_log_of_two_clog (d D : ℕ)
    (M L : ℕ → ℕ) [∀ n, NeZero (M n)]
    (ℓ : ∀ n, Fin (M n) → ℕ) (hN : ∀ n, ∑ k, ℓ n k = n + 1)
    (A : ∀ n, VaryingBondChain d D (n + 1)) (δ : ℕ → ℝ)
    (hlower : ∀ᶠ n in Filter.atTop, ∀ k, 2 * Nat.clog d D ≤ ℓ n k)
    (hupper : ∀ n k, ℓ n k ≤ L n)
    (happrox : ∀ n, IsPairApproximable (A n) (hN n) (δ n))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hL : Asymptotics.IsBigO Filter.atTop (fun n => (L n : ℝ))
      (fun n => Real.log (n + 1 : ℕ))) :
    ∃ (C : ℕ) (ψ : ∀ n, MPVSpace (Fin d) (n + 1)) (T : ℕ → ℕ),
      (∀ n, ‖ψ n‖ = 1 ∧ T n ≤ C * L n ∧
        IsPreparedInDepth (Geometry.ring (n + 1)) (T n) (fun s => ψ n s) ∧
        1 - ‖⟪ψ n, (‖state (A n)‖ : ℂ)⁻¹ • state (A n)⟫_ℂ‖ ≤ δ n ∧
        (n + 1 < 2 * Nat.clog d D → ψ n = (‖state (A n)‖ : ℂ)⁻¹ • state (A n))) ∧
      Filter.Tendsto
        (fun n => 1 - ‖⟪ψ n, (‖state (A n)‖ : ℂ)⁻¹ • state (A n)⟫_ℂ‖)
        Filter.atTop (nhds 0) ∧
      Asymptotics.IsBigO Filter.atTop (fun n => (T n : ℝ))
        (fun n => Real.log (n + 1 : ℕ)) := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_isPreparedInDepth_inhomogeneous_of_two_clog d D
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hlower
  have hring : ∀ n, ∃ (ψ : MPVSpace (Fin d) (n + 1)) (T : ℕ), ‖ψ‖ = 1 ∧
      (n₀ ≤ n → T ≤ C₀ * L n) ∧
      IsPreparedInDepth (Geometry.ring (n + 1)) T (fun s => ψ s) ∧
      1 - ‖⟪ψ, (‖state (A n)‖ : ℂ)⁻¹ • state (A n)⟫_ℂ‖ ≤ δ n ∧
      (n + 1 < 2 * Nat.clog d D → ψ = (‖state (A n)‖ : ℂ)⁻¹ • state (A n)) := by
    intro n
    by_cases h : 2 * Nat.clog d D ≤ n + 1 → ∀ k, 2 * Nat.clog d D ≤ ℓ n k
    · obtain ⟨ψ, T, hψ, hT, hprep, herr, hexact⟩ :=
        hC₀ (ℓ n) (hN n) (A n) (L n) (δ n) h (hupper n) (happrox n)
      exact ⟨ψ, T, hψ, fun _ => hT, hprep, herr, hexact⟩
    · obtain ⟨hu, hself⟩ := normalizedState_of_isPairApproximable (happrox n)
      obtain ⟨T, hprep⟩ : ∃ T, IsPreparedInDepth (Geometry.ring (n + 1)) T
          (fun s => ((‖state (A n)‖ : ℂ)⁻¹ • state (A n)) s) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact ⟨0, isPreparedInDepth_zero_of_le_one (by omega) _⟩
        · obtain ⟨_, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d D hd
          have hne : state (A n) ≠ 0 := fun h0 => by simp [h0] at hu
          rw [state_eq_chainState] at hne ⊢
          obtain ⟨T, _, hT⟩ := hCe (n + 1) _ hne
          exact ⟨T, hT⟩
      exact ⟨_, T, hu, fun hn => (h fun _ => hn₀ n hn).elim, hprep, hself, fun _ => rfl⟩
  choose ψ T hψ using hring
  -- Finitely many rings are exceptional, and every block length bound is positive.
  let C := C₀ + ∑ n ∈ Finset.range n₀, T n
  have hT : ∀ n, T n ≤ C * L n := by
    intro n
    have hL1 : 1 ≤ L n := by
      by_contra h
      have hzero : ∀ k, ℓ n k = 0 := fun k => by have := hupper n k; omega
      have := hN n
      simp [hzero] at this
    rcases le_or_gt n₀ n with hn | hn
    · exact ((hψ n).2.1 hn).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · exact ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)).trans
        (Nat.le_add_left _ C₀)).trans (Nat.le_mul_of_pos_right _ hL1)
  have hdepth : Asymptotics.IsBigO Filter.atTop (fun n => (T n : ℝ))
      (fun n => (L n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n => ?_)
    simp only [Real.norm_natCast]
    exact_mod_cast hT n
  refine ⟨C, ψ, T, fun n => ⟨(hψ n).1, hT n, (hψ n).2.2⟩, ?_, hdepth.trans hL⟩
  refine squeeze_zero (fun n => ?_) (fun n => (hψ n).2.2.2.1) hδ
  have hu := (normalizedState_of_isPairApproximable (happrox n)).1
  have hle := norm_inner_le_norm (𝕜 := ℂ) (ψ n) ((‖state (A n)‖ : ℂ)⁻¹ • state (A n))
  rw [(hψ n).1, hu, mul_one] at hle
  exact sub_nonneg.mpr hle

end MPSPreparation
