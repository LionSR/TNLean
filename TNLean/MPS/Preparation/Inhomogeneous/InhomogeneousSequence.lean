/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
import TNLean.MPS.Preparation.Inhomogeneous.PartialIsometryPreparation
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Circuit.AccuracyScale
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation

/-!
# Exact and accuracy-dependent preparation of inhomogeneous matrix product states

A nonzero inhomogeneous state with fixed bond bound `D` can be prepared exactly in depth
`O(N)`. Treat the entire ring as one block, normalize its positive-part state, and regard
that `D²`-dimensional vector as one entangled pair. The isometric extension of the polar
factor prepares the target exactly. No injectivity or spectral assumption is required.

This controls the short-chain branch `N < q` when an accuracy-dependent blocking length
exceeds the whole ring. Generic finite-dimensional synthesis is used only for the fixed
finite set `N < 2 ⌈log_d D⌉`, not for arbitrarily long chains.

Sequences whose pair-approximation errors tend to zero without a rate are treated in
`OptimalBlockThreshold`.

## Main results

* `exists_isPreparedInDepth_normalizedChainState`: exact preparation in depth at most `C N`,
  uniformly over all nonzero chains of fixed bond dimension.
* `exists_isPreparedInDepth_inhomogeneous_le_log_of_uniform_rate`: accuracy-dependent
  preparation under a uniform decay rate.

## References

* arXiv:2307.01696, paragraphs "The sequential-RG circuit" (including its footnote on
  non-injective tensors) and "Inhomogeneous short-range correlated MPS".
-/

@[expose] public section

section InhomogeneousSequence

section

open Matrix MPSTensor QuantumCircuit VaryingBondChain
open scoped BigOperators InnerProductSpace

namespace MPSPreparation

/-- Every vector on one site is a product vector, so no gates are needed. -/
theorem isPreparedInDepth_zero_one_site {d : ℕ} (ψ : Cfg d 1 → ℂ) :
    IsPreparedInDepth (Geometry.ring 1) 0 ψ := by
  refine ⟨1, IsUnitaryCircuit.one _ _ 0, fun _ a => ψ (fun _ => a), funext fun s => ?_⟩
  simp only [Matrix.one_mulVec, Fin.prod_univ_one]
  exact congrArg ψ (funext fun i => congrArg s (Subsingleton.elim _ _))

/-- On one block covering the chain, the normalized positive-part state is the pair-family
vector of one normalized pair. -/
theorem exists_pairFamilyVector_eq_normalized_chainPosState {d D N : ℕ}
    (A : MPSChainTensor (Fin d) (Fin D) N) (hA : chainState A ≠ 0) (hsum : ∑ _ : Fin 1, N = N) :
    ∃ ω : Fin D × Fin D → ℂ, ∑ p, star (ω p) * ω p = 1 ∧
      pairFamilyVector (fun _ : Fin 1 => ω) =
        (‖chainState A‖ : ℂ)⁻¹ • chainPosState A hsum := by
  set Y : MPVSpace (Fin (D * D)) 1 := (‖chainState A‖ : ℂ)⁻¹ • chainPosState A hsum
  have hY : ‖Y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      ← norm_chainState_eq A hsum, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]
  let e : Fin D × Fin D ≃ Cfg (D * D) 1 :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (Equiv.funUnique (Fin 1) _).symm)
  refine ⟨fun p => Y (e p), ?_, ?_⟩
  · rw [e.sum_comp (fun τ => star (Y τ) * Y τ), sum_star_mul_self_eq_norm_sq, hY]
    norm_num
  · ext τ
    rw [pairFamilyVector_apply]
    simp only [pairFamilyState, Fin.prod_univ_one]
    rw [show finRotate 1 0 = 0 from Subsingleton.elim _ _]
    refine congrArg Y (funext fun k => ?_)
    rw [Subsingleton.elim k 0]
    exact Equiv.apply_symm_apply finProdFinEquiv (τ 0)

/-- **Exact preparation in linear depth.** For fixed physical dimension `d ≥ 1` and bond
bound `D`, there is `C` such that every nonzero inhomogeneous chain state on a positive ring
of `N` sites has a normalized state prepared in depth at most `C N`. No injectivity is assumed.

The sequential circuit of arXiv:2307.01696 is applied to one block covering the ring, with
its normalized positive-part state as the initial pair. -/
theorem exists_isPreparedInDepth_normalizedChainState (d D : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, ∀ (N : ℕ) [NeZero N] (A : MPSChainTensor (Fin d) (Fin D) N), chainState A ≠ 0 →
      ∃ T : ℕ, T ≤ C * N ∧
        IsPreparedInDepth (Geometry.ring N) T
          (fun s => ((‖chainState A‖ : ℂ)⁻¹ • chainState A) s) := by
  classical
  by_cases hd1 : d ≤ 1
  · exact ⟨0, fun N _ A _ => ⟨0, by simp, isPreparedInDepth_zero_of_le_one hd1 _⟩⟩
  have hd2 : 2 ≤ d := by omega
  obtain ⟨C, hC⟩ := exists_isPreparedInDepth_blockMatVector d D hd2
  obtain ⟨K, hK⟩ := exists_isPreparedInDepth_of_norm_eq_one hd (2 * Nat.clog d D)
  refine ⟨max C K, fun N _ A hA => ?_⟩
  have hunit : ‖(‖chainState A‖ : ℂ)⁻¹ • chainState A‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]
  by_cases hN : 2 * Nat.clog d D ≤ N
  · have hsum : ∑ _ : Fin 1, N = N := by simp
    obtain ⟨ω, hω, hpair⟩ := exists_pairFamilyVector_eq_normalized_chainPosState A hA hsum
    obtain ⟨W, _, hW, hprep⟩ := hC (fun _ : Fin 1 => N) hsum A (fun _ => ω)
      (fun _ => hω) N (fun _ => hN) (fun _ => le_rfl)
    rw [hpair, blockMatVector_smul, ← chainState_eq_blockMatVector hsum hW] at hprep
    exact ⟨C * N, Nat.mul_le_mul_right N (le_max_left C K), hprep⟩
  · by_cases hN1 : N = 1
    · subst hN1
      refine ⟨0, Nat.zero_le _, ?_⟩
      exact isPreparedInDepth_zero_one_site (d := d)
        (fun s => ((‖chainState A‖ : ℂ)⁻¹ • chainState A) s)
    · refine ⟨K, ?_, hK N (by have := NeZero.ne N; omega) (by omega) _ hunit⟩
      exact (le_max_right C K).trans
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne N)))

end MPSPreparation

end

end InhomogeneousSequence

section InhomogeneousUniformRate

/-!
## Accuracy-dependent inhomogeneous preparation under a uniform decay rate

An explicit pair-approximation bound `K N^k exp(-r q)`, with constants independent of the
ring length, gives preparation depth `O(log(N/ε))` at every positive ring length and every
`0 < ε ≤ 1`. Blocks have lengths between `q` and `2q`, so no divisibility assumption is
needed. If the chosen `q` exceeds `N`, exact linear-depth inhomogeneous preparation applies.

**Scope restriction (uniform rate):** arXiv:2307.01696 defines the inhomogeneous sequence by
convergence of its pair-approximation errors, without deriving the uniform exponential bound
assumed here. This is a conditional accuracy-dependent theorem, not a proof of that bound
from the source's finite-correlation definition. See
`docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

### Main result

* `exists_isPreparedInDepth_inhomogeneous_le_log_of_uniform_rate`: the conditional
  accuracy-dependent depth bound, including every positive ring length.

### References

* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS" and the choice of
  logarithmic blocking after Lemma 1 in the translation-invariant case.
-/

open Matrix MPSTensor QuantumCircuit VaryingBondChain
open scoped BigOperators InnerProductSpace

namespace MPSPreparation

/-- A uniform pair-approximation rate on the original family for lengths `N ≥ N₀`
gives physical depth `O(log(N/ε))` on that same range. Short blocking scales still use
the exact preparation branch, without altering any member of the family.

The rate is an additional quantitative hypothesis in arXiv:2307.01696's inhomogeneous
setting; see `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`. -/
theorem exists_isPreparedInDepth_inhomogeneous_le_log_of_uniform_rate_from
    (d D : ℕ) (hd : 0 < d) (A : ∀ N, VaryingBondChain d D N)
    (K r : ℝ) (k : ℕ) (hK : 0 < K) (hr : 0 < r) (N₀ : ℕ)
    (hrate : ∀ (N : ℕ) [NeZero N] (q : ℕ), 0 < q → q ≤ N → N₀ ≤ N →
      ∃ (M : ℕ) (_ : 0 < M) (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N),
        (∀ j, q ≤ ℓ j) ∧ (∀ j, ℓ j ≤ 2 * q) ∧
        IsPairApproximable (A N) hN (K * ((N : ℝ) ^ k * Real.exp (-(r * q))))) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ C * Real.log (N / ε) ∧
        IsPreparedInDepth (Geometry.ring N) T (fun s => ψ s) ∧
        1 - ‖⟪ψ, (‖state (A N)‖ : ℂ)⁻¹ • state (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨Cb, hCb⟩ := exists_isPreparedInDepth_of_isPairApproximable d D
  obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d D hd
  have hne (N : ℕ) [NeZero N] (hN₀ : N₀ ≤ N) : state (A N) ≠ 0 := by
    obtain ⟨M, _, ℓ, hsum, _, _, hA⟩ := hrate N N (Nat.pos_of_ne_zero (NeZero.ne N)) le_rfl hN₀
    rw [← norm_ne_zero_iff, state_eq_chainState, norm_chainState_eq _ hsum]
    exact norm_ne_zero_iff.mpr hA.1
  have hexact (N : ℕ) [NeZero N] (hN₀ : N₀ ≤ N) : IsPreparedInDepth (Geometry.ring N) (Ce * N)
      fun s => ((‖state (A N)‖ : ℂ)⁻¹ • state (A N)) s := by
    obtain ⟨T, hT, hprep⟩ := hCe N (zeroPad (A N)) (by
      rw [← state_eq_chainState]
      exact hne N hN₀)
    simpa only [← state_eq_chainState] using hprep.mono hT
  obtain ⟨C, -, hC⟩ := exists_preparation_of_block_error_every_length
    (H := fun N => MPVSpace (Fin d) N) (admissible := fun N => N ≠ 0 ∧ N₀ ≤ N)
    (Prep := fun N T ψ => IsPreparedInDepth (Geometry.ring N) T fun s => ψ s)
    (u := fun N => (‖state (A N)‖ : ℂ)⁻¹ • state (A N))
    (fun N hN => by
      have : NeZero N := ⟨hN.1⟩
      exact norm_smul_inv_norm (hne N hN.2)) hK hr k (2 * Nat.clog d D)
    (max (2 * Cb) Ce * (2 * Nat.clog d D)) (fun q => max (2 * Cb) Ce * q) (fun x => x)
    (Real.log_pos one_lt_two) (monotone_id.monotoneOn _) (fun _ hx => hx)
    (exists_linear_cost_le _) (fun _ => isPreparedInDepth_zero_one_site _)
    (fun N q hN2 hN hLq hq0 hqN => by
      have : NeZero N := ⟨hN.1⟩
      obtain ⟨M, hM, ℓ, hsum, hℓq, hℓ2q, happ⟩ := hrate N q hq0 hqN hN.2
      let : NeZero M := ⟨hM.ne'⟩
      obtain ⟨ψ, hψ, hprep, herr⟩ := hCb ℓ hsum (A N) (2 * q) _
        (fun j => hLq.trans (hℓq j)) hℓ2q happ
      refine ⟨ψ, hψ, hprep.mono ?_, herr⟩
      rw [← mul_assoc, mul_comm Cb 2]
      exact Nat.mul_le_mul_right q (le_max_left _ _))
    (fun N hN2 hN _ => by
      have : NeZero N := ⟨hN.1⟩
      exact (hexact N hN.2).mono (Nat.mul_le_mul_right N (le_max_right _ _)))
    fun N hN2 hN hL => by
      have : NeZero N := ⟨hN.1⟩
      exact (hexact N hN.2).mono (Nat.mul_le_mul (le_max_right _ _) hL.le)
  exact ⟨C, fun ε hε hε1 N _ hN₀ =>
    hC ε hε hε1 N (Nat.pos_of_ne_zero (NeZero.ne N)) ⟨NeZero.ne N, hN₀⟩⟩

/-- **Depth `O(log(N/ε))` under a uniform exponential pair-approximation rate.**
Suppose at every scale `1 ≤ q ≤ N` one family of inhomogeneous chains has a partition
with block lengths between `q` and `2q` and pair-approximation error at most
`K N^k exp(-r q)`, where `K,r > 0` and `k` are independent of the ring length. Then every
normalized target state has an approximation of error at most `ε` prepared in depth at most
`C log(N/ε)`, for one
constant `C` and all positive ring lengths and `0 < ε ≤ 1`.

The uniform rate is an additional hypothesis, not a consequence proved here of the source's
finite-correlation assumption. See the scope restriction in the module docstring. -/
theorem exists_isPreparedInDepth_inhomogeneous_le_log_of_uniform_rate
    (d D : ℕ) (hd : 0 < d) (A : ∀ N, VaryingBondChain d D N)
    (K r : ℝ) (k : ℕ) (hK : 0 < K) (hr : 0 < r)
    (hrate : ∀ (N : ℕ) [NeZero N] (q : ℕ), 0 < q → q ≤ N →
      ∃ (M : ℕ) (_ : 0 < M) (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N),
        (∀ j, q ≤ ℓ j) ∧ (∀ j, ℓ j ≤ 2 * q) ∧
        IsPairApproximable (A N) hN (K * ((N : ℝ) ^ k * Real.exp (-(r * q))))) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N],
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ C * Real.log (N / ε) ∧
        IsPreparedInDepth (Geometry.ring N) T (fun s => ψ s) ∧
        1 - ‖⟪ψ, (‖state (A N)‖ : ℂ)⁻¹ • state (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨C, hC⟩ := exists_isPreparedInDepth_inhomogeneous_le_log_of_uniform_rate_from
    d D hd A K r k hK hr 0 (fun N _ q hq hqN _ => hrate N q hq hqN)
  exact ⟨C, fun ε hε hε1 N _ => hC ε hε hε1 N (Nat.zero_le N)⟩

end MPSPreparation

end InhomogeneousUniformRate
