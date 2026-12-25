/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TNLean.MPS.Preparation.Tree.UnequalMERA
import TNLean.MPS.Preparation.Normal.DepthLogBound
import TNLean.MPS.Preparation.Normal.LogDepthPreparation
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import TNLean.MPS.Preparation.Circuit.AccuracyScale
import TNLean.MPS.Preparation.Tree.PolarMerge
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Normal.BlockApproximationError

/-!
# Normal MPS as finite-range MERA at every chain length

Malz, Styliaris, Wei, and Cirac (arXiv:2307.01696, paragraph "Connection to MERA") read the
tree-RG circuit of eq. (16) as a finite-range multiscale entanglement renormalization ansatz
(MERA) with `O(log log N)` layers and conclude that, within the approximation error, normal
translation-invariant MPS are finite-range MERA with `O(log log N)` layers.

This file proves the all-length bounded-dimension statement using `MPSPreparation.UnequalMERA`
and polar-merge trees (`MPSPreparation.exists_isometryTree_matrix_eq_polarIsoMatrix_block`),
with a uniform physical leaf bound `R` chosen before `N` and `ε` (resolving the earlier
equal-block chain-length restriction recorded in `docs/paper-gaps/mswc24_tree_mera_scope.tex`).

## Main results

* `MPSPreparation.exists_power_mul_bounds` — dyadic tree-height bracket `2^h s ≤ Y < 2^h (2 s)`.
* `MPSPreparation.exists_polarForest` — realizing `blockIsometryState A ω hN` as an `UnequalMERA`.
* `MPSPreparation.exists_unequalMERA_every_length`,
  `MPSPreparation.exists_unequalMERA_of_normal` — bounded-dimension unequal-block finite-range
  MERA approximations at every positive chain length (with nonzero periodic state, and without
  that hypothesis for `N ≥ N₀`).

**Local fix (nonvanishing periodic state):** in `exists_unequalMERA_every_length`, the
nonzero-state hypothesis is required for normalization; `exists_unequalMERA_of_normal` removes it
for all sufficiently long chains. See
`docs/paper-gaps/mswc24_depth_upper_bound_nonzero_state.tex`.

## References

* arXiv:2307.01696, eqs. (5), (10) and (16), Lemma 1'(i), paragraphs "The tree-RG circuit" and
  "Connection to MERA", and Supplemental Material, proof of Theorem 1.
-/

@[expose] public section

open MPTensor

open Matrix MPSTensor
open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSPreparation

/-! ### Finite-range MERA approximations at every positive chain length -/

/-- Dyadic bracket `2^h * s ≤ Y < 2^h * (2 * s)` for every `0 < s ≤ Y`. -/
theorem exists_power_mul_bounds {s Y : ℕ} (hs : 0 < s) (hY : s ≤ Y) :
    ∃ h : ℕ, 2 ^ h * s ≤ Y ∧ Y < 2 ^ h * (2 * s) := by
  have hq : Y / s ≠ 0 := (Nat.div_pos hY hs).ne'
  refine ⟨Nat.log 2 (Y / s), ?_, ?_⟩
  · exact (Nat.mul_le_mul_right s (Nat.pow_log_le_self 2 hq)).trans (Nat.div_mul_le_self Y s)
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) one_lt_two (Y / s)
    have h2 : Y < (Y / s + 1) * s := by
      have := Nat.lt_div_mul_add (a := Y) (b := s) hs
      linarith only [this]
    calc Y < (Y / s + 1) * s := h2
      _ ≤ 2 ^ (Nat.log 2 (Y / s) + 1) * s := Nat.mul_le_mul_right s h1
      _ = 2 ^ Nat.log 2 (Y / s) * (2 * s) := by rw [pow_succ]; ring

/-- Realize `blockIsometryState A ω hN` as an `UnequalMERA` of coarse depth `h` and physical leaf
bound `c` whenever every block length satisfies `2^h * s ≤ ℓ k ≤ 2^h * c`. -/
theorem exists_polarForest {d D s h c M N : ℕ} (A : MPSTensor d D)
    (hD : 0 < D) (hs : 0 < s) (hM : 0 < M)
    (hinj : ∀ m, s ≤ m → Kraus.IsInjective (Kraus.block A m))
    (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N)
    (hlower : ∀ k, 2 ^ h * s ≤ ℓ k) (hupper : ∀ k, ℓ k ≤ 2 ^ h * c)
    (ω : Fin D × Fin D → ℂ) (hω : ∑ p, star (ω p) * ω p = 1) :
    ∃ 𝓜 : UnequalMERA d D c h N, 𝓜.state = blockIsometryState A ω hN := by
  classical
  choose T hT using fun k =>
    exists_isometryTree_matrix_eq_polarIsoMatrix_block A hs hinj h (ℓ k) c (hlower k) (hupper k)
  exact UnequalMERA.exists_of_trees_eq_blockIsometryState hD A hM hN T hT ω hω

/-- **Every-length bounded-dimension MERA approximation.** For a normal tensor, there are
constants `R ≥ 1` and `C ≥ 2`, independent of `N` and `ε`, such that every nonzero periodic
state on a positive chain has, for every `ε > 0`, a unit MERA state with error at most `ε`.
Each top-pair leg has dimension at most `D`, internal tree legs have dimension at most `D²`,
every physical leaf has at most `R` sites, and the total
number of layers is bounded by `C (1 + log(1 + max(0, log(N/ε))))`.

The forest is explicitly a tree of isometries, including its unitary top disentangler.
All lower disentanglers are identities. The regularization includes single-site chains and
accuracies above one; the large-size bound is `O(log log(N/ε))`.

Source: arXiv:2307.01696, eq. (16), the paragraph "Connection to MERA", and the unequal-block
partition in the proof of Theorem 1. See the Local fix of the module docstring for the
nonzero-state hypothesis. -/
theorem exists_unequalMERA_every_length {d D : ℕ} (A : MPSTensor d D)
    (hA : Kraus.IsNormal A) :
    ∃ R : ℕ, 1 ≤ R ∧ ∃ C : ℝ, 2 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ∀ (N : ℕ) [NeZero N], mpvState A N ≠ 0 →
        ∃ (D' h : ℕ) (𝓜 : UnequalMERA d D' R h N), D' ≤ D ∧
          ((h + 2 : ℕ) : ℝ) ≤ C * (1 + Real.log (1 + max 0 (Real.log (N / ε)))) ∧
          1 - ‖⟪𝓜.state, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine ⟨1, le_rfl, 2, le_rfl, fun ε _ N _ h0 => absurd ?_ h0⟩
    ext s; simp [mpvState_apply, Matrix.trace]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, le_rfl, 2, le_rfl, fun ε _ N _ h0 => absurd ?_ h0⟩
    ext s; exact (s ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩).elim0
  have : NeZero D := ⟨hD.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨B, ζ, σ, t, L, hζ, hmpv, hNB, hLC, hσ, htr, hfix, ht0, ht1, hlam, _, hinj⟩ :=
    exists_normalGaugeData hA
  set s := L + 1 with hsdef
  have hs0 : 0 < s := by omega
  have hinjs : ∀ m, s ≤ m → Kraus.IsInjective (Kraus.block B m) := fun m hm => hinj m (by omega)
  obtain ⟨K, r, hK, hr0, _, herr⟩ :=
    exists_blockApproximationError_le_exp B hNB hLC hσ htr hfix hlam ht0 ht1
  -- Short rings are single leaves.
  have hleaf : ∀ {N T : ℕ}, 0 < N → N ≤ 4 * s → ∀ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 →
      ∃ (D' h : ℕ) (𝓜 : UnequalMERA d D' (4 * s) h N), D' ≤ D ∧ h ≤ T ∧ 𝓜.state = ψ :=
    fun hN0 hNs ψ hψ => by
      obtain ⟨𝓜, h𝓜⟩ := UnequalMERA.exists_single_leaf hN0 hNs ψ hψ
      exact ⟨1, 0, 𝓜, hD, Nat.zero_le _, h𝓜⟩
  -- Blocks of `q` to `2q` sites are trees of height at most `log₂ q`.
  have hforest : ∀ {M N q : ℕ} (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N), 0 < M → s ≤ q →
      (∀ k, q ≤ ℓ k) → (∀ k, ℓ k ≤ 2 * q) → ∀ ω : Fin D × Fin D → ℂ, ∑ p, star (ω p) * ω p = 1 →
      ∃ (D' h : ℕ) (𝓜 : UnequalMERA d D' (4 * s) h N), D' ≤ D ∧
        h ≤ 1 * (Nat.log 2 q + 1) ∧ 𝓜.state = blockIsometryState B ω hN :=
    fun {M N q} ℓ hN hM hsq hℓ hℓ2 ω hω => by
      obtain ⟨h, hh1, hh2⟩ := exists_power_mul_bounds hs0 hsq
      obtain ⟨𝓜, h𝓜⟩ := exists_polarForest (c := 4 * s) B hD hs0 hM hinjs ℓ hN
        (fun k => hh1.trans (hℓ k)) (fun k => (hℓ2 k).trans (by linarith only [hh2])) ω hω
      have := Nat.le_log_of_pow_le one_lt_two ((Nat.le_mul_of_pos_right _ hs0).trans hh1)
      exact ⟨D, h, 𝓜, le_rfl, by omega, h𝓜⟩
  obtain ⟨c, hc0, hc⟩ := exists_preparation_of_block_error_every_length
    (u := fun N => normalizedMPVState B N) (admissible := fun N => mpvState B N ≠ 0)
    (Prep := fun N T ψ => ∃ (D' h : ℕ) (𝓜 : UnequalMERA d D' (4 * s) h N), D' ≤ D ∧ h ≤ T ∧
      𝓜.state = ψ) (fun _ h => norm_normalizedMPVState h) hK hr0 1 s 0
    (fun q => 1 * (Nat.log 2 q + 1)) (fun x => Real.log (x + 1)) log_log_two_add_one_pos
    monotoneOn_log_add_one (fun x hx => Real.log_nonneg (by linarith only [hx]))
    (exists_tree_cost_le 1)
    (fun h => hleaf one_pos (by omega) _ (norm_normalizedMPVState h))
    (fun N q _ _ hsq hq0 hqN => by
      obtain ⟨m, ℓ, hm, hsum, hℓq, hℓ2⟩ := exists_remainderBlocks hq0 hqN
      have hω : ∑ p, star (fixedPointPair σ p) * fixedPointPair σ p = 1 := by
        rw [fixedPointPair_norm_sq hσ.posSemidef, htr]
      have hinjℓ := fun k => hinjs _ (hsq.trans (hℓq k))
      refine ⟨_, norm_blockIsometryState B hω hsum hinjℓ,
        hforest ℓ hsum (Nat.succ_pos m) hsq hℓq hℓ2 _ hω,
        (herr (m + 1) ℓ hsum q hℓq hinjℓ).trans ?_⟩
      have hMN : ((m + 1 : ℕ) : ℝ) ≤ N := by
        rw [← hm]; exact_mod_cast Nat.div_le_self N q
      rw [pow_one]
      gcongr)
    (fun N hN hB0 hsN => by
      have : NeZero N := ⟨by omega⟩
      rw [← blockIsometryState_normalizedTracePair B N (by simp : ∑ _ : Fin 1, N = N)]
      exact hforest _ _ one_pos hsN (fun _ => le_rfl) (fun _ => by omega) _
        (sum_star_normalizedTracePair_mul B N (hinjs N hsN) hB0))
    (fun N hN hB0 hNs => hleaf (by omega) (by omega) _ (norm_normalizedMPVState hB0))
  refine ⟨4 * s, by omega, c + 2, by linarith only [hc0], fun ε hε N _ h0 => ?_⟩
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hbound : ∀ {h : ℕ}, (h : ℝ) ≤ c * Real.log (1 + max 0 (Real.log (N / ε))) →
      ((h + 2 : ℕ) : ℝ) ≤ (c + 2) * (1 + Real.log (1 + max 0 (Real.log (N / ε)))) := fun hh => by
    have hlog : 0 ≤ Real.log (1 + max 0 (Real.log (N / ε))) :=
      Real.log_nonneg (by linarith only [le_max_left 0 (Real.log (N / ε))])
    push_cast
    linarith only [hh, hlog, hc0]
  rcases le_or_gt ε 1 with hε1 | hε1
  · obtain ⟨ψ, T, -, hT, ⟨D', h, 𝓜, hD', hh, rfl⟩, herr'⟩ :=
      hc ε hε hε1 N hN0 (mpvState_ne_zero_of_mpv_eq hζ (hmpv N) h0)
    refine ⟨D', h, 𝓜, hD', hbound ?_,
      by rwa [← norm_inner_normalizedMPVState_of_mpv_eq hζ (hmpv N)]⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    rw [max_eq_right (Real.log_nonneg (hN1.trans (le_div_self (by positivity) hε hε1))), add_comm]
    exact (Nat.cast_le.2 hh).trans hT
  · obtain ⟨𝓜⟩ := UnequalMERA.nonempty_bond_one hd hN0 (by omega : 1 ≤ 4 * s)
    refine ⟨1, 0, 𝓜, hD, hbound ?_, ?_⟩
    · rw [Nat.cast_zero]
      exact mul_nonneg hc0 (Real.log_nonneg (by linarith only [le_max_left 0 (Real.log (N / ε))]))
    · linarith only [hε1, norm_nonneg ⟪𝓜.state, normalizedMPVState A N⟫_ℂ]

/-- Every sufficiently long chain of a normal tensor has the bounded-dimension MERA
approximation, without an additional nonvanishing assumption. -/
theorem exists_unequalMERA_of_normal {d D : ℕ} [NeZero D] (A : MPSTensor d D)
    (hA : Kraus.IsNormal A) :
    ∃ R : ℕ, 1 ≤ R ∧ ∃ C : ℝ, 2 ≤ C ∧ ∃ N₀ : ℕ,
      ∀ ε : ℝ, 0 < ε → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∃ (D' h : ℕ) (𝓜 : UnequalMERA d D' R h N), D' ≤ D ∧
          ((h + 2 : ℕ) : ℝ) ≤ C * (1 + Real.log (1 + max 0 (Real.log (N / ε)))) ∧
          1 - ‖⟪𝓜.state, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  obtain ⟨R, hR, C, hC, hall⟩ := exists_unequalMERA_every_length A hA
  obtain ⟨N₀, hN₀⟩ := exists_mpvState_ne_zero_of_le A hA
  exact ⟨R, hR, C, hC, N₀, fun ε hε N _ hN => hall ε hε N (hN₀ N hN)⟩

end MPSPreparation
