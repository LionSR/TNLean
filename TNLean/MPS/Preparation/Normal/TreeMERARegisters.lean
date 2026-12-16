/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Preparation.Normal.DepthLogBound
import TNLean.MPS.Preparation.Normal.LogDepthPreparation
import TNLean.MPS.Preparation.Circuit.RegisterTreeState
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import TNLean.MPS.Preparation.Tree.TreeMERA
import TNLean.MPS.Preparation.Tree.UnequalMERA
import TNLean.MPS.Preparation.Tree.PolarMerge

/-!
# Normal MPS as finite-range MERA, with registers of `s` sites

Malz, Styliaris, Wei, and Cirac (arXiv:2307.01696, paragraph "Connection to MERA") read the
tree-RG circuit of eq. (16) as a finite-range MERA with `O(log log N)` layers and conclude that,
within the approximation error, normal translation-invariant MPS are finite-range MERA with
`O(log log N)` layers. `TNLean.MPS.Preparation.TreeMERA` proves this for tensors whose two-site
blocked tensor is injective. This file removes that hypothesis: the finest isometries of the MERA
write two *registers* of `s` sites, where `s` is a length from which on the blocked tensors are
injective, as in the source's picture, which starts from a blocked tensor.

## The MERA on registers

A `MPSPreparation.BinaryMERA (Fin s → Fin d) D k`, on the alphabet of registers of `s` sites,
has its finest isometry `ℂ^{D²} → ℂ^{d^s} ⊗ ℂ^{d^s}`, that is, from one site to two neighbouring
registers of `s` sites;
the coarse isometries and the disentanglers are those of `BinaryMERA`. Its state on
`M 2^{k+1}` registers, read on the `M s 2^{k+1}` sites (`MPSPreparation.registerCfgEquiv`), is
`MPSPreparation.BinaryMERA.registerState`.

The tree-RG MERA of the `s`-site blocked tensor `B` of `A` (`MPSPreparation.treeMERA`) needs only
that the two-site blocked tensor of `B`, that is `A` blocked over `2s` sites, is injective, which
holds when `A` blocked over `s` sites is. Blocking `B` over `2^{k+1}` sites is blocking `A` over
`s 2^{k+1}` sites, so the state of this MERA is the approximating state of eq. (10) with block
length `q = s 2^{k+1}` (`MPSPreparation.approximatingMPVState_eq_registerState_treeMERA`), and
the approximation error of `A` itself applies, with no transport of the gauge data to `B`.

## Main results

* `MPSPreparation.approximatingMPVState_eq_registerState_treeMERA` — the approximating state of
  eq. (10) for `q = s 2^{k+1}` is the state of the tree-RG MERA of `A` blocked over `s` sites.
* `MPSPreparation.exists_registerState_treeMERA_approximationError_le` and
  `MPSPreparation.exists_registerState_treeMERA_approximationError_le_and_le_logb` — in the gauge
  of eq. (5), the error is at most `ε` once `s 2^{k+1} ≥ ξ log(C N/ε)`, and the least such `k`
  satisfies `k ≤ log₂(max 1 (ξ log(C N/ε)))`.
* `MPSPreparation.exists_binaryMERA_registerState_approximationError_le` — **every normal tensor**
  `A`: there are `s₀ ≥ 1`, `ξ > 0` and `C > 0` such that for every `s ≥ s₀`, `ε > 0` and `M ≥ 1`
  some binary finite-range MERA with registers of `s` sites and
  `k + 1 ≤ log₂(max 1 (ξ log(C N/ε))) + 1` isometry layers has error at most `ε` against the
  normalized state `|φ_N(A)⟩`, `N = M s 2^{k+1}`.
* `MPSPreparation.exists_unequalMERA_every_length`,
  `MPSPreparation.exists_unequalMERA_of_normal` — bounded-dimension unequal-block finite-range
  MERA approximations at every positive chain length (with nonzero periodic state, and without
  that hypothesis for `N ≥ N₀`).

**Scope restriction (chain length):** in `exists_registerState_treeMERA_approximationError_le`,
`exists_registerState_treeMERA_approximationError_le_and_le_logb`, and
`exists_binaryMERA_registerState_approximationError_le`, the chain lengths are `N = M s 2^{k+1}`,
with `k` given by the threshold, not every fixed `N` and `ε`: the MERA has `M` complete binary
trees of equal registers. `exists_unequalMERA_every_length` and `exists_unequalMERA_of_normal`
below remove this restriction, with a physical leaf bound fixed before `N` and `ε`. See the
resolved note `docs/paper-gaps/mswc24_tree_mera_scope.tex`.

**Local fix (nonvanishing periodic state):** in `exists_unequalMERA_every_length`, the
nonzero-state hypothesis is required for normalization; `exists_unequalMERA_of_normal` removes it
for all sufficiently long chains. See
`docs/paper-gaps/mswc24_depth_upper_bound_nonzero_state.tex`.

## References

* arXiv:2307.01696, eqs. (5), (10) and (16), Lemma 1'(i), and paragraphs "The tree-RG circuit"
  and "Connection to MERA".
-/

open MPTensor

open Matrix MPSTensor
open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSPreparation

variable {d D s k : ℕ}

/-! ### The state on the sites of the registers -/

/-- The configurations of `M` blocks of `s q` sites, read as configurations of `M` blocks of `q`
registers of `s` sites. -/
noncomputable def registerCfgEquiv (d s q M : ℕ) :
    Cfg d (M * (s * q)) ≃ (Fin (M * q) → Fin s → Fin d) :=
  ((Kraus.blockConfigEquiv (Fin d) M (s * q)).symm.trans
    (Equiv.piCongrRight fun _ => nestedBlockEquiv (Fin d) rfl)).trans
    (Kraus.blockConfigEquiv (Fin s → Fin d) M q)

namespace BinaryMERA

variable (𝓜 : BinaryMERA (Fin s → Fin d) D k)

/-- The **state of a MERA on registers of `s` sites**, read on the `N = M s 2^{k+1}` sites: the
state of the MERA on `M 2^{k+1}` sites of dimension `d^s`, each site a register of `s` sites. -/
noncomputable def registerState [NeZero D] (M : ℕ) : MPVSpace (Fin d) (M * (s * 2 ^ (k + 1))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (registerCfgEquiv d s (2 ^ (k + 1)) M).symm
    (𝓜.state M)

/-- The amplitude of the state on registers at a configuration of the sites: the amplitude of
the MERA at the configuration of the registers of every block. -/
theorem registerState_apply [NeZero D] (M : ℕ) (τ : Cfg d (M * (s * 2 ^ (k + 1)))) :
    𝓜.registerState M τ = 𝓜.amplitude fun j => nestedBlockEquiv (Fin d) rfl
      ((Kraus.blockConfigEquiv (Fin d) M (s * 2 ^ (k + 1))).symm τ j) := by
  rw [registerState, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_symm, state_apply]
  simp [registerCfgEquiv]
  rfl

/-- The state of a MERA on registers is a unit vector. -/
theorem norm_registerState [NeZero D] (M : ℕ) : ‖𝓜.registerState M‖ = 1 := by
  rw [registerState, LinearIsometryEquiv.norm_map, norm_state]

end BinaryMERA

/-! ### The tree-RG MERA on registers -/

/-- **The approximating state is the state of a MERA on registers** (arXiv:2307.01696,
paragraph "Connection to MERA", with eqs. (10) and (16)). Let `A` blocked over `s` sites be
injective, let `σ ≥ 0` with `Tr σ = 1`, and let `u` be a unitary with `u |0⟩|0⟩ = |ω⟩`. For block
length `q = s 2^{k+1}` and `M ≥ 1` blocks, the approximating state `|φ'_N⟩ = V^{⊗M} |Ω⟩` of
eq. (10) is the state, read on the sites, of the tree-RG MERA with `k + 1` isometry layers of
`A` blocked over `s` sites. -/
theorem approximatingMPVState_eq_registerState_treeMERA [NeZero D] (A : MPSTensor d D)
    (hs : Kraus.IsInjective (Kraus.block A s)) {σ : Matrix (Fin D) (Fin D) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) (k M : ℕ) [NeZero M]
    (u : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin D × Fin D) ℂ) (hu0 : ∀ p, u p (0, 0) = fixedPointPair σ p) :
    approximatingMPVState A σ (s * 2 ^ (k + 1)) M =
      (treeMERA (Kraus.block A s) (isInjective_block_two hs) k u hu).registerState M := by
  have hq : Kraus.IsInjective (Kraus.block A (s * 2 ^ (k + 1))) := by
    rw [mul_comm]
    exact block_isInjective_mul_of_block_isInjective A (pow_pos two_pos _) hs
  rw [(inner_approximatingMPVState_mpvState A hq hσ htr M).1]
  set 𝓜 := treeMERA (Kraus.block A s) (isInjective_block_two hs) k u hu
  have htop : 𝓜.topPair = fixedPointPair σ := funext hu0
  have htree : 𝓜.treeMatrix = polarIsoMatrix (Kraus.block (Kraus.block A s) (2 ^ (k + 1))) :=
    (binaryTreeMatrix_treeLayers k _).trans (polarIsoMatrix_block_eq_treeIsoMatrix k _).symm
  ext τ
  rw [approximatingMPVStateRaw_apply, BinaryMERA.registerState_apply, BinaryMERA.amplitude, htop,
    htree, mpv_approximatingTensor]
  refine Finset.sum_congr rfl fun x _ => congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
  rw [polarIsoMatrix_block_block, Equiv.symm_apply_apply]

/-- **Normal MPS are finite-range MERA on registers, within `ε`** (arXiv:2307.01696, paragraph
"Connection to MERA"). Let `A` be normal, in the gauge `∑ᵢ (Aⁱ)† Aⁱ = 1`, `E_A(σ) = σ`, `σ > 0`,
`Tr σ = 1` of eq. (5), and let `0 < t < 1` bound the moduli of the eigenvalues of `E_A` other than
`1`, with `ξ = -1/log t`. Then there is `C > 0` such that for every `s ≥ 1` with `A` blocked over
`s` sites injective, every unitary `u` with `u |0⟩|0⟩ = |ω⟩`, every `ε > 0`, and every `k` and
`M ≥ 1` with `ξ log(C N/ε) ≤ s 2^{k+1}`, `N = M s 2^{k+1}`, the state of the tree-RG MERA with
`k + 1` isometry layers of `A` blocked over `s` sites, read on the `N` sites, has error
`1 - |⟨ψ|φ_N⟩| ≤ ε` against the normalized state `|φ_N⟩` of `A`.

The error bound is `exists_approximationError_le_mul` at `γ = 1/2`, with rate `e^{-q/ξ}`; that
theorem strengthens Lemma 1'(i) of the source, which is stated for `0 < γ < 1/2` with rate
`e^{-γq/ξ}`. The constant `C` does not depend on `s`. -/
theorem exists_registerState_treeMERA_approximationError_le [NeZero D] (A : MPSTensor d D)
    (hN : Kraus.IsNormal A) (hA : IsLeftCanonical A)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef) (htr : σ.trace = 1)
    (hfix : Kraus.mapLM A σ = σ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (hs : Kraus.IsInjective (Kraus.block A s))
      (u : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
      (hu : u ∈ Matrix.unitaryGroup (Fin D × Fin D) ℂ), (∀ p, u p (0, 0) = fixedPointPair σ p) →
      ∀ ε : ℝ, 0 < ε → ∀ (k M : ℕ) [NeZero M],
        correlationLength (t : ℂ) * Real.log (C * (M * (s * 2 ^ (k + 1))) / ε) ≤
            s * 2 ^ (k + 1) →
          1 - ‖⟪(treeMERA (Kraus.block A s) (isInjective_block_two hs) k u hu).registerState
            M, normalizedMPVState A (M * (s * 2 ^ (k + 1)))⟫_ℂ‖ ≤ ε := by
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hξ : 0 < correlationLength (t : ℂ) :=
    correlationLength_pos (by rwa [hnorm]) (by rwa [hnorm])
  obtain ⟨K, hK, herr⟩ := exists_approximationError_le_mul A hN hA hσ htr hfix
    (lam₂ := (t : ℂ)) (fun μ hμ hne => (hlam μ hμ hne).trans_eq hnorm.symm)
    (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨K, hK, fun s hs0 hs u hu hu0 ε hε k M _ hk => ?_⟩
  rw [← approximatingMPVState_eq_registerState_treeMERA A hs hσ.posSemidef htr k M u hu hu0]
  refine (herr _ M).trans ?_
  set ξ := correlationLength (t : ℂ)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hq1 : (1 : ℝ) ≤ s * 2 ^ (k + 1) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hs0) (one_le_pow₀ one_le_two)
  have hexp : Real.exp (-(2 * (1 / 2 : ℝ)) * ((s * 2 ^ (k + 1) : ℕ) : ℝ) / ξ) =
      Real.exp (-((s : ℝ) * 2 ^ (k + 1) / ξ)) := by
    push_cast
    ring_nf
  rw [hexp]
  exact mul_mul_exp_neg_div_le_of_mul_log_le hK hM1 hq1 hξ hε (by exact_mod_cast hk)

/-- **The number of layers is `O(log log(N/ε))`, with registers** (arXiv:2307.01696, paragraph
"Connection to MERA": "a finite-range MERA with $O(\log \log N)$ layers"). In the setting of
`exists_registerState_treeMERA_approximationError_le`, for every `s ≥ 1` with `A` blocked over `s`
sites injective, every unitary `u` with `u |0⟩|0⟩ = |ω⟩`, every `ε > 0` and every `M ≥ 1` there
is `k` such that, with `N = M s 2^{k+1}` and `x = ξ log(C N/ε)`, the threshold `x ≤ s 2^{k+1}`
holds, the tree-RG MERA with `k + 1` isometry layers on registers of `s` sites has error at most
`ε`, and `k ≤ log₂(max 1 x)`. The exponent `k` is the least one with the threshold. -/
theorem exists_registerState_treeMERA_approximationError_le_and_le_logb [NeZero D]
    (A : MPSTensor d D) (hN : Kraus.IsNormal A) (hA : IsLeftCanonical A)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef) (htr : σ.trace = 1)
    (hfix : Kraus.mapLM A σ = σ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (hs : Kraus.IsInjective (Kraus.block A s))
      (u : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
      (hu : u ∈ Matrix.unitaryGroup (Fin D × Fin D) ℂ), (∀ p, u p (0, 0) = fixedPointPair σ p) →
      ∀ ε : ℝ, 0 < ε → ∀ (M : ℕ) [NeZero M], ∃ k : ℕ,
        correlationLength (t : ℂ) * Real.log (C * (M * (s * 2 ^ (k + 1))) / ε) ≤
            s * 2 ^ (k + 1) ∧
        1 - ‖⟪(treeMERA (Kraus.block A s) (isInjective_block_two hs) k u hu).registerState
            M, normalizedMPVState A (M * (s * 2 ^ (k + 1)))⟫_ℂ‖ ≤ ε ∧
        (k : ℝ) ≤ Real.logb 2 (max 1
          (correlationLength (t : ℂ) * Real.log (C * (M * (s * 2 ^ (k + 1))) / ε))) := by
  obtain ⟨C, hC, h⟩ := exists_registerState_treeMERA_approximationError_le A hN hA hσ htr hfix
    ht0 ht1 hlam
  refine ⟨C, hC, fun s hs0 hs u hu hu0 ε hε M _ => ?_⟩
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  obtain ⟨k, hk, hlog⟩ := exists_mul_log_le_mul_two_pow_and_le_logb
    (correlationLength_pos (by rwa [hnorm]) (by rwa [hnorm])) hC
    (M := (M : ℝ)) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)) hε (s := (s : ℝ))
    (by exact_mod_cast hs0)
  exact ⟨k, hk, h s hs0 hs u hu hu0 ε hε k M hk, hlog⟩

/-- **Normal MPS are finite-range MERA with `O(log log(N/ε))` layers, for the chain lengths
`N = M s 2^{k+1}`** (a scope restriction of arXiv:2307.01696, paragraph "Connection to MERA":
"Hence, within the approximation error $\eps$", normal TI-MPS are contained in the finite-range
MERA with `O(log log N)` layers, which is not restricted to these lengths; see
`docs/paper-gaps/mswc24_tree_mera_scope.tex`). For every normal tensor `A` with
`D ≥ 1` there are `s₀ ≥ 1`, `ξ > 0` and `C > 0` with the following property. For every register
length `s ≥ s₀`, every `ε > 0` and every `M ≥ 1` there are `k` and a binary finite-range MERA
with `k + 1` isometry layers, whose finest isometries write registers of `s` sites, such that
`k ≤ log₂(max 1 (ξ log(C N/ε)))` and its state, read on the `N = M s 2^{k+1}` sites, has error
`1 - |⟨ψ|φ_N⟩| ≤ ε` against the normalized state `|φ_N⟩` of `A`.

The MERA is the tree-RG MERA of the gauge-equivalent rescaling `B` of `A` in the gauge of eq. (5)
(`exists_normalGaugeData`), blocked over `s` sites, with a disentangler preparing the pairs of the
fixed-point state (`exists_disentangler_fixedPointPair`); `s₀` is a length from which on the
blocked tensors of `B` are injective, and the rescaling changes `|φ_N⟩` by a phase only. -/
theorem exists_binaryMERA_registerState_approximationError_le [NeZero D] (A : MPSTensor d D)
    (hA : Kraus.IsNormal A) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∃ ξ C : ℝ, 0 < ξ ∧ 0 < C ∧ ∀ s : ℕ, s₀ ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ (M : ℕ) [NeZero M], ∃ (k : ℕ) (𝓜 : BinaryMERA (Fin s → Fin d) D k),
        (k : ℝ) ≤ Real.logb 2 (max 1 (ξ * Real.log (C * (M * (s * 2 ^ (k + 1))) / ε))) ∧
        1 - ‖⟪𝓜.registerState M, normalizedMPVState A (M * (s * 2 ^ (k + 1)))⟫_ℂ‖ ≤ ε := by
  obtain ⟨B, ζ, σ, t, L, hζ, hmpv, hNB, hLC, hσ, htr, hfix, ht0, ht1, hlam, hnorm, hinj⟩ :=
    exists_normalGaugeData hA
  obtain ⟨C, hC, h⟩ := exists_registerState_treeMERA_approximationError_le_and_le_logb B hNB hLC
    hσ htr hfix ht0 ht1 fun μ hμ hne => (hlam μ hμ hne).trans_eq hnorm
  obtain ⟨u, hu, hu0⟩ := exists_disentangler_fixedPointPair hσ.posSemidef htr
  refine ⟨L + 1, L.succ_pos, correlationLength (t : ℂ), C,
    correlationLength_pos (by rwa [hnorm]) (by rwa [hnorm]), hC, fun s hs ε hε M _ => ?_⟩
  have hsB := hinj s (by omega)
  obtain ⟨k, -, herr, hk⟩ := h s (by omega) hsB u hu hu0 ε hε M
  refine ⟨k, treeMERA (Kraus.block B s) (isInjective_block_two hsB) k u hu, hk, ?_⟩
  rwa [← norm_inner_normalizedMPVState_of_mpv_eq hζ (hmpv _)]

/-! ### Finite-range MERA approximations at every positive chain length -/

private theorem exists_power_mul_bounds {s Y : ℕ} (hs : 0 < s) (hY : s ≤ Y) :
    ∃ h : ℕ, 2 ^ h * s ≤ Y ∧ Y < 2 ^ h * (2 * s) := by
  have hq : Y / s ≠ 0 := (Nat.div_pos hY hs).ne'
  refine ⟨Nat.log 2 (Y / s), ?_, ?_⟩
  · exact (Nat.mul_le_mul_right s (Nat.pow_log_le_self 2 hq)).trans (Nat.div_mul_le_self Y s)
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) one_lt_two (Y / s)
    have h2 : Y < (Y / s + 1) * s := by
      have := Nat.lt_div_mul_add (a := Y) (b := s) hs
      nlinarith
    calc Y < (Y / s + 1) * s := h2
      _ ≤ 2 ^ (Nat.log 2 (Y / s) + 1) * s := Nat.mul_le_mul_right s h1
      _ = 2 ^ Nat.log 2 (Y / s) * (2 * s) := by rw [pow_succ]; ring

private theorem tree_height_bound {a b X : ℝ} {h : ℕ} (ha : 0 < a) (hb : 0 ≤ b)
    (hX : 0 ≤ X) (hh : (2 : ℝ) ^ h ≤ a * X + b + 1) :
    ((h + 2 : ℕ) : ℝ) ≤ (2 + Real.logb 2 (a + b + 1) + 1 / Real.log 2) *
      (1 + Real.log (X + 1)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : 0 < a * X + b + 1 := by positivity
  have hh' : (h : ℝ) ≤ Real.logb 2 (a * X + b + 1) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hp, Real.rpow_natCast]
    exact hh
  have hmul : a * X + b + 1 ≤ (a + b + 1) * (X + 1) := by nlinarith
  have hlog : Real.logb 2 (a * X + b + 1) ≤
      Real.logb 2 (a + b + 1) + Real.logb 2 (X + 1) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    exact Real.logb_le_logb_of_le one_lt_two hp hmul
  have hk : 0 ≤ Real.logb 2 (a + b + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have ht : 0 ≤ 1 / Real.log 2 := by positivity
  have hL : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by linarith)
  have hb2 : Real.logb 2 (X + 1) = 1 / Real.log 2 * Real.log (X + 1) := by
    rw [Real.logb]; ring
  rw [hb2] at hlog
  have hcross : 0 ≤ (2 + Real.logb 2 (a + b + 1)) * Real.log (X + 1) :=
    mul_nonneg (by linarith) hL
  push_cast
  nlinarith

private theorem exists_polarForest {d D s h c M N : ℕ} (A : MPSTensor d D)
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
  set a := 1 / r with ha
  set b : ℝ := max (Real.log K) 0 / r + s + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set C := 2 + Real.logb 2 (a + b + 1) + 1 / Real.log 2 with hCdef
  have hC : 2 ≤ C := by
    have : 0 ≤ Real.logb 2 (a + b + 1) := Real.logb_nonneg one_lt_two (by linarith)
    have hden : 0 ≤ 1 / Real.log 2 := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    dsimp [C]
    linarith
  refine ⟨4 * s, by omega, C, hC, fun ε hε N _ h0 => ?_⟩
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hcap : (2 : ℝ) ≤ C * (1 + Real.log (1 + max 0 (Real.log (N / ε)))) := by
    have hlog : 0 ≤ Real.log (1 + max 0 (Real.log (N / ε))) :=
      Real.log_nonneg (by linarith [le_max_left 0 (Real.log (N / ε))])
    have : 0 ≤ C * Real.log (1 + max 0 (Real.log (N / ε))) :=
      mul_nonneg (by linarith) hlog
    nlinarith
  by_cases hε1 : ε ≤ 1
  swap
  · obtain ⟨𝓜⟩ := UnequalMERA.nonempty_bond_one hd hN0 (by omega : 1 ≤ 4 * s)
    refine ⟨1, 0, 𝓜, hD, hcap, ?_⟩
    have := norm_nonneg ⟪𝓜.state, normalizedMPVState A N⟫_ℂ
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hlog0 : 0 ≤ Real.log (N / ε) :=
    Real.log_nonneg (hN1.trans (le_div_self (by positivity) hε hε1))
  have hdepth : ∀ h : ℕ, (2 : ℝ) ^ h ≤ a * Real.log (N / ε) + b + 1 →
      ((h + 2 : ℕ) : ℝ) ≤ C * (1 + Real.log (1 + max 0 (Real.log (N / ε)))) := by
    intro h hh
    simpa only [max_eq_right hlog0, add_comm (1 : ℝ) (Real.log (N / ε))] using
      (tree_height_bound ha0 hb0 hlog0 hh)
  have hphase := norm_inner_normalizedMPVState_of_mpv_eq hζ (hmpv N)
  have hself : ∀ v : MPVSpace (Fin d) N, ‖v‖ = 1 → 1 - ‖⟪v, v⟫_ℂ‖ ≤ ε := fun v hv => by
    rw [inner_self_eq_norm_sq_to_K, hv]
    norm_num [hε.le]
  have hB0 : mpvState B N ≠ 0 := mpvState_ne_zero_of_mpv_eq hζ (hmpv N) h0
  set Q := a * Real.log (N / ε) + b with hQ
  set q := ⌈Q⌉₊ with hqdef
  have hQq : Q ≤ q := Nat.le_ceil Q
  have hqQ : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsq : s ≤ q := by
    have : (s : ℝ) ≤ q := by
      have hnonneg : 0 ≤ a * Real.log (N / ε) + max (Real.log K) 0 / r + 1 := by positivity
      dsimp [Q, b] at hQq
      linarith
    exact_mod_cast this
  by_cases hqN : q ≤ N
  · have hq0 : 0 < q := hs0.trans_le hsq
    obtain ⟨m, ℓ, hm, hsum, hℓq, hℓ2⟩ := exists_remainderBlocks hq0 hqN
    have hinjℓ : ∀ k, Kraus.IsInjective (Kraus.block B (ℓ k)) := fun k =>
      hinjs _ (hsq.trans (hℓq k))
    have hω : ∑ p, star (fixedPointPair σ p) * fixedPointPair σ p = 1 := by
      rw [fixedPointPair_norm_sq hσ.posSemidef, htr]
    obtain ⟨h, hh1, hh2⟩ := exists_power_mul_bounds hs0 hsq
    obtain ⟨𝓜, h𝓜⟩ := exists_polarForest (c := 4 * s) B hD hs0 (Nat.succ_pos m) hinjs ℓ hsum
      (fun k => hh1.trans (hℓq k)) (fun k => (hℓ2 k).trans (by nlinarith))
      (fixedPointPair σ) hω
    refine ⟨D, h, 𝓜, le_rfl, hdepth h ?_, ?_⟩
    · have hp : 2 ^ h ≤ q := (Nat.le_mul_of_pos_right _ hs0).trans hh1
      have hp' : (2 : ℝ) ^ h ≤ q := by exact_mod_cast hp
      linarith
    · rw [h𝓜, ← hphase]
      refine (herr (m + 1) ℓ hsum q hℓq hinjℓ).trans ?_
      have hMN : ((m + 1 : ℕ) : ℝ) ≤ N := by
        rw [← hm]; exact_mod_cast Nat.div_le_self N q
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
      have hrq : Real.log K + Real.log N - Real.log ε ≤ r * q := by
        have h1 : r * Q ≤ r * q := mul_le_mul_of_nonneg_left hQq hr0.le
        have h2 : r * Q = Real.log (N / ε) + max (Real.log K) 0 + r * (s + 1) := by
          simp only [Q, b, a]; field_simp; ring
        rw [Real.log_div hNpos.ne' hε.ne'] at h2
        have : 0 ≤ r * (s + 1) := by positivity
        linarith [le_max_left (Real.log K) 0]
      calc K * (((m + 1 : ℕ) : ℝ) * Real.exp (-(r * q)))
          ≤ K * (N * Real.exp (-(r * q))) := by gcongr
        _ ≤ ε := mul_mul_exp_neg_le_of_log_le hK hNpos hε hrq
  · have hNQ : (N : ℝ) < Q := Nat.lt_ceil.mp (not_le.mp hqN)
    by_cases hsN : s ≤ N
    · have hsum : ∑ _ : Fin 1, N = N := by simp
      have hid := blockIsometryState_normalizedTracePair B N hsum
      have hinjN := hinjs N hsN
      have hω := sum_star_normalizedTracePair_mul B N hinjN hB0
      obtain ⟨h, hh1, hh2⟩ := exists_power_mul_bounds hs0 hsN
      obtain ⟨𝓜, h𝓜⟩ := exists_polarForest (c := 4 * s) B hD hs0 (by decide : 0 < 1) hinjs
        (fun _ : Fin 1 => N) hsum (fun _ => hh1) (fun _ => by nlinarith)
        (normalizedTracePair B N) hω
      refine ⟨D, h, 𝓜, le_rfl, hdepth h ?_, ?_⟩
      · have hp : 2 ^ h ≤ N := (Nat.le_mul_of_pos_right _ hs0).trans hh1
        have hp' : (2 : ℝ) ^ h ≤ N := by exact_mod_cast hp
        linarith
      · rw [h𝓜, hid, ← hphase]
        exact hself _ (norm_normalizedMPVState hB0)
    · obtain ⟨𝓜, h𝓜⟩ := UnequalMERA.exists_single_leaf hN0 (by omega : N ≤ 4 * s)
        (normalizedMPVState A N) (norm_normalizedMPVState h0)
      exact ⟨1, 0, 𝓜, hD, hcap, by rw [h𝓜]; exact hself _ (norm_normalizedMPVState h0)⟩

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
