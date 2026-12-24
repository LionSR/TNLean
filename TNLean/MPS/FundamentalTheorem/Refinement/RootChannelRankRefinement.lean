/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Channel.KrausMap.KrausRank
public import QICLean.Channel.Semigroup.LindbladForm.GKSLTheorem
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import QICLean.Channel.PSDConeAutomorphism.IrreduciblePositiveRoot
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.PSDConeAutomorphism.InjectivePositiveMapRank
import QICLean.Channel.PSDConeAutomorphism.UnitalChannelRank

/-!
# Tensor refinement from channel-root rank bounds

This module derives matrix-product-state refinement and root-rigidity
consequences for the converse of arXiv:1708.00029, Theorem 4.1, lines
812--818, from the channel-root rank inequalities and irreducible-power
rigidity theorems in `QICLean.Channel.PSDConeAutomorphism`:

* Any completely positive root whose Choi rank is at most that of the
  target transfer map gives a `p`-refinement on the original alphabet.
* Any unital channel root — and in particular any channel root of an
  irreducible unital transfer map, even when singular — yields a
  `p`-refinement in arbitrary bond dimension.
* Any transfer map of the commuting projected-semigroup form
  `exp(t L) P` with a GKSL generator `L`, an idempotent channel `P`,
  and `t ≥ 0` is `p`-refinable for every `p > 0`, including singular
  nonunital and reducible targets.
* For an irreducible trace-preserving tensor, every completely positive
  root is a channel, and every complex-linear perturbation in the kernel
  of the linearized power map has zero output trace.

Roots that move in a linear family inside one Choi face are treated in
`RootRankNullFamily`.

**Scope restriction (structured singular transfer maps):** Each refinement
criterion here imposes an explicit structural hypothesis on the transfer
map or on a supplied root — unitality with irreducibility, or a commuting
projected-semigroup representation — relative to the unrestricted converse of arXiv:1708.00029,
Theorem 4.1, lines 812--818. The general singular nonunital root-selection
problem remains open; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

namespace MPSTensor

/-- A completely positive root of a tensor's transfer map gives a
`p`-refinement on the original physical alphabet whenever its Choi rank
is at most the Choi rank of the target transfer map. Source context:
arXiv:1708.00029, Theorem 4.1, converse, lines 812--818. -/
theorem isPRefinable_of_cp_root_choiRank_le_transferMap
    {d D p : ℕ} (B : MPSTensor d D) (hp : 0 < p)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsCPMap F)
    (hpow : Kraus.mapLM B = F ^ p)
    (hRank : Channel.choiRank F ≤ Channel.choiRank (Kraus.mapLM B)) :
    IsPRefinable B p := by
  have hBound : Channel.choiRank F ≤ d :=
    hRank.trans (Channel.choiRank_le_of_hasKrausCard ⟨B, by intro X; simp⟩)
  exact isPRefinable_of_channel_root_hasKrausRankLE B hp F hpow
    ⟨Channel.choiRank F, hBound, Channel.hasKrausCard_choiRank_of_cp hF⟩

/-- Any unital channel root of a tensor's transfer map yields a
`p`-refinement on the original physical alphabet, in arbitrary bond
dimension and without irreducibility or invertibility assumptions.
Source context: arXiv:1708.00029, Theorem 4.1, converse, lines 812--818. -/
theorem isPRefinable_of_unital_channel_root
    {d D p : ℕ} (B : MPSTensor d D) (hp : 0 < p)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hF : IsChannel F) (hOne : F 1 = 1)
    (hpow : Kraus.mapLM B = F ^ p) :
    IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_unital hF hOne hp)

/-- Channel divisibility gives a `p`-refinement whenever the target
transfer map is irreducible and unital, in arbitrary bond dimension and
including singular targets. No bounded-root assumption is made.
Source context: arXiv:1708.00029, Theorem 4.1, converse, lines 812--818. -/
theorem isPRefinable_of_isPDivisibleChannel_of_irreducible_unital
    {d D p : ℕ} (B : MPSTensor d D) (hp : 0 < p)
    (hIrr : IsIrreducibleMap (Kraus.mapLM B))
    (hOne : Kraus.mapLM B 1 = 1)
    (hDiv : IsPDivisibleChannel (Kraus.mapLM B) p) :
    IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  have hIrrF : IsIrreducibleMap (F ^ p) := hpow ▸ hIrr
  have hOneF : (F ^ p) 1 = 1 := by rwa [← hpow]
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_irreducible_unital hF hp hIrrF hOneF)

/-- Every tensor whose transfer map is a commuting idempotent channel
followed by Markovian evolution is `p`-refinable for every positive
exponent on its original physical alphabet. Singular nonunital and
reducible targets in arbitrary bond dimension are allowed. Source context:
arXiv:1708.00029, Theorem 4.1, converse, lines 812--818. -/
theorem isPRefinable_of_projected_semigroup_transfer
    {d D p : ℕ} (B : MPSTensor d D) (hp : 0 < p)
    {L P : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hL : IsGKSLGenerator L) (hP : IsChannel P) (hIdem : P * P = P)
    (hComm : Commute P L) {t : ℝ} (ht : 0 ≤ t)
    (hB : Kraus.mapLM B = expSemigroup L t * P) :
    IsPRefinable B p := by
  obtain ⟨F, hF, hpow, hRank⟩ :=
    Channel.exists_root_choiRank_le_of_projected_semigroup hL hP hIdem hComm ht hp
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp
    (hB.trans hpow.symm) (hB ▸ hRank)

/-- Every completely positive root of an irreducible trace-preserving
tensor's transfer map is automatically a quantum channel. Source context:
arXiv:1708.00029, Theorem 4.1, converse, lines 812--818. -/
theorem isChannel_of_cp_root_of_isIrreducibleFamily_isTP
    {d D p : ℕ} (B : MPSTensor d D) (hp : 0 < p)
    (hIrr : Kraus.IsIrreducibleFamily B) (hTP : Kraus.IsTP B)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsCPMap F)
    (hpow : Kraus.mapLM B = F ^ p) :
    IsChannel F := by
  have hIrrF : IsIrreducibleMap (F ^ p) := by
    rw [← hpow]
    exact Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hIrr
  have hTPF : IsTracePreservingMap (F ^ p) := by
    rw [← hpow]
    exact (Kraus.isChannel_mapLM B hTP).tp
  exact ⟨hF, hF.isPositiveMap.isTracePreservingMap_of_irreducible_pow hp hTPF hIrrF⟩

/-- For an irreducible trace-preserving tensor and a positive root of its
transfer map, every complex-linear perturbation in the kernel of the
linearized power map has zero output trace on every input. Source context:
arXiv:1708.00029, Theorem 4.1, converse, lines 812--818. -/
theorem trace_eq_zero_of_root_power_linearization_eq_zero
    {d D p : ℕ} (B : MPSTensor d D) (hp : 0 < p)
    (hIrr : Kraus.IsIrreducibleFamily B) (hTP : Kraus.IsTP B)
    {F H : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsPositiveMap F)
    (hpow : Kraus.mapLM B = F ^ p)
    (hH : ∑ k ∈ Finset.range p, F ^ k * H * F ^ (p - 1 - k) = 0) :
    ∀ X : Matrix (Fin D) (Fin D) ℂ, Matrix.trace (H X) = 0 := by
  have hIrrF : IsIrreducibleMap (F ^ p) := by
    rw [← hpow]
    exact Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hIrr
  have hTPF : IsTracePreservingMap (F ^ p) := by
    rw [← hpow]
    exact (Kraus.isChannel_mapLM B hTP).tp
  exact hF.trace_eq_zero_of_power_linearization_eq_zero hp hTPF hIrrF hH

end MPSTensor
