/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
public import TNLean.MPS.FundamentalTheorem.Refinement.PeripheralRootRank
import Mathlib.Data.Int.GCD
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Channel.Schwarz.Closure
import QICLean.Kraus.BlockingTransfer
import QICLean.Kraus.IrreducibleAction
import QICLean.Spectral.Eigenvalue.EigenspaceMap
import TNLean.MPS.CanonicalForm.Periodic.Blocking.Spectrum
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible
import TNLean.MPS.FundamentalTheorem.Refinement.RootIrreducibility

/-!
# Refinement of matrix product states with peripheral transfer range

A transfer channel whose outputs lie in its peripheral space is divisible
only if there is a root that fits the original physical alphabet. The
refining tensor can keep the same bond dimension and be left canonical.
The forward implication for normalized periodic blocks gives an equivalence.
As a concrete consequence, if the transfer powers repeat from their first
step, every refinement order coprime to the repetition period is possible.

**Scope restriction (peripheral range):** These results address the converse
of arXiv:1708.00029, Theorem 4.1, lines 812--818, under a hypothesis on the
transfer range. The forward implication for block sums also requires weights
of modulus one, as in `DivisibleOfRefinable`. The unrestricted reverse
implication remains open. See
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open MPTensor
open scoped Matrix

namespace MPSTensor

variable {d D p : ℕ}

/-- A root of the transfer map on the same physical and virtual spaces.
Its Kraus rank is at most that of the target, even if the given physical
alphabet is redundant. -/
theorem exists_isLeftCanonical_root_of_peripheralRange (B : MPSTensor d D) (hp : 0 < p)
    (hran : LinearMap.range (Kraus.mapLM B) ≤ Module.End.peripheralSubspace (Kraus.mapLM B))
    (hdiv : IsPDivisibleChannel (Kraus.mapLM B) p) :
    ∃ A : MPSTensor d D, IsLeftCanonical A ∧ Kraus.mapLM B = Kraus.mapLM A ^ p ∧
      Channel.choiRank (Kraus.mapLM A) ≤ Channel.choiRank (Kraus.mapLM B) := by
  obtain ⟨G, hG, hpow, hle⟩ := exists_channel_root_choiRank_le_of_peripheralRange hp hdiv hran
  have hb : Channel.choiRank G ≤ d :=
    hle.trans (Channel.choiRank_le_of_hasKrausCard ⟨B, fun _ ↦ rfl⟩)
  obtain ⟨A, ha⟩ := exists_tensor_of_hasKrausRankLE
    ⟨Channel.choiRank G, hb, Channel.hasKrausCard_choiRank_of_cp hG.cp⟩
  refine ⟨A, ?_, by rwa [ha], by rwa [ha]⟩
  exact kraus_sum_conjTranspose_mul_of_tp A G (fun X ↦ LinearMap.congr_fun ha.symm X) hG.tp

/-- **Theorem 4.1, converse for transfer maps with peripheral range.**
One translationally invariant tensor on the same physical alphabet works
simultaneously for every positive chain length. -/
theorem isPRefinable_of_isPDivisibleChannel_of_peripheralRange
    (B : MPSTensor d D) (hp : 0 < p)
    (hran : LinearMap.range (Kraus.mapLM B) ≤ Module.End.peripheralSubspace (Kraus.mapLM B))
    (hdiv : IsPDivisibleChannel (Kraus.mapLM B) p) : IsPRefinable B p := by
  obtain ⟨A, -, hpow, -⟩ := exists_isLeftCanonical_root_of_peripheralRange B hp hran hdiv
  apply isPRefinable_of_transferMap_eq_block B A hp
  rwa [Kraus.transferMap_block]

/-- Theorem 4.1 for a single periodic block with peripheral transfer range. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_of_peripheralRange
    {m : ℕ} (B : MPSTensor d D) (hPer : IsPeriodic m B) (hp : 0 < p)
    (hran : LinearMap.range (Kraus.mapLM B) ≤ Module.End.peripheralSubspace (Kraus.mapLM B)) :
    IsPDivisibleChannel (Kraus.mapLM B) p ↔ IsPRefinable B p :=
  ⟨isPRefinable_of_isPDivisibleChannel_of_peripheralRange B hp hran,
    isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hPer hp⟩

/-- The corrected Theorem 4.1 equivalence for a sum of periodic blocks
with weights of modulus one and peripheral transfer range. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_peripheralRange
    {r : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (period : Fin r → ℕ) (hPer : ∀ k, IsPeriodic (period k) (B k)) (hp : 0 < p)
    (hran : LinearMap.range (Kraus.mapLM (toTensorFromBlocks μ B)) ≤
      Module.End.peripheralSubspace (Kraus.mapLM (toTensorFromBlocks μ B))) :
    IsPDivisibleChannel (Kraus.mapLM (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p :=
  ⟨isPRefinable_of_isPDivisibleChannel_of_peripheralRange _ hp hran,
    isPDivisibleChannel_of_isPRefinable_toTensorFromBlocks B μ hμ period hPer hp⟩

/-- A return time for the first transfer step gives refinements of every
coprime order, with no root supplied. The return time need not be minimal. -/
theorem isPRefinable_of_coprime_of_transferMap_pow_succ_eq (B : MPSTensor d D)
    (hB : IsChannel (Kraus.mapLM B)) {q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (he : Kraus.mapLM B ^ (q + 1) = Kraus.mapLM B) :
    IsPRefinable B p := by
  obtain ⟨r, k, hr⟩ : ∃ r k : ℕ, r * p = q * k + 1 := by
    by_cases hq' : q = 1
    · exact ⟨1, p - 1, by rw [hq', one_mul, one_mul]; omega⟩
    obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
    refine ⟨r, p * r / q, ?_⟩
    rw [mul_comm, add_comm, ← hr, Nat.mod_add_div]
  have hrep (k : ℕ) : Kraus.mapLM B ^ (q * k + 1) = Kraus.mapLM B := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, add_assoc, pow_add, he, ← pow_succ, ih]
  apply isPRefinable_of_isPDivisibleChannel_of_peripheralRange B hp
    (range_le_peripheralSubspace_of_pow_succ_eq hB hq he)
  exact ⟨Kraus.mapLM B ^ r, ⟨hB.cp.pow r, hB.tp.pow r⟩, by rw [← pow_mul, hr, hrep]⟩

end MPSTensor

/-!
## Which refinement orders are possible for a periodic tensor?

For a single periodic block of period \(m\), every refinement order is
coprime to \(m\). Conversely, if the transfer map takes values in its
peripheral space, every coprime order works. This includes the case where
the transfer map has linear rank \(m\), the smallest possible value at
period \(m\). Linear rank counts the dimension of the space of outputs.
Choi rank counts the minimal number of Kraus operators.

**Scope restriction (peripheral range):** The necessary condition holds for
every periodic block. Sufficiency is proved here for peripheral range.
The unrestricted converse of arXiv:1708.00029, Theorem 4.1, lines 812--818,
is discussed in `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

namespace MPSTensor

variable {d D m p : ℕ} {B : MPSTensor d D}

/-- A channel root of an irreducible periodic block has the same period,
which must be coprime to the order of the root. -/
theorem IsPeriodic.coprime_of_isPDivisibleChannel (hB : IsPeriodic m B) (hp : 0 < p)
    (hdiv : IsPDivisibleChannel (Kraus.mapLM B) p) : p.Coprime m := by
  have : NeZero D := ⟨hB.bondDim_ne_zero⟩
  obtain ⟨F, hF, hpow⟩ := hdiv
  obtain ⟨r, A, hA, hTP⟩ := hF.exists_kraus_map_eq_and_normalized
  have he : Kraus.mapLM B = Kraus.mapLM (Kraus.block A p) := by
    rw [Kraus.transferMap_block, ← hA, hpow]
  have hirr := isIrreducibleFamily_of_transferMap_eq_block B A p hB.irreducible he
  obtain ⟨n, hper⟩ := exists_isPeriodic_of_irreducible_of_isLeftCanonical A hirr hTP
  have hc := IsPeriodic.coprime_of_isIrreducibleFamily_block A hper p (by
    apply Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM
    rw [← he]
    exact Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hB.irreducible)
  have hmn := period_eq_of_setOf_pow_eq_one hB.period_pos hper.period_pos (by
    rw [← hB.peripheral_eq, he, hper.peripheral_block hp, hc.gcd_eq_one, Nat.div_one])
  exact hmn.symm ▸ hc.symm

/-- The peripheral action has exact return time \(m\), so if the entire range
is peripheral the transfer map itself returns after \(m\) more steps. -/
theorem IsPeriodic.transferMap_pow_succ_eq_of_peripheralRange (hB : IsPeriodic m B)
    (hran : LinearMap.range (Kraus.mapLM B) ≤ Module.End.peripheralSubspace (Kraus.mapLM B)) :
    Kraus.mapLM B ^ (m + 1) = Kraus.mapLM B := by
  have hE := Kraus.isChannel_mapLM B hB.leftCanonical
  have h : Module.End.peripheralSubspace (Kraus.mapLM B) ≤
      Module.End.eigenspace (Kraus.mapLM B ^ m) 1 := by
    rw [hE.pos.peripheralSubspace_eq_iSup_eigenspace hE.tp]
    refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
    have he : μ ^ m = 1 := by rwa [hB.peripheral_eq] at hμ
    intro X hX
    rw [Module.End.mem_eigenspace_iff, Module.End.pow_apply_of_mem_eigenspace hX, he]
  apply LinearMap.ext
  intro Y
  rw [pow_succ, mul_apply_eq_comp, Module.End.mem_eigenspace_iff.mp (h (hran ⟨Y, rfl⟩)), one_smul]

/-- Under peripheral range the possible refinement orders are exactly the
positive integers coprime to the period. This test does not require finding a root. -/
theorem IsPeriodic.isPRefinable_iff_coprime_of_peripheralRange (hB : IsPeriodic m B) (hp : 0 < p)
    (hran : LinearMap.range (Kraus.mapLM B) ≤ Module.End.peripheralSubspace (Kraus.mapLM B)) :
    IsPRefinable B p ↔ p.Coprime m := by
  refine ⟨fun h ↦ hB.coprime_of_isPDivisibleChannel hp
    (isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hB hp h), fun hc ↦ ?_⟩
  exact isPRefinable_of_coprime_of_transferMap_pow_succ_eq B
    (Kraus.isChannel_mapLM B hB.leftCanonical) hp hB.period_pos hc
    (hB.transferMap_pow_succ_eq_of_peripheralRange hran)

private theorem IsPeriodic.period_le_finrank_range_inf_peripheralSubspace
    (hB : IsPeriodic m B) :
    m ≤ Module.finrank ℂ (LinearMap.range (Kraus.mapLM B) ⊓
      Module.End.peripheralSubspace (Kraus.mapLM B) : Submodule ℂ _) := by
  let E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) := Kraus.mapLM B
  obtain ⟨ω, hω⟩ := hB.primitiveRoot
  let μ (i : Fin m) := ω ^ (i : ℕ)
  have hinj : Function.Injective μ := fun i j hij ↦ Fin.ext (hω.pow_inj i.isLt j.isLt hij)
  have hm (i) : μ i ∈ peripheralEigenvalues E := by
    unfold E
    rw [hB.peripheral_eq]
    change (ω ^ (i : ℕ)) ^ m = 1
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  choose X hX using fun i ↦ (hm i).1.exists_hasEigenvector
  have hli := E.eigenvectors_linearIndependent' μ hinj X hX
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range X)) = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine hdim.ge.trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  constructor
  · have hn : μ i ≠ 0 := norm_ne_zero_iff.mp (by rw [(hm i).2]; exact one_ne_zero)
    exact ⟨(μ i)⁻¹ • X i, by
      change E _ = _
      rw [map_smul, (hX i).apply_eq_smul, inv_smul_smul₀ hn]⟩
  · have hE := Kraus.isChannel_mapLM B hB.leftCanonical
    rw [hE.pos.peripheralSubspace_eq_iSup_eigenspace hE.tp]
    exact (le_iSup₂_of_le (μ i) (hm i) le_rfl : E.eigenspace (μ i) ≤ _) (hX i).1

/-- The linear rank of a transfer map is at least the period. -/
theorem IsPeriodic.period_le_finrank_range (hB : IsPeriodic m B) :
    m ≤ Module.finrank ℂ (LinearMap.range (Kraus.mapLM B)) :=
  hB.period_le_finrank_range_inf_peripheralSubspace.trans (Submodule.finrank_mono inf_le_left)

/-- A rank test using only the transfer map and the period. When its image
has the minimum possible dimension, divisibility and refinement are decided
by coprimality. -/
theorem IsPeriodic.isPRefinable_iff_coprime_of_finrank_range_le
    (hB : IsPeriodic m B) (hp : 0 < p)
    (hrank : Module.finrank ℂ (LinearMap.range (Kraus.mapLM B)) ≤ m) :
    IsPRefinable B p ↔ p.Coprime m := by
  apply hB.isPRefinable_iff_coprime_of_peripheralRange hp
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left
    (hrank.trans hB.period_le_finrank_range_inf_peripheralSubspace))

end MPSTensor
