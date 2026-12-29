/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
public import QICLean.Channel.Peripheral.Projection.SpectralProjection
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import QICLean.Channel.Peripheral.Projection.CesaroRecurrence
import QICLean.Channel.Schwarz.Closure
import TNLean.MPS.FundamentalTheorem.Refinement.SectorDynamics
import TNLean.MPS.FundamentalTheorem.Refinement.SectorExtension

/-!
# Rank-bounded channel roots on the peripheral range

Given any channel, a second channel agrees with its reversible dynamics
immediately and attains the prescribed asymptotic dynamics exactly from
step two onwards. Its Choi rank is at most the rank of every prescribed
positive step and at most the larger of twice the dimension minus one and
one quarter of its square. If the peripheral space contains an invertible matrix,
the rank is at most twice the ambient dimension minus one.

Consequently every divisible channel with peripheral range has a root of
no greater Choi rank. The original root may have larger rank.

**Scope restriction (peripheral range):** In the application to the converse
of arXiv:1708.00029, Theorem 4.1, lines 812--818, the transfer map must have
all its outputs in its peripheral spectral subspace. The unrestricted
root-selection problem remains open. See
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius

namespace MPSTensor

variable {D p : ℕ} {F E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- Once a power agrees with the projected evolution, agreement on the
peripheral space propagates the equality to every subsequent power. -/
theorem pow_eq_of_agree_on_peripheralSubspace {G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    {k : ℕ} (ha : ∀ Y ∈ F.peripheralSubspace, G Y = F Y)
    (hpow : G ^ k = F ^ k * F.peripheralProjection) :
    ∀ n, k ≤ n → G ^ n = F ^ n * F.peripheralProjection := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hpow
  | succ n _ ih =>
    rw [pow_succ', ih, pow_succ' F, mul_assoc]
    apply LinearMap.ext
    intro Y
    rw [mul_apply_eq_comp, mul_apply_eq_comp F]
    apply ha
    rw [← (F.commute_peripheralProjection.pow_right n).eq, mul_apply_eq_comp]
    exact F.peripheralProjection_apply_mem _

/-- **Two steps to the asymptotic dynamics.** The same channel realizes
every prescribed power from the second onwards. Its rank is bounded by
each projected power's rank, and is linear in the ambient dimension if
the recurrent subspace has full support. For dimensions at least eight
the uniform bound is the integer part of one quarter of the squared
dimension, including arbitrary transient inputs. -/
theorem exists_channel_asymptotic_powers_choiRank_le (hF : IsChannel F) :
    ∃ G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel G ∧ (∀ Y ∈ F.peripheralSubspace, G Y = F Y) ∧
      (∀ n, 2 ≤ n → G ^ n = F ^ n * F.peripheralProjection) ∧
      (∀ n, 0 < n → Channel.choiRank G ≤ Channel.choiRank (F ^ n * F.peripheralProjection)) ∧
      ((∃ Y ∈ F.peripheralSubspace, IsUnit Y) → Channel.choiRank G ≤ 2 * D - 1) ∧
      Channel.choiRank G ≤ max (2 * D - 1) (D ^ 2 / 4) := by
  obtain ⟨K, d, m, W, w, π, U, hW, hd, hm, hw, hw₁, hU, hmem, hact⟩ :=
    SectorTransport.exists_peripheral_coordinates hF
  have hfix X := F.peripheralProjection_apply_of_mem ((hmem _).2 ⟨X, rfl⟩)
  have hran Y := (hmem _).1 (F.peripheralProjection_apply_mem Y)
  obtain ⟨G, hG, hagree, hpow, hle, hlinear, hcap⟩ :=
    SectorTransport.exists_two_step_realization hF hF.peripheralProjection hW hd hm hw hw₁
      hfix hran hU hact
  have ha (Y) (hY : Y ∈ F.peripheralSubspace) : G Y = F Y := by
    obtain ⟨X, rfl⟩ := (hmem _).1 hY
    exact hagree X
  refine ⟨G, hG, ha, pow_eq_of_agree_on_peripheralSubspace ha hpow, hle, ?_, hcap⟩
  rintro ⟨Y, hY, hu⟩
  have hfull := SectorTransport.sectorProj_eq_one_of_isUnit hW hu ((hmem _).1 hY)
  exact hlinear hfull

/-- The peripheral range of a positive power lies in the peripheral space of
the original channel. Recurrence times for the power give recurrence times
for that channel by multiplication by \(p\). -/
theorem peripheralSubspace_pow_le (hF : IsChannel F) (hp : 0 < p) :
    (F ^ p).peripheralSubspace ≤ F.peripheralSubspace := by
  intro Y hY
  rw [← F.range_peripheralProjection, Module.End.mem_range_peripheralProjection_iff hF.pos hF.tp]
  rw [← (F ^ p).range_peripheralProjection,
    Module.End.mem_range_peripheralProjection_iff (hF.pos.pow p) (hF.tp.pow p)] at hY
  intro ε hε
  obtain ⟨n, hn, hclose⟩ := hY ε hε
  exact ⟨p * n, Nat.mul_pos hp hn, by rwa [pow_mul]⟩

/-- A supplied channel root can be replaced without changing its action on
the peripheral space if the target has already reached that space. -/
theorem exists_replacement_root_choiRank_le_of_peripheralRange
    (hF : IsChannel F) (hp : 0 < p) (hpow : E = F ^ p)
    (hran : LinearMap.range E ≤ E.peripheralSubspace) :
    ∃ G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel G ∧ E = G ^ p ∧ Channel.choiRank G ≤ Channel.choiRank E ∧
      (∀ Y ∈ F.peripheralSubspace, G Y = F Y) ∧
      (2 ≤ p → (∃ Y ∈ LinearMap.range E, IsUnit Y) → Channel.choiRank G ≤ 2 * D - 1) ∧
      (2 ≤ p → Channel.choiRank G ≤ max (2 * D - 1) (D ^ 2 / 4)) := by
  subst E
  by_cases hp' : 2 ≤ p
  swap
  · have : p = 1 := by omega
    exact ⟨F, hF, rfl, by simp [this], fun _ _ ↦ rfl,
      fun h ↦ (hp' h).elim, fun h ↦ (hp' h).elim⟩
  have he : F ^ p * F.peripheralProjection = F ^ p := by
    rw [← (F.commute_peripheralProjection.pow_right p).eq]
    exact LinearMap.ext fun Y ↦ F.peripheralProjection_apply_of_mem
      (peripheralSubspace_pow_le hF hp (hran ⟨Y, rfl⟩))
  obtain ⟨G, hG, ha, hpow, hle, hlin, hcap⟩ :=
    exists_channel_asymptotic_powers_choiRank_le hF
  refine ⟨G, hG, he.symm.trans (hpow p hp').symm, by simpa only [he] using hle p hp, ha,
    ?_, fun _ ↦ hcap⟩
  rintro _ ⟨Y, hY, hu⟩
  exact hlin ⟨Y, peripheralSubspace_pow_le hF hp (hran hY), hu⟩

/-- Rank-bounded root selection for every divisible channel with peripheral
range. No bound on bond dimension, number of sectors or multiplicities is required.
See arXiv:1708.00029, Theorem 4.1, converse, lines 812--818. -/
theorem exists_channel_root_choiRank_le_of_peripheralRange (hp : 0 < p)
    (hdiv : IsPDivisibleChannel E p) (hran : LinearMap.range E ≤ E.peripheralSubspace) :
    ∃ G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel G ∧ E = G ^ p ∧ Channel.choiRank G ≤ Channel.choiRank E := by
  obtain ⟨F, hF, hpow⟩ := hdiv
  obtain ⟨G, hG, he, hle, -⟩ :=
    exists_replacement_root_choiRank_le_of_peripheralRange hF hp hpow hran
  exact ⟨G, hG, he, hle⟩

/-- A sufficient criterion that avoids spectral data. It includes all
idempotent channels and all channels periodic from their first step. -/
theorem range_le_peripheralSubspace_of_pow_succ_eq (hE : IsChannel E) {q : ℕ} (hq : 0 < q)
    (he : E ^ (q + 1) = E) : LinearMap.range E ≤ E.peripheralSubspace := by
  rintro _ ⟨Y, rfl⟩
  rw [← E.range_peripheralProjection, Module.End.mem_range_peripheralProjection_iff hE.pos hE.tp]
  intro ε hε
  refine ⟨q, hq, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_succ, he, sub_self, norm_zero]
  exact hε.le

end MPSTensor
