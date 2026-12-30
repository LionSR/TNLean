/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.OutputCompression
public import TNLean.MPS.FundamentalTheorem.Refinement.PeripheralRootRank
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import TNLean.MPS.FundamentalTheorem.Refinement.TransientExample

/-!
# The exact worst-case rank of a root with peripheral target range

In dimension at least seven, for every order at least two, the smallest
uniform Kraus budget for divisible channels with peripheral range is
the integer part of one quarter of the squared dimension. The same
budget suffices for simultaneous realization of all projected powers.
The extremizers are idempotent channels with transient inputs.

The lower bound concerns the specified channel. It need not hold for a
different transfer map representing the same matrix product vectors.
This distinction matters in the converse of arXiv:1708.00029, Theorem 4.1.
-/

@[expose] public section

open MPTensor
open scoped Matrix

namespace MPSTensor

variable {D p : ℕ}

local notation "EndMat" => Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)

private theorem quadratic_dominates (hd : 7 ≤ D) :
    max (D + (D - 2)) (D ^ 2 / 4) = D ^ 2 / 4 := by
  have : 8 * D ≤ D ^ 2 + 8 := by nlinarith
  omega

/-- **Exact uniform rank at every order.** Among divisible targets with
peripheral range, the worst minimum Choi rank at order \(p\ge2\) is exactly
\(\lfloor D^2/4\rfloor\) for \(D\ge7\). The root may also respect the target's own rank. -/
theorem isLeast_root_choiRank_of_peripheralRange (hd : 7 ≤ D) (hp : 2 ≤ p) :
    IsLeast {r : ℕ | ∀ E : EndMat, IsPDivisibleChannel E p →
      LinearMap.range E ≤ E.peripheralSubspace →
      ∃ G : EndMat, IsChannel G ∧ E = G ^ p ∧
        Channel.choiRank G ≤ Channel.choiRank E ∧ Channel.choiRank G ≤ r} (D ^ 2 / 4) := by
  constructor
  · rintro E ⟨F, hF, hpow⟩ hran
    obtain ⟨G, hG, he, hle, -, -, hb⟩ :=
      exists_replacement_root_choiRank_le_of_peripheralRange hF (by omega) hpow hran
    exact ⟨G, hG, he, hle, (hb hp).trans_eq (quadratic_dominates hd)⟩
  · intro r hr
    obtain ⟨E, hE, he, -, hrank, -, hall⟩ :=
      Transient.exists_idempotent_all_roots_quadratic (D := D) (by omega)
    have hi : IsIdempotentElem E := by rw [pow_two] at he; exact he
    have hdiv : IsPDivisibleChannel E p := ⟨E, hE, (hi.pow_eq (by omega : p ≠ 0)).symm⟩
    obtain ⟨G, hG, hg, -, hb⟩ :=
      hr E hdiv (range_le_peripheralSubspace_of_pow_succ_eq hE one_pos he)
    exact (hrank.symm.trans (hall p (by omega) G hG.cp hg.symm).symm).trans_le hb

/-- **Exact uniform rank for simultaneous realization.** Requiring a
single channel to realize every asymptotic power from time two, with
the prescribed peripheral action from time one, costs no more in the
worst case than realizing just the second step. -/
theorem isLeast_asymptotic_powers_choiRank (hd : 7 ≤ D) :
    IsLeast {r : ℕ | ∀ F : EndMat, IsChannel F →
      ∃ G : EndMat, IsChannel G ∧
        (∀ Y ∈ F.peripheralSubspace, G Y = F Y) ∧
        (∀ n, 2 ≤ n → G ^ n = F ^ n * F.peripheralProjection) ∧
        Channel.choiRank G ≤ r} (D ^ 2 / 4) := by
  constructor
  · intro F hF
    obtain ⟨G, hG, ha, he, -, -, hb⟩ := exists_channel_asymptotic_powers_choiRank_le hF
    exact ⟨G, hG, ha, he, hb.trans_eq (quadratic_dominates hd)⟩
  · intro r hr
    obtain ⟨E, hE, he, -, hrank, -, hall⟩ :=
      Transient.exists_idempotent_all_roots_quadratic (D := D) (by omega)
    obtain ⟨G, hG, -, hg, hb⟩ := hr E hE
    have hran := range_le_peripheralSubspace_of_pow_succ_eq hE one_pos he
    have heq : G ^ 2 = E := by
      rw [hg 2 le_rfl, he, ← E.commute_peripheralProjection.eq]
      exact LinearMap.ext fun Y ↦ E.peripheralProjection_apply_of_mem (hran ⟨Y, rfl⟩)
    exact (hrank.symm.trans (hall 2 (by decide) G hG.cp heq).symm).trans_le hb

/-- **Exact separation between maps and states.** A single idempotent
target forces every completely positive root to have \(\lfloor D^2/4\rfloor\)
Kraus operators. For the periodic states, each fine alphabet of positive
size admits one tensor working at exactly the orders allowed by the
dimension of the physical isometry. This holds for every representation
of the target, including those with redundant physical labels. -/
theorem exists_idempotent_sharp_refinement_costs (hd : 4 ≤ D) :
    ∃ E : EndMat, IsChannel E ∧ E ^ 2 = E ∧ Channel.choiRank E = D ^ 2 / 4 ∧
      (∀ p : ℕ, 0 < p → ∀ F : EndMat,
        IsCPMap F → F ^ p = E → Channel.choiRank F = D ^ 2 / 4) ∧
      ∀ r : ℕ, 0 < r → ∃ A : MPSTensor r (D - D / 2), IsLeftCanonical A ∧
        ∀ p : ℕ, 0 < p → ∀ {s : ℕ} (B : MPSTensor s D), Kraus.mapLM B = E →
          ((∃ V : Matrix (Fin p → Fin r) (Fin s) ℂ, Vᴴ * V = 1 ∧
            ∀ N, 0 < N → ∀ τ : Fin N → Fin p → Fin r,
              coeff (Kraus.block A p) (List.ofFn τ) =
                ∑ σ : Fin N → Fin s, (∏ k, V (τ k) (σ k)) * coeff B (List.ofFn σ)) ↔
            s ≤ r ^ p) := by
  obtain ⟨E, he, hid, -, hr, ⟨U, hu, hout, hc⟩, hall⟩ :=
    Transient.exists_idempotent_all_roots_quadratic hd
  refine ⟨E, he, hid, hr, fun p hp F hf heq ↦ (hall p hp F hf heq).trans hr, fun r hr ↦ ?_⟩
  obtain ⟨A, ha, hiso⟩ := exists_tensor_for_compressed_powers he hu hout (hc.trans hr)
  have hi : IsIdempotentElem E := by rw [pow_two] at hid; exact hid
  refine ⟨A, ha, fun p hp {s} B hb ↦ ⟨?_, hiso p hp B (hb.trans (hi.pow_eq hp.ne').symm)⟩⟩
  rintro ⟨V, hv, -⟩
  simpa using Matrix.IsIsometry.card_le V hv

end MPSTensor
