/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.BlockingTransfer
public import TNLean.MPS.FundamentalTheorem.Refinement.PeripheralRootRank
import QICLean.Channel.KrausMap.KrausFreedom
import QICLean.Channel.KrausMap.KrausRectangular
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Channel.Peripheral.Projection.CesaroRecurrence
import QICLean.Kraus.Transfer
import TNLean.MPS.FundamentalTheorem.Refinement.OutputCompression
import TNLean.MPS.FundamentalTheorem.Refinement.SectorDynamics
import TNLean.MPS.FundamentalTheorem.Refinement.SectorExtension

/-!
# A common fine tensor for every asymptotic power

The physical alphabet can be chosen once, independently of the blocking
length. For every length at least two, a local isometry relates the blocked
tensor to any minimal Kraus representation of the corresponding projected
power. The construction is valid for arbitrary channels, including ones
with transient input states.

This concerns the projected transfer powers. It gives a refinement of the
original powers only at lengths where projection leaves the power unchanged.
-/

@[expose] public section

open MPTensor
open scoped Matrix

namespace MPSTensor

variable {d D : ℕ} {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- The words of length \(n\) on the fine alphabet give a Kraus family for the
\(n\)-th transfer power. -/
theorem choiRank_transferMap_pow_le (A : MPSTensor d D) (n : ℕ) :
    Channel.choiRank (Kraus.mapLM A ^ n) ≤ d ^ n := by
  rw [← Kraus.transferMap_block, Channel.choiRank_mapLM_eq_finrank_span]
  refine (finrank_range_le_card (R := ℂ) (Kraus.block A n)).trans ?_
  simp

/-- Every completely positive map has a minimal Kraus family. Its words
bound the Choi rank of each power, including the square of any candidate root. -/
theorem choiRank_pow_le (hF : IsCPMap F) (n : ℕ) :
    Channel.choiRank (F ^ n) ≤ Channel.choiRank F ^ n := by
  obtain ⟨A, hA⟩ := Channel.hasKrausCard_choiRank_of_cp hF
  have ha : F = Kraus.mapLM A := LinearMap.ext hA
  conv_lhs => rw [ha]
  exact choiRank_transferMap_pow_le A n

/-- A square root of a full Choi rank map needs at least \(D\) letters. -/
theorem le_choiRank_of_sq_full (hF : IsCPMap F)
    (hfull : Channel.choiRank (F ^ 2) = D ^ 2) : D ≤ Channel.choiRank F :=
  (Nat.pow_le_pow_iff_left two_ne_zero).mp (hfull.symm.trans_le (choiRank_pow_le hF 2))

/-- One left-canonical tensor simultaneously refines minimal tensors for
every projected power of length at least two. The common fine alphabet is
no larger than *each* coarse alphabet. For full peripheral support it has at
most \(2D-1\) letters. -/
theorem exists_tensor_for_asymptotic_powers (hF : IsChannel F) :
    ∃ (r : ℕ) (A : MPSTensor r D), IsLeftCanonical A ∧ r ≤ max (2 * D - 1) (D ^ 2 / 4) ∧
      ((∃ Y ∈ F.peripheralSubspace, IsUnit Y) → r ≤ 2 * D - 1) ∧
      ∀ n, 2 ≤ n →
        Kraus.mapLM (Kraus.block A n) = F ^ n * F.peripheralProjection ∧
        ∀ {s : ℕ} (B : MPSTensor s D), Kraus.mapLM B = F ^ n * F.peripheralProjection →
          Channel.choiRank (Kraus.mapLM B) = s →
          r ≤ s ∧ ∃ V : Matrix (Fin n → Fin r) (Fin s) ℂ, Vᴴ * V = 1 ∧
            ∀ α, Kraus.block A n α = ∑ j, V α j • B j := by
  obtain ⟨G, hG, -, hpow, hle, hlin, hcap⟩ :=
    exists_channel_asymptotic_powers_choiRank_le hF
  obtain ⟨A, hA⟩ := Channel.hasKrausCard_choiRank_of_cp hG.cp
  have ha : G = Kraus.mapLM A := LinearMap.ext hA
  refine ⟨_, A, kraus_sum_conjTranspose_mul_of_tp A G hA hG.tp, hcap, hlin, fun n hn ↦ ?_⟩
  have hb : Kraus.mapLM (Kraus.block A n) = F ^ n * F.peripheralProjection := by
    rw [Kraus.transferMap_block, ← ha, hpow n hn]
  refine ⟨hb, fun {s} B hB hs ↦ ⟨?_, kraus_rectangular_freedom' _ _ (fun Y ↦ ?_) ?_⟩⟩
  · rw [← hs, hB]
    exact hle n (by omega)
  · rw [← Kraus.transferMap_apply, ← Kraus.transferMap_apply, hb, hB]
  · simp only [Fintype.card_fin, Fintype.card_fun]
    rw [← hs, hB, ← hb, Kraus.transferMap_block]
    exact choiRank_transferMap_pow_le A n

end MPSTensor

/-!
## Linear physical dimension for the asymptotic matrix product vectors

On a ring the transient inputs disappear from every positive-length
coefficient. Even when realizing the projected transfer maps themselves
requires quadratically many letters, one fine tensor with at most \(2D-1\)
letters realizes the corresponding periodic states for *all* blocking
lengths from two onward. Its bond dimension can decrease.

This result uses the positive-length convention of arXiv:1708.00029,
lines 719--724. The coarse and fine physical dimensions can differ.
-/

open MPTensor Matrix

namespace MPSTensor

variable {D : ℕ} {G F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

private theorem choiRank_pow_le_min_pow (hg : IsChannel G) {n : ℕ} (hn : 2 ≤ n) :
    Channel.choiRank (G ^ n) ≤ min (Channel.choiRank G) (2 * D - 1) ^ n := by
  rcases le_total (Channel.choiRank G) (2 * D - 1) with ha | ha
  · rw [min_eq_left ha]
    exact choiRank_pow_le hg.cp n
  rw [min_eq_right ha]
  refine (ChoiRectangular.choiRank_le_mul _).trans ?_
  rcases Nat.eq_zero_or_pos D with hd | hd
  · simp [hd]
  rw [← pow_two]
  exact (Nat.pow_le_pow_left (show D ≤ 2 * D - 1 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hn)

/-- **A common linear alphabet on all rings.** A single left-canonical
tensor works at every scale \(n \ge 2\). Its fine alphabet has at most
\(2D-1\) letters and is no larger than each minimal coarse alphabet.
Every coarse tensor with enough room for its labels in the fine words
admits a local isometry, including every minimal representation. -/
theorem exists_tensor_for_asymptotic_mpv (hF : IsChannel F) :
    ∃ r h, r ≤ 2 * D - 1 ∧ h ≤ D ∧ ∃ A : MPSTensor r h, IsLeftCanonical A ∧
      ∀ n, 2 ≤ n →
        (r ≤ Channel.choiRank (F ^ n * F.peripheralProjection) ∧
         Channel.choiRank (F ^ n * F.peripheralProjection) ≤ r ^ n) ∧
        ∀ {s : ℕ} (B : MPSTensor s D), Kraus.mapLM B = F ^ n * F.peripheralProjection →
          s ≤ r ^ n → ∃ V : Matrix (Fin n → Fin r) (Fin s) ℂ, Vᴴ * V = 1 ∧
            ∀ N, 0 < N → ∀ τ : Fin N → Fin n → Fin r,
              coeff (Kraus.block A n) (List.ofFn τ) =
                ∑ σ : Fin N → Fin s, (∏ k, V (τ k) (σ k)) * coeff B (List.ofFn σ) := by
  obtain ⟨K, d, m, W, w, π, U, hW, hd, hm, hw, hw₁, hU, hmem, hact⟩ :=
    SectorTransport.exists_peripheral_coordinates hF
  have hfix X := F.peripheralProjection_apply_of_mem ((hmem _).2 ⟨X, rfl⟩)
  have hran Y := (hmem _).1 (F.peripheralProjection_apply_mem Y)
  obtain ⟨t, hD, J, hj, hq⟩ := SectorTransport.exists_transient_coordinates hW
  obtain ⟨G, hg, ha, he, hle, hlin, hout, -⟩ := SectorTransport.exists_supported_realization
    hF hF.peripheralProjection hW hd hm hw hw₁ hfix hran hU hact hD hj hq
  have hp : ∀ n, 2 ≤ n → G ^ n = F ^ n * F.peripheralProjection := by
    apply pow_eq_of_agree_on_peripheralSubspace _ he
    intro Y hY
    obtain ⟨X, rfl⟩ := (hmem _).1 hY
    exact ha X
  let h := ∑ i, m i * d i
  obtain ⟨V, hv, -, hev⟩ := exists_orthogonal_complement (n := h) hj
    (by rw [Fintype.card_fin, add_comm]; exact hD)
  have hvv : V * Vᴴ = SectorTransport.sectorProj W := by
    rw [hq, add_comm] at hev
    exact (eq_sub_of_add_eq hev).trans (sub_sub_cancel _ _)
  let r := min (Channel.choiRank G) (2 * D - 1)
  have hr : Channel.choiRank (G * singleKrausMap (V * Vᴴ)) ≤ r := by
    refine le_min ?_ ?_
    · have hid : (singleKrausMap (1 : Matrix (Fin D) (Fin D) ℂ)).comp
          (G.comp (singleKrausMap (V * Vᴴ))) = G * singleKrausMap (V * Vᴴ) := by
        ext1 Y
        simp [mul_apply_eq_comp]
      rw [← hid]
      exact choiRank_sandwich_le hg.cp _ _
    · rw [hvv]
      exact hlin.trans (SectorTransport.linear_cost_bound hW hd hm π.bijective)
  obtain ⟨A, hA, hiso⟩ := exists_tensor_for_compressed_powers hg hv (by rwa [hvv]) hr
  refine ⟨r, h, min_le_right _ _, Nat.le.intro hD, A, hA, fun n hn ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact (min_le_left _ _).trans (hle n (by omega))
  · rw [← hp n hn]
    exact choiRank_pow_le_min_pow hg hn
  · rw [← hp n hn]
    exact hiso n (by omega)

end MPSTensor
