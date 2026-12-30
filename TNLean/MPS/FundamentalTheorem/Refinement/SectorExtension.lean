/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.SectorCosts
public import TNLean.MPS.FundamentalTheorem.Refinement.SectorInstrument
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausRectangular
import QICLean.Channel.Schwarz.Closure
import TNLean.MPS.FundamentalTheorem.Refinement.ScalarSector
import TNLean.MPS.FundamentalTheorem.Refinement.SectorChannel
import TNLean.MPS.FundamentalTheorem.Refinement.TransientCompression

/-!
# A two-step realization on the entire input space

On the supporting corner, use a sparse Fourier ensemble or, for a
single full reset, a paired sign ensemble. On the complementary
inputs, share one list of Kraus labels between all logical outputs. The first
output already has the correct measured blocks. The next transition depends
only on those blocks, so every later step is exact.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace MPSTensor.SectorTransport

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m d : κ → ℕ} {D : ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ}
  {π : Equiv.Perm κ} {U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ}
  {P F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- A common realization agreeing with the prescribed dynamics on every
sector. The first step lands on the recurrent support. Only the case of
one Kraus operator on that support can still exceed the quadratic budget. -/
theorem exists_supported_realization (hF : IsChannel F) (hP : IsChannel P)
    (hW : W.IsIsometry) (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hfix : ∀ X, P (embed W w X) = embed W w X)
    (hran : ∀ Y, ∃ X, P Y = embed W w X) (hU : ∀ i, (U i).IsUnitaryBetween)
    (hact : ∀ X, F (embed W w X) = embed W w fun i ↦ U i * X (π i) * (U i)ᴴ)
    {t : ℕ} {J : Matrix (Fin D) (Fin t) ℂ}
    (hD : (∑ i, m i * d i) + t = D) (hj : Jᴴ * J = 1) (hq : J * Jᴴ = 1 - sectorProj W) :
    ∃ G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel G ∧ (∀ X, G (embed W w X) = F (embed W w X)) ∧ G ^ 2 = F ^ 2 * P ∧
      (∀ p : ℕ, 0 < p → Channel.choiRank G ≤ Channel.choiRank (F ^ p * P)) ∧
      Channel.choiRank (G * singleKrausMap (sectorProj W)) ≤ D + (D - 2) ∧
      (∀ Y, sectorProj W * G Y = G Y) ∧
      (max (D + (D - 2)) (D ^ 2 / 4) < Channel.choiRank G →
        2 ≤ t ∧ Channel.choiRank (G * singleKrausMap (sectorProj W)) ≤ 1 ∧
          ∀ Y, G Y = G (sectorProj W * Y * sectorProj W) +
            G ((1 - sectorProj W) * Y * (1 - sectorProj W))) := by
  by_cases hbudget : (∑ i, (m i + m (π i) - 1)) ≤ D + (D - 2)
  swap
  · obtain ⟨rfl, G, hg, ha, he, hp, hr⟩ := exists_paired_transition hF hP hW hd hm hw hw₁
      hfix hran hU hact hD (lt_of_not_ge hbudget)
    have hfull : sectorProj W = 1 := by
      have hz : J * Jᴴ = 0 := by ext; simp [Matrix.mul_apply]
      exact (sub_eq_zero.mp (hq.symm.trans hz)).symm
    have hg' : G * singleKrausMap (sectorProj W) = G := by
      apply LinearMap.ext
      intro Y
      simp [mul_apply_eq_comp, hfull]
    exact ⟨G, hg, ha, he, hp, by rwa [hg'], fun Y ↦ by rw [hfull, Matrix.one_mul],
      fun h ↦ (not_lt_of_ge (hr.trans (le_max_left _ _)) h).elim⟩
  obtain ⟨T, hT, hrank, hsup, hdep, hread, hstep⟩ := exists_transition hW hm hw hw₁ π U
  obtain ⟨B, hB, heB, hcost⟩ :=
    exists_logical_instrument hF hP hW hm hw hj hq hran hU hact
  let r := univ.sup fun i ↦ Channel.choiRank (B i)
  obtain ⟨H, hH, hr, hsH, hreadH⟩ := exists_shared_output (r := r) hW hw hB
    (fun i ↦ Finset.le_sup (f := fun i ↦ Channel.choiRank (B i)) (mem_univ i))
  let M := H.comp (singleKrausMap Jᴴ)
  let G := T + M
  have hM : IsCPMap M := hH.comp (singleKrausMap_isCPMap _)
  have hleM : Channel.choiRank M ≤ r := by
    have he : (singleKrausMap (1 : Matrix (Fin D) (Fin D) ℂ)).comp M = M := by
      ext1 Y
      simp
    exact (he ▸ choiRank_sandwich_le hH 1 Jᴴ : Channel.choiRank M ≤ _).trans hr
  have hle := (choiRank_add_le hT hM).trans (Nat.add_le_add hrank hleM)
  have hs (Y) : sectorProj W * G Y = G Y := by
    simp only [G, M, LinearMap.add_apply, LinearMap.comp_apply, Matrix.mul_add, hsup, hsH]
  have hjs : Jᴴ * sectorProj W = 0 := by
    rw [show sectorProj W = 1 - J * Jᴴ by rw [hq, sub_sub_cancel], Matrix.mul_sub,
      Matrix.mul_one, ← Matrix.mul_assoc, hj, Matrix.one_mul, sub_self]
  have he (Y) (hY : sectorProj W * Y = Y) : G Y = T Y := by
    have hz : Jᴴ * Y = 0 := by rw [← hY, ← Matrix.mul_assoc, hjs, Matrix.zero_mul]
    simp only [G, M, LinearMap.add_apply, LinearMap.comp_apply, singleKrausMap_apply,
      hz, Matrix.zero_mul, map_zero, add_zero]
  have hmixed (Y) : read W (G Y) = read W (F (P Y)) := by
    have ha (Y Z) : read W (Y + Z) = read W Y + read W Z := by
      funext i a
      simp only [read, Matrix.mul_add, Matrix.add_mul, Pi.add_apply]
    have heq : (1 - sectorProj W) * Y * (1 - sectorProj W) =
        J * (Jᴴ * Y * J) * Jᴴ := by rw [← hq]; simp only [Matrix.mul_assoc]
    simp only [G, M, LinearMap.add_apply, LinearMap.comp_apply, singleKrausMap_apply,
      conjTranspose_conjTranspose, ha, hreadH, hread]
    conv_rhs => rw [projection_split hP hW hw hw₁ hfix hran, map_add, hact, ha, heq, heB]
  have htp (Y) : (G Y).trace = Y.trace := by
    have h : sectorProj W * F (P Y) = F (P Y) := by
      obtain ⟨X, hX⟩ := hran Y
      rw [hX, hact, embed, sectorProj_mul_assemble hW]
    rw [trace_eq_of_read_eq (hs Y) h (hmixed Y), hF.tp, hP.tp]
  have htrans (p) (hp : 0 < p) :
      r ≤ Channel.choiRank (F ^ p * P * singleKrausMap (1 - sectorProj W)) :=
    Finset.sup_le fun i _ ↦ hcost i p hp
  have hc Y : G (sectorProj W * Y * sectorProj W) = T Y := by
    rw [he _ (by simp only [← Matrix.mul_assoc, sectorProj_sq hW])]
    apply hdep
    funext i a
    rw [read, read, ← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_slice_mul_sectorProj hW,
      Matrix.mul_assoc _ (sectorProj W), sectorProj_mul_slice hW]
  have hgt : G * singleKrausMap (sectorProj W) = T := by
    apply LinearMap.ext
    intro Y
    rw [mul_apply_eq_comp, singleKrausMap_apply, sectorProj_hermitian, hc]
  refine ⟨G, ⟨hT.add hM, htp⟩, fun X ↦ ?_, ?_, ?_, ?_, hs, ?_⟩
  · rw [he (embed W w X) (by unfold embed; rw [sectorProj_mul_assemble hW]), hstep, hact]
  · apply LinearMap.ext
    intro Y
    obtain ⟨X, hX⟩ := hran Y
    rw [pow_two, pow_two F, mul_apply_eq_comp, he _ (hs Y), hdep _ _ (hmixed Y),
      mul_apply_eq_comp, mul_apply_eq_comp, hX, hact, hstep, hact]
  · intro p hp
    rw [choiRank_pow_projection hF hP hW hd hw hw₁ hfix hran hU hact]
    exact hle.trans (Nat.add_le_add
      (linear_cost_le_reset hm π.bijective (π.bijective.iterate p)) (htrans p hp))
  · rw [hgt]
    exact hrank.trans hbudget
  · intro hex
    obtain ⟨ht, hsmall⟩ := cost_excess hd hm π.bijective hD
      (fun i ↦ ChoiRectangular.choiRank_le_mul (B i)) hbudget (hex.trans_le hle)
    refine ⟨ht, by rw [hgt]; exact hrank.trans hsmall, fun Y ↦ ?_⟩
    have hz : T ((1 - sectorProj W) * Y * (1 - sectorProj W)) = 0 := by
      rw [← map_zero T]
      apply hdep
      funext i a
      simp only [read, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, sectorProj_mul_slice hW,
        sub_self, Matrix.mul_zero, Matrix.zero_mul]
    have hjq : Jᴴ * (1 - sectorProj W) = Jᴴ := by rw [Matrix.mul_sub, hjs, Matrix.mul_one, sub_zero]
    have hqj : (1 - sectorProj W) * J = J := by rw [← hq, Matrix.mul_assoc, hj, Matrix.mul_one]
    rw [hc]
    simp only [G, M, LinearMap.add_apply, LinearMap.comp_apply, singleKrausMap_apply,
      conjTranspose_conjTranspose, hz, zero_add]
    rw [← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ, hjq,
      Matrix.mul_assoc _ (1 - sectorProj W), hqj]

/-- One realization covers all times. In the only case where the supported
construction could exceed the uniform bound, a square-zero transient step
can share the recurrent Kraus label. -/
theorem exists_two_step_realization (hF : IsChannel F) (hP : IsChannel P)
    (hW : W.IsIsometry) (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hfix : ∀ X, P (embed W w X) = embed W w X)
    (hran : ∀ Y, ∃ X, P Y = embed W w X) (hU : ∀ i, (U i).IsUnitaryBetween)
    (hact : ∀ X, F (embed W w X) = embed W w fun i ↦ U i * X (π i) * (U i)ᴴ) :
    ∃ G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel G ∧ (∀ X, G (embed W w X) = F (embed W w X)) ∧ G ^ 2 = F ^ 2 * P ∧
      (∀ p : ℕ, 0 < p → Channel.choiRank G ≤ Channel.choiRank (F ^ p * P)) ∧
      (sectorProj W = 1 → Channel.choiRank G ≤ D + (D - 2)) ∧
      Channel.choiRank G ≤ max (D + (D - 2)) (D ^ 2 / 4) := by
  obtain ⟨t, hD, J, hj, hq⟩ := exists_transient_coordinates hW
  obtain ⟨G, hg, ha, he, hle, hlin, hout, hex⟩ := exists_supported_realization
    hF hP hW hd hm hw hw₁ hfix hran hU hact hD hj hq
  have hfull (he : sectorProj W = 1) : Channel.choiRank G ≤ D + (D - 2) := by
    have hid : G * singleKrausMap (sectorProj W) = G := by
      apply LinearMap.ext
      intro Y
      simp [mul_apply_eq_comp, he]
    rw [hid] at hlin
    exact hlin
  rcases le_or_gt (Channel.choiRank G) (max (D + (D - 2)) (D ^ 2 / 4)) with hb | hb
  · exact ⟨G, hg, ha, he, hle, hfull, hb⟩
  obtain ⟨ht, hr, hs⟩ := hex hb
  obtain ⟨H, hH, hh, hl, hagr⟩ :=
    Transient.exists_compressed_square ht hD hj hq hg hout hr hs
  have hc := hl.trans ((corner_product_bound ((add_comm _ _).trans hD)).trans
    (le_max_right (D + (D - 2)) _))
  have hle' := hc.trans hb.le
  refine ⟨H, hH, fun X ↦ ?_, hh.trans he, fun p hp ↦ hle'.trans (hle p hp),
    fun h ↦ hle'.trans (hfull h), hc⟩
  exact (hagr _ (by simp only [sectorProj, embed, assemble_mul hW, Matrix.one_mul,
    Matrix.mul_one])).trans (ha X)

end MPSTensor.SectorTransport
