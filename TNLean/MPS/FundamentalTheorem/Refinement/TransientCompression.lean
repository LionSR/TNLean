/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.OrthogonalInputRank
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Channel.Schwarz.Closure
import TNLean.MPS.FundamentalTheorem.Refinement.TransientLift

/-!
# Reduction to a single unitary corner

Compressing a supported channel to its output and complementary input
corners gives two channels. When the recurrent restriction has Choi rank
one, it is unitary. A transient jump can then share its Kraus label.
-/

@[expose] public section

noncomputable section

open Matrix

namespace MPSTensor.Transient

variable {D h t : ℕ}
  {U : Matrix (Fin D) (Fin h) ℂ} {J : Matrix (Fin D) (Fin t) ℂ}
  {G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- Compressing to a corner containing the outputs preserves the channel
condition for any isometric choice of input coordinates. -/
theorem compress_channel (hg : IsChannel G) (hj : Jᴴ * J = 1)
    (hout : ∀ Y, U * Uᴴ * G Y = G Y) :
    IsChannel ((singleKrausMap Uᴴ).comp (G.comp (singleKrausMap J))) := by
  refine ⟨(singleKrausMap_isCPMap _).comp (hg.cp.comp (singleKrausMap_isCPMap _)), fun X ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singleKrausMap_apply,
    conjTranspose_conjTranspose, trace_mul_cycle, hout, hg.tp, singleKrausMap_apply,
    trace_mul_cycle, hj, Matrix.one_mul]

/-- Embedding a compressed output recovers the original output. -/
theorem recover_output (hg : IsChannel G) (hout : ∀ Y, U * Uᴴ * G Y = G Y)
    (Y : Matrix (Fin t) (Fin t) ℂ) :
    U * ((singleKrausMap Uᴴ).comp (G.comp (singleKrausMap J))) Y * Uᴴ = G (J * Y * Jᴴ) := by
  have hr (X) : G X * (U * Uᴴ) = G X := by
    simpa only [hg.pos.map_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      using congrArg conjTranspose (hout Xᴴ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singleKrausMap_apply,
    singleKrausMap_apply, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hout, Matrix.mul_assoc, hr]

/-- Only the restriction of the input to the output corner contributes
to the rank of the compressed channel. -/
theorem choiRank_compression_le (hg : IsChannel G) (hu : Uᴴ * U = 1) :
    Channel.choiRank ((singleKrausMap Uᴴ).comp (G.comp (singleKrausMap U))) ≤
      Channel.choiRank (G * singleKrausMap (U * Uᴴ)) := by
  have he : (G * singleKrausMap (U * Uᴴ)).comp (singleKrausMap U) =
      G.comp (singleKrausMap U) := by
    apply LinearMap.ext
    intro Y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_apply_eq_comp, singleKrausMap_apply,
      singleKrausMap_apply, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  rw [← he]
  exact choiRank_sandwich_le (hg.cp.comp (singleKrausMap_isCPMap _)) Uᴴ U

private theorem exists_unitary_restriction (hg : IsChannel G)
    (hu : Uᴴ * U = 1) (hout : ∀ Y, U * Uᴴ * G Y = G Y)
    (hr : Channel.choiRank (G * singleKrausMap (U * Uᴴ)) ≤ 1) :
    ∃ V : Matrix (Fin h) (Fin h) ℂ, V * Vᴴ = 1 ∧
      ∀ Y, G (U * Y * Uᴴ) = U * (V * Y * Vᴴ) * Uᴴ := by
  let A := (singleKrausMap Uᴴ).comp (G.comp (singleKrausMap U))
  have ha : IsChannel A := compress_channel hg hu hout
  have hr' : Channel.choiRank A ≤ 1 := (choiRank_compression_le hg hu).trans hr
  obtain ⟨K, hk⟩ := Channel.hasKrausCard_mono (Channel.hasKrausCard_choiRank_of_cp ha.cp) hr'
  have hv : (K 0)ᴴ * K 0 = 1 := by
    simpa using kraus_sum_conjTranspose_mul_of_tp K A hk ha.tp
  refine ⟨K 0, mul_eq_one_comm.mp hv, fun Y ↦ ?_⟩
  have h : U * A Y * Uᴴ = G (U * Y * Uᴴ) := recover_output hg hout Y
  rw [hk] at h
  simpa using h.symm

/-- Discarded input coherences and rank one on the supporting corner
allow the square to be realized at a cost of at most \(th\), where
\(t\) is the transient dimension and \(h\) the output dimension. -/
theorem exists_compressed_square (ht : 2 ≤ t) (hd : h + t = D)
    {R : Mat} (hj : Jᴴ * J = 1) (hq : J * Jᴴ = 1 - R)
    (hg : IsChannel G) (hout : ∀ Y, R * G Y = G Y)
    (hr : Channel.choiRank (G * singleKrausMap R) ≤ 1)
    (hs : ∀ Y, G Y = G (R * Y * R) + G ((1 - R) * Y * (1 - R))) :
    ∃ H : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ), IsChannel H ∧
      H ^ 2 = G ^ 2 ∧ Channel.choiRank H ≤ t * h ∧
      ∀ Y, R * Y * R = Y → H Y = G Y := by
  obtain ⟨U, hu, hoj, he⟩ := exists_orthogonal_complement (n := h) hj
    (by rw [Fintype.card_fin, add_comm, hd])
  have ho : Jᴴ * U = 0 := by simpa using congrArg conjTranspose hoj
  have heq : U * Uᴴ = R := by
    rw [hq, add_comm] at he
    exact (eq_sub_of_add_eq he).trans (sub_sub_cancel _ _)
  rw [← heq] at hout hr
  obtain ⟨V, hv, ha⟩ := exists_unitary_restriction hg hu hout hr
  let B := (singleKrausMap Uᴴ).comp (G.comp (singleKrausMap J))
  have hb : IsChannel B := compress_channel hg hj hout
  have hstep (Y) : G Y = U * (V * (Uᴴ * Y * U) * Vᴴ + B (Jᴴ * Y * J)) * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, ← ha, show U * B _ * Uᴴ = _ from
      recover_output (J := J) hg hout (Jᴴ * Y * J)]
    conv_lhs => rw [hs Y, ← hq, ← heq]
    simp only [Matrix.mul_assoc]
  obtain ⟨H, hH, heH, hle, hagr⟩ := exists_step_replacement ht hu hj ho hv hb hg hstep
  refine ⟨H, hH, heH, hle, fun Y hy ↦ ?_⟩
  have hm : U * (Uᴴ * Y * U) * Uᴴ = Y := by
    rw [← heq] at hy
    simpa only [Matrix.mul_assoc] using hy
  simpa only [hm] using hagr (Uᴴ * Y * U)

end MPSTensor.Transient
