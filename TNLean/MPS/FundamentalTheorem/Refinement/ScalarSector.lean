/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.SectorCosts
import TNLean.MPS.FundamentalTheorem.Refinement.ResetChannel

/-!
# The scalar sector with full recurrent support

A single one-dimensional logical system leaves a space of output
matrices of dimension one. Trace preservation determines the entire
channel on this space, so the sign-frame construction applies.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace MPSTensor.SectorTransport

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m d : κ → ℕ} {D : ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ}
  {π : Equiv.Perm κ} {U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ}
  {P F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

omit [DecidableEq κ] in
private theorem scalar_projection (hD : 2 ≤ D) (hk : ∃ i : κ, ∀ j, j = i)
    (hd : ∀ i, d i = 1) (hP : IsChannel P)
    (hran : ∀ Y, ∃ X, P Y = embed W w X) :
    ∃ ρ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ Y, P Y = Y.trace • ρ := by
  obtain ⟨i, hi⟩ := hk
  let A := embed W w fun _ ↦ 1
  have hs (Y) : ∃ c : ℂ, P Y = c • A := by
    obtain ⟨X, hX⟩ := hran Y
    let j : Fin (d i) := ⟨0, by rw [hd i]; decide⟩
    let c := X i j j
    have he (k) : X k = c • 1 := by
      rw [hi k]
      have heq (a : Fin (d i)) : a = j := Fin.ext (by have := hd i; omega)
      ext a b
      rw [heq a, heq b]
      simp [c]
    refine ⟨c, ?_⟩
    rw [hX]
    simp only [A, embed, assemble, he, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_comm c]
  let Z := (D : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ)
  have ht : (P Z).trace = 1 := by
    rw [hP.tp, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ (by positivity)]
  refine ⟨P Z, hP.map_posSemidef (PosSemidef.one.smul (by positivity)), ht, fun Y ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs Z
  obtain ⟨c, hc⟩ := hs Y
  rw [ha, trace_smul, smul_eq_mul] at ht
  rw [← hP.tp Y, hc, ha, trace_smul, smul_eq_mul, smul_smul, mul_assoc,
    mul_comm _ a, ht, mul_one]

/-- In the only case in which the unpaired transport would use `2D-1`
labels, use a sign-frame realization of the full reset instead. -/
theorem exists_paired_transition (hF : IsChannel F) (hP : IsChannel P)
    (hW : W.IsIsometry) (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hfix : ∀ X, P (embed W w X) = embed W w X)
    (hran : ∀ Y, ∃ X, P Y = embed W w X) (hU : ∀ i, (U i).IsUnitaryBetween)
    (hact : ∀ X, F (embed W w X) = embed W w fun i ↦ U i * X (π i) * (U i)ᴴ)
    {t : ℕ} (hD : (∑ i, m i * d i) + t = D)
    (hex : D + (D - 2) < ∑ i, (m i + m (π i) - 1)) :
    t = 0 ∧ ∃ G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel G ∧ (∀ X, G (embed W w X) = F (embed W w X)) ∧ G ^ 2 = F ^ 2 * P ∧
      (∀ p : ℕ, 0 < p → Channel.choiRank G ≤ Channel.choiRank (F ^ p * P)) ∧
      Channel.choiRank G ≤ D + (D - 2) := by
  obtain ⟨h₂, ht, hk, hd₁⟩ := scalar_sector_of_excess hd hm π.bijective hD hex
  obtain ⟨ρ, hρ, htrace, he⟩ := scalar_projection h₂ hk hd₁ hP hran
  obtain ⟨G, hg, hr, hgρ, heq⟩ := Reset.exists_channel_sq_reset h₂ hρ htrace
  have hc : Channel.choiRank G ≤ D + (D - 2) := by omega
  have hfa (X) : F (embed W w X) = embed W w X := by
    have h : P (F (embed W w X)) = F (embed W w X) := by rw [hact, hfix]
    rw [he, hF.tp, ← he, hfix] at h
    exact h.symm
  refine ⟨ht, G, hg, fun X ↦ ?_, ?_, fun n _ ↦ ?_, hc⟩
  · rw [hfa, ← hfix X, he, map_smul, hgρ]
  · apply LinearMap.ext
    intro Y
    rw [pow_two, pow_two, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, heq, ← he]
    obtain ⟨X, hX⟩ := hran Y
    rw [hX, hfa, hfa]
  · rw [choiRank_pow_projection hF hP hW hd hw hw₁ hfix hran hU hact]
    exact (hc.trans hex.le).trans ((linear_cost_le_reset hm π.bijective
      (π.bijective.iterate n)).trans (Nat.le_add_right _ _))

end MPSTensor.SectorTransport
