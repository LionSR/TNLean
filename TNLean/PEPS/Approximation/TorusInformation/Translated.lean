/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Ground

/-!
# Specialization to a single translated interaction

A term on a fixed nonempty offset set contributes to the incident
norm sum at most once for each offset. The resulting parameters
are uniform in the side of the torus. The application to an
ordinary square of offsets allows interactions of arbitrary arity.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ} [NeZero n]

open Approximation

variable {q R : ℕ} {J Δ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}

variable {W : Type} [Fintype W] [DecidableEq W]

omit [NeZero n] in
theorem boxGap_add (x y z : TorusVertex n n) : boxGap (z + x) (z + y) = boxGap x y := by
  simp [boxGap, arcGap]

/-- The term indexed by `x` is the same matrix translated by `x`. -/
theorem LocalTerms.translates [Nonempty W] (w : TorusVertex n n → W ↪ TorusVertex n n)
    (a : W → TorusVertex n n) (hw : ∀ x i, w x i = x + a i)
    (hd : ∀ i j, boxGap (a i) (a j) ≤ R)
    {H : Matrix (W → Fin q) (W → Fin q) ℂ} (hh : H.IsHermitian) (hJ : ‖H‖ ≤ J) :
    LocalTerms (Interaction.translates w H) R (Fintype.card W * J) := by
  refine ⟨Interaction.isHermitian_ofPlaceAlong_term w (h := fun _ ↦ H) (fun _ ↦ hh),
    fun _ ↦ Finset.map_nonempty.mpr Finset.univ_nonempty, ?_, ?_⟩
  · intro x u hu v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
    rw [hw, hw, boxGap_add]
    exact hd i j
  intro x
  have hsub : (Finset.univ.filter fun z ↦ x ∈ Finset.univ.map (w z)) ⊆
      Finset.univ.image (fun i ↦ x - a i) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hz).2
    exact Finset.mem_image.mpr ⟨i, hi, by rw [hw, add_sub_cancel_right]⟩
  refine (Finset.sum_le_sum fun z _ ↦
    (Interaction.norm_ofPlaceAlong_term_le w (fun _ ↦ H) z).trans hJ).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)))
      ((norm_nonneg H).trans hJ)

private theorem offsets {r : ℕ} (hr : r ≤ n) (i j : Fin r) :
    arcGap (i.val : ZMod n) (j.val : ZMod n) ≤ r := by
  rw [arcGap_eq, ZMod.val_natCast_of_lt (i.isLt.trans_le hr),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hr)]
  unfold Nat.dist
  omega

/-- A fixed `r` by `r` term of norm at most `J` contributes
at most `r² J` at each site of every torus with `n ≥ r`. -/
theorem LocalTerms.square {r : ℕ} (hp : 0 < r) (hr : r ≤ n)
    (w : TorusVertex n n → SquareLatticeVertex r r ↪ TorusVertex n n)
    (hw : ∀ x i, w x i = x + ((i.1.val : ZMod n), (i.2.val : ZMod n)))
    {H : Matrix (SquareLatticeVertex r r → Fin q) (SquareLatticeVertex r r → Fin q) ℂ}
    (hh : H.IsHermitian) (hJ : ‖H‖ ≤ J) :
    LocalTerms (Interaction.translates w H) r ((r : ℝ) ^ 2 * J) := by
  have : Nonempty (SquareLatticeVertex r r) := ⟨⟨0, hp⟩, ⟨0, hp⟩⟩
  have hd (i j : SquareLatticeVertex r r) :
      boxGap ((i.1.val : ZMod n), (i.2.val : ZMod n)) (j.1.val, j.2.val) ≤ r :=
    max_le (offsets hr _ _) (offsets hr _ _)
  simpa [SquareLatticeVertex, sq] using
    translates w (fun i ↦ (i.1.val, i.2.val)) hw hd hh hJ

end TNLean.PEPS.TorusInformation
