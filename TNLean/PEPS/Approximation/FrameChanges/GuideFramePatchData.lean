/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.FrameChanges.GuideFrameRewrite
public import TNLean.PEPS.Approximation.Frames.FrameRegisters
import TNLean.PEPS.Approximation.FrameChanges.GuideFrameRewriteCircuit
import QICLean.Analysis.Norm.MatrixToEuclidean
import TNLean.PEPS.Approximation.Frames.SheetStack
import TNLean.PEPS.Approximation.NestedPatches.AdaptivePatchSupply

/-!
# Patch data of small-patch rewrites from the adaptive patch constraint

The small-patch rewrites between frames of guides of Proposition 7.1
(`GuideFrameRewrite.PlaneConditions.hasFrameChange`) take three kinds of
patch data as hypotheses: polynomial bounds on the numbers of tags, errors at most `L^{-60}` of the
patch projectors on the ground vector, and a tag for every hole of the old frame. In the dyadic
protocol every hole and every additional patch is the patch chosen from Proposition 4.1 at test
exponent `60` (`EncodedFrame.patchAt`), and this file derives all three from that supply.

The tags of a supplied patch are nonempty without any convention: with an empty outer sample there
is the identity tag, and with a nonempty outer sample and no tag the cylinder sum vanishes, so its
error on a unit vector is `1 > L^{-p}`.

## Main definitions

* `EncodedFrame.IsSuppliedPatch`: a patch chosen from the supply of Proposition 4.1 at some center
  and admissible scale.
* `EncodedFrame.suppliedPatch`: the supplied patch at every center, with a radius depending on the
  center, and its center, scale, tag count, error and tag.

## Main results

* `EncodedFrame.IsSuppliedPatch.norm_toEuclideanLin_proj_sub_le`,
  `EncodedFrame.IsSuppliedPatch.card_tag_le`, `EncodedFrame.IsSuppliedPatch.nonempty_tag`: the
  error, the tag count and the nonemptiness of the tags of a supplied patch.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Proposition 4.1 `prop:patch`,
  `03-patches.tex`, lines 26–49; the holes with test exponent `60` and one adaptive choice on
  every sheet, `06-geometry.tex`, lines 109–118; the trivial one-branch encoding of an empty
  outer square, `06-geometry.tex`, lines 123–124, and `05-frames.tex`, lines 67–69; the
  `L^{-60}` patch tests of the protocol gates, `06-geometry.tex`, lines 574–583.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS

open Matrix QuantumCircuit.Party

namespace EncodedFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} {pos : ι → ℝ × ℝ}
  {Ω : EuclideanSpace ℂ (ι → Fin q)} {B₀ C c p : ℝ} {L : ℕ}

/-- **A supplied patch.** The patch chosen from the supply of Proposition 4.1 at some center `z`
and some scale `0 < u ≤ B₀ log L`.

Polynomial-PEPS manuscript, Proposition 4.1 `prop:patch`, `03-patches.tex`, lines 26–49, and
`06-geometry.tex`, lines 109–118. -/
def IsSuppliedPatch (S : AdaptivePatchSupply pos Ω B₀ C c p L) (P : SquarePatch pos q) : Prop :=
  ∃ z u, ∃ hu : 0 < u ∧ u ≤ B₀ * Real.log L, patchAt S z hu = P

namespace IsSuppliedPatch

variable {S : AdaptivePatchSupply pos Ω B₀ C c p L} {P : SquarePatch pos q}

/-- The projector of a supplied patch has error at most `L^{-p}` on `Ω`.

Polynomial-PEPS manuscript, `03-patches.tex`, lines 26–33. -/
theorem norm_toEuclideanLin_proj_sub_le (h : IsSuppliedPatch S P) :
    ‖toEuclideanLin P.proj Ω - Ω‖ ≤ (L : ℝ) ^ (-p) := by
  obtain ⟨z, u, hu, rfl⟩ := h
  exact norm_toEuclideanLin_proj_patchAt_sub_le S z hu

/-- **Tag count of a supplied patch.** For natural constants `C' ≥ max 1 C` and `c' ≥ c`, a
supplied patch has at most `C' L^{c'}` tags.

Polynomial-PEPS manuscript, `03-patches.tex`, lines 34–45, and `05-frames.tex`, lines 50–69. -/
theorem card_tag_le (h : IsSuppliedPatch S P) (hL : 1 ≤ L) {C' c' : ℕ} (hC : C ≤ C')
    (hC' : 1 ≤ C') (hc : c ≤ c') : Fintype.card P.Tag ≤ C' * L ^ c' := by
  obtain ⟨z, u, hu, rfl⟩ := h
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hC'' : (1 : ℝ) ≤ C' := by exact_mod_cast hC'
  have hpow : (L : ℝ) ^ c ≤ (L : ℝ) ^ (c' : ℝ) := Real.rpow_le_rpow_of_exponent_le hL' hc
  have hone : (1 : ℝ) ≤ (L : ℝ) ^ (c' : ℝ) := Real.one_le_rpow hL' (Nat.cast_nonneg _)
  have hpos : 0 < (L : ℝ) ^ c := Real.rpow_pos_of_pos (by linarith) c
  have key : max 1 (C * (L : ℝ) ^ c) ≤ (C' : ℝ) * (L : ℝ) ^ (c' : ℝ) := by
    refine max_le (by nlinarith) ?_
    rcases le_or_gt 0 C with hC0 | hC0
    · calc C * (L : ℝ) ^ c ≤ C * (L : ℝ) ^ (c' : ℝ) := mul_le_mul_of_nonneg_left hpow hC0
        _ ≤ C' * (L : ℝ) ^ (c' : ℝ) := mul_le_mul_of_nonneg_right hC (by linarith)
    · nlinarith only [hC, hpow, hpos]
  rw [Real.rpow_natCast] at key
  exact_mod_cast (card_tag_patchAt_le S z hu).trans key

/-- **Supplied patches have tags.** If `‖Ω‖ = 1`, `L ≥ 2` and `p > 0`, a supplied patch has a
tag. With an empty outer sample this is the identity tag; with a nonempty outer sample and no tag
the cylinder sum would vanish and have error `1 > L^{-p}` on `Ω`.

Polynomial-PEPS manuscript, `03-patches.tex`, lines 26–45, and the one-branch encoding of an
empty outer square, `05-frames.tex`, lines 67–69. -/
theorem nonempty_tag (h : IsSuppliedPatch S P) (hΩ : ‖Ω‖ = 1) (hL : 2 ≤ L) (hp : 0 < p) :
    Nonempty P.Tag := by
  obtain ⟨z, u, hu, rfl⟩ := h
  rcases (patchAt S z hu).outer.eq_empty_or_nonempty with ho | ho
  · exact ⟨.inl ⟨(), ho⟩⟩
  · by_contra hne
    rw [not_nonempty_iff] at hne
    have hcyl : (patchAt S z hu).cylSum = 0 :=
      Finset.sum_eq_zero fun s _ => (hne.false (.inr ⟨s, ho⟩)).elim
    have he := norm_toEuclideanLin_one_sub_cylSum_patchAt_le S z hu
    rw [hcyl, sub_zero, toEuclideanLin_one_apply, hΩ] at he
    have hlt : (L : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hL) (by linarith)
    linarith

end IsSuppliedPatch

theorem rpow_neg_sixty (L : ℕ) : (L : ℝ) ^ (-(60 : ℝ)) = ((L : ℝ) ^ 60)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  norm_cast

/-- **Supplied patches.** The patch chosen from the supply of Proposition 4.1 at every center
`z`, with radius `ρ z` in `(0, B₀ log L]`. It depends only on the center and the radius, so a
given center and radius receive the same patch on every sheet.

Polynomial-PEPS manuscript, `03-patches.tex`, lines 26–49, and `06-geometry.tex`,
lines 109–118. -/
def suppliedPatch (S : AdaptivePatchSupply pos Ω B₀ C c p L) (ρ : ℝ × ℝ → ℝ)
    (hρ : ∀ z, 0 < ρ z ∧ ρ z ≤ B₀ * Real.log L) (z : ℝ × ℝ) : SquarePatch pos q :=
  patchAt S z (hρ z)

variable (S : AdaptivePatchSupply pos Ω B₀ C c p L) {ρ : ℝ × ℝ → ℝ}
  (hρ : ∀ z, 0 < ρ z ∧ ρ z ≤ B₀ * Real.log L)

@[simp] theorem suppliedPatch_center (z : ℝ × ℝ) : (suppliedPatch S ρ hρ z).center = z :=
  patchAt_center S z (hρ z)

@[simp] theorem suppliedPatch_scale (z : ℝ × ℝ) : (suppliedPatch S ρ hρ z).scale = ρ z :=
  patchAt_scale S z (hρ z)

theorem isSuppliedPatch_suppliedPatch (z : ℝ × ℝ) : IsSuppliedPatch S (suppliedPatch S ρ hρ z) :=
  ⟨z, ρ z, hρ z, rfl⟩

/-- Supplied patches at a center with equal radii agree. -/
theorem suppliedPatch_congr {ρ' : ℝ × ℝ → ℝ} (hρ' : ∀ z, 0 < ρ' z ∧ ρ' z ≤ B₀ * Real.log L)
    {z : ℝ × ℝ} (h : ρ z = ρ' z) : suppliedPatch S ρ hρ z = suppliedPatch S ρ' hρ' z := by
  unfold suppliedPatch
  generalize hρ z = a, hρ' z = b
  revert a b
  rw [h]
  intro a b
  rfl

/-- The patch data of supplied patches at test exponent `60`: at most `C' L^{c'}` tags, error at
most `L^{-60}` on `Ω`, and a tag, for `‖Ω‖ = 1`, `L ≥ 2` and natural `C' ≥ max 1 C`, `c' ≥ c`.

Polynomial-PEPS manuscript, `03-patches.tex`, lines 26–49, and `06-geometry.tex`,
lines 109–124 and 574–583. -/
theorem suppliedPatch_data (S : AdaptivePatchSupply pos Ω B₀ C c 60 L) (hΩ : ‖Ω‖ = 1)
    (hL : 2 ≤ L) {C' c' : ℕ} (hC : C ≤ C') (hC' : 1 ≤ C') (hc : c ≤ c') :
    (∀ z, Fintype.card (suppliedPatch S ρ hρ z).Tag ≤ C' * L ^ c') ∧
      (∀ z, ‖toEuclideanLin (suppliedPatch S ρ hρ z).proj Ω - Ω‖ ≤ ((L : ℝ) ^ 60)⁻¹) ∧
      ∀ z, Nonempty (suppliedPatch S ρ hρ z).Tag :=
  ⟨fun z => (isSuppliedPatch_suppliedPatch S hρ z).card_tag_le (by omega) hC hC' hc,
    fun z => by
      rw [← rpow_neg_sixty]
      exact (isSuppliedPatch_suppliedPatch S hρ z).norm_toEuclideanLin_proj_sub_le,
    fun z => (isSuppliedPatch_suppliedPatch S hρ z).nonempty_tag hΩ hL (by norm_num)⟩

end EncodedFrame

end TNLean.PEPS
