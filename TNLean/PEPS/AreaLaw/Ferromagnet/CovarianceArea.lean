/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Moment

/-!
# Edge bounds from unconditional covariances

For a fixed integer displacement each step costs at most the number of
crossing edges in its direction. The finite bound retains the anisotropy
and the exact entropy cost. Its first-moment version applies simultaneously
to boxes and tori of all sizes.
-/

@[expose] public section

open Finset ProbabilityTheory Real

noncomputable section

namespace ManyBody.Ferromagnet

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {X : V → Type} [∀ i, LinearOrder (X i)] [∀ i, Fintype (X i)] {p : Config X → ℝ}

/-- **Anisotropic area estimate.** Each displacement is counted once, even
if many pairs across the cut realize it. No summability assumption. -/
theorem anisotropic_area (D : Translations d G)
    (δ : V → V → Fin d → ℤ) (hδ : ∀ x y, D.move (δ x y) x y)
    (hp : IsMTP2 p) (hn : ∑ x, p x = 1) (A : Finset V) (q : ℕ)
    (hsize : ∀ i, Fintype.card (X i) ≤ q + 1)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hc : ∀ i ∈ A, ∀ j ∉ A, ∀ a b, thresholdCov p i j a b ≤ f (δ i j)) :
    regionEntropy (coherent p) A / log 2 ≤ (q : ℝ) ^ 2 *
      ∑ k, (D.axis A k).card *
        ∑ z ∈ (A ×ˢ Aᶜ).image (Function.uncurry δ), (z k).natAbs * pairCost (f z) := by
  refine (regionEntropy_le_pairs hp hn A q hsize
    (fun i j ↦ f (δ i j)) (fun i j ↦ hf _) hc).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (D.sum_le A δ hδ (fun z ↦ pairCost (f z)) (fun z ↦ pairCost_nonneg (hf z))
    _ (D.count A)).trans_eq ?_
  simp only [Nat.cast_sum, Nat.cast_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun z _ ↦ by ring

/-- The entropy cost per unit boundary, before multiplying by the squared
number of nontrivial thresholds per site. -/
def firstMoment (f : (Fin d → ℤ) → ℝ) :=
  ∑' z, (steps z : ℝ) * pairCost (f z)

/-- A finite first moment of the pair cost yields a volume-independent area law. -/
theorem moment_area (D : Translations d G)
    (δ : V → V → Fin d → ℤ) (hδ : ∀ x y, D.move (δ x y) x y)
    (hp : IsMTP2 p) (hn : ∑ x, p x = 1) (A : Finset V) (q : ℕ)
    (hsize : ∀ i, Fintype.card (X i) ≤ q + 1)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hs : Summable fun z ↦ (steps z : ℝ) * pairCost (f z))
    (hc : ∀ i ∈ A, ∀ j ∉ A, ∀ a b, thresholdCov p i j a b ≤ f (δ i j)) :
    regionEntropy (coherent p) A / log 2 ≤
      (q : ℝ) ^ 2 * firstMoment f * (edgeBoundary G A).card := by
  refine (regionEntropy_le_pairs hp hn A q hsize
    (fun i j ↦ f (δ i j)) (fun i j ↦ hf _) hc).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (D.sum_le A δ hδ (fun z ↦ pairCost (f z)) (fun z ↦ pairCost_nonneg (hf z))
    _ (D.count_le A)).trans ?_
  let S := (A ×ˢ Aᶜ).image (Function.uncurry δ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs.sum_le_tsum S
    (fun z _ ↦ mul_nonneg (Nat.cast_nonneg _) (pairCost_nonneg (hf z)))) (Nat.cast_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun z _ ↦ by rw [Nat.cast_mul, mul_right_comm]

/-- **Power-law area bound in fixed dimension.** One constant for every
open box and rectangular torus and all their cuts. The displacement is
`y - x` in a box and `periodicShift x y` on a torus. -/
theorem power_area {C s : ℝ} (hC : 0 ≤ C) (hs : (d : ℝ) + 1 < s) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} (D : Translations d G)
      (δ : W → W → Fin d → ℤ), (∀ x y, D.move (δ x y) x y) →
      ∀ (Y : W → Type) [∀ i, LinearOrder (Y i)] [∀ i, Fintype (Y i)],
      (∀ i, Fintype.card (Y i) ≤ q + 1) →
      ∀ (P : Config Y → ℝ), IsMTP2 P → (∑ x, P x) = 1 →
      ∀ (A : Finset W),
      (∀ i ∈ A, ∀ j ∉ A, ∀ a b, thresholdCov P i j a b ≤
        C * (steps (δ i j) + 1 : ℝ) ^ (-s)) →
      regionEntropy (coherent P) A / log 2 ≤ K * (edgeBoundary G A).card := by
  let f := fun z : Fin d → ℤ ↦ C * (steps z + 1 : ℝ) ^ (-s)
  have hf : ∀ z, 0 ≤ f z := fun z ↦ by unfold f; positivity
  have hm : 0 ≤ firstMoment f :=
    tsum_nonneg fun z ↦ mul_nonneg (Nat.cast_nonneg _) (pairCost_nonneg (hf z))
  refine ⟨q ^ 2 * firstMoment f, mul_nonneg (sq_nonneg _) hm, ?_⟩
  intro W _ _ G D δ hδ Y _ _ hy P hp hn A hc
  exact moment_area D δ hδ hp hn A q hy f hf (summable_power_cost hC hs) hc

/-- Open boxes contain all the monotone coordinate paths required by `power_area`. -/
theorem boxShift_move {a b : Fin d → ℤ} (x y : integerBox a b) :
    (boxTranslations a b).move (y.val - x.val) x y := rfl

end ManyBody.Ferromagnet
