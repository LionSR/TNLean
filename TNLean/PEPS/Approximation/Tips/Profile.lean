/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.SquareReset
public import TNLean.PEPS.Approximation.Cells.AngularGridCells

/-!
# Distances to a bounded number of points

The function `h` measures the local length scale. At each resolution
the sites with small `h` lie in a bounded number of boxes. This
allows the centers to coincide, move with the scale or lie outside
the sample.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}

/-- A nonnegative Lipschitz scale with at most `k` exceptional boxes. -/
structure Profile (h : SquareLatticeVertex m m → ℝ) (k : ℕ) (D : ℝ) : Prop where
  radius : 0 ≤ D
  nonneg : ∀ x, 0 ≤ h x
  lip : ∀ x y, h x ≤ h y + gap x y
  cover : ∀ s : ℝ, 1 ≤ s → ∃ F : Finset (ℝ × ℝ), F.card ≤ k ∧
    ∀ x, h x ≤ s → ∃ z ∈ F, dist (sitePosition m x) z ≤ D * s

/-- Opposite centers have substantial clearance except at the tips. -/
def Separated (h : SquareLatticeVertex m m → ℝ)
    (U E : Finset (SquareLatticeVertex m m)) : Prop :=
  ∀ x ∈ U, 2 ≤ h x → ∀ y ∈ E, 8 * max (h x) (h y) ≤ gap x y

/-- Counting constant for physical sites, including the edges of cells. -/
def volume (k : ℕ) (D : ℝ) : ℝ := k * (2 * D + 5) ^ 2

theorem volume_nonneg (k : ℕ) (D : ℝ) : 0 ≤ volume k D := by unfold volume; positivity

private theorem unit_injective (m : ℕ) :
    Function.Injective fun x ↦ owner 0 1 (sitePosition m x) := by
  intro x y hxy
  simpa [sitePosition, owner, Prod.ext_iff, Fin.ext_iff] using hxy

theorem Profile.count (g : Profile h k D) (hs : 1 ≤ s)
    (hU : ∀ x ∈ U, h x ≤ s) : (U.card : ℝ) ≤ volume k D * s ^ 2 := by
  obtain ⟨F, hF, hc⟩ := g.cover s hs
  let n := ⌈D * s⌉₊
  have hsub : U.image (fun x ↦ owner 0 1 (sitePosition m x)) ⊆ candidateIndices 0 1 F n := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨z, hz, hdist⟩ := hc x (hU x hx)
    exact Finset.mem_biUnion.mpr ⟨z, hz, mem_indexBox_of_dist_le zero_lt_one
      (mem_cell_owner zero_lt_one) hdist (by rw [mul_one]; exact Nat.le_ceil _)⟩
  have hk := (Finset.card_le_card hsub).trans (card_candidateIndices_le _ _ _ _)
  rw [Finset.card_image_of_injective U (unit_injective m)] at hk
  have hd := g.radius
  have hn : (n : ℝ) < D * s + 1 := Nat.ceil_lt_add_one (by positivity)
  calc
    _ ≤ (k : ℝ) * (2 * n + 3) ^ 2 := by
      exact_mod_cast hk.trans (Nat.mul_le_mul_right _ hF)
    _ ≤ (k : ℝ) * ((2 * D + 5) * s) ^ 2 := by gcongr; linarith
    _ = volume k D * s ^ 2 := by rw [volume, mul_pow, mul_assoc]

end TNLean.PEPS.Approximation.Tips
