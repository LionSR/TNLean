/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Clearance

/-!
# Counting the sites and cells added at one scale

All newly appearing centers have height less than twice the scale.
Their neighborhoods fit inside boundedly many boxes of comparable
size. The old part can be arbitrarily large.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}

/-- The number of whole cells that may have to be added. -/
noncomputable def cellCount (k : ℕ) (D : ℝ) : ℕ :=
  k * (2 * ⌈(4 + 2 * D) / (1 / 2)⌉₊ + 3) ^ 2

theorem old_subset (h : SquareLatticeVertex m m → ℝ) (hs : 1 ≤ s)
    (U : Finset (SquareLatticeVertex m m)) :
    halo h s (retained h (2 * s) U) ⊆ halo h s (retained h s U) := by
  rintro x ⟨z, hz, hd⟩
  exact ⟨z, retained_mono (by linarith : s ≤ 2 * s) hz, hd⟩

theorem new_sites (g : Profile h k D) (hs : 1 ≤ s) (U : Finset (SquareLatticeVertex m m)) :
    ((target h s U \ target h (2 * s) U).card : ℝ) ≤
      25 * volume k D * s ^ 2 := by
  have ht : volume k D * (5 * s) ^ 2 = 25 * volume k D * s ^ 2 := by ring
  rw [← ht]
  apply g.count (by linarith)
  intro x hx
  obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨z, hz, hd⟩ := mem_core.mp hx
  have hsmall : h z < 2 * s := by
    by_contra! hbig
    apply hx'
    exact mem_core.mpr ⟨z, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hbig⟩,
      hd.trans ((radius_le_outer hs (g.nonneg z)).trans
        (sub_le_self _ (by positivity)))⟩
  linarith [g.lip x z, radius_le hs (g.nonneg z)]

theorem new_cells (g : Profile h k D) (hs : 1 ≤ s) (U : Finset (SquareLatticeVertex m m)) :
    ∃ S : Finset (ℤ × ℤ), (∀ i, i ∈ S ↔
      touches 0 (1 / 2 * s) 0 (halo h s (retained h s U)) i ∧
      ¬ touches 0 (1 / 2 * s) 0 (halo h s (retained h (2 * s) U)) i) ∧
      S.card ≤ cellCount k D := by
  let A := halo h s (retained h (2 * s) U)
  let B := halo h s (retained h s U)
  obtain ⟨F, hF, hc⟩ := g.cover (2 * s) (by linarith)
  have hcover : ∀ x ∈ B \ A, ∃ c ∈ F, dist x c ≤ (4 + 2 * D) * s := by
    rintro x ⟨⟨z, hz, hd⟩, ha⟩
    have hsmall : h z < 2 * s := by
      by_contra! hbig
      exact ha ⟨z, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hbig⟩, hd⟩
    obtain ⟨c, hfc, hzc⟩ := hc z hsmall.le
    refine ⟨c, hfc, (dist_triangle x (sitePosition m z) c).trans ?_⟩
    linarith [outer_le hs (g.nonneg z)]
  obtain ⟨S, hS, hn⟩ := exists_newIndices_scaled (o := 0) (r := 0) A
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) hcover
  have heq : A ∪ (B \ A) = B := Set.union_sdiff_cancel (old_subset h hs U)
  rw [zero_mul, heq] at hS
  rw [add_zero] at hn
  exact ⟨S, hS, hn.trans (Nat.mul_le_mul_right _ hF)⟩

end TNLean.PEPS.Approximation.Tips
