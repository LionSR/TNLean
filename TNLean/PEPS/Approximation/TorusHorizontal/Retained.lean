/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Collars
public import TNLean.PEPS.Approximation.TorusHorizontal.Disjoint

/-!
# The two retained regions

Remove a tapered gap at each end of each cell. The retained part
of the horizontal band contains every wedge together with its
entire shielding rectangle.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {I : Type} (σ : Cells m h I) (Y : Rows n h)

variable [Fintype I]

/-- The sites to be inserted, on both seams together. -/
noncomputable def holes : Finset (TorusVertex m n) :=
  Finset.univ.biUnion fun p ↦ gap h (slab σ Y p)

/-- Retained sites on the inside of the horizontal band. -/
noncomputable def inside := rows m Y \ holes σ Y

/-- Retained sites on the outside of the band. -/
noncomputable def outside := (rows m Y)ᶜ \ holes σ Y

/-- The parts to be charged using duality. -/
noncomputable def wedges := Finset.univ.biUnion fun i ↦ wedge h (shield σ Y i)

/-- The parts charged before using duality. -/
noncomputable def interior (i : I) := (inside σ Y ∩ (slice σ Y i).sites) \ wedges σ Y

theorem retained_disjoint : Disjoint (inside σ Y) (outside σ Y) :=
  disjoint_compl_right.mono Finset.sdiff_subset Finset.sdiff_subset

theorem retained_union : inside σ Y ∪ outside σ Y = (holes σ Y)ᶜ := by
  rw [inside, outside, ← Finset.union_sdiff_distrib, Finset.union_compl, Finset.compl_eq_univ_sdiff]

variable {σ Y} {x : TorusVertex m n} {i : I}

theorem away {j : I} {c : Bool} (hx : x ∈ inside σ Y) :
    x ∉ gap h (slab σ Y (c, j)) :=
  fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, h⟩)

theorem middle_inside (h₁ : h ≤ (x.2 - Y.start).val)
    (h₂ : (x.2 - Y.start).val + h < Y.len) : x ∈ inside σ Y := by
  refine Finset.mem_sdiff.mpr ⟨mem_rows.mpr (by omega), ?_⟩
  intro he
  obtain ⟨⟨c, j⟩, -, hx⟩ := Finset.mem_biUnion.mp he
  have hd : depth h (σ.len j) (x.1 - σ.start j).val ≤ h := min_le_left _ _
  obtain ⟨-, ht⟩ := gap_at_cut.mp hx
  have hu := Y.upper
  cases c
  · change (x.2 - Y.start).val < _ ∨ n ≤ (x.2 - Y.start).val + _ at ht
    omega
  · change (x.2 - (Y.start + ↑Y.len)).val < _ ∨
      n ≤ (x.2 - (Y.start + ↑Y.len)).val + _ at ht
    rw [passed (by omega : (x.2 - Y.start).val < Y.len) (by omega)] at ht
    omega

theorem shield_inside : (shield σ Y i).sites ⊆ inside σ Y := by
  intro x hx
  obtain ⟨-, h₁, h₂⟩ := mem_shield.mp hx
  exact middle_inside h₁ h₂

theorem outside_slice : outside σ Y ⊆ (slice σ Y i).sitesᶜ := by
  intro x hx
  exact Finset.mem_compl.mpr fun h ↦ Finset.mem_compl.mp (Finset.mem_sdiff.mp hx).1
    (mem_rows.mpr (mem_slice.mp h).2)

variable (σ Y)

theorem two_families : inside σ Y = Finset.univ.biUnion (interior σ Y) ∪ wedges σ Y := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ wedges σ Y
    · exact Finset.mem_union_right _ h
    obtain ⟨i, hi⟩ := σ.cover_shift x.1
    have hy := mem_rows.mp (Finset.mem_sdiff.mp hx).1
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx, mem_slice.mpr ⟨hi, hy⟩⟩, h⟩⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).1
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
      exact shield_inside (mem_wedge.mp hi).1

theorem separate_families (i j : I) : Disjoint (interior σ Y i) (wedge h (shield σ Y j)) :=
  Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩)

end TNLean.PEPS.TorusHorizontal
