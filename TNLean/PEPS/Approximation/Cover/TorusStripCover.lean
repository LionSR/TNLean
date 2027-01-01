/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.CyclicBands
public import TNLean.PEPS.Approximation.Cover.StripCover

/-!
# A strip cover for arbitrary torus circumferences

Each strip collects the terms whose chosen anchors lie within 8/20
spacings of the strip center. We delete terms at distance at most
4/20 spacings from an endpoint and truncate the relative dynamics
at 6/20. One extra twentieth absorbs the interaction radius.
-/

@[expose] public section

namespace TNLean.PEPS.TorusCover

variable {n h a d m : ℕ} [NeZero m]
    {ι : Type*} [Fintype ι] {S : ι → Finset (TorusVertex n h)}
    {x : ι → TorusVertex n h}

open Classical in
/-- All strips with the given offset, including any empty ones. -/
noncomputable def bands (x : ι → TorusVertex n h) (m : ℕ) [NeZero m] (o : ℤ) :
    List (Finset ι) :=
  (Finset.univ : Finset (ZMod m)).toList.map fun j ↦
    Finset.univ.filter fun i ↦ InBand (x i).1 j o 8

@[simp]
theorem length_bands (x : ι → TorusVertex n h) (m : ℕ) [NeZero m] (o : ℤ) :
    (bands x m o).length = m := by simp [bands, ZMod.card]

open Classical in
theorem mem_bands {I : Finset ι} {o : ℤ} : I ∈ bands x m o ↔
    ∃ j : ZMod m, I = Finset.univ.filter fun i ↦ InBand (x i).1 j o 8 := by
  simp [bands, eq_comm]

open Classical in
theorem covered_by_band {i : ι} {o : ℤ} {j : ZMod m} (hi : InBand (x i).1 j o 8) :
    ∃ I ∈ bands x m o, i ∈ I :=
  ⟨_, mem_bands.mpr ⟨j, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

variable [Fact (1 < n)] [Fact (1 < h)]
    (hx : ∀ i, x i ∈ S i)
    (ha : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, (torusGraph n h).edist u v ≤ a)

include hx ha in
/-- Support separation includes all sites of each term, even when a
strip crosses the origin or a term wraps around the torus. -/
theorem separated_bands (hs : 20 * m * a ≤ n) (o : ℤ) :
    Separated S (bands x m o) := by
  classical
  apply List.pairwise_map.mpr
  refine List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _) ?_
  intro j _ k _ hjk i hi l hl
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  have h₁ := (Finset.mem_filter.mp hi).2.move (ha i _ (hx i) _ hy) hs
  have h₂ := (Finset.mem_filter.mp hl).2.move (ha l _ (hx l) _ hy') hs
  exact hjk (h₁.unique h₂)

/-- A concrete cover on the graph used for torus PEPS. The clearance
allows `d` Lieb–Robinson iterations. There is no divisibility condition. -/
noncomputable def torusCover (hx : ∀ i, x i ∈ S i)
    (ha : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, (torusGraph n h).edist u v ≤ a)
    (hn : 20 * m * ((d + 1) * a) ≤ n) : StripCover (torusGraph n h) S a d := by
  classical
  have hs : 20 * m * a ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left a (Nat.succ_pos d))).trans hn
  refine {
    centers := bands x m 10
    endpoints := bands x m 0
    omitted := Finset.univ.filter fun i ↦ ∃ j : ZMod m, InBand (x i).1 j 0 4
    collar := Finset.univ.filter fun v ↦ ∃ j : ZMod m, InBand v.1 j 0 6
    separated₁ := separated_bands hx ha hs _
    separated₂ := separated_bands hx ha hs _
    first := ?_
    second := ?_
    clearance := ?_ }
  · intro i hi
    rcases covered_column (x i).1 m with h | ⟨j, hj⟩
    · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · exact covered_by_band (hj.mono (by decide))
  · intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (hi (hx i))).2
    exact covered_by_band (hj.mono (by decide))
  · intro i hi y hy z hz
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    have hy' := hj.move (ha i _ (hx i) _ hy) hs
    exact lt_of_not_ge fun h ↦ hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j,
      hy'.move h hn⟩)

end TNLean.PEPS.TorusCover
