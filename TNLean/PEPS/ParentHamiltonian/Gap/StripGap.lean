/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.RegionOverlap
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.ManyBody.Sites.Lattice.Square
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.WeightedPositiveKernel
import TNLean.PEPS.ParentHamiltonian.Region.RegionFullGroundSpace
import TNLean.PEPS.ParentHamiltonian.Region.RegionGroundSpaceNesting

/-!
# The gap from strip overlaps

Group the vertices of a region into consecutive layers. Assume every edge
inside it stays within a layer or joins neighbors. Place one canonical parent
projection on each pair of consecutive layers. A physical angle bound
is needed only for neighboring strips. A linear projection test on the
middle and right layers handles exact gluing to all earlier strips.
A relative factorization on each middle layer suffices for both tests,
as does a uniform correction for the right layer.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder

namespace TNLean.PEPS.Overlap

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {d : ℕ} (A : Tensor Γ d)

/-- The canonical parent penalty of a region on the full Hilbert space. -/
noncomputable def penalty (D : Finset V) :
    Module.End ℂ (EuclideanSpace ℂ (V → Fin d)) :=
  toEuclideanLin (ManyBody.place (X := fun _ ↦ Fin d) D (canonicalRegionParentInteraction A D))

theorem penalty_positive (D : Finset V) : (penalty A D).IsPositive :=
  (place_canonical_isSymmetricProjection A D).isPositive

open Classical in
/-- Operator comparison when the intersection of a regional cover is known. -/
theorem regional_comparison {ι : Type*} [Fintype ι] (D : ι → Finset V) (U : Finset V)
    {ε : ℝ} {m : ℕ} (hε : 0 ≤ ε) (hm : 0 < m) (hmε : (m : ℝ) * ε < 1)
    (hCard : ∀ i, ((Finset.univ.erase i).filter (fun j ↦ ¬ Disjoint (D i) (D j))).card ≤ m)
    (hf : ∀ i j, j ∈ Finset.univ.erase i → ¬ Disjoint (D i) (D j) →
      (ground A (D i)).IsFriedrichsBound (ground A (D j)) ε ∨
        (ground A (D j)).IsFriedrichsBound (ground A (D i)) ε)
    (hk : (⨅ i, ground A (D i)) = ground A U) :
    ((1 - (m : ℝ) * ε : ℝ) : ℂ) • penalty A U ≤ ∑ i, penalty A (D i) := by
  classical
  let P := fun i ↦ penalty A (D i)
  have hP (i) : (P i).IsPositive := penalty_positive A _
  have hp : (∑ i, P i).IsPositive := LinearMap.isPositive_sum _ fun i _ ↦ hP i
  have hgap : ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ →
      μ = 0 ∨ ((1 - (m : ℝ) * ε : ℝ) : ℂ) ≤ μ := by
    have hg := regional_gap_of_angles A D hε hm hmε hCard hf
    simpa only [Interaction.hamiltonian_ofPlace, map_sum] using! hg
  have he := hp.smul_orthogonal_ker_projection_le_of_forall_hasEigenvalue hgap
  have hk' : LinearMap.ker (∑ i, P i) = ground A U :=
    (WeightedPositiveKernel.ker_sum_eq_iInf hP).trans hk
  have hq : (ground A U)ᗮ.starProjection.toLinearMap = penalty A U :=
    LinearMap.ext (ground_orthogonal_projection A U)
  simpa only [hk', hq] using he

namespace Triplet

open OpenRegion

/-- This test sees only `Y`, `Z` and the splitting of the boundary of `Y`.
Adding sites on the left not incident to `Y` is harmless. -/
private def splitCondition (Y Z : Finset V) (hd : Disjoint Y Z)
    (l e z : Edge Γ → Prop) [Fintype (Labels A l)] [Fintype (Labels A e)]
    (h : Split (IsRegionBoundaryEdge Y) l z) (k : Split z e (bridge Y Z)) : Prop :=
  SplitsRows (spectatorKernel (RegionPhysicalConfig (d := d) Z)
    (block fun i j m ↦ openRegionWeight A Y ((h.equiv A).symm (i, (k.equiv A).symm (j, m)))))
      (rightSpace fun i r ↦ openRegionWeight A Z (((OpenRegion.second hd).equiv A).symm (r, i)))

private lemma same_middle_right {g g' : Triplet V} (h : g.Splits A)
    (hy : g.Y = g'.Y) (hr : g.Z = g'.Z)
    (hl : bridge (Γ := Γ) g.X g.Y = bridge g'.X g'.Y)
    (he : exterior (Γ := Γ) g.Y (g.X ∪ g.Z) = exterior g'.Y (g'.X ∪ g'.Z))
    (hz : exterior (Γ := Γ) g.Y g.X = exterior g'.Y g'.X) : g'.Splits A := by
  change splitCondition A g.Y g.Z g.yz (bridge g.X g.Y) (exterior g.Y (g.X ∪ g.Z))
    (exterior g.Y g.X) (OpenRegion.second g.xy) g.rightLeg at h
  change splitCondition A g'.Y g'.Z g'.yz (bridge g'.X g'.Y) (exterior g'.Y (g'.X ∪ g'.Z))
    (exterior g'.Y g'.X) (OpenRegion.second g'.xy) g'.rightLeg
  convert h using 1 <;> first | exact hy.symm | exact hr.symm | exact hl.symm | exact he.symm |
    exact hz.symm

/-- Glue across a separating overlap by solving the right projection problem. -/
theorem ground_union_of_splits (D F : Finset V) (hf : (ofPair D F).Splits A)
    (hs : (ofPair D F).Separates Γ) :
    ground A (D ∪ F) = ground A D ⊓ ground A F := by
  have h := (ofPair D F).intersection_of_splits A hs hf
  have hr : D ∩ F ∪ F \ D = F := by
    rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
  have hu : D ∪ F \ D = D ∪ F := by ext; simp
  simpa only [ofPair, Finset.sdiff_union_inter, hr, hu] using h

/-- Glue the open spaces across a separating overlap. -/
theorem ground_union (D F : Finset V) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hf : (ofPair D F).HasFactorization A ε) (hs : (ofPair D F).Separates Γ) :
    ground A (D ∪ F) = ground A D ⊓ ground A F :=
  ground_union_of_splits A D F ((ofPair D F).splits_of_factorization A hε hε1 hf) hs

end Triplet

/-- A region split into `n + 2` consecutive layers. Any internal edge
can cross at most one layer boundary. Empty layers are allowed. -/
structure StripCover (Γ : SimpleGraph V) (D : Finset V) (n : ℕ) where
  /-- The layer containing a vertex of `D`. -/
  index : V → ℕ
  /-- Only layers `0` to `n + 1` occur in `D`. -/
  bounded : ∀ v ∈ D, index v ≤ n + 1
  /-- The layer index varies by at most one along edges inside `D`. -/
  step : ∀ v ∈ D, ∀ w ∈ D, Γ.Adj v w → index v ≤ index w + 1

namespace StripCover

open Finset OpenRegion

variable {D : Finset V} {n : ℕ} (c : StripCover Γ D n)

/-- A strip consists of a pair of consecutive layers. -/
def strip (k : ℕ) : Finset V := D.filter fun v ↦ c.index v = k ∨ c.index v = k + 1

private def through (k : ℕ) : Finset V := D.filter fun v ↦ c.index v ≤ k

/-- Use the same layer coordinates on a smaller region. -/
def restrict {F : Finset V} (h : F ⊆ D) : StripCover Γ F n where
  index := c.index
  bounded v hv := c.bounded v (h hv)
  step v hv u hu := c.step v (h hv) u (h hu)

/-- Test only the middle layer of each triple of consecutive layers. -/
def HasFactorizations (ε : ℝ) : Prop :=
  ∀ k, k < n → (Triplet.ofPair (c.strip k) (c.strip (k + 1))).HasFactorization A ε

/-- A linear gluing test and a physical angle test on each consecutive triple. -/
def HasBounds (ε : ℝ) : Prop :=
  ∀ k, k < n → PairBound A (c.strip k) (c.strip (k + 1)) ε

/-- The correction inequality on the middle and right layers supplies both tests. -/
theorem HasBounds.of_corrections {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (h : ∀ k, k < n → (Triplet.ofPair (c.strip k) (c.strip (k + 1))).HasCorrection A ε) :
    c.HasBounds A ε :=
  fun k hk ↦ PairBound.of_correction A _ _ hε hε1 (h k hk)

/-- A middle-only relative product estimate also supplies both tests. -/
theorem HasFactorizations.bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (h : c.HasFactorizations A ε) : c.HasBounds A ε :=
  fun k hk ↦ PairBound.of_factorization A _ _ hε hε1 (h k hk)

omit [Fintype V] [DecidableRel Γ.Adj] in
private lemma prefix_separates (k : ℕ) :
    (Triplet.ofPair (c.through (k + 1)) (c.strip (k + 1))).Separates Γ := by
  intro b
  have hp (hx : b.val.1 ∈ D) (hy : b.val.2 ∈ D) :=
    c.step _ hx _ hy b.property.2
  have hq (hx : b.val.1 ∈ D) (hy : b.val.2 ∈ D) :=
    c.step _ hy _ hx b.property.2.symm
  simp only [Triplet.ofPair, bridge, IsRegionIncidentEdge, mem_sdiff, strip, through, mem_filter]
  grind

/-- Linear tests on the middle and right layers of consecutive triples. -/
def HasSplittings : Prop :=
  ∀ k, k < n → (Triplet.ofPair (c.strip k) (c.strip (k + 1))).Splits A

private lemma prefix_splits (hf : c.HasSplittings A) (k : ℕ) (hk : k < n) :
    (Triplet.ofPair (c.through (k + 1)) (c.strip (k + 1))).Splits A := by
  refine Triplet.same_middle_right A (hf k hk) ?_ ?_ ?_ ?_ ?_
  · ext
    simp only [Triplet.ofPair, strip, through, mem_inter, mem_filter]
    grind
  · ext
    simp only [Triplet.ofPair, strip, through, mem_sdiff, mem_filter]
    grind
  all_goals
    funext b
    apply propext
    have hp (hx : b.val.1 ∈ D) (hy : b.val.2 ∈ D) :=
      c.step _ hx _ hy b.property.2
    have hq (hx : b.val.1 ∈ D) (hy : b.val.2 ∈ D) :=
      c.step _ hy _ hx b.property.2.symm
    simp only [Triplet.ofPair, bridge, exterior, IsRegionIncidentEdge, IsRegionBoundaryEdge,
      mem_sdiff, mem_union, mem_inter, strip, through, mem_filter]
    grind

/-- Exact gluing of all strips. Only adjacent pairs are tested, even when
a much larger region is attached on one side of the middle layer. -/
theorem intersection_of_splits (hf : c.HasSplittings A) :
    (⨅ i : Fin (n + 1), ground A (c.strip i)) = ground A D := by
  have hrec (k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℂ (V → Fin d)) :
      x ∈ ground A (c.through (k + 1)) ↔ ∀ j ≤ k, x ∈ ground A (c.strip j) := by
    induction k with
    | zero =>
      have he : c.through 1 = c.strip 0 := by ext; simp [through, strip]; omega
      simp [he]
    | succ k ih =>
      have he : c.through (k + 2) = c.through (k + 1) ∪ c.strip (k + 1) := by
        ext
        simp only [through, strip, mem_union, mem_filter]
        grind
      rw [he, Triplet.ground_union_of_splits A _ _ (c.prefix_splits A hf k hk)
        (c.prefix_separates k), Submodule.mem_inf, ih (Nat.le_of_succ_le hk)]
      exact ⟨fun h j hj ↦ (Nat.eq_or_lt_of_le hj).elim (fun he ↦ he.symm ▸ h.2)
        (fun hj' ↦ h.1 j (Nat.le_of_lt_succ hj')),
        fun h ↦ ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h _ le_rfl⟩⟩
  have he : c.through (n + 1) = D := filter_true_of_mem c.bounded
  ext x
  have h := hrec n le_rfl x
  rw [he] at h
  rw [Submodule.mem_iInf, h]
  exact ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩,
    fun h j ↦ h j (Nat.le_of_lt_succ j.isLt)⟩

/-- Relative product tests imply exact gluing. -/
theorem intersection {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (hf : c.HasFactorizations A ε) :
    (⨅ i : Fin (n + 1), ground A (c.strip i)) = ground A D :=
  c.intersection_of_splits A fun k hk ↦
    Triplet.splits_of_factorization _ A hε hε1 (hf k hk)

/-- No condition is imposed on the two outside layers. -/
theorem intersection_of_injective
    (h : ∀ k < n, Function.Injective (openRegionMap A (c.strip k ∩ c.strip (k + 1)))) :
    (⨅ i : Fin (n + 1), ground A (c.strip i)) = ground A D :=
  c.intersection_of_splits A fun k hk ↦
    Triplet.splits_of_injective _ A (h k hk)

omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
private lemma adjacent (i j : Fin (n + 1)) (hne : j ≠ i)
    (hover : ¬ Disjoint (c.strip i) (c.strip j)) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  obtain ⟨v, h₁, h₂⟩ := not_disjoint_iff.mp hover
  simp only [strip, mem_filter] at h₁ h₂
  omega

omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
private lemma count (i : Fin (n + 1)) (s : Finset (Fin (n + 1)))
    (h : ∀ j ∈ s, j ≠ i ∧ ¬ Disjoint (c.strip i) (c.strip j)) : s.card ≤ 2 := by
  have hs : s.image Fin.val ⊆ {i.val - 1, i.val + 1} := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have ha := c.adjacent i j (h j hj).1 (h j hj).2
    simp only [mem_insert, mem_singleton]
    omega
  rw [← card_image_of_injective s Fin.val_injective]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

/-- The canonical strip Hamiltonian dominates `1 - 2ε` times the full
regional penalty. The bound is independent of the number of layers. -/
theorem comparison {ε : ℝ} (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hf : c.HasBounds A ε) :
    ((1 - 2 * ε : ℝ) : ℂ) • penalty A D ≤ ∑ i : Fin (n + 1), penalty A (c.strip i) := by
  have hp (i j : Fin (n + 1)) (h : i.val + 1 = j.val) :
      (ground A (c.strip i)).IsFriedrichsBound (ground A (c.strip j)) ε := by
    rw [← h]
    exact (hf i (by omega)).angle
  have h := regional_comparison A (fun i : Fin (n + 1) ↦ c.strip i) D hε (by decide : 0 < 2)
    (by simpa using hε2) (fun i ↦ c.count i _ fun _ hj ↦ by simpa using hj)
    (fun i j hj ho ↦ (c.adjacent i j (by simpa using hj) ho).imp (hp i j) (hp j i))
    (c.intersection_of_splits A fun i hi ↦ (hf i hi).splits)
  simpa using h


omit [Fintype V] [DecidableRel Γ.Adj] [LinearOrder V] in
theorem strip_subset (k : ℕ) : c.strip k ⊆ D := filter_subset _ _

omit [Fintype V] [DecidableRel Γ.Adj] in
private lemma multiplicity {S : Finset V} (h : S.Nonempty) :
    (univ.filter (fun k : Fin (n + 1) ↦ S ⊆ c.strip k)).card ≤ 2 := by
  obtain ⟨v, hv⟩ := h
  let s := univ.filter (fun k : Fin (n + 1) ↦ S ⊆ c.strip k)
  have hs : s.image Fin.val ⊆ {c.index v - 1, c.index v} := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    have ha := (mem_filter.mp ((mem_filter.mp hk).2 hv)).2
    simp only [mem_insert, mem_singleton]
    omega
  change s.card ≤ 2
  rw [← card_image_of_injective s Fin.val_injective]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

end StripCover

variable {ι : Type*} [Fintype ι] (S : ι → Finset V)
    (P : ι → Module.End ℂ (EuclideanSpace ℂ (V → Fin d)))

/-- Sum of the parent terms entirely contained in a specified region. -/
noncomputable def localSum (D : Finset V) : Module.End ℂ (EuclideanSpace ℂ (V → Fin d)) :=
  ∑ i with S i ⊆ D, P i

private lemma scale_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X Y : Module.End ℂ H} {a : ℝ} (ha : 0 ≤ a) (h : X ≤ Y) :
    (a : ℂ) • X ≤ (a : ℂ) • Y := by
  rw [LinearMap.le_def, ← smul_sub]
  exact (LinearMap.le_def.mp h).smul_of_nonneg (Complex.zero_le_real.mpr ha)

private lemma sum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {κ : Type*} [Fintype κ] {X Y : κ → Module.End ℂ H} (h : ∀ i, X i ≤ Y i) :
    ∑ i, X i ≤ ∑ i, Y i := by
  rw [LinearMap.le_def, ← Finset.sum_sub_distrib]
  exact LinearMap.isPositive_sum _ fun i _ ↦ LinearMap.le_def.mp (h i)

namespace StripCover

open Finset

variable {D : Finset V} {n : ℕ} (c : StripCover Γ D n)

omit [DecidableRel Γ.Adj] in
private lemma sum_strips_le (hs : ∀ i, (S i).Nonempty) (hp : ∀ i, (P i).IsPositive) :
    ∑ k : Fin (n + 1), localSum S P (c.strip k) ≤ (2 : ℂ) • localSum S P D := by
  classical
  simp only [localSum, sum_filter]
  rw [sum_comm, Finset.smul_sum]
  refine sum_le fun i ↦ ?_
  by_cases hi : S i ⊆ D
  · rw [ite_eq_left hi, ← sum_filter, sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    have hcard : (((univ.filter (fun k : Fin (n + 1) ↦ S i ⊆ c.strip k)).card : ℕ) : ℂ) ≤ 2 := by
      exact_mod_cast c.multiplicity (hs i)
    rw [LinearMap.le_def, ← sub_smul]
    exact (hp i).smul_of_nonneg (sub_nonneg.mpr hcard)
  · have h' (k : Fin (n + 1)) : ¬ S i ⊆ c.strip k :=
      fun hh ↦ hi (hh.trans (c.strip_subset k))
    simp [hi, h']

/-- A lower bound for the energy in each strip gives a lower bound on
the whole region. Each nonempty interaction occurs in at most two strips. -/
theorem extend (hs : ∀ i, (S i).Nonempty) (hp : ∀ i, (P i).IsPositive)
    {ε γ : ℝ} (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hf : c.HasBounds A ε)
    (hγ : 0 ≤ γ) (hlocal : ∀ k : Fin (n + 1),
      (γ : ℂ) • penalty A (c.strip k) ≤ localSum S P (c.strip k)) :
    ((γ * (1 - 2 * ε) / 2 : ℝ) : ℂ) • penalty A D ≤ localSum S P D := by
  have h := scale_le hγ (c.comparison A hε hε2 hf)
  rw [Finset.smul_sum] at h
  have ht := scale_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ((h.trans (sum_le hlocal)).trans (c.sum_strips_le S P hs hp))
  rw [smul_smul, smul_smul, smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num, one_smul] at ht
  rw [show ((γ * (1 - 2 * ε) / 2 : ℝ) : ℂ) =
    (((1 / 2 : ℝ) : ℂ) * γ) * ((1 - 2 * ε : ℝ) : ℂ) by push_cast; ring]
  exact ht

end StripCover

/-- Open ground spaces decrease when the region is enlarged, with all
operators acting on the original graph. -/
theorem ground_antitone : Antitone (ground A) := by
  intro D F hDF x hx
  rw [ground, ← groundSpace_zero, mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul,
    place_mulVec_eq_zero_iff A _ (isRegionParentInteraction_canonical A F)] at hx
  rw [ground, ← groundSpace_zero, mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul,
    place_mulVec_eq_zero_iff A _ (isRegionParentInteraction_canonical A D)]
  intro τ
  change regionSliceMap D τ x.ofLp ∈ regionGroundSpace A D
  rw [regionSliceMap_eq_subregionSliceMap_comp hDF τ]
  exact regionGroundSpace_nested A hDF τ (hx (regionComplementConfigOfSubset hDF τ))

/-- An operator inequality determines the whole kernel and its spectral gap. -/
theorem gap_of_projection_le {α : Type*} [Fintype α] [DecidableEq α]
    {U : Submodule ℂ (EuclideanSpace ℂ α)} {H : Matrix α α ℂ}
    {γ : ℝ} (hne : U ≠ ⊥) (hle : U ≤ groundSpace H 0)
    (hγ : 0 < γ) (h : (γ : ℂ) • Uᗮ.starProjection.toLinearMap ≤ toEuclideanLin H) :
    groundSpace H 0 = U ∧ IsGapped H 0 γ := by
  have hp : (toEuclideanLin H).IsPositive := by
    have hq := (Submodule.isSymmetricProjection_starProjection Uᗮ).isPositive.smul_of_nonneg
      (Complex.zero_le_real.mpr hγ.le)
    simpa using (LinearMap.le_def.mp h).add hq
  have hle' := hle
  rw [groundSpace_zero] at hle'
  have hb := (hp.smul_starProjection_orthogonal_le_iff hle').mp h
  have hgap := (isGapped_zero_and_groundSpace_eq_iff_re_inner
    (Matrix.isPositive_toEuclideanLin_iff.mp hp) hle hγ).mpr
    ⟨hne, fun x hx ↦ (hb x hx).trans_eq (inner_re_symm (𝕜 := ℂ) _ _)⟩
  exact ⟨hgap.2, hgap.1⟩

/-- A lower bound by the open-region penalty identifies the whole ground
space, including any degeneracy due to free virtual boundary bonds. -/
theorem open_gap_of_penalty_le {D : Finset V} {H : Matrix (V → Fin d) (V → Fin d) ℂ}
    {γ : ℝ} (hne : ground A D ≠ ⊥) (hle : ground A D ≤ groundSpace H 0)
    (hγ : 0 < γ) (h : (γ : ℂ) • penalty A D ≤ toEuclideanLin H) :
    groundSpace H 0 = ground A D ∧ IsGapped H 0 γ := by
  apply gap_of_projection_le hne hle hγ
  have hq : (ground A D)ᗮ.starProjection.toLinearMap = penalty A D :=
    LinearMap.ext (ground_orthogonal_projection A _)
  rwa [hq]

/-- Comparing to the full-region penalty controls both the gap and the
entire kernel, provided that the closed PEPS is nonzero and has zero energy. -/
theorem isGapped_of_penalty_le {H : Matrix (V → Fin d) (V → Fin d) ℂ} {γ : ℝ}
    (hA : stateCoeff A ≠ 0) (hψ : stateCoeff A ∈ H.mulVecLin.ker)
    (hγ : 0 < γ) (h : (γ : ℂ) • penalty A Finset.univ ≤ toEuclideanLin H) :
    H.mulVecLin.ker = Submodule.span ℂ {stateCoeff A} ∧ IsGapped H 0 γ := by
  have hu (x : EuclideanSpace ℂ (V → Fin d)) :
      x ∈ ground A Finset.univ ↔ x.ofLp ∈ Submodule.span ℂ {stateCoeff A} := by
    rw [← ker_place_univ_canonical A]
    simp [ground, LinearMap.mem_ker, toEuclideanLin, toLpLin]
  have hv (x : EuclideanSpace ℂ (V → Fin d)) :
      x ∈ groundSpace H 0 ↔ x.ofLp ∈ H.mulVecLin.ker := by
    simp [groundSpace_zero, LinearMap.mem_ker, toEuclideanLin, toLpLin]
  have hle : ground A Finset.univ ≤ groundSpace H 0 := by
    intro x hx
    exact (hv x).mpr (((Submodule.span_singleton_le_iff_mem _ _).mpr hψ) ((hu x).mp hx))
  have hne : ground A Finset.univ ≠ ⊥ := by
    have hx : WithLp.toLp 2 (stateCoeff A) ∈ ground A Finset.univ :=
      (hu _).mpr (Submodule.mem_span_singleton_self _)
    intro hz
    rw [hz, Submodule.mem_bot] at hx
    exact hA (congrArg WithLp.ofLp hx)
  obtain ⟨he, hg⟩ := open_gap_of_penalty_le A hne hle hγ h
  refine ⟨?_, hg⟩
  ext x
  exact (hv (WithLp.toLp 2 x)).symm.trans
    ((show WithLp.toLp 2 x ∈ groundSpace H 0 ↔ WithLp.toLp 2 x ∈ ground A Finset.univ
      by rw [he]).trans (hu _))

namespace StripCover

variable {D : Finset V} {n m : ℕ} (c : StripCover Γ D n)
    (b : ∀ i : Fin (n + 1), StripCover Γ (c.strip i) m)

/-- The doubly overlapping patches of a two-stage cover. -/
def patch (t : Fin (n + 1) × Fin (m + 1)) : Finset V := (b t.1).strip t.2

/-- The canonical patch parent dominates the penalty of the whole open
region. The estimate has no dependence on the rank of its boundary map. -/
theorem patch_comparison {ε η : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hf : c.HasBounds A ε)
    (hη : 0 ≤ η) (hη2 : 2 * η < 1) (hb : ∀ i, (b i).HasBounds A η) :
    (((1 - 2 * η) * (1 - 2 * ε) : ℝ) : ℂ) • penalty A D ≤
      ∑ t, penalty A (c.patch b t) := by
  have h := scale_le (sub_pos.mpr hη2).le (c.comparison A hε hε2 hf)
  rw [Finset.smul_sum] at h
  have he := h.trans (sum_le fun i ↦ (b i).comparison A hη hη2 (hb i))
  rw [smul_smul, ← Complex.ofReal_mul] at he
  simpa only [Fintype.sum_prod_type] using! he

/-- **Open patch gap with free boundary conditions.** The exact ground
space can be degenerate. No injectivity of the full region is assumed. -/
theorem open_patch_gap (hne : ground A D ≠ ⊥) {ε η : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hf : c.HasBounds A ε)
    (hη : 0 ≤ η) (hη2 : 2 * η < 1) (hb : ∀ i, (b i).HasBounds A η) :
    let R := c.patch b
    let H := (Interaction.ofPlace (X := fun _ ↦ Fin d) R
      (fun t ↦ canonicalRegionParentInteraction A (R t))).hamiltonian
    groundSpace H 0 = ground A D ∧ IsGapped H 0 ((1 - 2 * η) * (1 - 2 * ε)) := by
  apply open_gap_of_penalty_le A hne _ (mul_pos (sub_pos.mpr hη2) (sub_pos.mpr hε2))
  · simpa only [Interaction.hamiltonian_ofPlace, map_sum] using!
      c.patch_comparison A b hε hε2 hf hη hη2 hb
  · rw [groundSpace_zero, Interaction.hamiltonian_ofPlace, map_sum]
    change ground A D ≤ (∑ t, penalty A (c.patch b t)).ker
    rw [WeightedPositiveKernel.ker_sum_eq_iInf (fun t ↦ penalty_positive A (c.patch b t))]
    exact le_iInf fun t ↦ ground_antitone A
      (((b t.1).strip_subset t.2).trans (c.strip_subset t.1))

/-- Transfer any lower bound for the patch Hamiltonian to the original
local terms. A term with nonempty support occurs in at most four patches. -/
theorem patch_transfer (hs : ∀ i, (S i).Nonempty) (hp : ∀ i, (P i).IsPositive)
    {γ : ℝ} (hγ : 0 ≤ γ) (hpatch : ∀ i, (γ : ℂ) • penalty A (c.patch b i) ≤
      localSum S P (c.patch b i)) {X : Module.End ℂ (EuclideanSpace ℂ (V → Fin d))}
    (h : X ≤ ∑ i, penalty A (c.patch b i)) :
    ((γ / 4 : ℝ) : ℂ) • X ≤ localSum S P D := by
  have h₁ := scale_le hγ h
  rw [Finset.smul_sum] at h₁
  have h₂ := h₁.trans (sum_le hpatch)
  rw [Fintype.sum_prod_type] at h₂
  have h₃ := h₂.trans (sum_le (fun i ↦ (b i).sum_strips_le S P hs hp))
  rw [← Finset.smul_sum] at h₃
  have h₄ := scale_le (a := 2) (by norm_num) (c.sum_strips_le S P hs hp)
  norm_num at h₄
  have h₅ := scale_le (a := 1 / 4) (by norm_num) (h₃.trans h₄)
  rw [smul_smul, smul_smul, smul_smul, show ((1 / 4 : ℝ) : ℂ) * 2 * 2 = 1
    by norm_num, one_smul, ← Complex.ofReal_mul, show 1 / 4 * γ = γ / 4 by ring] at h₅
  exact h₅

/-- Compare an arbitrary local parent to the open-region penalty by testing
only its restrictions to the bounded patches. -/
theorem bulk_comparison (hs : ∀ i, (S i).Nonempty) (hp : ∀ i, (P i).IsPositive)
    {ε η γ : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hf : c.HasBounds A ε)
    (hη : 0 ≤ η) (hη2 : 2 * η < 1) (hb : ∀ i, (b i).HasBounds A η)
    (hγ : 0 < γ) (hpatch : ∀ i, ∀ j : Fin (m + 1),
      (γ : ℂ) • penalty A ((b i).strip j) ≤ localSum S P ((b i).strip j)) :
    ((γ * (1 - 2 * η) * (1 - 2 * ε) / 4 : ℝ) : ℂ) • penalty A D ≤ localSum S P D := by
  have h := c.patch_transfer A S P b hs hp hγ.le (fun i ↦ hpatch i.1 i.2)
    (c.patch_comparison A b hε hε2 hf hη hη2 hb)
  rw [smul_smul, ← Complex.ofReal_mul, show γ / 4 * ((1 - 2 * η) * (1 - 2 * ε)) =
    γ * (1 - 2 * η) * (1 - 2 * ε) / 4 by ring] at h
  exact h

/-- **Open bulk gap for the original interaction.** Each term kills the
open space of its support. Only terms contained in `D` are included. -/
theorem open_bulk_gap (H : Interaction (fun _ : V ↦ Fin d) S) (hs : ∀ i, (S i).Nonempty)
    (hp : ∀ i, (H.term i).PosSemidef) (hne : ground A D ≠ ⊥)
    (hk : ∀ i, ground A (S i) ≤ groundSpace (H.term i) 0) {ε η γ : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hf : c.HasBounds A ε)
    (hη : 0 ≤ η) (hη2 : 2 * η < 1) (hb : ∀ i, (b i).HasBounds A η)
    (hγ : 0 < γ) (hpatch : ∀ i, ∀ j : Fin (m + 1),
      (γ : ℂ) • penalty A ((b i).strip j) ≤
        localSum S (fun a ↦ toEuclideanLin (H.term a)) ((b i).strip j)) :
    let H' := ∑ i with S i ⊆ D, H.term i
    groundSpace H' 0 = ground A D ∧ IsGapped H' 0 (γ * (1 - 2 * η) * (1 - 2 * ε) / 4) := by
  apply open_gap_of_penalty_le A hne _
    (div_pos (mul_pos (mul_pos hγ (sub_pos.mpr hη2)) (sub_pos.mpr hε2)) (by norm_num))
  · rw [map_sum]
    exact c.bulk_comparison A S _ b hs (fun i ↦ Matrix.isPositive_toEuclideanLin_iff.mpr (hp i))
      hε hε2 hf hη hη2 hb hγ hpatch
  · rw [groundSpace_zero, map_sum]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := hk i (ground_antitone A (Finset.mem_filter.mp hi).2 hx)
    rwa [groundSpace_zero, LinearMap.mem_ker] at hi'

variable (c : StripCover Γ Finset.univ n)
    (b : ∀ i : Fin (n + 1), StripCover Γ (c.strip i) m)

/-- **A two-stage bulk gap bound.** Cover the system by strips and each strip
by patches in any other direction. The full parent uses only the patch terms.
Neither the number of strips nor the number of patches enters the bound. -/
theorem patch_gap (hA : stateCoeff A ≠ 0) {ε η : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hf : c.HasBounds A ε)
    (hη : 0 ≤ η) (hη2 : 2 * η < 1) (hb : ∀ i, (b i).HasBounds A η) :
    let D := c.patch b
    let H := (Interaction.ofPlace (X := fun _ ↦ Fin d) D
      (fun i ↦ canonicalRegionParentInteraction A (D i))).hamiltonian
    H.mulVecLin.ker = Submodule.span ℂ {stateCoeff A} ∧
      IsGapped H 0 ((1 - 2 * η) * (1 - 2 * ε)) := by
  let D := c.patch b
  apply isGapped_of_penalty_le A hA
  · rw [ker_hamiltonian_ofPlace A D _ (fun i ↦ isRegionParentInteraction_canonical A (D i))]
    exact stateCoeff_mem_regionParentGroundSpace A D
  · exact mul_pos (sub_pos.mpr hη2) (sub_pos.mpr hε2)
  · simpa only [Interaction.hamiltonian_ofPlace, map_sum] using!
      c.patch_comparison A b hε hε2 hf hη hη2 hb

/-- **A gap for the original interaction from bounded patches.** Suppose its
terms supported in each patch dominate the regional penalty there times `γ`.
An interaction term is counted at most twice in each of the two directions.
The original terms can have arbitrary nonempty supports and weights. -/
theorem bulk_gap (H : Interaction (fun _ : V ↦ Fin d) S) (hs : ∀ i, (S i).Nonempty)
    (hp : ∀ i, (H.term i).PosSemidef) (hA : stateCoeff A ≠ 0)
    (hψ : stateCoeff A ∈ H.hamiltonian.mulVecLin.ker) {ε η γ : ℝ}
    (hε : 0 ≤ ε) (hε2 : 2 * ε < 1) (hf : c.HasBounds A ε)
    (hη : 0 ≤ η) (hη2 : 2 * η < 1) (hb : ∀ i, (b i).HasBounds A η)
    (hγ : 0 < γ) (hpatch : ∀ i, ∀ j : Fin (m + 1),
      (γ : ℂ) • penalty A ((b i).strip j) ≤
        localSum S (fun a ↦ toEuclideanLin (H.term a)) ((b i).strip j)) :
    H.hamiltonian.mulVecLin.ker = Submodule.span ℂ {stateCoeff A} ∧
      IsGapped H.hamiltonian 0 (γ * (1 - 2 * η) * (1 - 2 * ε) / 4) := by
  apply isGapped_of_penalty_le A hA hψ
    (div_pos (mul_pos (mul_pos hγ (sub_pos.mpr hη2)) (sub_pos.mpr hε2)) (by norm_num))
  let T := fun i ↦ toEuclideanLin (H.term i)
  have ht (i) : (T i).IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr (hp i)
  have h := c.bulk_comparison A S T b hs ht hε hε2 hf hη hη2 hb hγ hpatch
  simpa [LocalInteraction.hamiltonian, localSum, T] using h

end StripCover

namespace Square

/-- Divide a side of length `a` into layers of width `w`. The final layer
absorbs any remainder. A short side always gives a single strip. -/
def layer (a w x : ℕ) : ℕ := min (x / w) (a / w - 2 + 1)

private lemma layer_step {a w x y : ℕ} (hw : 0 < w) (h : x ≤ y + 1) :
    layer a w x ≤ layer a w y + 1 := by
  have h' := Nat.div_le_div_right (show x ≤ y + w by omega) (c := w)
  rw [Nat.add_div_right _ hw] at h'
  unfold layer
  omega

private lemma layer_bounds {a w x i : ℕ} (hw : 0 < w) (hx : x < a)
    (h : layer a w x = i ∨ layer a w x = i + 1) :
    i * w ≤ x ∧ x < (i + 3) * w := by
  have h' := Nat.div_le_div_right hx.le (c := w)
  rw [← Nat.le_div_iff_mul_le hw, ← Nat.div_lt_iff_lt_mul hw]
  unfold layer at h
  omega

/-- Inside two consecutive strips, the common layer has width exactly `w`. -/
theorem overlap_iff {a w x i : ℕ} (hw : 0 < w) (hi : i < a / w - 2) :
    ((layer a w x = i ∨ layer a w x = i + 1) ∧
      (layer a w x = i + 1 ∨ layer a w x = i + 2)) ↔
    (i + 1) * w ≤ x ∧ x < (i + 2) * w := by
  rw [← Nat.le_div_iff_mul_le hw, ← Nat.div_lt_iff_lt_mul hw]
  unfold layer
  omega

variable (a b w : ℕ) (hw : 0 < w)

/-- A cover of an open `a` by `b` square lattice by vertical strips. -/
def vertical : StripCover (squareLatticeGraph a b) Finset.univ (a / w - 2) where
  index v := layer a w v.1.val
  bounded _ _ := min_le_right _ _
  step v _ u _ h := by
    apply layer_step hw
    change squareLatticeHorizontalNeighbor v u ∨ squareLatticeVerticalNeighbor v u at h
    unfold squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor at h
    rcases h with h | h <;> omega

/-- The independent horizontal coordinate of the open square lattice. -/
def across : StripCover (squareLatticeGraph a b) Finset.univ (b / w - 2) where
  index v := layer b w v.2.val
  bounded _ _ := min_le_right _ _
  step v _ u _ h := by
    apply layer_step hw
    change squareLatticeHorizontalNeighbor v u ∨ squareLatticeVerticalNeighbor v u at h
    unfold squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor at h
    rcases h with h | h <;> omega

/-- Subdivide each vertical strip into patches by horizontal strips. -/
def horizontal (i : Fin (a / w - 2 + 1)) :
    StripCover (squareLatticeGraph a b) ((vertical a b w hw).strip i) (b / w - 2) :=
  (across a b w hw).restrict ((vertical a b w hw).strip_subset i)

/-- The resulting family of patches has side lengths at most `3w`,
uniformly in both dimensions of the lattice. -/
def patches := (vertical a b w hw).patch (horizontal a b w hw)

theorem patch_bounds (t : Fin (a / w - 2 + 1) × Fin (b / w - 2 + 1))
    (v : SquareLatticeVertex a b) (hv : v ∈ patches a b w hw t) :
    (t.1.val * w ≤ v.1.val ∧ v.1.val < (t.1.val + 3) * w) ∧
    (t.2.val * w ≤ v.2.val ∧ v.2.val < (t.2.val + 3) * w) := by
  obtain ⟨hx, hy⟩ := Finset.mem_filter.mp hv
  exact ⟨layer_bounds hw v.1.isLt (Finset.mem_filter.mp hx).2, layer_bounds hw v.2.isLt hy⟩

/-- **Open square-lattice bulk gap from strip boundaries.** The Hamiltonian has
bounded patch size for fixed `w`. The only tests involve the common layers of
adjacent vertical strips and of adjacent patches in a vertical strip. -/
theorem gap (Ψ : Tensor (squareLatticeGraph a b) d) (hΨ : stateCoeff Ψ ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hε2 : 2 * ε < 1)
    (hv : (vertical a b w hw).HasFactorizations Ψ ε)
    (hh : ∀ i, (horizontal a b w hw i).HasFactorizations Ψ ε) :
    let D := patches a b w hw
    let H := (Interaction.ofPlace (X := fun _ ↦ Fin d) D
      (fun i ↦ canonicalRegionParentInteraction Ψ (D i))).hamiltonian
    H.mulVecLin.ker = Submodule.span ℂ {stateCoeff Ψ} ∧ IsGapped H 0 ((1 - 2 * ε) ^ 2) := by
  simpa only [pow_two] using!
    (vertical a b w hw).patch_gap Ψ (horizontal a b w hw) hΨ hε hε2
      (hv.bounds Ψ _ hε (by linarith)) hε hε2
      (fun i ↦ (hh i).bounds Ψ _ hε (by linarith))

end Square

end TNLean.PEPS.Overlap
