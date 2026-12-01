/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Approximation.Local.PhysicalFactorization
import TNLean.PEPS.Approximation.Local.SparseGeometry
import TNLean.PEPS.Approximation.Local.SparsePurification
import TNLean.PEPS.Approximation.Local.WindowPEPS

/-!
# Physical branches for disconnected tests

A marked tile product factors across the nonempty tile pieces of a sparse test.
On a surviving shift the pieces are data, so each factor is the target marginal.
-/

open ManyBody Matrix
open scoped BigOperators InnerProductSpace

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m k q : ℕ} [NeZero m]

private theorem disjoint_piece_owners (hL : 3 * m ≤ L) (t : ZMod m)
    (R : Finset (SquareLatticeVertex L L)) {S U : Finset (SquareLatticeVertex L L)}
    (hS : S ∈ sparseTilePieces hL t R) (hU : U ∈ sparseTilePieces hL t R) (hne : S ≠ U) :
    Disjoint (S.image (rectangles hL t).owner) (U.image (rectangles hL t).owner) := by
  classical
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
  let owner := (rectangles hL t).owner
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  obtain ⟨x,hx,hxj⟩ := Finset.mem_image.mp hj
  obtain ⟨y,hy,hyj⟩ := Finset.mem_image.mp hj'
  have hxs : owner x = owner s := (Finset.mem_filter.mp hx).2
  have hyu : owner y = owner u := (Finset.mem_filter.mp hy).2
  apply hne
  change R.filter (fun v ↦ owner v = owner s) = R.filter (fun v ↦ owner v = owner u)
  rw [hxs.symm.trans (hxj.trans (hyj.symm.trans hyu))]

/-- The marginal of a physical product of normalized marked tile states is the product
of its own marginals on the actual tile intersections of any test. -/
theorem regionState_marked_tile_pieces (hL : 3 * m ≤ L) (hk : k < m) (hq : 2 ≤ q)
    (t : ZMod m) (u : (i : AxisIndex L t × AxisIndex L t) → EuclideanSpace ℂ
      ((dataSites hk t i.1 i.2 → Fin q) × (register hk t i.1 i.2 → Fin q)))
    (hu : ∀ i, ‖u i‖ = 1) (R : Finset (SquareLatticeVertex L L)) :
    let P := sparseTilePieces hL t R
    let φ := markedState hq t (tileProduct hL hk t u)
    regionState φ (P.biUnion id) = productOfMarginals (by omega) φ P := by
  classical
  let P := sparseTilePieces hL t R
  let φ := markedState hq t (tileProduct hL hk t u)
  let owner := (rectangles hL t).owner
  have hφ : ‖φ‖ = 1 := by simp [φ, norm_tileProduct, hu]
  obtain ⟨F,hF⟩ := exists_marked_tile_factors hL hk hq t u
  let f (i : AxisIndex L t × AxisIndex L t) :
      EuclideanSpace ℂ (blockSystem owner (Qudits _ q) i) := WithLp.toLp 2 fun a ↦
    F i (fun v ↦ a ⟨v.val,(mem_blockPreimage_singleton owner).mpr v.property⟩)
  have hprod (z) : φ (blockConfigEquiv owner (Qudits _ q) z) = ∏ i, f i (z i) := by
    rw [show φ (blockConfigEquiv owner (Qudits _ q) z) = _ from (hF _).symm]
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (F i)
    funext v
    exact blockConfigEquiv_apply_of_eq owner z v.property
  have hdis (S) (hS : S ∈ P) (F) (hF : F ⊆ P) (hn : S ∉ F) :
      Disjoint S (F.biUnion id) := by
    apply (Finset.disjoint_biUnion_right ..).mpr
    intro U hU
    exact (sparseTilePieces_partition hL t R).2.2 hS (hF hU) (fun h ↦ hn (h ▸ hU))
  have bound := traceNorm_productOfMarginals_le (by omega : 0 < q) φ hφ P (fun _ ↦ 0) hdis
    (fun S hS F hF hn A B hA hB _ _ ↦ by
      have hd : Disjoint (S.image owner) ((F.biUnion id).image owner) := by
        apply Finset.disjoint_left.mpr
        intro j hj hj'
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj'
        obtain ⟨U,hU,hv⟩ := Finset.mem_biUnion.mp hv
        exact Finset.disjoint_left.mp (disjoint_piece_owners hL t R hS (hF hU)
          (fun h ↦ hn (h ▸ hU))) hj (Finset.mem_image_of_mem _ hv)
      rw [covariance_eq_zero_of_block_product owner φ hφ f hprod hd hA hB, sub_self, norm_zero])
  simp only [Finset.sum_const_zero, mul_zero] at bound
  exact sub_eq_zero.mp ((rectangularTraceNorm_eq_zero_iff _).mp
    (le_antisymm bound (rectangularTraceNorm_nonneg _)))

/-- Choose a normalized purification in the original tile for every sparse measurement. -/
noncomputable def sparsePurifiedTile (hk : k < m) (hm : 8 ≤ m) (hq : 2 ≤ q) (t : ZMod m)
    (i : AxisIndex L t × AxisIndex L t)
    (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)) (hΩ : ‖Ω‖ = 1) :=
  (exists_sparse_purified_tile hk hm hq t i.1 i.2 Ω hΩ).choose

/-- Every chosen physical sparse purification is normalized. -/
@[simp] theorem norm_sparsePurifiedTile (hk : k < m) (hm : 8 ≤ m) (hq : 2 ≤ q) (t : ZMod m)
    (i : AxisIndex L t × AxisIndex L t)
    (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)) (hΩ : ‖Ω‖ = 1) :
    ‖sparsePurifiedTile hk hm hq t i Ω hΩ‖ = 1 :=
  (exists_sparse_purified_tile hk hm hq t i.1 i.2 Ω hΩ).choose_spec.1

/-- On at most `k` data sites of one tile, the physical branch has the exact target marginal. -/
theorem regionState_sparse_branch_data (hL : 3 * m ≤ L) (hk : k < m) (hm : 8 ≤ m) (hq : 2 ≤ q)
    (t : ZMod m) (i j : AxisIndex L t)
    (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (S : Finset (SquareLatticeVertex L L)) (hS : S.card ≤ k) (hB : S ⊆ dataSites hk t i j) :
    regionState (markedState hq t
      (tileProduct hL hk t (fun a ↦ sparsePurifiedTile hk hm hq t a Ω hΩ))) S =
      regionState Ω S := by
  apply regionState_eq_of_data_marginal hB
  rw [regionState_tileProduct_data hL hk hq t _ (fun _ ↦ norm_sparsePurifiedTile ..) (i,j)]
  apply (exists_sparse_purified_tile hk hm hq t i j Ω hΩ).choose_spec.2
  exact (Finset.card_subtype ..).le.trans ((Finset.card_filter_le ..).trans hS)

/-- For each surviving shift the actual branch marginal factors exactly into the
target marginals on the nonempty intersections with its tiles. -/
theorem regionState_good_shift_product (hL : 3 * m ≤ L) (hk : k < m) (hm : 8 ≤ m) (hq : 2 ≤ q)
    (t : ZMod m) (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (R : Finset (SquareLatticeVertex L L)) (hR : R.card ≤ k) {n : ℕ} (hn : 0 < n)
    (ht : t ∉ sparseExclusions m k n R) :
    let P := sparseTilePieces hL t R
    let φ := markedState hq t (tileProduct hL hk t (fun i ↦ sparsePurifiedTile hk hm hq t i Ω hΩ))
    regionState φ (P.biUnion id) = productOfMarginals (by omega) Ω P := by
  classical
  dsimp only
  rw [regionState_marked_tile_pieces hL hk hq t _ (fun _ ↦ norm_sparsePurifiedTile ..) R]
  ext a b
  unfold productOfMarginals
  apply Finset.prod_congr rfl
  intro S hS
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hS
  let i := locate hL t v.1
  let j := locate hL t v.2
  have hc : S.card ≤ k := by
    rw [← hv]
    exact (Finset.card_filter_le ..).trans hR
  have hd : S ⊆ dataSites hk t i j := by
    rw [← hv]
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    have he' : (locate hL t x.1, locate hL t x.2) = (i, j) := he
    obtain ⟨hi,hj⟩ := Prod.ext_iff.mp he'
    change locate hL t x.1 = i at hi
    change locate hL t x.2 = j at hj
    rw [← hi, ← hj]
    exact mem_dataSites_of_sparse_good hL hk hn ht hx
  unfold regionalEntry
  rw [regionState_sparse_branch_data hL hk hm hq t i j Ω hΩ S hc hd]

end TNLean.PEPS.Approximation.ShiftedTiling
