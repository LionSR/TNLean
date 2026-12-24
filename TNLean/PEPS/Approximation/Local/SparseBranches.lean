/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.SparseGeometry
public import TNLean.PEPS.Approximation.Local.TileProduct
public import TNLean.PEPS.Approximation.Local.SparsePurification
public import QICLean.Analysis.Norm.SchattenNorm
import TNLean.PEPS.Approximation.Local.WindowPEPS
import TNLean.PEPS.Approximation.Local.NestedMarginals
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Physical branches for disconnected tests

A marked tile product factors across the nonempty tile pieces of a sparse test.
On a surviving shift the pieces are data, so each factor is the target marginal.
-/

@[expose] public section

open ManyBody Matrix
open scoped BigOperators Kronecker InnerProductSpace

namespace TNLean.PEPS.Approximation

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {q : ℕ}

private theorem supported_block_image (owner : V → K) {D : Finset V}
    {A : Matrix (V → Fin q) (V → Fin q) ℂ} (hA : A ∈ supportedOperators (Qudits V q) D) :
    A.submatrix (blockConfigEquiv owner (Qudits V q)) (blockConfigEquiv owner (Qudits V q)) ∈
      supportedOperators (blockSystem owner (Qudits V q)) (D.image owner) := by
  let E := D.image owner
  have hd : D ⊆ blockPreimage owner E :=
    fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩
  obtain ⟨M, he⟩ := exists_eq_place_of_mem_supportedOperators (supportedOperators_mono hd hA)
  let f := blockRegionConfigEquiv owner (Qudits V q) E
  let M' := M.submatrix f f
  let e := blockConfigEquiv owner (Qudits V q)
  have hp := reindex_blockConfigEquiv_place (f := owner) (D' := E) M'
  have hrew : reindex f f M' = M := by ext a b; simp [M', reindex_apply, submatrix_apply]
  change reindex e e (place E M') = place (blockPreimage owner E) (reindex f f M') at hp
  rw [hrew, ← he] at hp
  change A.submatrix e e ∈ _
  rw [← hp, reindex_apply, submatrix_submatrix]
  simpa using place_mem_supportedOperators (D := E) M'

private theorem outer_trace {B : Type*} [Fintype B] (f : EuclideanSpace ℂ B) :
    (vecMulVec f.ofLp (star f.ofLp)).trace = (‖f‖ : ℂ)^2 := by
  rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  rfl

/-- Exact factorization for arbitrary operators whose supports meet disjoint sets of blocks.
The hypothesis specifies the physical amplitudes as a product on the partition; the
individual factors may have arbitrary norms. -/
theorem covariance_eq_zero_of_block_product (owner : V → K)
    (φ : EuclideanSpace ℂ (V → Fin q)) (hφ : ‖φ‖ = 1)
    (f : (k : K) → EuclideanSpace ℂ (blockSystem owner (Qudits V q) k))
    (hprod : ∀ z, φ (blockConfigEquiv owner (Qudits V q) z) = ∏ k, f k (z k))
    {D E : Finset V} (hDE : Disjoint (D.image owner) (E.image owner))
    {A B : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hA : A ∈ supportedOperators (Qudits V q) D) (hB : B ∈ supportedOperators (Qudits V q) E) :
    ⟪φ, toEuclideanCLM (𝕜 := ℂ) (A * B) φ⟫_ℂ =
      ⟪φ, toEuclideanCLM (𝕜 := ℂ) A φ⟫_ℂ * ⟪φ, toEuclideanCLM (𝕜 := ℂ) B φ⟫_ℂ := by
  classical
  let X := blockSystem owner (Qudits V q)
  let e := blockConfigEquiv owner (Qudits V q)
  let ρ (k : K) := vecMulVec (f k).ofLp (star (f k).ofLp)
  let mass (k : K) := (ρ k).trace
  let M := vecMulVec φ.ofLp (star φ.ofLp)
  have hρ : M.submatrix e e = piKronecker ρ := by
    ext z w
    change φ (e z) * star (φ (e w)) = ∏ k, f k (z k) * star (f k (w k))
    rw [hprod, hprod, star_prod, Finset.prod_mul_distrib]
  have htr : ∏ k, mass k = 1 := by
    rw [show (∏ k, mass k) = (piKronecker ρ).trace from (trace_piKronecker ρ).symm, ← hρ,
      trace_submatrix_equiv, outer_trace, hφ]
    norm_num
  let σ (k : K) := (mass k)⁻¹ • ρ k
  have hpos (k : K) : mass k ≠ 0 := fun hk ↦
    one_ne_zero (htr ▸ Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have hσ (k : K) : (σ k).trace = 1 := by
    rw [show (σ k).trace = (mass k)⁻¹ * mass k from trace_smul .., inv_mul_cancel₀ (hpos k)]
  have hσprod : piKronecker σ = M.submatrix e e := by
    rw [hρ]
    ext z w
    change (∏ k, (mass k)⁻¹ * ρ k (z k) (w k)) = _
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, htr, inv_one, one_mul]
    rfl
  have hexp (O : Matrix (V → Fin q) (V → Fin q) ℂ) :
      ⟪φ, toEuclideanCLM (𝕜 := ℂ) O φ⟫_ℂ = (piKronecker σ * O.submatrix e e).trace := by
    change ⟪φ, toEuclideanLin O φ⟫_ℂ = _
    rw [inner_toEuclideanLin_eq_trace, hσprod, submatrix_mul_equiv, trace_submatrix_equiv]
  rw [hexp, hexp, hexp, ← submatrix_mul_equiv A B e e e]
  exact trace_piKronecker_mul_mul σ hσ hDE (supported_block_image owner hA)
    (supported_block_image owner hB)

end TNLean.PEPS.Approximation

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
  exact sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp
    (le_antisymm bound (traceNorm_nonneg _)))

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

private theorem traceNorm_swap {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) :
    traceNorm (A - B) = traceNorm (B - A) := by
  rw [show A - B = (-1 : ℂ) • (B - A) by simp, traceNorm_smul]
  simp

/-- For one physical sparse branch, transport the target clustering estimate on
its tile pieces to the full trace-norm error on the original tested sites. -/
theorem sparseBranch_error_of_tile_clustering (hL : 3 * m ≤ L) (hk : k < m) (hm : 8 ≤ m)
    (hq : 2 ≤ q) (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (R : Finset (SquareLatticeVertex L L)) (hR : R.card ≤ k) (t : ZMod m) {n : ℕ}
    (hn : 0 < n) (ht : t ∉ sparseExclusions m k n R) {δ : ℝ}
    (hcluster : let P := sparseTilePieces hL t R
      traceNorm (regionState Ω (P.biUnion id) - productOfMarginals (by omega) Ω P) ≤ δ) :
    traceNorm (regionState (markedState hq t (tileProduct hL hk t
      (fun i ↦ sparsePurifiedTile hk hm hq t i Ω hΩ))) R - regionState Ω R) ≤ δ := by
  let P := sparseTilePieces hL t R
  let φ := markedState hq t (tileProduct hL hk t (fun i ↦ sparsePurifiedTile hk hm hq t i Ω hΩ))
  have he := regionState_good_shift_product hL hk hm hq t Ω hΩ R hR hn ht
  have h : traceNorm (regionState φ (P.biUnion id) -
      regionState Ω (P.biUnion id)) ≤ δ := by
    rw [traceNorm_swap, he]
    exact hcluster
  exact (sparseTilePieces_partition hL t R).1 ▸ h

end TNLean.PEPS.Approximation.ShiftedTiling
