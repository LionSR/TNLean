/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Circuit.GHZSeedCircuit
public import TNLean.MPS.Preparation.Circuit.SparseWindowGHZ
public import TNLean.MPS.Preparation.Circuit.UnequalRegisterTreeState
public import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation
public import QICLean.Circuit.Model.Measurement
public import QICLean.Circuit.Compile.ChainUniversality
public import QICLean.Circuit.Model.UnitaryPlacement
public import QICLean.Circuit.Model.UnitaryRegion

/-!
# Unblocking ring circuits and grouped-site preparations

Identifies `M` grouped sites of `g ≥ 1` qudits of dimension `d` with `Geometry.ring (M * g)` via
`MPSPreparation.groupCfgEquiv` and provides:
1. `MPSPreparation.exists_unblockRing_depth_factor`: compiles depth-`T` unitary circuits on
   `Geometry.ring M` to depth-`K (T + 1)` unitary circuits on `Geometry.ring (M * g)`.
2. `MPSPreparation.exists_isOneRoundConversion_group_of_isInjectiveOn`: one-round depth-`O(L)`
   preparation of grouped block-isometry superpositions on `Geometry.ring (M * g)`.
3. `MPSPreparation.exists_isMeasurementConversion_group_sum_blockIsometryState`: multi-round
   depth-`O(h + 1)` preparation of grouped block-isometry superpositions on `Geometry.ring (M * g)`.

Source: arXiv:2307.01696, "Tree-RG circuit with measurements", "Long-range MPS using measurements",
and Supplemental Material, proof of Theorem 1; arXiv:1606.00608, Section II.C.
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit ManyBody
open scoped BigOperators

namespace MPSPreparation

/-! ### Configuration regrouping -/

/-- The configurations of `M` blocks of `g` sites are the configurations of `M * g` sites. -/
noncomputable abbrev blkEqv (d M g : ℕ) := Kraus.blockConfigEquiv (Fin d) M g

/-- Identify configurations of `M` sites with alphabet `Fin n` with configurations of `M * g`
physical sites of dimension `d`, via a local basis equivalence `e : Fin n ≃ Cfg d g`. -/
noncomputable def groupCfgEquiv {d g n : ℕ} (e : Fin n ≃ Cfg d g) (M : ℕ) :
    Cfg n M ≃ Cfg d (M * g) :=
  (Equiv.piCongrRight fun _ : Fin M ↦ e).trans (blkEqv d M g)

theorem groupCfgEquiv_apply {d g n M : ℕ} (e : Fin n ≃ Cfg d g) (x : Cfg n M) (idx : Fin (M * g)) :
    groupCfgEquiv e M x idx = e (x (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := by
  simp only [groupCfgEquiv, blkEqv, Equiv.trans_apply, Kraus.blockConfigEquiv_apply,
    Equiv.piCongrRight_apply, Pi.map_apply]

private theorem blkEqv_symm_apply {d M g : ℕ} (s : Cfg d (M * g)) (k : Fin M) (r : Fin g) :
    (blkEqv d M g).symm s k r = s (finProdFinEquiv (k, r)) := by
  conv_rhs => rw [← (blkEqv d M g).apply_symm_apply s]
  rw [blkEqv, Kraus.blockConfigEquiv_apply, Equiv.symm_apply_apply]

@[simp]
theorem groupCfgEquiv_symm_apply {d g n M : ℕ} (e : Fin n ≃ Cfg d g) (s : Cfg d (M * g))
    (k : Fin M) : (groupCfgEquiv e M).symm s k = e.symm (fun r ↦ s (finProdFinEquiv (k, r))) := by
  change e.symm ((blkEqv d M g).symm s k) = _; congr 1

private theorem reindex_mulVec_comp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (U : Matrix α α ℂ) (v : α → ℂ) :
    Matrix.reindex e e U *ᵥ (fun b ↦ v (e.symm b)) = fun b ↦ (U *ᵥ v) (e.symm b) := by
  ext b; simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun a ↦ U (e.symm b) a * v a

private theorem reindex_groupCfgEquiv_eq {d g n M : ℕ} (e : Fin n ≃ Cfg d g)
    (U : Matrix (Cfg n M) (Cfg n M) ℂ) :
    Matrix.reindex (groupCfgEquiv e M) (groupCfgEquiv e M) U =
      Matrix.reindex (blkEqv d M g) (blkEqv d M g)
        (Matrix.reindex (siteConfigurationEquiv (Equiv.refl (Fin M)) fun _ ↦ e)
          (siteConfigurationEquiv (Equiv.refl (Fin M)) fun _ ↦ e) U) := by ext x y; rfl

/-! ### Unitary-circuit unblocking on the ring -/

private abbrev unblockSiteDepth (d g : ℕ) := unitaryGateCount (Fin g) (fun _ ↦ Fin d) * (2 * g)
private abbrev unblockCellDepth (d g : ℕ) :=
  unitaryGateCount (Fin (2 * g)) (fun _ ↦ Fin d) * (2 * (2 * g))

private theorem finRotate_ne_self_of_two_le {M : ℕ} (hM : 2 ≤ M) (b : Fin M) :
    finRotate M b ≠ b := fun h ↦ by
  have hv := congrArg Fin.val h; rw [finRotate_val] at hv; split_ifs at hv <;> omega

private def cellArcFun {M : ℕ} (g : ℕ) (b : Fin M) (i : Fin (2 * g)) : Fin (M * g) :=
  if h : i.val < g then finProdFinEquiv (b, ⟨i.val, h⟩)
  else finProdFinEquiv (finRotate M b, ⟨i.val - g, by omega⟩)

private theorem cellArcFun_injective {M : ℕ} (g : ℕ) (hM : 2 ≤ M) (b : Fin M) :
    Function.Injective (cellArcFun g b) := fun i j hij ↦ by
  dsimp only [cellArcFun] at hij; split_ifs at hij with hi hj hj
  · exact Fin.ext (by simpa using congrArg Fin.val (Prod.mk.inj (finProdFinEquiv.injective hij)).2)
  · exact absurd (Prod.mk.inj (finProdFinEquiv.injective hij)).1.symm
      (finRotate_ne_self_of_two_le hM b)
  · exact absurd (Prod.mk.inj (finProdFinEquiv.injective hij)).1 (finRotate_ne_self_of_two_le hM b)
  · have := congrArg Fin.val (Prod.mk.inj (finProdFinEquiv.injective hij)).2
    exact Fin.ext (by simp at this; omega)

private theorem cellArcFun_succ {M g : ℕ} [NeZero M] [NeZero g] (b : Fin M)
    (p p' : Fin (2 * g)) (h : p'.val = p.val + 1) : cellArcFun g b p' = cellArcFun g b p + 1 := by
  have hMg : ∑ _ : Fin M, g = M * g := by simp
  have : NeZero (M * g) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne g)⟩
  dsimp only [cellArcFun]; simp_rw [← blockSite_const g hMg]; split_ifs
  · exact blockSite_succ hMg b _ _ (by simp; omega)
  · omega
  · exact blockSite_finRotate hMg b _ (by simp; omega) _ (by simp; omega)
  · exact blockSite_succ hMg (finRotate M b) _ _ (by simp; omega)

private def cellConfigEquiv (d M g : ℕ) (hM : 2 ≤ M) (b : Fin M) :
    RegionConfig (fun _ : Fin M ↦ Cfg d g) ((Geometry.ring M).cell b) ≃ Cfg d (2 * g) where
  toFun a i := if h : i.val < g then a ⟨b, by simp⟩ ⟨i.val, h⟩
    else a ⟨finRotate M b, by simp⟩ ⟨i.val - g, by omega⟩
  invFun c k r := if k.val = b then c ⟨r.val, by omega⟩ else c ⟨g + r.val, by omega⟩
  left_inv a := funext fun ⟨k, hk⟩ ↦ funext fun r ↦ by
    rcases (by simpa [Geometry.ring] using hk : k = b ∨ k = finRotate M b) with rfl | rfl
    · simp [r.isLt]
    · simp only [ite_eq_right (finRotate_ne_self_of_two_le hM b),
        show ¬ g + r.val < g by omega, ↓reduceDIte]; congr 1; ext; simp
  right_inv c := funext fun i ↦ by
    by_cases hi : i.val < g
    · simp [hi]
    · simp only [dite_eq_right hi, ite_eq_right (finRotate_ne_self_of_two_le hM b)]
      congr 1; ext; simp only; omega

private theorem cellConfigEquiv_apply_symm {d M g : ℕ} (hM : 2 ≤ M) (b : Fin M)
    (x : Cfg d (M * g)) :
    cellConfigEquiv d M g hM b
        (fun v : {v // v ∈ (Geometry.ring M).cell b} ↦ (blkEqv d M g).symm x v.val) =
      x ∘ cellArcFun g b := funext fun i ↦ by
  change (if h : i.val < g then (blkEqv d M g).symm x b ⟨i.val, h⟩
    else (blkEqv d M g).symm x (finRotate M b) ⟨i.val - g, by omega⟩) = _
  dsimp only [Function.comp_apply, cellArcFun]; split_ifs <;> exact blkEqv_symm_apply x _ _

private theorem isUnitaryCircuit_unblock_piKronecker {d g M : ℕ} [NeZero g] [NeZero M]
    (u : Fin M → Matrix (Cfg d g) (Cfg d g) ℂ) (hu : ∀ k, u k ∈ unitaryGroup (Cfg d g) ℂ) :
    IsUnitaryCircuit (Geometry.ring (M * g)) (unblockSiteDepth d g)
      (Matrix.reindex (blkEqv d M g) (blkEqv d M g) (Matrix.piKronecker u)) := by
  have : NeZero (M * g) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne g)⟩
  have hMg : ∑ _ : Fin M, g = M * g := by simp
  rw [show Matrix.reindex (blkEqv d M g) (blkEqv d M g) (Matrix.piKronecker u) = blockLayerOp hMg u
    from by
      ext x y; rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply,
        blockLayerOp_apply]
      exact Finset.prod_congr rfl fun k _ ↦ by
        congr 1 <;> funext r <;> rw [blkEqv_symm_apply, Function.comp_apply, blockSite_const g hMg]]
  exact (isUnitaryCircuitOn_blockLayerOp hMg fun k ↦
    isGateProduct_pathGraph_unitaryGateCount (hu k)).isUnitaryCircuit

private theorem exists_unblock_layer_factor {d g M : ℕ} [NeZero g] [NeZero M] (hM : 2 ≤ M)
    (L : Layer (Geometry.ring M) KrausGate (fun _ ↦ Cfg d g) (fun _ ↦ Cfg d g))
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) (i : L.Index) :
    ∃ (Uc : Matrix (Cfg d (M * g)) (Cfg d (M * g)) ℂ)
      (v : Fin M → Matrix (Cfg d g) (Cfg d g) ℂ),
      IsUnitaryCircuit (Geometry.ring (M * g)) (unblockCellDepth d g) Uc ∧
      (∀ k, v k ∈ unitaryGroup (Cfg d g) ℂ) ∧
      Matrix.reindex (blkEqv d M g) (blkEqv d M g) (L.kraus KrausGate.ev i) =
        Uc * Matrix.reindex (blkEqv d M g) (blkEqv d M g) (Matrix.piKronecker v) := by
  classical
  have : NeZero (M * g) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne g)⟩
  let cov := L.cells.biUnion (Geometry.ring M).cell
  let v : Fin M → Matrix (Cfg d g) (Cfg d g) ℂ := fun k ↦
    if hk : k ∈ cov then 1 else (L.onsite ⟨k, hk⟩).op (i.2 ⟨k, hk⟩)
  let G : L.cells → Matrix (Cfg d (2 * g)) (Cfg d (2 * g)) ℂ := fun b ↦
    Matrix.reindex (cellConfigEquiv d M g hM b.val) (cellConfigEquiv d M g hM b.val)
      ((L.gate b).op (i.1 b))
  let arc : L.cells → Fin (2 * g) ↪ Fin (M * g) :=
    fun b ↦ ⟨cellArcFun g b.val, cellArcFun_injective g hM b.val⟩
  have hcell_mem : ∀ (b : L.cells) (p : Fin (2 * g)),
      (finProdFinEquiv.symm (cellArcFun g b.val p)).1 ∈ (Geometry.ring M).cell b.val := fun b p ↦ by
    dsimp only [cellArcFun]; split_ifs <;> simp [Equiv.symm_apply_apply]
  have hmem_iff : ∀ u : Fin (M * g), (∃ b : L.cells, ∃ p : Fin (2 * g), cellArcFun g b.val p = u) ↔
      (finProdFinEquiv.symm u).1 ∈ cov := fun u ↦ by
    refine ⟨fun ⟨b, p, hp⟩ ↦ hp ▸ Finset.mem_biUnion.mpr ⟨b.val, b.property, hcell_mem b p⟩,
      fun hu ↦ ?_⟩
    obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective u; rw [Equiv.symm_apply_apply] at hu
    obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hu
    rcases (by simpa [Geometry.ring] using hkb : k = b ∨ k = finRotate M b) with h | h
    · exact ⟨⟨b, hb⟩, ⟨r.val, by omega⟩, by simp [cellArcFun, r.isLt, h]⟩
    · exact ⟨⟨b, hb⟩, ⟨g + r.val, by omega⟩, by
        simp only [cellArcFun, show ¬ g + r.val < g by omega, ↓reduceDIte, h]; congr 2; ext; simp⟩
  have hdisj : ((Finset.univ : Finset L.cells) : Set L.cells).PairwiseDisjoint
      fun b ↦ Finset.univ.map (arc b) := fun b _ b' _ hne ↦
    Finset.disjoint_left.mpr fun u hu hu' ↦ by
      obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨p', -, hp'⟩ := Finset.mem_map.mp hu'
      exact Finset.disjoint_left.mp (L.pairwiseDisjoint b.property b'.property fun h ↦
        hne (Subtype.ext h))
        (hcell_mem b p)
        ((show cellArcFun g b'.val p' = cellArcFun g b.val p from hp') ▸ hcell_mem b' p')
  have hcomm : ((Finset.univ : Finset L.cells) : Set L.cells).Pairwise (Function.onFun Commute
      fun b ↦ placeAlong (X := fun _ : Fin (M * g) ↦ Fin d) (arc b) (G b)) :=
    fun b hb b' hb' hne ↦ commute_placeAlong_of_disjoint _ (hdisj hb hb' hne) _ _
  let Uc : Matrix (Cfg d (M * g)) (Cfg d (M * g)) ℂ := Finset.univ.noncommProd
    (fun b : L.cells ↦ placeAlong (X := fun _ : Fin (M * g) ↦ Fin d) (arc b) (G b)) hcomm
  refine ⟨Uc, v, (IsUnitaryCircuitOn.finset_noncommProd Geometry.ring_cell_nonempty Finset.univ
    (fun b ↦ Finset.univ.map (arc b)) hdisj _ (fun b _ ↦ IsGateProduct.isUnitaryCircuitOn_ring
      (windowEquiv (arc b)) (fun p p' h ↦ cellArcFun_succ b.val p p' h)
      (isGateProduct_pathGraph_unitaryGateCount (submatrix_equiv_mem_unitary.mpr ((hL.1 b).2 _))))
    hcomm).isUnitaryCircuit, fun k ↦ if hk : k ∈ cov then by
        simp only [v, dite_eq_left hk]; exact one_mem _
      else by simp only [v, dite_eq_right hk]; exact (hL.2 ⟨k, hk⟩).2 _, ?_⟩
  have hUc_app : ∀ x y : Cfg d (M * g), Uc x y =
      if ∀ u, (∀ b : L.cells, ∀ p, cellArcFun g b.val p ≠ u) → x u = y u then
        ∏ b : L.cells, G b (x ∘ cellArcFun g b.val) (y ∘ cellArcFun g b.val) else 0 := fun x y ↦ by
    simpa only [Finset.mem_univ, true_implies] using noncommProd_placeAlong_apply
      (fun b : L.cells ↦ cellArcFun g b.val) (fun b ↦ cellArcFun_injective g hM b.val) G Finset.univ
      (fun b hb b' hb' hne ↦ by
        simpa [arc, Finset.coe_map, Set.image_univ] using
          Finset.disjoint_coe.mpr (hdisj hb hb' hne)) hcomm x y
  ext x y; rw [Matrix.mul_apply]
  let z₀ : Cfg d (M * g) := fun u ↦ if (finProdFinEquiv.symm u).1 ∈ cov then y u else x u
  have hzb : ∀ k, (blkEqv d M g).symm z₀ k =
      if k ∈ cov then (blkEqv d M g).symm y k else (blkEqv d M g).symm x k := fun k ↦ funext fun r ↦
    by simp only [blkEqv_symm_apply, z₀, Equiv.symm_apply_apply]; split_ifs <;> rfl
  rw [Finset.sum_eq_single z₀]
  · have h1 : Uc x z₀ = ∏ b : L.cells, G b (x ∘ cellArcFun g b.val) (y ∘ cellArcFun g b.val) := by
      rw [hUc_app, ite_eq_left fun u hu ↦ by
        dsimp only [z₀]; rw [ite_eq_right fun hc ↦ by
          obtain ⟨b, p, hp⟩ := (hmem_iff u).mpr hc; exact hu b p hp]]
      exact Finset.prod_congr rfl fun b _ ↦ congrArg _ (funext fun p ↦ by
        dsimp only [Function.comp_apply, z₀]
        rw [ite_eq_left (Finset.mem_biUnion.mpr ⟨b.val, b.property, hcell_mem b p⟩)])
    have h2 : Matrix.reindex (blkEqv d M g) (blkEqv d M g) (Matrix.piKronecker v) z₀ y =
        ∏ s : L.Free, (L.onsite s).op (i.2 s) ((blkEqv d M g).symm x s.val)
          ((blkEqv d M g).symm y s.val) := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ cov),
        Finset.prod_eq_one fun k hk ↦ by
          have hk' := (Finset.mem_filter.mp hk).2; simp [v, hk', hzb k],
        one_mul, ← Finset.prod_coe_sort]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun k ↦ by simp [cov]) _ _ fun s ↦ by
        have hns := (Finset.mem_filter.mp s.property).2
        simp only [v, dite_eq_right hns, hzb s.val, ite_eq_right hns]; rfl
    rw [h1, h2, Matrix.reindex_apply, Matrix.submatrix_apply, Layer.kraus_apply]
    exact congrArg (· * _) (Finset.prod_congr rfl fun b _ ↦ by
      simp only [G, Matrix.reindex_apply, Matrix.submatrix_apply,
        ← cellConfigEquiv_apply_symm hM b.val, Equiv.symm_apply_apply]; rfl)
  · intro z _ hne; obtain ⟨u, hu⟩ := Function.ne_iff.mp hne
    by_cases hc : (finProdFinEquiv.symm u).1 ∈ cov
    · rw [show Matrix.reindex (blkEqv d M g) (blkEqv d M g) (Matrix.piKronecker v) z y = 0 by
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply]
        obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective u; rw [Equiv.symm_apply_apply] at hc
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [v, hc, show (blkEqv d M g).symm z k
          ≠ (blkEqv d M g).symm y k from fun h ↦ hu (by
            have h' := congrFun h r; rw [blkEqv_symm_apply, blkEqv_symm_apply] at h'
            exact h'.trans (by dsimp only [z₀]; rw [Equiv.symm_apply_apply, ite_eq_left hc]))]),
        mul_zero]
    · rw [show Uc x z = 0 by
        rw [hUc_app, ite_eq_right]
        exact fun hall ↦ hu ((hall u fun b p hp ↦ hc ((hmem_iff u).mp ⟨b, p, hp⟩)).symm.trans
          (by dsimp only [z₀]; rw [ite_eq_right hc])), zero_mul]
  · simp

private theorem isUnitaryCircuit_unblock_circuit_mul_piKronecker
    {d g M : ℕ} [NeZero g] [NeZero M] (hM : 2 ≤ M) :
    ∀ (Ls : List (Layer (Geometry.ring M) KrausGate (fun _ ↦ Cfg d g) (fun _ ↦ Cfg d g)))
      (c : UnitaryCircuit (Geometry.ring M) (fun _ ↦ Cfg d g)), c.layers = Ls →
      ∀ (u : Fin M → Matrix (Cfg d g) (Cfg d g) ℂ), (∀ k, u k ∈ unitaryGroup (Cfg d g) ℂ) →
        IsUnitaryCircuit (Geometry.ring (M * g))
          ((unblockCellDepth d g + unblockSiteDepth d g) * c.depth + unblockSiteDepth d g)
          (Matrix.reindex (blkEqv d M g) (blkEqv d M g) (c.op * Matrix.piKronecker u))
  | [], c, hc, u, hu => by
    have : NeZero (M * g) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne g)⟩
    rw [show c.depth = 0 by simp [UnitaryCircuit.depth_eq_sum, hc], mul_zero, zero_add,
      show Matrix.reindex (blkEqv d M g) (blkEqv d M g) (c.op * Matrix.piKronecker u) =
        (c.phase • (1 : Matrix (Cfg d (M * g)) (Cfg d (M * g)) ℂ)) *
          Matrix.reindex (blkEqv d M g) (blkEqv d M g) (Matrix.piKronecker u) by
        rw [c.op_eq_smul_one hc, smul_mul_assoc, Matrix.one_mul, smul_mul_assoc, Matrix.one_mul]
        rfl]
    simpa only [zero_add] using ((IsGateProduct.smul_one c.norm_phase 0).isUnitaryCircuit).mul
      (isUnitaryCircuit_unblock_piKronecker u hu)
  | L :: Ls, c, hc, u, hu => by
    classical
    have hLu := c.isUnitary L (hc ▸ List.mem_cons_self)
    obtain ⟨i⟩ := (Layer.nonempty_unique_index_of_forall_isUnitary hLu).map fun q ↦ q.default
    have hdepth : c.depth = L.depth + c.tail.depth := by
      simp [UnitaryCircuit.depth_eq_sum, hc, UnitaryCircuit.tail]
    have hop : c.op = c.tail.op * L.kraus KrausGate.ev i := c.op_eq_tail_op_mul hc i
    by_cases hcells : L.cells = ∅
    · let v : Fin M → Matrix (Cfg d g) (Cfg d g) ℂ := fun k ↦
        (L.onsite ⟨k, by simp [hcells]⟩).op (i.2 ⟨k, by simp [hcells]⟩)
      rw [hdepth, show L.depth = 0 by simp [Layer.depth, hcells], zero_add, hop, Matrix.mul_assoc,
        show L.kraus KrausGate.ev i = Matrix.piKronecker v by
          ext y x; rw [Layer.kraus_apply, Matrix.piKronecker_apply,
            Finset.prod_eq_one fun b _ ↦ absurd b.property (by simp [hcells]), one_mul]
          exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun k : Fin M ↦ by simp [hcells])
            (fun s : L.Free ↦ (L.onsite s).op (i.2 s) (y s.val) (x s.val))
            (fun k : Fin M ↦ v k (y k) (x k)) fun _ ↦ rfl, Matrix.piKronecker_mul]
      exact isUnitaryCircuit_unblock_circuit_mul_piKronecker hM Ls c.tail (congrArg List.tail hc)
        (fun k ↦ v k * u k) fun k ↦ Submonoid.mul_mem _ ((hLu.2 ⟨k, by simp [hcells]⟩).2 _) (hu k)
    · have hLd : L.depth = 1 := by
        obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp hcells
        exact ite_eq_left ⟨b, Finset.mem_filter.mpr ⟨hb, Geometry.ring_cost_pos b⟩⟩
      obtain ⟨Uc, v, hUc, hv, hfac⟩ := exists_unblock_layer_factor hM L hLu i
      have hih := isUnitaryCircuit_unblock_circuit_mul_piKronecker hM Ls c.tail
        (congrArg List.tail hc) (fun _ ↦ 1) (fun _ ↦ one_mem _)
      rw [Matrix.piKronecker_one, Matrix.mul_one] at hih
      rw [hop, Matrix.mul_assoc, Matrix.reindex_mul, Matrix.reindex_mul, hfac, Matrix.mul_assoc Uc,
        ← Matrix.reindex_mul, Matrix.piKronecker_mul, ← Matrix.mul_assoc]
      exact ((hih.mul hUc).mul (isUnitaryCircuit_unblock_piKronecker (fun k ↦ v k * u k)
        fun k ↦ Submonoid.mul_mem _ (hv k) (hu k))).mono (by rw [hdepth, hLd]; linarith only [])

/-- **Unitary-circuit unblocking on the ring.** Every depth-`T` unitary circuit on `Geometry.ring M`
with grouped dimension `d ^ g` compiles to a depth-`K (T + 1)` unitary circuit on
`Geometry.ring (M * g)`, with `K` depending only on `d` and `g`.

Source: arXiv:1606.00608, Section II.C; arXiv:2307.01696, "Long-range MPS using measurements". -/
theorem exists_unblockRing_depth_factor (d g : ℕ) [NeZero g] :
    ∃ K : ℕ, ∀ (M : ℕ) [NeZero M] {T : ℕ}
      {U : Matrix (Fin M → Cfg d g) (Fin M → Cfg d g) ℂ},
      IsUnitaryCircuit (Geometry.ring M) T U →
      IsUnitaryCircuit (Geometry.ring (M * g)) (K * (T + 1))
        (Matrix.reindex (Kraus.blockConfigEquiv (Fin d) M g)
          (Kraus.blockConfigEquiv (Fin d) M g) U) := by
  refine ⟨unblockCellDepth d g + unblockSiteDepth d g, fun M _ T U hU ↦ ?_⟩
  rcases Nat.lt_or_ge M 2 with hM1 | hM2
  · obtain rfl : M = 1 := by have := NeZero.pos M; omega
    let u : Fin 1 → Matrix (Cfg d g) (Cfg d g) ℂ := fun _ ↦
      Matrix.reindex (Equiv.funUnique (Fin 1) (Cfg d g)) (Equiv.funUnique (Fin 1) (Cfg d g)) U
    rw [show U = Matrix.piKronecker u by
      ext y x; rw [Matrix.piKronecker_apply, Fin.prod_univ_one]
      simp only [u, Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1 <;> funext k <;> rw [Subsingleton.elim k 0] <;> rfl]
    exact (isUnitaryCircuit_unblock_piKronecker u fun _ ↦
      submatrix_equiv_mem_unitary.mpr hU.mem_unitaryGroup).mono
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos T)))
  · obtain ⟨c, hcd, rfl⟩ := hU
    have h := isUnitaryCircuit_unblock_circuit_mul_piKronecker hM2 c.layers c rfl
      (fun _ ↦ 1) (fun _ ↦ one_mem _)
    rw [Matrix.piKronecker_one, Matrix.mul_one] at h
    have := Nat.mul_le_mul_left (unblockCellDepth d g + unblockSiteDepth d g) hcd
    exact h.mono (by rw [Nat.mul_succ]; omega)

/-! ### One-round original-site preparation for grouped tensors -/

private theorem blockOffset_mul_right {K : ℕ} (ℓ : Fin K → ℕ) (g n : ℕ) :
    blockOffset (fun k ↦ ℓ k * g) n = blockOffset ℓ n * g := by
  simp only [blockOffset, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp

private theorem blockSite_mul_right {K M g : ℕ} {ℓ : Fin K → ℕ}
    (hM : ∑ k, ℓ k = M) (hN : ∑ k, ℓ k * g = M * g) (k : Fin K) (j : Fin (ℓ k)) (r : Fin g) :
    blockSite hN k (finProdFinEquiv (j, r)) = finProdFinEquiv (blockSite hM k j, r) := by
  apply Fin.ext; simp only [blockSite_val, blockOffset_mul_right, finProdFinEquiv_apply_val]; ring

private theorem registerSite_mul_right {K M r₁ g : ℕ} {ℓ : Fin K → ℕ} (hM : ∑ k, ℓ k = M)
    (hr : ∀ k, r₁ + r₁ ≤ ℓ k) (hN : ∑ k, ℓ k * g = M * g)
    (hr' : ∀ k, r₁ * g + r₁ * g ≤ ℓ k * g) (k : Fin K) (j : Fin r₁) (r : Fin g) :
    registerSite hN hr' k (finProdFinEquiv (j, r)) =
      finProdFinEquiv (registerSite hM hr k j, r) := by
  rw [registerSite_eq, registerSite_eq, ← blockSite_mul_right hM hN]; congr 1; apply Fin.ext
  have hsub : (ℓ k - r₁) * g = ℓ k * g - r₁ * g := Nat.sub_mul (ℓ k) r₁ g
  simp only [finProdFinEquiv_apply_val]; rw [Nat.mul_add, Nat.mul_comm g (ℓ k - r₁), hsub]; omega

private theorem windowGHZState_groupCfgEquiv {d g n K M r₁ : ℕ}
    [NeZero d] [NeZero g] [NeZero n] [NeZero K] [NeZero M] (e : Fin n ≃ Cfg d g) (he0 : e 0 = 0)
    {ℓ : Fin K → ℕ} (hM : ∑ k, ℓ k = M) (hr : ∀ k, r₁ + r₁ ≤ ℓ k)
    (hN : ∑ k, ℓ k * g = M * g) (hr' : ∀ k, r₁ * g + r₁ * g ≤ ℓ k * g)
    (α' : Cfg n r₁ → ℂ) (s : Cfg d (M * g)) :
    windowGHZState hN hr' (fun u ↦ α' ((groupCfgEquiv e r₁).symm u)) s =
      windowGHZState hM hr α' ((groupCfgEquiv e M).symm s) := by
  have hreg : ∀ k, (groupCfgEquiv e r₁).symm (s ∘ registerSite hN hr' k) =
      (groupCfgEquiv e M).symm s ∘ registerSite hM hr k := fun k ↦ funext fun j ↦ by
    rw [groupCfgEquiv_symm_apply, Function.comp_apply, groupCfgEquiv_symm_apply]
    congr 1; funext r; rw [Function.comp_apply, registerSite_mul_right hM hr hN hr' k j r]
  simp only [windowGHZState, hreg 0]
  refine if_congr (and_congr (forall_congr' fun k ↦ by
      rw [← (groupCfgEquiv e r₁).symm.injective.eq_iff, hreg k, hreg 0])
    ⟨fun h m hm ↦ ?_, fun h i hi ↦ ?_⟩) rfl rfl
  · rw [groupCfgEquiv_symm_apply]; apply e.injective; rw [Equiv.apply_symm_apply, he0]
    funext r; refine h (finProdFinEquiv (m, r)) fun k p hp ↦ ?_
    obtain ⟨⟨j, r'⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [registerSite_mul_right hM hr hN hr' k j r'] at hp
    exact hm k j (Prod.mk.inj (finProdFinEquiv.injective hp)).1
  · obtain ⟨⟨m, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    have h0 := congrArg e (h m fun k j hkj ↦
      hi k (finProdFinEquiv (j, r)) (by rw [registerSite_mul_right hM hr hN hr', hkj]))
    rw [groupCfgEquiv_symm_apply, Equiv.apply_symm_apply, he0] at h0; exact congrFun h0 r

/-- **One-round original-site preparation for grouped tensors.** Prepares coherent superpositions
of grouped block-isometry states on `Geometry.ring (M * g)` in one round of measurements and depth
at most `C L`, where `L` bounds the grouped block lengths.

Source: arXiv:2307.01696, paragraph "Long-range MPS using measurements". -/
theorem exists_isOneRoundConversion_group_of_isInjectiveOn
    {d g n : ℕ} [NeZero d] [NeZero g] [NeZero n] (hd : 2 ≤ d) (e : Fin n ≃ Cfg d g)
    (he0 : e 0 = 0) (D b : ℕ) :
    ∃ C L₀ : ℕ, ∀ (A : MPSTensor n D) (S : Finset (Fin D × Fin D))
      (ω : Fin b → Fin D × Fin D → ℂ),
      (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) →
      ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
      ∀ {K : ℕ} [NeZero K] (ℓ : Fin K → ℕ) {M : ℕ} [NeZero M] (hM : ∑ k, ℓ k = M) (L : ℕ),
        (∀ j (c : Fin K → Fin D × Fin D), pairProductState (ω j) c ≠ 0 → ∀ k, c k ∈ S) →
        (∀ k, L₀ ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        (∀ k, IsInjectiveOn (Kraus.block A (ℓ k)) (S : Set (Fin D × Fin D))) →
        ∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin (M * g) → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring (M * g)) T₁ T₂ (fun σ ↦ ∏ i, v i (σ i))
            (fun s ↦ ∑ j, α j * blockIsometryState A (ω j) hM ((groupCfgEquiv e M).symm s)) := by
  classical
  have hg1 : 1 ≤ g := NeZero.pos g
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine ⟨0, 0, fun _ _ ω hω α hα _ _ _ _ _ _ _ _ _ _ _ ↦ absurd hα (by
      cases b with | zero => simp | succ b => simpa using hω 0 0)⟩
  have hn2 : 2 ≤ n := by
    have : n = d ^ g := by simpa using Fintype.card_congr e
    have : d ≤ d ^ g := Nat.le_self_pow (NeZero.ne g) d; omega
  set r₁ := b + D + 2
  have hpow : r₁ < n ^ r₁ := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hn2 r₁)
  obtain ⟨dig⟩ : Nonempty (Fin D ↪ Cfg n r₁) := Function.Embedding.nonempty_of_card_le (by
    simp; omega)
  obtain ⟨dig₀⟩ : Nonempty (Fin b ↪ Cfg n r₁) := Function.Embedding.nonempty_of_card_le (by
    simp; omega)
  obtain ⟨CG, hCG⟩ := exists_isOneRoundConversion_windowGHZState (d := d)
    ((show 2 ≤ r₁ by omega).trans (Nat.le_mul_of_pos_right r₁ hg1))
  obtain ⟨CU, hCU⟩ := exists_isUnitaryCircuit_registerCfg_of_pairProductState_supported
    (d := n) (D := D) (b := b) (r₁ := r₁) (by omega) dig.injective dig₀.injective hD
  obtain ⟨Ku, hKu⟩ := exists_unblockRing_depth_factor d g
  refine ⟨CG * g + Ku * (CU + 1), 3 * r₁,
    fun A S ω hω α hα K _ ℓ M _ hM L hωS hℓ hL hinj ↦ ?_⟩
  have : NeZero (M * g) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne g)⟩
  have hr : ∀ k, r₁ + r₁ ≤ ℓ k := fun k ↦ by have := hℓ k; omega
  have hN : ∑ k, ℓ k * g = M * g := by rw [← Finset.sum_mul, hM]
  have hr' : ∀ k, r₁ * g + r₁ * g ≤ ℓ k * g := fun k ↦
    (Nat.add_mul r₁ r₁ g).symm.trans_le (Nat.mul_le_mul_right g (hr k))
  have hL1 : 1 ≤ L := by have := hℓ 0; have := hL 0; omega
  obtain ⟨U, T, hU, hT, hj⟩ := hCU A S ω hω ℓ hM L hωS hℓ hL hinj
  set α' : Cfg n r₁ → ℂ := Function.extend dig₀ α 0
  obtain ⟨v, hv⟩ := hCG (fun k ↦ ℓ k * g) hN hr' (L * g)
    (fun k ↦ (Nat.mul_assoc 3 r₁ g).symm.trans_le (Nat.mul_le_mul_right g (hℓ k)))
    (fun k ↦ Nat.mul_le_mul_right g (hL k)) (fun u ↦ α' ((groupCfgEquiv e r₁).symm u)) (by
      rw [(groupCfgEquiv e r₁).symm.sum_comp fun u ↦ star (α' u) * α' u,
        sum_extend_zero dig₀.injective α (fun _ a ↦ star a * a) (by simp)]; exact hα)
  have hconv := hv.mulVec (show IsUnitaryCircuit (Geometry.ring (M * g)) (Ku * (T + 1))
      (Matrix.reindex (groupCfgEquiv e M) (groupCfgEquiv e M) U) by
    rw [reindex_groupCfgEquiv_eq]; exact hKu M (hU.relabelBasis fun _ ↦ e))
  rw [zero_add, show windowGHZState hN hr' (fun u ↦ α' ((groupCfgEquiv e r₁).symm u)) =
      fun s ↦ windowGHZState hM hr α' ((groupCfgEquiv e M).symm s) from
        funext (windowGHZState_groupCfgEquiv e he0 hM hr hN hr' α'),
    reindex_mulVec_comp, mulVec_windowGHZState_of_registerCfg dig₀.injective hj α] at hconv
  have hKT : Ku * (T + 1) ≤ Ku * ((CU + 1) * L) :=
    Nat.mul_le_mul_left Ku (by rw [Nat.add_mul, Nat.one_mul]; omega)
  exact ⟨CG * (L * g), Ku * (T + 1), (Nat.add_le_add_left hKT _).trans_eq (by ring), v, hconv⟩

/-! ### Multi-round original-site tree preparation for grouped tensors -/

private theorem leafOffset_mul_right (w : ℕ → ℕ) (g m : ℕ) :
    leafOffset (fun i ↦ w i * g) m = leafOffset w m * g := by simp only [leafOffset, Finset.sum_mul]

private theorem isTreeLayout_mul_right {h s L g : ℕ} {w : ℕ → ℕ} (hT : IsTreeLayout h s L w) :
    IsTreeLayout h (s * g) (L * g) (fun i ↦ w i * g) where
  two_mul_le i hi := (Nat.add_mul s s g).symm.trans_le (Nat.mul_le_mul_right g (hT.two_mul_le i hi))
  even i hi := (hT.even i hi).mul_right g
  le := by rw [leafOffset_mul_right]; exact Nat.mul_le_mul_right g hT.le

private theorem nodeLen_mul_right (h L : ℕ) (w : ℕ → ℕ) (g j p : ℕ) :
    nodeLen h (L * g) (fun i ↦ w i * g) j p = nodeLen h L w j p * g := by
  unfold nodeLen nodeStart nodeStop; simp only [leafOffset_mul_right]
  split_ifs <;> exact (Nat.sub_mul _ _ g).symm

private theorem leafLen_mul_right (h L : ℕ) (w : ℕ → ℕ) (g p : ℕ) :
    leafLen h (L * g) (fun i ↦ w i * g) p = leafLen h L w p * g := by
  rw [leafLen_eq, leafLen_eq, leafOffset_mul_right]; split_ifs <;> simp [Nat.sub_mul]

private theorem blockInputCfg_eq_placeCfg_of_le_add {d s g D h n : ℕ} [NeZero d] [NeZero s]
    {w : ℕ → ℕ} (hT : IsTreeLayout h s n w) (hn : n ≤ leafOffset w (2 ^ (h + 1)) + g)
    (hgs : g ≤ s) {dig : Fin D → Cfg d s}
    (hdig : ∀ l (i : Fin s), s - g ≤ i.val → dig l i = 0) (l r : Fin D) :
    blockInputCfg (NeZero.pos d) n dig l r =
      placeCfg (fun p : Fin (2 ^ 0) ↦ nodeWindow hT 0 p)
        fun _ ↦ blockInputCfg (NeZero.pos d) n dig l r ∘ nodeWindow hT 0 0 := by
  have hstart : nodeStart h w 0 0 = 0 := by simp [nodeStart, leafOffset]
  have hstop : nodeStop h w 0 0 = leafOffset w (2 ^ (h + 1)) := by simp [nodeStop, nodeLeaves]
  have hroot := nodeStart_add_le hT (Nat.zero_le _) (Nat.two_pow_pos 0)
  rw [hstart, hstop] at hroot; have hle := hT.le
  refine (eq_placeCfg (W := fun p : Fin (2 ^ 0) ↦ nodeWindow hT 0 p)
    (nodeWindow_injective₂ hT (Nat.zero_le (h + 1)))
    (z := blockInputCfg (NeZero.pos d) n dig l r) fun y hy ↦ ?_).trans (by
      congr 1; funext p; rw [show p = 0 from Fin.ext (by have := p.isLt; simp at this; omega)]; rfl)
  have hy' : ∀ t : Fin (s + s), (nodeWindow hT 0 0 t).val ≠ y.val := fun t ht ↦ hy 0 t (Fin.ext ht)
  have hval : ∀ t : Fin (s + s), (nodeWindow hT 0 0 t).val =
      if t.val < s then t.val else leafOffset w (2 ^ (h + 1)) - (s + s) + t.val := fun t ↦ by
    rw [nodeWindow_val hT (Nat.zero_le _) (Nat.two_pow_pos 0)]
    simp only [nodeOffset, hstart, hstop, zero_add]
  have hys : s ≤ y.val := by
    by_contra hc; exact hy' ⟨y.val, by omega⟩ (by rw [hval]; simp only; split_ifs <;> omega)
  have hyn : y.val + s < leafOffset w (2 ^ (h + 1)) ∨ leafOffset w (2 ^ (h + 1)) ≤ y.val := by
    by_contra hc; push Not at hc
    exact hy' ⟨y.val - (leafOffset w (2 ^ (h + 1)) - (s + s)), by omega⟩
      (by rw [hval]; simp only; split_ifs <;> omega)
  simp only [blockInputCfg, show ¬ y.val < s by omega, ↓reduceDIte]
  split_ifs with hy2
  · exact hdig r ⟨y.val - (n - s), by omega⟩ (by have := y.isLt; simp only; omega)
  · rfl

private theorem treeBlockOp_apply_of_dvd {d g s χ h n : ℕ} [NeZero d] [NeZero s]
    {w : ℕ → ℕ} (hT : IsTreeLayout h s n w)
    (hdiv : ∀ j ≤ h + 1, ∀ p < 2 ^ j, g ∣ nodeLen h n w j p)
    {V : (m : ℕ) → Matrix (Cfg d m) (Fin χ) ℂ} {W : ℕ → ℕ → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ}
    (hV : ∀ m, s ≤ m → g ∣ m → (V m).IsIsometry)
    (hW : ∀ m₁ m₂, s ≤ m₁ → s ≤ m₂ → g ∣ m₁ → g ∣ m₂ → (W m₁ m₂).IsIsometry)
    (hsplit : ∀ {m₁ m₂ m : ℕ}, s ≤ m₁ → s ≤ m₂ → g ∣ m₁ → g ∣ m₂ → (hm : m₁ + m₂ = m) →
      ∀ (τ : Cfg d m) (x : Fin χ), V m τ x =
        ∑ e, V m₁ (fun i ↦ τ ⟨i.val, by omega⟩) (e 0) *
          V m₂ (fun i ↦ τ ⟨m₁ + i.val, by omega⟩) (e 1) * W m₁ m₂ e x)
    {ι₀ : Fin χ → Cfg d (s + s)} {enc : Fin χ → Cfg d s}
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc) (x : Fin χ) (τ : Cfg d n) :
    treeBlockOp hT V W ι₀ enc τ
      (placeCfg (fun p : Fin (2 ^ 0) ↦ nodeWindow hT 0 p) fun _ ↦ ι₀ x) = V n τ x := by
  classical
  have hcongr : ∀ {L L' : ℕ} (hL : L = L') (σ : Cfg d L) (σ' : Cfg d L'),
      (∀ i : Fin L, σ i = σ' (Fin.cast hL i)) → ∀ z, V L σ z = V L' σ' z := by
    intro _ _ hL _ _ hσ _; subst hL; congr 1; funext i; exact hσ i
  have hleaf : ∀ (y : Fin (2 ^ (h + 1)) → Fin χ),
      treeLeafOp hT (treeLeafGate hT V ι₀ enc) τ (nodeCfg hT ι₀ enc (h + 1) y) =
        ∏ p : Fin (2 ^ (h + 1)), V (leafLen h n w p) (τ ∘ leafWindow hT p) (y p) := fun y ↦ by
    have hcomm : ((List.finRange (2 ^ (h + 1))).toFinset : Set (Fin (2 ^ (h + 1)))).Pairwise
        (Function.onFun Commute fun p : Fin (2 ^ (h + 1)) ↦ placeAlong (X := fun _ : Fin n ↦ Fin d)
          ⟨leafWindow hT p, leafWindow_injective hT p.isLt⟩ (treeLeafGate hT V ι₀ enc p)) :=
      fun p _ p' _ hne ↦ commute_placeAlong_of_disjoint _ (Finset.disjoint_coe.mp (by
        simpa using disjoint_range_leafWindow hT p.isLt p'.isLt fun h' ↦ hne (Fin.ext h'))) _ _
    rw [treeLeafOp, ← Finset.noncommProd_toFinset (List.finRange _) _ hcomm (List.nodup_finRange _),
      noncommProd_placeAlong_apply (fun p : Fin (2 ^ (h + 1)) ↦ leafWindow hT p)
        (fun p ↦ leafWindow_injective hT p.isLt) _ _
        (fun p _ p' _ hne ↦ disjoint_range_leafWindow hT p.isLt p'.isLt fun h' ↦ hne (Fin.ext h')),
      ite_eq_left fun i hi ↦ absurd hi (by
        obtain ⟨p, hp, i', hi'⟩ := exists_leafWindow_eq hT i
        simpa only [List.toFinset_finRange, Finset.mem_univ, true_implies, not_forall, not_not]
          using ⟨⟨p, hp⟩, i', hi'⟩)]
    simp only [List.toFinset_finRange]; refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hne : leafLen h n w p = nodeLen h n w (h + 1) p := by
      rw [leafLen_eq]; simp only [nodeLen, nodeStart, nodeStop, nodeLeaves, Nat.sub_self, pow_zero,
        mul_one, leafOffset_succ]; split_ifs <;> omega
    rw [nodeCfg_comp_leafWindow, treeLeafGate, extUnitary_apply
      (hV _ (by have := two_mul_le_leafLen hT p.isLt; omega) (hne ▸ hdiv (h + 1) le_rfl p p.isLt))
      (leafInput_injective hT hι₀ henc p) Function.injective_id]
    exact Function.injective_id.extend_apply _ _ _
  have hlevels : ∀ k j, j + k = h + 1 → ∀ (y : Fin (2 ^ j) → Fin χ),
      (treeLeafOp hT (treeLeafGate hT V ι₀ enc) *
          treeLevelsOp hT (treeNodeGate (h := h) (n := n) (w := w) W ι₀ enc) j k) τ
        (nodeCfg hT ι₀ enc j y) =
      ∏ p : Fin (2 ^ j), V (nodeLen h n w j p) (segCfg hT j p τ) (y p) := by
    intro k; induction k with
    | zero =>
      intro j hj y; obtain rfl : j = h + 1 := by omega
      rw [treeLevelsOp, Matrix.mul_one, hleaf]
      exact Finset.prod_congr rfl fun p _ ↦ hcongr rfl _ _ (fun i ↦ by
        simp only [Function.comp_apply, segCfg, Fin.cast_eq_self]; congr 1; apply Fin.ext
        rw [leafWindow_val hT p.isLt]
        simp only [nodeStart, nodeLeaves, Nat.sub_self, pow_zero, mul_one]
        have := leafOffset_add_leafLen hT p.isLt; have := i.isLt
        exact (Nat.mod_eq_of_lt (by omega)).symm) _
    | succ k ih =>
      intro j hj y; have hjh : j ≤ h := by omega
      rw [treeLevelsOp_succ', ← Matrix.mul_assoc, Matrix.mul_apply]
      have hlayer : ∀ c : Cfg d n, treeLevelOp hT (treeNodeGate W ι₀ enc) j c
          (nodeCfg hT ι₀ enc j y) = Function.extend (fun e : Fin (2 ^ j) → (Fin 2 → Fin χ) ↦
            placeCfg (fun p : Fin (2 ^ j) ↦ nodeWindow hT j p) fun p ↦ coarseOutput enc (e p))
            (fun e ↦ ∏ p : Fin (2 ^ j), W (nodeLen h n w (j + 1) (2 * p))
              (nodeLen h n w (j + 1) (2 * p + 1)) (e p) (y p)) 0 c := fun c ↦ by
        rw [treeLevelOp, dite_eq_left (by omega)]
        exact list_prod_placeAlong_placeCfg (nodeWindow_injective₂ hT (by omega)) _
          (fun p ↦ treeInput ι₀ enc j p) (fun _ ↦ coarseOutput enc)
          (fun _ ↦ coarseOutput_injective henc) _ (fun p c z ↦ by
            have hp1 : 2 * p.val < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
            have hp2 : 2 * p.val + 1 < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
            exact extUnitary_apply (hW _ _ (by have := two_mul_le_nodeLen hT (by omega) hp1; omega)
              (by have := two_mul_le_nodeLen hT (by omega) hp2; omega)
              (hdiv _ (by omega) _ hp1) (hdiv _ (by omega) _ hp2))
              (treeInput_injective hι₀ henc j p) (coarseOutput_injective henc) c z) y c
      simp_rw [hlayer]
      rw [sum_extend_zero (s := fun e : Fin (2 ^ j) → (Fin 2 → Fin χ) ↦
          placeCfg (d := d) (fun p : Fin (2 ^ j) ↦ nodeWindow hT j p) fun p ↦
            coarseOutput enc (e p))
        (fun _ _ he ↦ funext fun p ↦ coarseOutput_injective henc
          (congrFun (placeCfg_injective (nodeWindow_injective₂ hT (by omega)) he) p)) _
        (fun c v ↦ (treeLeafOp hT (treeLeafGate hT V ι₀ enc) *
          treeLevelsOp hT (treeNodeGate W ι₀ enc) (j + 1) k) τ c * v) fun _ ↦ mul_zero _]
      have hprod2 : ∀ f : Fin (2 ^ (j + 1)) → ℂ, ∏ p', f p' = ∏ p : Fin (2 ^ j),
          f ⟨2 * p.val, by have := p.isLt; rw [pow_succ]; omega⟩ *
            f ⟨2 * p.val + 1, by have := p.isLt; rw [pow_succ]; omega⟩ := fun f ↦ by
        let eqv := finProdFinEquiv.trans (finCongr (pow_succ 2 j).symm)
        rw [← eqv.prod_comp, Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun p _ ↦ by
          rw [Fin.prod_univ_two]; congr 1 <;> congr 1 <;> ext <;>
            simp [eqv, finProdFinEquiv, Nat.add_comm]
      simp_rw [placeCfg_coarseOutput_eq_nodeCfg hT ι₀ enc hjh, ih (j + 1) (by omega), hprod2,
        ← Finset.prod_mul_distrib,
        show ∀ (e : Fin (2 ^ j) → Fin 2 → Fin χ) (p : Fin (2 ^ j)) (hp : 2 * p.val < 2 ^ (j + 1)),
          unpair e ⟨2 * p.val, hp⟩ = (e p) 0 from fun e p _ ↦ unpair_apply e p 0,
        show ∀ (e : Fin (2 ^ j) → Fin 2 → Fin χ) (p : Fin (2 ^ j))
          (hp : 2 * p.val + 1 < 2 ^ (j + 1)), unpair e ⟨2 * p.val + 1, hp⟩ = (e p) 1 from
          fun e p _ ↦ unpair_apply e p 1]
      rw [← Fintype.prod_sum (fun (p : Fin (2 ^ j)) (b : Fin 2 → Fin χ) ↦
        V (nodeLen h n w (j + 1) (2 * p)) (segCfg hT (j + 1) (2 * p) τ) (b 0) *
          V (nodeLen h n w (j + 1) (2 * p + 1)) (segCfg hT (j + 1) (2 * p + 1) τ) (b 1) *
          W (nodeLen h n w (j + 1) (2 * p)) (nodeLen h n w (j + 1) (2 * p + 1)) b (y p))]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp1 : 2 * p.val < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
      have hp2 : 2 * p.val + 1 < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
      rw [hsplit (by have := two_mul_le_nodeLen hT (by omega : j + 1 ≤ h + 1) hp1; omega)
        (by have := two_mul_le_nodeLen hT (by omega : j + 1 ≤ h + 1) hp2; omega)
        (hdiv _ (by omega) _ hp1) (hdiv _ (by omega) _ hp2) (nodeLen_two_mul_add hT hjh p.isLt)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have e1 := nodeStart_two_mul (w := w) hjh p.val
      have e3 := nodeStop_two_mul (h := h) (w := w) j p.val
      have c1 := nodeStart_add_le hT (by omega : j + 1 ≤ h + 1) hp1
      have hn1 : nodeLen h n w (j + 1) (2 * p) =
          nodeStart h w (j + 1) (2 * p + 1) - nodeStart h w j p := by
        simp only [nodeLen, show ¬ (2 * p.val + 1 = 2 ^ (j + 1)) by rw [pow_succ]; omega,
          ↓reduceIte, e1, e3]
      exact congrArg₂ _ (congrArg₂ _ (congrArg (fun z ↦ V _ z _) (funext fun i ↦ by
          simp only [segCfg]; congr 1; exact Fin.ext (by simp only [e1])))
        (congrArg (fun z ↦ V _ z _) (funext fun i ↦ by
          simp only [segCfg]; congr 1; apply Fin.ext; simp only; rw [hn1]; congr 1; omega))) rfl
  rw [treeBlockOp, show placeCfg (fun p : Fin (2 ^ 0) ↦ nodeWindow hT 0 p) (fun _ ↦ ι₀ x) =
      nodeCfg hT ι₀ enc 0 (fun _ ↦ x) by simp only [nodeCfg, treeInput, ↓reduceIte],
    hlevels (h + 1) 0 (by omega) (fun _ ↦ x), Finset.prod_eq_single (0 : Fin (2 ^ 0))
      (fun b _ hb ↦ absurd (Fin.ext (by have := b.isLt; simp at this; omega)) hb) (by simp)]
  exact hcongr (by simp [nodeLen, nodeStart, leafOffset]) _ _ (fun i ↦ by
    have hi : i.val < n := by have := i.isLt; simp [nodeLen, nodeStart, leafOffset] at this; omega
    simp only [segCfg]; congr 1; apply Fin.ext; simp [nodeStart, leafOffset, Nat.mod_eq_of_lt hi]) x

private noncomputable def groupSupportedPolarIso {d g n D χ : ℕ}
    (e : Fin n ≃ Cfg d g) (A : MPSTensor n D) (eS : Fin χ ↪ Fin (D * D)) (m : ℕ) :
    Matrix (Cfg d m) (Fin χ) ℂ :=
  if h : m = (m / g) * g then Matrix.of fun τ x ↦ supportedCfgPolarIso A eS (m / g)
    ((groupCfgEquiv e (m / g)).symm (fun i ↦ τ (Fin.cast h.symm i))) x
  else 0

private theorem groupSupportedPolarIso_mul_right {d g n D χ : ℕ} [NeZero g]
    (e : Fin n ≃ Cfg d g) (A : MPSTensor n D) (eS : Fin χ ↪ Fin (D * D))
    (k : ℕ) (τ : Cfg d (k * g)) (x : Fin χ) :
    groupSupportedPolarIso e A eS (k * g) τ x =
      polarIsoMatrix (Kraus.block A k) ((groupCfgEquiv e k).symm τ) (eS x) := by
  have hdiv : k * g / g = k := Nat.mul_div_cancel k (NeZero.pos g)
  have h : k * g = (k * g / g) * g := by rw [hdiv]
  simp only [groupSupportedPolarIso, dite_eq_left h, Matrix.of_apply, supportedCfgPolarIso,
    Matrix.submatrix_apply, id_eq]
  generalize_proofs hcast; revert hcast; rw [hdiv]; intro _; rfl

private theorem isIsometry_groupSupportedPolarIso {d g n D χ : ℕ} [NeZero g]
    (e : Fin n ≃ Cfg d g) (A : MPSTensor n D) (eS : Fin χ ↪ Fin (D * D)) {m : ℕ} (hm : g ∣ m)
    (hinj : IsInjectiveOn (Kraus.block A (m / g)) (Set.range (virtualPairEquiv D ∘ eS))) :
    (groupSupportedPolarIso e A eS m).IsIsometry := by
  have h : m = (m / g) * g := (Nat.div_mul_cancel hm).symm
  let eqv : Cfg n (m / g) ≃ Cfg d m :=
    (groupCfgEquiv e (m / g)).trans (Equiv.arrowCongr (finCongr h.symm) (Equiv.refl (Fin d)))
  rw [show groupSupportedPolarIso e A eS m = (supportedCfgPolarIso A eS (m / g)).submatrix
      eqv.symm id by ext τ x; simp only [groupSupportedPolarIso, dite_eq_left h, Matrix.of_apply,
        Matrix.submatrix_apply, id_eq]; rfl, Matrix.IsIsometry]
  ext x y; rw [Matrix.mul_apply, ← isIsometry_supportedCfgPolarIso hinj, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  exact eqv.symm.sum_comp fun σ ↦ star (supportedCfgPolarIso A eS (m / g) σ x) *
    supportedCfgPolarIso A eS (m / g) σ y

private theorem groupSupportedPolarIso_split {d g n D χ : ℕ} [NeZero g]
    (e : Fin n ≃ Cfg d g) (A : MPSTensor n D) (eS : Fin χ ↪ Fin (D * D))
    {m₁ m₂ m : ℕ} (hm₁ : g ∣ m₁) (hm₂ : g ∣ m₂) (hm : m₁ + m₂ = m)
    (h₁ : IsInjectiveOn (Kraus.block A (m₁ / g)) (Set.range (virtualPairEquiv D ∘ eS)))
    (h₂ : IsInjectiveOn (Kraus.block A (m₂ / g)) (Set.range (virtualPairEquiv D ∘ eS)))
    (τ : Cfg d m) (x : Fin χ) :
    groupSupportedPolarIso e A eS m τ x =
      ∑ t, groupSupportedPolarIso e A eS m₁ (fun i ↦ τ ⟨i.val, by omega⟩) (t 0) *
        groupSupportedPolarIso e A eS m₂ (fun i ↦ τ ⟨m₁ + i.val, by omega⟩) (t 1) *
        supportedMergeIso A eS (m₁ / g) (m₂ / g) t x := by
  obtain ⟨k₁, rfl⟩ := hm₁; obtain ⟨k₂, rfl⟩ := hm₂; subst hm
  have h1 : g * k₁ / g = k₁ := Nat.mul_div_right k₁ (NeZero.pos g)
  have h2 : g * k₂ / g = k₂ := Nat.mul_div_right k₂ (NeZero.pos g)
  have heval : ∀ {a b : ℕ} (hab : a = b) (σ : Cfg d a) (z : Fin χ), groupSupportedPolarIso e A eS
      a σ z = groupSupportedPolarIso e A eS b (fun i ↦ σ (Fin.cast hab.symm i)) z := by
    intro _ _ hab _ _; subst hab; rfl
  rw [h1] at h₁; rw [h2] at h₂
  rw [h1, h2, heval (show g * k₁ + g * k₂ = (k₁ + k₂) * g by ring),
    groupSupportedPolarIso_mul_right]
  change supportedCfgPolarIso A eS (k₁ + k₂) _ x = _
  rw [supportedCfgPolarIso_split h₁ h₂ (n := k₁ + k₂) rfl]
  refine Finset.sum_congr rfl fun t _ ↦ by
    rw [heval (Nat.mul_comm g k₁), heval (Nat.mul_comm g k₂),
      groupSupportedPolarIso_mul_right, groupSupportedPolarIso_mul_right]
    exact congrArg (· * _) (congrArg₂ (· * ·)
      (congrArg (fun σ ↦ polarIsoMatrix _ σ _) (funext fun j ↦ by
        simp only [id_eq, groupCfgEquiv_symm_apply]; congr 1))
      (congrArg (fun σ ↦ polarIsoMatrix _ σ _) (funext fun j ↦ by
        simp only [id_eq, groupCfgEquiv_symm_apply]; congr 1; funext r; congr 1
        apply Fin.ext; simp only [Fin.val_cast, finProdFinEquiv_apply_val]; ring)))

private theorem groupSupportedPolarTree_apply {d g n D χ s h L : ℕ}
    [NeZero d] [NeZero g] [NeZero (s * g)]
    (e : Fin n ≃ Cfg d g) (A : MPSTensor n D) (S : Finset (Fin D × Fin D))
    (eS : Fin χ ↪ Fin (D * D)) (heS : Set.range (virtualPairEquiv D ∘ eS) = (S : Set _))
    (hinj : ∀ m, s ≤ m → IsInjectiveOn (Kraus.block A m) (S : Set _))
    {w : ℕ → ℕ} (hT : IsTreeLayout h (s * g) (L * g) (fun i ↦ w i * g))
    {dig : Fin D → Cfg d (s * g)} (hdig : Function.Injective dig)
    (hdig0 : ∀ l (i : Fin (s * g)), s * g - g ≤ i.val → dig l i = 0)
    (hrem : L * g ≤ leafOffset (fun i ↦ w i * g) (2 ^ (h + 1)) + g) (hgs : g ≤ s * g)
    (hr' : s * g + s * g ≤ L * g) {enc : Fin χ → Cfg d (s * g)} (henc : Function.Injective enc)
    (l r : Fin D) (τ : Cfg d (L * g)) (hp : (l, r) ∈ S) :
    treeBlockOp hT (groupSupportedPolarIso e A eS)
        (fun m₁ m₂ ↦ supportedMergeIso A eS (m₁ / g) (m₂ / g))
        (fun x ↦ blockInputCfg (NeZero.pos d) (L * g) dig (virtualPairEquiv D (eS x)).1
          (virtualPairEquiv D (eS x)).2 ∘ nodeWindow hT 0 0)
        enc τ (blockInputCfg (NeZero.pos d) (L * g) dig l r) =
      polarIsoMatrix (Kraus.block A L) ((groupCfgEquiv e L).symm τ) (finProdFinEquiv (l, r)) := by
  have hroot : ∀ x, blockInputCfg (NeZero.pos d) (L * g) dig (virtualPairEquiv D (eS x)).1
      (virtualPairEquiv D (eS x)).2 = placeCfg (fun p : Fin (2 ^ 0) ↦ nodeWindow hT 0 p) fun _ ↦
        blockInputCfg (NeZero.pos d) (L * g) dig (virtualPairEquiv D (eS x)).1
          (virtualPairEquiv D (eS x)).2 ∘ nodeWindow hT 0 0 :=
    fun x ↦ blockInputCfg_eq_placeCfg_of_le_add hT hrem hgs hdig0 _ _
  have hι₀ : Function.Injective (fun x : Fin χ ↦ blockInputCfg (NeZero.pos d) (L * g) dig
      (virtualPairEquiv D (eS x)).1 (virtualPairEquiv D (eS x)).2 ∘ nodeWindow hT 0 0) :=
    fun x y hxy ↦ eS.injective ((virtualPairEquiv D).injective (by
      dsimp only at hxy
      have hcfg := blockInputCfg_injective (NeZero.pos d) hr' hdig
        (l := (virtualPairEquiv D (eS x)).1) (r := (virtualPairEquiv D (eS x)).2)
        (l' := (virtualPairEquiv D (eS y)).1) (r' := (virtualPairEquiv D (eS y)).2)
        (by rw [hroot x, hroot y, hxy])
      exact Prod.ext hcfg.1 hcfg.2))
  have hinj' : ∀ m, s * g ≤ m →
      IsInjectiveOn (Kraus.block A (m / g)) (Set.range (virtualPairEquiv D ∘ eS)) :=
    fun m hm ↦ heS ▸ hinj _ ((Nat.le_div_iff_mul_le (NeZero.pos g)).mpr hm)
  obtain ⟨x, hx⟩ : ∃ x, virtualPairEquiv D (eS x) = (l, r) := by
    have : (l, r) ∈ Set.range (virtualPairEquiv D ∘ eS) := by rw [heS]; exact hp
    simpa only [Set.mem_range, Function.comp_apply] using this
  have hu := treeBlockOp_apply_of_dvd hT
    (fun j _ p _ ↦ by rw [nodeLen_mul_right]; exact dvd_mul_left g _)
    (fun m hm hdm ↦ isIsometry_groupSupportedPolarIso e A eS hdm (hinj' m hm))
    (fun m₁ m₂ hm₁ hm₂ _ _ ↦ isIsometry_supportedMergeIso (hinj' m₁ hm₁) (hinj' m₂ hm₂)
      (heS ▸ hinj _ (((Nat.le_div_iff_mul_le (NeZero.pos g)).mpr hm₁).trans
        (Nat.le_add_right _ _))))
    (fun {m₁ m₂ m} hm₁ hm₂ hdm₁ hdm₂ hm τ' x' ↦
      groupSupportedPolarIso_split e A eS hdm₁ hdm₂ hm (hinj' m₁ hm₁) (hinj' m₂ hm₂) τ' x')
    hι₀ henc x τ
  rw [← hroot x] at hu
  have hex : eS x = finProdFinEquiv (l, r) :=
    (virtualPairEquiv D).injective (by simpa [virtualPairEquiv] using hx)
  rw [← hex, ← groupSupportedPolarIso_mul_right e A eS L τ x]; simpa only [hx] using hu

private theorem windowGHZState_extend_eq_sum {d b K N s : ℕ} [NeZero d] [NeZero K] [NeZero N]
    {ℓ : Fin K → ℕ} (hN : ∑ k, ℓ k = N) (hr : ∀ k, s + s ≤ ℓ k) {dig₀ : Fin b → Cfg d s}
    (hdig₀ : Function.Injective dig₀) (α : Fin b → ℂ) :
    windowGHZState hN hr (Function.extend dig₀ α 0) =
      ∑ j, α j • Pi.single (registerCfg hN hr (dig₀ j)) (1 : ℂ) := by
  classical
  ext x; rw [windowGHZState_extend hN hr hdig₀]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]

private theorem blockLayerOp_pairLayerOp_mulVec_windowGHZ_blockMatVector
    {d D b r₁ K N : ℕ} [NeZero d] [NeZero K] [NeZero N] {ℓ : Fin K → ℕ}
    (hN : ∑ k, ℓ k = N) (hr : ∀ k, r₁ + r₁ ≤ ℓ k) {dig : Fin D → Cfg d r₁}
    (hdig : Function.Injective dig) {dig₀ : Fin b → Cfg d r₁} (hdig₀ : Function.Injective dig₀)
    (X : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ) (S : Finset (Fin D × Fin D))
    (ω : Fin b → Fin D × Fin D → ℂ) (hω : ∀ j, ∑ p, star (ω j p) * ω j p = 1)
    (hωS : ∀ j (c : Fin K → Fin D × Fin D), pairProductState (ω j) c ≠ 0 → ∀ k, c k ∈ S)
    {U : ∀ k, Matrix (Cfg d (ℓ k)) (Cfg d (ℓ k)) ℂ}
    {W : Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ}
    (hU : ∀ k l r τ, (l, r) ∈ S →
      U k τ (blockInputCfg (NeZero.pos d) (ℓ k) dig l r) = X k τ (finProdFinEquiv (l, r)))
    (hW : ∀ u j, W u (windowInput (dig₀ j)) =
      Function.extend (fun p : Fin D × Fin D ↦ twoCfg dig p.1 p.2) (ω j) 0 u) (α : Fin b → ℂ) :
    (blockLayerOp hN U * pairLayerOp hN hr (fun _ ↦ W)) *ᵥ
        windowGHZState hN hr (Function.extend dig₀ α 0) =
      fun s ↦ ∑ j, α j * blockMatVector X hN (pairFamilyVector fun _ ↦ ω j) s := by
  classical
  have hj : ∀ j, (blockLayerOp hN U * pairLayerOp hN hr (fun _ ↦ W)) *ᵥ
      Pi.single (registerCfg hN hr (dig₀ j)) 1 =
      fun s ↦ blockMatVector X hN (pairFamilyVector fun _ ↦ ω j) s := fun j ↦ funext fun s ↦ by
    obtain ⟨W₀, -, hW₀⟩ := exists_pairUnitary (NeZero.pos d) hdig (ω j) (hω j)
    rw [blockMatVector_pairFamilyVector_eq_mulVec (NeZero.pos d) hN hr hdig X (fun _ ↦ ω j)
      (U := U) (fun c hc k τ ↦ hU k _ _ τ (hωS j c (by rwa [pairFamilyState_const] at hc) k))
      (W := fun _ ↦ W₀) (fun _ ↦ hW₀) s, ← mulVec_mulVec, ← mulVec_mulVec,
      pairLayerOp_mulVec_registerCfg_eq hN hr dig (dig₀ j) (fun _ ↦ ω j)
        (fun _ u ↦ hW u j) (fun _ ↦ hW₀)]
  rw [windowGHZState_extend_eq_sum hN hr hdig₀, mulVec_sum]
  funext s; simp only [mulVec_smul, hj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem exists_group_tree_encodings {d g D : ℕ} [NeZero d] [NeZero g] (hd : 2 ≤ d)
    (S : Finset (Fin D × Fin D)) {s : ℕ} (hs : D * D + D + 2 ≤ s) :
    ∃ (eS : Fin S.card ↪ Fin (D * D)) (enc : Fin S.card → Cfg d (s * g))
      (dig : Fin D → Cfg d (s * g)),
      Set.range (virtualPairEquiv D ∘ eS) = (S : Set _) ∧ Function.Injective enc ∧
      Function.Injective dig ∧ ∀ l (i : Fin (s * g)), s * g - g ≤ i.val → dig l i = 0 := by
  classical
  have hg1 : 1 ≤ g := NeZero.pos g
  have hs_le : s ≤ s * g := Nat.le_mul_of_pos_right s hg1
  have hs1 : s - 1 ≤ s * g - g := by
    have := Nat.mul_le_mul_left (s - 1) hg1; rwa [mul_one, Nat.sub_mul, one_mul] at this
  have hpow : ∀ k, k < d ^ k := fun k ↦ (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd k)
  have hcard : S.card ≤ D * D := by simpa using (Finset.card_le_univ (s := S))
  let t : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let eS : Fin S.card ↪ Fin (D * D) := ⟨fun x ↦ (virtualPairEquiv D).symm (t x).val,
    fun _ _ hxy ↦ t.injective (Subtype.ext ((virtualPairEquiv D).symm.injective hxy))⟩
  obtain ⟨enc⟩ : Nonempty (Fin S.card ↪ Cfg d (s * g)) :=
    Function.Embedding.nonempty_of_card_le (by have := hpow (s * g); simp; omega)
  obtain ⟨dig'⟩ : Nonempty (Fin D ↪ Cfg d (s * g - g)) :=
    Function.Embedding.nonempty_of_card_le (by have := hpow (s * g - g); simp; omega)
  let dig : Fin D → Cfg d (s * g) := fun l i ↦
    if hi : i.val < s * g - g then dig' l ⟨i.val, hi⟩ else 0
  refine ⟨eS, enc, dig, ?_, enc.injective, fun _ _ heq ↦ dig'.injective (funext fun i ↦ by
      simpa [dig, show i.val < s * g - g from i.isLt] using congrFun heq ⟨i.val, by omega⟩),
    fun _ i hi ↦ by simp [dig, show ¬ i.val < s * g - g by omega]⟩
  ext p; constructor
  · rintro ⟨x, rfl⟩; change (virtualPairEquiv D) ((virtualPairEquiv D).symm (t x).val) ∈ S
    rw [Equiv.apply_symm_apply]; exact (t x).property
  · intro hp; refine ⟨t.symm ⟨p, hp⟩, ?_⟩
    change (virtualPairEquiv D) ((virtualPairEquiv D).symm (t (t.symm ⟨p, hp⟩)).val) = p
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Multi-round original-site preparation of coherent grouped block states.** Prepares coherent
superpositions of grouped block-isometry states directly on `Geometry.ring (M * g)` in depth
`C (h + 1)` for every label count `b ≤ B` and every partition with lengths between `2^{h+2} s` and
`2^{h+1} (8 s)`.

Source: arXiv:2307.01696, "Tree-RG circuit with measurements" and
"Long-range MPS using measurements". -/
theorem exists_isMeasurementConversion_group_sum_blockIsometryState
    {d g n D : ℕ} [NeZero g] (hd : 2 ≤ d) (e : Fin n ≃ Cfg d g)
    (A : MPSTensor n D) (S : Finset (Fin D × Fin D)) (B L : ℕ)
    (hinj : ∀ m, L ≤ m → IsInjectiveOn (Kraus.block A m) (S : Set _)) :
    ∃ s C : ℕ, 2 ≤ s ∧ L ≤ s ∧ ∀ {b : ℕ}, b ≤ B →
      ∀ (h : ℕ) {K M : ℕ} [NeZero K] [NeZero M] (ℓ : Fin K → ℕ) (hM : ∑ k, ℓ k = M),
        (∀ k, 2 ^ (h + 2) * s ≤ ℓ k) → (∀ k, ℓ k ≤ 2 ^ (h + 1) * (8 * s)) →
        ∀ (ω : Fin b → Fin D × Fin D → ℂ),
        (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) →
        (∀ j (x : Fin K → Fin D × Fin D), pairProductState (ω j) x ≠ 0 → ∀ k, x k ∈ S) →
        ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
        ∃ v : Fin (M * g) → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring (M * g)) (C * (h + 1)) (fun σ ↦ ∏ i, v i (σ i))
            (fun x ↦ ∑ j, α j * blockIsometryState A (ω j) hM ((groupCfgEquiv e M).symm x)) := by
  classical
  have : NeZero d := ⟨by omega⟩; have hg1 : 1 ≤ g := NeZero.pos g
  set s := L + B + D * D + D + 2
  have hgs' : g ≤ s * g := Nat.le_mul_of_pos_left g (by omega)
  have : NeZero (s * g) := ⟨by omega⟩; have : NeZero (s * g + s * g) := ⟨by omega⟩
  have hpow : s * g < d ^ (s * g) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd (s * g))
  obtain ⟨eS, enc, dig, heS, henc, hdig, hdig0⟩ :=
    exists_group_tree_encodings (g := g) hd S (s := s) (by omega)
  obtain ⟨CG, hCG⟩ := exists_isMeasurementConversion_windowGHZState (d := d)
    ((show 2 ≤ s by omega).trans (Nat.le_mul_of_pos_right s hg1))
  let KW := unitaryGateCount (Fin (s * g + s * g)) (fun _ ↦ Fin d) * (2 * (s * g + s * g))
  obtain ⟨CT, hCT⟩ := exists_rounds_blockLayerOp_treeBlockOp d (s * g) ((8 * s + 3) * g)
  refine ⟨s, CG + KW + CT, by omega, by omega,
    fun {b} hb h {K M} _ _ ℓ hM hℓ₁ hℓ₂ ω hω hωS α hα ↦ ?_⟩
  obtain ⟨dig₀⟩ : Nonempty (Fin b ↪ Cfg d (s * g)) :=
    Function.Embedding.nonempty_of_card_le (by have := Nat.le_mul_of_pos_right s hg1; simp; omega)
  have : NeZero (M * g) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne g)⟩
  have hN : ∑ k, ℓ k * g = M * g := by rw [← Finset.sum_mul, hM]
  let w' : Fin K → ℕ → ℕ := fun k i ↦ balancedWidths (2 ^ (h + 1)) (ℓ k) i * g
  have hT : ∀ k, IsTreeLayout h (s * g) (ℓ k * g) (w' k) :=
    fun k ↦ isTreeLayout_mul_right (isTreeLayout_balancedWidths (hℓ₁ k))
  have hℓ'3 : ∀ k, 3 * (s * g) ≤ ℓ k * g := fun k ↦
    (Nat.mul_assoc 3 s g).symm.trans_le (Nat.mul_le_mul_right g ((Nat.mul_le_mul_right s
      ((show 3 ≤ 2 ^ 2 by omega).trans (Nat.pow_le_pow_right two_pos (by omega)))).trans (hℓ₁ k)))
  have hr' : ∀ k, s * g + s * g ≤ ℓ k * g := fun k ↦ by have := hℓ'3 k; omega
  have hrem : ∀ k, ℓ k * g ≤ leafOffset (w' k) (2 ^ (h + 1)) + g := fun k ↦ by
    rw [leafOffset_mul_right]
    exact (Nat.mul_le_mul_right g (le_leafOffset_balancedWidths_add_one h (ℓ k))).trans_eq (by ring)
  let ι₀ : ∀ k, Fin S.card → Cfg d (s * g + s * g) := fun k x ↦
    blockInputCfg (NeZero.pos d) (ℓ k * g) dig (virtualPairEquiv D (eS x)).1
      (virtualPairEquiv D (eS x)).2 ∘ nodeWindow (hT k) 0 0
  obtain ⟨R, hRf, hRd, himpl, -⟩ := hCT (groupSupportedPolarIso e A eS)
    (fun m₁ m₂ ↦ supportedMergeIso A eS (m₁ / g) (m₂ / g)) h (fun k ↦ ℓ k * g) hN w' hT
    (fun k p ↦ by
      rw [leafLen_mul_right]; exact Nat.mul_le_mul_right g (leafLen_balancedWidths_le (hℓ₂ k) p))
    ι₀ enc
  obtain ⟨W, hWu, hW⟩ := exists_pairFamilyUnitary hdig dig₀.injective ω hω
  obtain ⟨u, -, hud, huop⟩ := isUnitaryCircuitOn_pairLayerOp hN hr' fun _ ↦
    isGateProduct_pathGraph_unitaryGateCount hWu
  have hzero : IsZeroOn {x | ∃ k y, s * g ≤ y.val ∧ y.val + s * g < ℓ k * g ∧ x = blockSite hN k y}
      (pairLayerOp hN hr' (fun _ ↦ W) *ᵥ windowGHZState hN hr' (Function.extend dig₀ α 0)) := by
    change pairLayerOp hN hr' (fun _ ↦ W) *ᵥ _ ∈ zeroOnSubmodule _
    rw [windowGHZState_extend_eq_sum hN hr' dig₀.injective, Matrix.mulVec_sum]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [Matrix.mulVec_smul]; refine Submodule.smul_mem _ _ ?_
      obtain ⟨W₀, -, hW₀⟩ := exists_pairUnitary (NeZero.pos d) hdig (ω j) (by simpa using hω j j)
      rw [pairLayerOp_mulVec_registerCfg_eq hN hr' dig (dig₀ j) (fun _ ↦ ω j)
        (fun _ u ↦ hW u j) (fun _ ↦ hW₀)]
      exact isZeroOn_pairLayerOp_mulVec_productVector hN hr' (fun _ ↦ W₀)
  have hall := (show u.toCircuit.IsImplementationOn KrausGate.ev
      {windowGHZState hN hr' (Function.extend dig₀ α 0)} (pairLayerOp hN hr' fun _ ↦ W) by
      rw [← huop]; exact u.isImplementationOn _).comp himpl fun v hv ↦ by
    rw [Set.mem_singleton_iff] at hv; subst v; refine hzero.mono fun x hx ↦ ?_
    obtain ⟨k, y, hy₁, hy₂, rfl⟩ := mem_treeCentralSites.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, y, hy₁, by have := (hT k).le; omega, rfl⟩
  obtain ⟨v, hseed⟩ := hCG (fun k ↦ ℓ k * g) hN hr' hℓ'3 (Function.extend dig₀ α 0) (by
    rw [sum_extend_zero dig₀.injective α (fun _ a ↦ star a * a) (by simp)]; exact hα)
  have hprep := hseed.trans (hall.isMeasurementConversion
    ((u.forall_isUnitary.mono fun _ hK ↦ Or.inl hK).comp _ hRf)
    ((Circuit.depth_comp _ _).trans (Nat.add_le_add hud hRd)) hseed.ne_zero rfl)
  rw [blockLayerOp_pairLayerOp_mulVec_windowGHZ_blockMatVector hN hr' hdig dig₀.injective
    (fun k ↦ (polarIsoMatrix (Kraus.block A (ℓ k))).submatrix (groupCfgEquiv e (ℓ k)).symm id) S ω
    (fun j ↦ by simpa using hω j j) hωS
    (fun k l r τ hp ↦ groupSupportedPolarTree_apply e A S eS heS (fun m hm ↦ hinj m (by omega))
      (hT k) hdig hdig0 (hrem k) hgs' (hr' k) henc l r τ hp) hW α] at hprep
  have hbmv : ∀ (ω₀ : Fin D × Fin D → ℂ) (x : Cfg d (M * g)),
      blockMatVector (fun k ↦ (polarIsoMatrix (Kraus.block A (ℓ k))).submatrix
          (groupCfgEquiv e (ℓ k)).symm id) hN (pairFamilyVector fun _ ↦ ω₀) x =
        blockIsometryState A ω₀ hM ((groupCfgEquiv e M).symm x) := fun ω₀ x ↦ by
    rw [blockMatVector_apply, blockIsometryState_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ ↦ ?_)
      (by rw [pairFamilyVector_apply, pairFamilyState_const])
    simp only [Matrix.submatrix_apply, id_eq]; congr 1; funext q
    rw [groupCfgEquiv_symm_apply, blockCfgEquiv_apply, blockCfgEquiv_apply, Function.comp_apply,
      groupCfgEquiv_symm_apply]
    congr 1; funext r; rw [Function.comp_apply, blockSite_mul_right hM hN]
  simp_rw [hbmv] at hprep; exact ⟨v, hprep.mono (by dsimp only [KW]; nlinarith only [hud])⟩

end MPSPreparation
