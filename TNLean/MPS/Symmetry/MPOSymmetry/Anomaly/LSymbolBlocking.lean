/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.SimpleMPU.GroupRepresentation
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolComputation
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolPathInvariance
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.SingleBlockLSymbolGauge

/-!
# Physical blocking invariance of MPO action L-symbols

Simultaneously blocking a normal MPO group family `F` and invariant normal state tensors `A`, `B`
by any positive block length `L` preserves:

* `GroupFamily.IsNormalRepresentation` (`isNormalRepresentation_block`,
  `isNormalRepresentation_blockFin`),
* periodic-vector invariance `FixesMPV` (`fixesMPV_blockOp_block`, `fixesMPV_blockFin`),
* `FusionData` and `ActionData` with unchanged virtual boundary matrices, and
* the exact `L`-symbols and relative `H²(G, ℂˣ)` cohomology class
  (`lSymbol_actionDataBlockFin`, `relative_lSymbol_blockFin_H2π_eq`).

Source context: arXiv:2203.12563, Section 4; arXiv:2502.20257, line 3970.
-/

noncomputable section

open MPTensor MPOTensor MPOTensor.GroupFamily TNLean.Algebra ScalarCohomology
open scoped Matrix BigOperators Kronecker ScalarCohomology

namespace TNLean.MPS.LSymbolBlocking

section RawBlocking

/-- Blocking an action tensor equals the action of the blocked operator on the blocked state. -/
theorem actTensor_blockOp_block {α : Type*} [Fintype α] {D₁ D : ℕ}
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D)) (L : ℕ) :
    actTensor (T.blockOp L) (Kraus.block A L) = Kraus.block (actTensor T A) L := by
  funext x
  rw [actTensor_apply, Kraus.block_apply, evalWord_actTensor]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [MPOTensor.blockOp_apply_eq_evalWord, Kraus.block_apply]

/-- Blocking a product of MPO tensors commutes with `mulTensor`. -/
theorem mulTensor_blockOp {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (M : MPTensor (α × α) (Fin D₁)) (N : MPTensor (α × α) (Fin D₂)) (L : ℕ) :
    mulTensor (M.blockOp L) (N.blockOp L) = (mulTensor M N).blockOp L := by
  funext ⟨x, z⟩
  rw [mulTensor_apply, MPOTensor.blockOp_apply_eq_evalWord, evalWord_mulTensor]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [MPOTensor.blockOp_apply_eq_evalWord, MPOTensor.blockOp_apply_eq_evalWord]

private theorem evalWord_reindexPhysical {α β : Type*} {D : ℕ}
    (f : α → β) (A : MPTensor β (Fin D)) (w : List α) :
    Kraus.evalWord (Kraus.reindexPhysical f A) w = Kraus.evalWord A (w.map f) := by
  induction w with
  | nil => simp
  | cons a w ih => simp [Kraus.reindexPhysical, ih]

private theorem isInjective_block_reindexPhysical {α β : Type*} {D : ℕ}
    (e : α ≃ β) (A : MPTensor β (Fin D)) (m : ℕ) (hA : Kraus.IsInjective (Kraus.block A m)) :
    Kraus.IsInjective (Kraus.block (Kraus.reindexPhysical e A) m) := by
  unfold Kraus.IsInjective at hA ⊢
  have hfn : Kraus.block (Kraus.reindexPhysical e A) m =
      Kraus.block A m ∘ (Equiv.arrowCongr (Equiv.refl (Fin m)) e) := by
    funext s
    simp only [Function.comp_def, Kraus.block_apply, evalWord_reindexPhysical, List.map_ofFn]
    rfl
  rw [hfn, (Equiv.arrowCongr (Equiv.refl (Fin m)) e).surjective.range_comp]
  exact hA

/-- Positive physical blocking preserves `GroupFamily.IsNormalRepresentation`. -/
theorem isNormalRepresentation_block {G : Type} [Group G] {α : Type*} [Fintype α]
    {F : GroupFamily G α} (hF : F.IsNormalRepresentation) {L : ℕ} (hL : 0 < L) :
    (F.block L).IsNormalRepresentation where
  isNormal g := by
    obtain ⟨m, hm, hinj⟩ := (hF.isNormal g).block hL
    refine ⟨m, hm, ?_⟩
    rw [Kraus.isNBlkInjective_iff_isInjective_block] at hinj ⊢
    dsimp only [GroupFamily.block]
    rw [MPTensor.blockOp_eq_reindexPhysical_block]
    exact isInjective_block_reindexPhysical _ _ m hinj
  operator_mul g h N hN := by
    classical
    simp only [GroupFamily.block]
    rw [mpo_blockOp, mpo_blockOp, mpo_blockOp]
    change
      (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm) (mpo (F.tensor g) (N * L)) *
        (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm)
          (mpo (F.tensor h) (N * L)) =
        (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm)
          (mpo (F.tensor (g * h)) (N * L))
    rw [← map_mul, hF.operator_mul g h (N * L) (Nat.mul_pos hN hL)]

/-- Positive physical blocking preserves `FixesMPV`. -/
theorem fixesMPV_blockOp_block {α : Type*} [Fintype α] {D₁ D : ℕ}
    {T : MPTensor (α × α) (Fin D₁)} {A : MPTensor α (Fin D)}
    (hfix : FixesMPV T A) {L : ℕ} (hL : 0 < L) :
    FixesMPV (T.blockOp L) (Kraus.block A L) := by
  intro N hN
  ext σ
  rw [congrFun (mpo_mulVec_mpv (T.blockOp L) (Kraus.block A L) N) σ,
    actTensor_blockOp_block, MPSTensor.mpv_block_eq_mpv_blockConfig,
    MPSTensor.mpv_block_eq_mpv_blockConfig,
    ← congrFun (mpo_mulVec_mpv T A (N * L)) (Kraus.blockConfigEquiv α N L σ),
    congrFun (hfix (N * L) (Nat.mul_pos hN hL)) (Kraus.blockConfigEquiv α N L σ)]

end RawBlocking

section FinBlocking

/-- Canonical equivalence identifying `L`-site blocks of `Fin d` with `Fin (d ^ L)`. -/
def blockFinEquiv (d L : ℕ) : (Fin L → Fin d) ≃ Fin (d ^ L) :=
  finFunctionFinEquiv

/-- Reindex a blocked MPO group family on `Fin d` to a `GroupFamily G (Fin (d ^ L))`. -/
def groupFamilyBlockFin {G : Type} {d : ℕ} (F : GroupFamily G (Fin d)) (L : ℕ) :
    GroupFamily G (Fin (d ^ L)) where
  bondDim := F.bondDim
  bondDim_pos := F.bondDim_pos
  tensor g := Kraus.reindexPhysical
    (Equiv.prodCongr (blockFinEquiv d L).symm (blockFinEquiv d L).symm)
    ((F.tensor g).blockOp L)

/-- Reindex a blocked MPS tensor on `Fin d` to an `MPSTensor (d ^ L) D`. -/
def tensorBlockFin {d D : ℕ} (A : MPSTensor d D) (L : ℕ) : MPSTensor (d ^ L) D :=
  Kraus.reindexPhysical (blockFinEquiv d L).symm (Kraus.block A L)

/-- Periodic MPO evaluation commutes with simultaneous physical alphabet reindexing `e × e`. -/
theorem mpo_reindexPhysical_prodCongr {α β : Type*} {D : ℕ}
    (e : α ≃ β) (T : MPTensor (β × β) (Fin D)) (N : ℕ) :
    mpo (Kraus.reindexPhysical (Equiv.prodCongr e e) T) N =
      Matrix.reindex (Equiv.arrowCongr (Equiv.refl (Fin N)) e).symm
        (Equiv.arrowCongr (Equiv.refl (Fin N)) e).symm (mpo T N) := by
  ext σ τ
  simp only [mpo_apply, Matrix.reindex_apply, Matrix.submatrix_apply, mpoMatrixEntry,
    Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.symm_symm]
  congr 1
  rw [← kraus_evalWord_ofFn_pair, ← kraus_evalWord_ofFn_pair, evalWord_reindexPhysical]
  congr 1
  rw [List.map_ofFn]
  rfl

/-- MPO action `actTensor` commutes with physical alphabet reindexing `e`. -/
theorem actTensor_reindexPhysical_prodCongr {α β : Type*} [Fintype α] [Fintype β] {D₁ D : ℕ}
    (e : α ≃ β) (T : MPTensor (β × β) (Fin D₁)) (A : MPTensor β (Fin D)) :
    actTensor (Kraus.reindexPhysical (Equiv.prodCongr e e) T) (Kraus.reindexPhysical e A) =
      Kraus.reindexPhysical e (actTensor T A) := by
  funext i
  simp only [actTensor_apply, Kraus.reindexPhysical, Equiv.prodCongr_apply, Prod.map_apply]
  congr 1
  exact e.sum_comp (fun y ↦ T (e i, y) ⊗ₖ A y)

/-- MPO multiplication `mulTensor` commutes with physical alphabet reindexing `e × e`. -/
theorem mulTensor_reindexPhysical_prodCongr {α β : Type*} [Fintype α] [Fintype β] {D₁ D₂ : ℕ}
    (e : α ≃ β) (M : MPTensor (β × β) (Fin D₁)) (N : MPTensor (β × β) (Fin D₂)) :
    mulTensor (Kraus.reindexPhysical (Equiv.prodCongr e e) M)
        (Kraus.reindexPhysical (Equiv.prodCongr e e) N) =
      Kraus.reindexPhysical (Equiv.prodCongr e e) (mulTensor M N) := by
  funext ⟨i, k⟩
  simp only [mulTensor_apply, Kraus.reindexPhysical, Equiv.prodCongr_apply, Prod.map_apply]
  congr 1
  exact e.sum_comp (fun j ↦ M (e i, j) ⊗ₖ N (j, e k))

/-- `groupFamilyBlockFin F L` is a normal representation whenever `F` is and `L > 0`. -/
theorem isNormalRepresentation_blockFin {G : Type} [Group G] {d : ℕ}
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) {L : ℕ} (hL : 0 < L) :
    (groupFamilyBlockFin F L).IsNormalRepresentation where
  isNormal g := by
    obtain ⟨m, hm, hinj⟩ := (isNormalRepresentation_block hF hL).isNormal g
    refine ⟨m, hm, ?_⟩
    rw [Kraus.isNBlkInjective_iff_isInjective_block] at hinj ⊢
    dsimp only [groupFamilyBlockFin, GroupFamily.block] at hinj ⊢
    exact isInjective_block_reindexPhysical _ _ m hinj
  operator_mul g h N hN := by
    have hblk := (isNormalRepresentation_block hF hL).operator_mul g h N hN
    simp only [groupFamilyBlockFin, GroupFamily.block] at hblk ⊢
    rw [mpo_reindexPhysical_prodCongr, mpo_reindexPhysical_prodCongr, mpo_reindexPhysical_prodCongr]
    let eN := (Equiv.arrowCongr (Equiv.refl (Fin N)) (blockFinEquiv d L).symm).symm
    change (Matrix.reindexAlgEquiv ℂ ℂ eN) (mpo ((F.tensor g).blockOp L) N) *
        (Matrix.reindexAlgEquiv ℂ ℂ eN) (mpo ((F.tensor h).blockOp L) N) =
      (Matrix.reindexAlgEquiv ℂ ℂ eN) (mpo ((F.tensor (g * h)).blockOp L) N)
    rw [← map_mul, hblk]

/-- `tensorBlockFin A L` is normal whenever `A` is normal and `L > 0`. -/
theorem isNormal_tensorBlockFin {d D : ℕ} {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) {L : ℕ} (hL : 0 < L) :
    Kraus.IsNormal (tensorBlockFin A L) := by
  obtain ⟨m, hm, hinj⟩ := hA.block hL
  refine ⟨m, hm, ?_⟩
  rw [Kraus.isNBlkInjective_iff_isInjective_block] at hinj ⊢
  exact isInjective_block_reindexPhysical _ _ m hinj

/-- `FixesMPV` transfers to `groupFamilyBlockFin` and `tensorBlockFin`. -/
theorem fixesMPV_blockFin {G : Type} [Group G] {d D : ℕ}
    {F : GroupFamily G (Fin d)} {A : MPSTensor d D} {g : G}
    (hfix : FixesMPV (F.tensor g) A) {L : ℕ} (hL : 0 < L) :
    FixesMPV ((groupFamilyBlockFin F L).tensor g) (tensorBlockFin A L) := by
  intro N hN
  ext σ
  rw [congrFun (mpo_mulVec_mpv ((groupFamilyBlockFin F L).tensor g) (tensorBlockFin A L) N) σ]
  simp only [groupFamilyBlockFin, tensorBlockFin, actTensor_reindexPhysical_prodCongr,
    actTensor_blockOp_block, MPTensor.mpv_reindexPhysical]
  have h1 := congrFun (fixesMPV_blockOp_block hfix hL N hN) ((blockFinEquiv d L).symm ∘ σ)
  rw [congrFun (mpo_mulVec_mpv ((F.tensor g).blockOp L) (Kraus.block A L) N) _,
    actTensor_blockOp_block] at h1
  exact h1

/-- `ActionData` transfers across `blockFin` with identical boundary matrices. -/
def actionDataBlockFin {G : Type} [Group G] {d D : ℕ}
    {F : GroupFamily G (Fin d)} {A : MPSTensor d D} (ad : ActionData F A) (L : ℕ) :
    ActionData (groupFamilyBlockFin F L) (tensorBlockFin A L) where
  V := ad.V
  W := ad.W
  isReduction g := by
    refine MPTensor.IsReduction.iff_forall_evalWord.mpr fun w ↦ ?_
    change ad.V g * Kraus.evalWord
      (actTensor (Kraus.reindexPhysical
          (Equiv.prodCongr (blockFinEquiv d L).symm (blockFinEquiv d L).symm)
          ((F.tensor g).blockOp L))
        (Kraus.reindexPhysical (blockFinEquiv d L).symm (Kraus.block A L))) w * ad.W g =
      Kraus.evalWord (Kraus.reindexPhysical (blockFinEquiv d L).symm (Kraus.block A L)) w
    rw [actTensor_reindexPhysical_prodCongr, actTensor_blockOp_block,
      evalWord_reindexPhysical, evalWord_reindexPhysical, Kraus.evalWord_block,
      Kraus.evalWord_block]
    exact (ad.isReduction g).evalWord _

/-- `FusionData` transfers across `blockFin` with identical boundary matrices. -/
def fusionDataBlockFin {G : Type} [Group G] {d : ℕ}
    {F : GroupFamily G (Fin d)} (fd : FusionData F) (L : ℕ) :
    FusionData (groupFamilyBlockFin F L) where
  V := fd.V
  W := fd.W
  isReduction g h := by
    refine MPTensor.IsReduction.iff_forall_evalWord.mpr fun w ↦ ?_
    change fd.V g h * Kraus.evalWord
      (mulTensor
        (Kraus.reindexPhysical
          (Equiv.prodCongr (blockFinEquiv d L).symm (blockFinEquiv d L).symm)
          ((F.tensor g).blockOp L))
        (Kraus.reindexPhysical
          (Equiv.prodCongr (blockFinEquiv d L).symm (blockFinEquiv d L).symm)
          ((F.tensor h).blockOp L))) w * fd.W g h =
      Kraus.evalWord
        (Kraus.reindexPhysical
          (Equiv.prodCongr (blockFinEquiv d L).symm (blockFinEquiv d L).symm)
          ((F.tensor (g * h)).blockOp L)) w
    rw [mulTensor_reindexPhysical_prodCongr, mulTensor_blockOp,
      evalWord_reindexPhysical, evalWord_reindexPhysical,
      MPTensor.blockOp_eq_reindexPhysical_block, MPTensor.blockOp_eq_reindexPhysical_block,
      evalWord_reindexPhysical, evalWord_reindexPhysical, Kraus.evalWord_block,
      Kraus.evalWord_block]
    exact (fd.isReduction g h).evalWord _

/-- Blocking to `Fin (d ^ L)` preserves exact `L`-symbols. -/
theorem lSymbol_actionDataBlockFin {G : Type} [Group G] {d D : ℕ}
    {F : GroupFamily G (Fin d)} {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hD : 0 < D) (hinv : ∀ g, FixesMPV (F.tensor g) A)
    (fd : FusionData F) (ad : ActionData F A) {L : ℕ} (hL : 0 < L) (g h : G) :
    PermutationCochains.twoCochainEquiv.symm
        ((actionDataBlockFin ad L).lSymbol (fusionDataBlockFin fd L)) () g h =
      PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h := by
  have hAblk := isNormal_tensorBlockFin hA hL
  have hinv_blk : ∀ a, FixesMPV ((groupFamilyBlockFin F L).tensor a) (tensorBlockFin A L) :=
    fun a ↦ fixesMPV_blockFin (hinv a) hL
  have hprop : MPTensor.IsDressedProportional
      (actTensor (mulTensor ((groupFamilyBlockFin F L).tensor g)
        ((groupFamilyBlockFin F L).tensor h)) (tensorBlockFin A L))
      ((actionDataBlockFin ad L).actV g h)
      ((actionDataBlockFin ad L).fuseV (fusionDataBlockFin fd L) g h)
      (PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h).val := by
    obtain ⟨N₀, hN₀⟩ := ad.isDressedProportional_lSymbol (fd := fd) hA hinv () g h
    refine ⟨N₀, fun w hw ↦ ?_⟩
    have hact : (actionDataBlockFin ad L).actV g h = ad.actV g h := rfl
    have hfuse : (actionDataBlockFin ad L).fuseV (fusionDataBlockFin fd L) g h =
        ad.fuseV fd g h := rfl
    have hword : Kraus.evalWord
        (actTensor (mulTensor ((groupFamilyBlockFin F L).tensor g)
          ((groupFamilyBlockFin F L).tensor h)) (tensorBlockFin A L)) w =
        Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) A)
          ((w.map (blockFinEquiv d L).symm).flatMap List.ofFn) := by
      change Kraus.evalWord
        (actTensor (mulTensor
            (Kraus.reindexPhysical
              (Equiv.prodCongr (blockFinEquiv d L).symm (blockFinEquiv d L).symm)
              ((F.tensor g).blockOp L))
            (Kraus.reindexPhysical
              (Equiv.prodCongr (blockFinEquiv d L).symm (blockFinEquiv d L).symm)
              ((F.tensor h).blockOp L)))
          (Kraus.reindexPhysical (blockFinEquiv d L).symm (Kraus.block A L))) w = _
      rw [mulTensor_reindexPhysical_prodCongr, mulTensor_blockOp,
        actTensor_reindexPhysical_prodCongr, actTensor_blockOp_block,
        evalWord_reindexPhysical, Kraus.evalWord_block]
    rw [hact, hfuse, hword]
    refine hN₀ _ ?_
    rw [List.length_flatMap]
    have hsum : ((w.map (blockFinEquiv d L).symm).map fun x ↦ (List.ofFn x).length).sum =
        w.length * L := by
      simp [List.length_ofFn, Function.comp_def]
    rw [hsum]
    nlinarith
  exact Units.ext
    (ActionData.eq_lSymbol_of_isDressedProportional (fusionDataBlockFin fd L)
      (actionDataBlockFin ad L) hAblk hD hinv_blk g h hprop).symm

/-- Simultaneously blocking a normal MPO group family and two invariant normal states by any
positive block length `L` preserves their relative `L`-symbol cohomology class in `H²(G, ℂˣ)`,
for arbitrary choices of blocked fusion and action reductions. -/
theorem relative_lSymbol_blockFin_H2π_eq
    {G : Type} [Group G] {d D E : ℕ}
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation)
    {A : MPSTensor d D} {B : MPSTensor d E}
    (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B) (hD : 0 < D) (hE : 0 < E)
    (hinvA : ∀ g, FixesMPV (F.tensor g) A) (hinvB : ∀ g, FixesMPV (F.tensor g) B)
    (fd : FusionData F) (ad : ActionData F A) (bd : ActionData F B)
    {L : ℕ} (hL : 0 < L)
    (fd' : FusionData (groupFamilyBlockFin F L))
    (ad' : ActionData (groupFamilyBlockFin F L) (tensorBlockFin A L))
    (bd' : ActionData (groupFamilyBlockFin F L) (tensorBlockFin B L)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ActionData.relative_lSymbol_isMulCocycle₂ (isNormalRepresentation_blockFin hF hL)
        (isNormal_tensorBlockFin hA hL) (isNormal_tensorBlockFin hB hL) hD hE
        (fun g ↦ fixesMPV_blockFin (hinvA g) hL)
        (fun g ↦ fixesMPV_blockFin (hinvB g) hL) fd' ad' bd')) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ActionData.relative_lSymbol_isMulCocycle₂ hF hA hB hD hE hinvA hinvB fd ad bd)) := by
  have hFblk := isNormalRepresentation_blockFin hF hL
  have hAblk := isNormal_tensorBlockFin hA hL
  have hBblk := isNormal_tensorBlockFin hB hL
  have hinvA' : ∀ g, FixesMPV ((groupFamilyBlockFin F L).tensor g) (tensorBlockFin A L) :=
    fun g ↦ fixesMPV_blockFin (hinvA g) hL
  have hinvB' : ∀ g, FixesMPV ((groupFamilyBlockFin F L).tensor g) (tensorBlockFin B L) :=
    fun g ↦ fixesMPV_blockFin (hinvB g) hL
  have hcob := ActionData.relative_lSymbol_isMulCoboundary₂_div hFblk hAblk hBblk hD hE
    hinvA' hinvB' (fusionDataBlockFin fd L) fd' (actionDataBlockFin ad L) ad'
    (actionDataBlockFin bd L) bd'
  apply (H2π_eq_iff_isMulCoboundary₂_div _ _).2
  have heq : (fun p : G × G ↦
      PermutationCochains.twoCochainEquiv.symm
        ((actionDataBlockFin ad L).lSymbol (fusionDataBlockFin fd L)) () p.1 p.2 /
      PermutationCochains.twoCochainEquiv.symm
        ((actionDataBlockFin bd L).lSymbol (fusionDataBlockFin fd L)) () p.1 p.2) =
      (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () p.1 p.2 /
        PermutationCochains.twoCochainEquiv.symm (bd.lSymbol fd) () p.1 p.2) := by
    funext p
    rw [lSymbol_actionDataBlockFin hA hD hinvA fd ad hL p.1 p.2,
      lSymbol_actionDataBlockFin hB hE hinvB fd bd hL p.1 p.2]
  simpa only [heq] using hcob

end FinBlocking

end TNLean.MPS.LSymbolBlocking
