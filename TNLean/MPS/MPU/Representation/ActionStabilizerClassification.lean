/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Representation.ReductionCommonBlocking
import TNLean.MPS.MPU.Representation.ActionCommonBlocking
import TNLean.MPS.FundamentalTheorem.OperatorGroup.PermutedBlocksGauge

/-!
# Simple-MPU action tensors and stabilizer classification

Unifying capstone connecting `MPOTensor.GroupFamily.IsRepresentation` (simple injective MPU
representations) to permuted-block action reductions, simultaneous common blocking, and stabilizer
cohomology classification (arXiv:2502.20257, `main.tex` lines 1403--1931 and 7028--7064;
arXiv:2203.12563, Section 4.1, lines 731--761, and `sec:PBC`, lines 1064--1129).

Starting directly from `hF : F.IsRepresentation` acting on injective MPS blocks
`A : (x : X) → MPSTensor d (D x)` via the positive-length periodic action law
`hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))` (encoding `MPTensor.SameMPV₂Pos`, not
`MPTensor.SameMPV₂`, allowing block-dependent bond dimensions `D x`), without pre-supplied
`FusionData`, `BlockActionData`, or `IsNormalRepresentation`, we prove:

1. **Simultaneous common blocking** (`IsRepresentation.exists_simultaneous_common_blocking`): for
   finite `G` acting transitively on injective blocks, `L = max rf.commonBufferLength
   ad.commonBufferLength > 0` preserves `(F.block L).IsRepresentation`, injectivity of every
   `Kraus.block (A x) L`, and `CarriesMPV`, gives both fusion and action reductions
   `HasExteriorBufferLength 1` (with all-word interior identities), and preserves `ω`, the anomaly
   class in `H³(G, ℂˣ)`, the L-symbols, and the action-gauge class for arbitrary blocked action
   tensors.
2. **Basepoint-conjugacy transport (`x₀ ↦ g • x₀`)** (`basepointH2Equiv`,
   `h2EquivSolutionClasses_basepointH2Equiv`): conjugation `Stab_G(x₀) ≃* Stab_G(g • x₀)` induces
   an isomorphism on `H²(-, ℂˣ)` intertwining the `H²`-torsor actions and bijections, and implies
   independence from coset representatives `K`.
3. **End-to-end stabilizer classification directly on `F.IsRepresentation`**: L-symbol
   compatibility and tensor gauge law (`IsRepresentation.exists_fusion_and_action_lSymbol`),
   vanishing of `ω|_H` in `H³(H, ℂˣ)` (`IsRepresentation.map_anomalyClass_stabilizer_eq_zero`),
   tensor realization of Equation (20) (`IsRepresentation.exists_rescale_reconstructedLSymbol`),
   canonical tensor action-gauge class and `H²(H, ℂˣ)`-torsor classification
   (`IsRepresentation.tensorLSymbolClass`, `IsRepresentation.h2EquivSolutionClasses`,
   `IsRepresentation.existsUnique_relative_h2_of_permutedBlocks`), and for finite nonanomalous `F`
   simultaneous common blocking + `U(1)` stabilizer form (`lemma:h1h2`) + basepoint-conjugacy +
   `H²(H, U(1))` block-independence restriction criterion (`prop:BI_psi`)
   (`IsRepresentation.exists_stabilizer_u1_form_and_blockIndependent_iff`).

**Local fix (boundary-dressed scalars, exterior blocking, transition indices, and Eq. (20) gauge):**
* Comparison scalars `β`, `γ`, and L-symbols are boundary-dressed via arXiv:1706.07329v2, Thm 22;
  see `docs/paper-gaps/fbc25_boundary_dressed_l_symbols.tex`.
* Blocking to "nilpotency length one" (arXiv:2502.20257, lines 1498 and 1870) is formalized as
  `HasExteriorBufferLength 1`; see `docs/paper-gaps/mgsc18_nilpotency_length_one_terminology.tex`.
* The transition element `h₁ = k_{g₁g₂x}⁻¹ g₁ k_{g₂x}` uses the corrected index of
  <https://sirui-lu.com/QICLean/paper-gaps/fbc25_stabilizer_transition_index_typo.pdf>.
* Equation (20) holds in a fusion gauge trivial on `H × H × H`; see
  <https://sirui-lu.com/QICLean/paper-gaps/glm23_eq20_fusion_gauge.pdf>.

Closes the formal boundary audited in
`docs/paper-gaps/fbc25_mpu_action_stabilizer_source_audit.tex`.
-/

noncomputable section

open CategoryTheory MPTensor MPOTensor ScalarCohomology
open PermutationCochains (representation oneCochainEquiv twoCochainEquiv constCochain
  IsBlockIndependent)
open scoped Matrix Kronecker ScalarCohomology

namespace MPOTensor

namespace GroupFamily

universe u v

/-! ### Equivalence and blocking of fusion reductions -/

section FusionBlocking

variable {G : Type u} [Group G] {α : Type*} [Fintype α] {F : GroupFamily G α}

/-- View a selected pair-reduction family as `FusionData F` with identical boundary matrices.
Source: arXiv:2502.20257, `main.tex` lines 1403--1497. -/
def ReductionFamily.toFusionData (R : F.ReductionFamily) : FusionData F :=
  ⟨R.V, R.W, R.isReduction⟩

/-- View `FusionData F` as a selected pair-reduction family with identical boundary matrices.
Source: arXiv:2502.20257, `main.tex` lines 1403--1497. -/
def FusionData.toReductionFamily (fd : FusionData F) : F.ReductionFamily :=
  ⟨fd.V, fd.W, fd.isReduction⟩

/-- Blocking `fd : FusionData F` by `L` sites gives fusion tensors of `F.block L` with unchanged
virtual boundary matrices. Source: arXiv:2502.20257, `main.tex` line 1498. -/
def FusionData.block (fd : FusionData F) (L : ℕ) : FusionData (F.block L) :=
  (fd.toReductionFamily.block L).toFusionData

/-- All-word interior fusion identity, including the empty word (`V W = 1`).
Source: arXiv:2502.20257, `eq:fusion_2`, `main.tex` lines 1459--1497. -/
theorem FusionData.interior (fd : FusionData F) (g h : G) (w : List (α × α)) :
    fd.V g h * Kraus.evalWord (mulTensor (F.tensor g) (F.tensor h)) w * fd.W g h =
      Kraus.evalWord (F.tensor (g * h)) w :=
  (fd.isReduction g h).evalWord w

/-- Reciprocal fusion-tensor rescaling preserves exterior buffer lengths.
Source: arXiv:2502.20257, `eq:scalar_fus_ten`, `main.tex` lines 1500--1504. -/
theorem FusionData.hasExteriorBufferLength_rescale {G : Type} [Group G] {d : ℕ}
    {F : GroupFamily G (Fin d)} (fd : FusionData F) (β : ScalarCocycle G) (m : ℕ) :
    (fd.rescale β).toReductionFamily.HasExteriorBufferLength m ↔
      fd.toReductionFamily.HasExteriorBufferLength m :=
  fd.toReductionFamily.hasExteriorBufferLength_smul β m

/-- Reciprocal action-tensor rescaling preserves exterior buffer lengths.
Source: arXiv:2502.20257, `eq:scalar_act_ten`, `main.tex` lines 1871--1873. -/
theorem BlockActionData.hasExteriorBufferLength_rescale {G : Type} [Group G] {d : ℕ}
    {F : GroupFamily G (Fin d)} {X : Type v} [MulAction G X] {D : X → ℕ}
    {A : (x : X) → MPSTensor d (D x)} (ad : BlockActionData F A)
    (c : G → representation G X ℂˣ) (m : ℕ) :
    (ad.rescale c).HasExteriorBufferLength m ↔ ad.HasExteriorBufferLength m :=
  forall_congr' fun g ↦ forall_congr' fun x ↦
    MPSTensor.IsReductionExteriorBufferLength.reciprocal_smul_iff
      (oneCochainEquiv.symm c g x).ne_zero

/-- Evaluating a word of a physically reindexed tensor evaluates the mapped word. -/
private theorem evalWord_reindexPhysical_eq {α β : Type*} {D : ℕ}
    (f : α → β) (A : MPTensor β (Fin D)) (w : List α) :
    Kraus.evalWord (Kraus.reindexPhysical f A) w = Kraus.evalWord A (w.map f) := by
  induction w with
  | nil => simp
  | cons a w ih => simp [Kraus.reindexPhysical, ih]

/-- Dressed proportionality passes to physically blocked tensors for `L > 0`. -/
private theorem isDressedProportional_block {α : Type*} {D m : ℕ}
    {B : MPTensor α (Fin D)} {X Y : Matrix (Fin m) (Fin D) ℂ} {z : ℂ}
    (h : MPTensor.IsDressedProportional B X Y z) {L : ℕ} (hL : 0 < L) :
    MPTensor.IsDressedProportional (Kraus.block B L) X Y z := by
  obtain ⟨N₀, hN₀⟩ := h
  refine ⟨N₀, fun w hw ↦ ?_⟩
  rw [Kraus.evalWord_block]
  exact hN₀ _ (by rw [List.length_flatMap]; simp only [List.length_ofFn, List.map_const',
    List.sum_replicate, smul_eq_mul]; nlinarith)

/-- Dressed proportionality passes to blocked operator tensors `T.blockOp L` for `L > 0`. -/
private theorem isDressedProportional_blockOp {α : Type*} {D m : ℕ}
    {T : MPTensor (α × α) (Fin D)} {X Y : Matrix (Fin m) (Fin D) ℂ} {z : ℂ}
    (h : MPTensor.IsDressedProportional T X Y z) {L : ℕ} (hL : 0 < L) :
    MPTensor.IsDressedProportional (T.blockOp L) X Y z := by
  rw [MPTensor.blockOp_eq_reindexPhysical_block]
  obtain ⟨N₀, hN₀⟩ := isDressedProportional_block h hL
  exact ⟨N₀, fun w hw ↦ by
    rw [evalWord_reindexPhysical_eq]
    exact hN₀ _ (by simpa only [List.length_map] using hw)⟩

/-- Blocking preserves `CarriesMPV` written directly on `(F.block L).tensor g`. -/
private theorem carriesMPV_block {X : Type v} [MulAction G X] {D : X → ℕ}
    {A : (x : X) → MPTensor α (Fin (D x))}
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {L : ℕ} (hL : 0 < L) :
    ∀ g x, CarriesMPV ((F.block L).tensor g) (Kraus.block (A x) L)
      (Kraus.block (A (g • x)) L) :=
  fun g x ↦ (hperm g x).blockOp hL

/-- Blocking preserves injectivity for every positive block length. -/
private theorem isInjective_block_of_isInjective {α : Type*} {D : ℕ} {B : MPTensor α (Fin D)}
    (hB : Kraus.IsInjective B) {L : ℕ} (hL : 0 < L) :
    Kraus.IsInjective (Kraus.block B L) :=
  (Kraus.isNBlkInjective_iff_isInjective_block B L).1 <| by
    simpa using MPTensor.isNBlkInjective_mul_of_isNBlkInjective B hL
      (Kraus.isNBlkInjective_one_of_isInjective hB)

/-- Positive physical blocking preserves `IsNormalRepresentation`. -/
private theorem isNormalRepresentation_block_of_pos {G : Type} [Group G] {α : Type*} [Fintype α]
    {F : GroupFamily G α} (hF : F.IsNormalRepresentation) {L : ℕ} (hL : 0 < L) :
    (F.block L).IsNormalRepresentation where
  isNormal g := by
    obtain ⟨m, hm, hinj⟩ := (hF.isNormal g).block hL
    refine ⟨m, hm, (Kraus.isNBlkInjective_iff_isInjective_block _ m).2 ?_⟩
    rw [Kraus.isNBlkInjective_iff_isInjective_block] at hinj
    change Kraus.IsInjective (Kraus.block ((F.tensor g).blockOp L) m)
    rw [MPTensor.blockOp_eq_reindexPhysical_block]
    let e := (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α)).symm
    have hfn : Kraus.block (Kraus.reindexPhysical e (Kraus.block (F.tensor g) L)) m =
        Kraus.block (Kraus.block (F.tensor g) L) m ∘ (Equiv.arrowCongr (Equiv.refl _) e) := by
      funext s; simp only [Function.comp_def, Kraus.block_apply, evalWord_reindexPhysical_eq,
        List.map_ofFn]; rfl
    change Submodule.span ℂ (Set.range _) = ⊤
    rwa [hfn, (Equiv.arrowCongr (Equiv.refl (Fin m)) e).surjective.range_comp]
  operator_mul g h N hN := by
    classical
    simp only [GroupFamily.block, mpo_blockOp]
    let eN := Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm
    change eN (mpo (F.tensor g) (N * L)) * eN (mpo (F.tensor h) (N * L)) =
      eN (mpo (F.tensor (g * h)) (N * L))
    rw [← map_mul, hF.operator_mul g h (N * L) (Nat.mul_pos hN hL)]

end FusionBlocking

/-! ### Blocking invariance of `ω`, the anomaly class, and permuted-block L-symbols -/

section BlockingInvariance

variable {G : Type} [Group G] {α : Type*} [Fintype α] {F : GroupFamily G α}

/-- Positive physical blocking leaves the anomaly three-cocycle `ω` unchanged pointwise.
Source: arXiv:2502.20257, `main.tex` lines 1498 and 1506--1546. -/
theorem FusionData.omega_block (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {L : ℕ} (hL : 0 < L) : (fd.block L).omega = fd.omega := by
  have hFblk := isNormalRepresentation_block_of_pos hF hL
  funext ⟨g, h, k⟩
  have htriple : (F.block L).tripleTensor g h k = (F.tripleTensor g h k).blockOp L := by
    simp only [tripleTensor, GroupFamily.block, ← blockOp_mulTensor]
  have hassoc : (fd.block L).IsAssociator g h k (fd.omega (g, h, k)) := by
    unfold FusionData.IsAssociator; rw [htriple]
    exact isDressedProportional_blockOp (fd.isAssociator_omega hF g h k) hL
  exact Units.ext (FusionData.eq_omega_of_isAssociator hFblk hassoc).symm

/-- Positive physical blocking preserves the anomaly cohomology class in `H³(G, ℂˣ)`.
Source: arXiv:2502.20257, `main.tex` lines 1498 and 1541--1546. -/
theorem IsNormalRepresentation.anomalyClass_block (hF : F.IsNormalRepresentation)
    {L : ℕ} (hL : 0 < L) :
    (isNormalRepresentation_block_of_pos hF hL).anomalyClass = hF.anomalyClass := by
  obtain ⟨fd⟩ := hF.nonempty_fusionData
  rw [← FusionData.H3π_omega (isNormalRepresentation_block_of_pos hF hL) (fd.block L),
    ← FusionData.H3π_omega hF fd]
  exact (ScalarCohomology.H3π_eq_iff_isMulCoboundary₃_div _ _).2 <| by
    rw [fd.omega_block hF hL, div_self']; exact ⟨1, fun _ _ _ ↦ by simp⟩

variable {X : Type v} [MulAction G X] {D : X → ℕ} {A : (x : X) → MPTensor α (Fin (D x))}

/-- Positive physical blocking leaves the permuted-block L-symbols unchanged pointwise.
Source: arXiv:2502.20257, `main.tex` lines 1870--1924. -/
theorem BlockActionData.lSymbol_block (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (fd : FusionData F) (ad : BlockActionData F A) {L : ℕ} (hL : 0 < L) :
    (ad.block L).lSymbol (fd.block L) = ad.lSymbol fd := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  have hact : actTensor (mulTensor ((F.block L).tensor g) ((F.block L).tensor h))
        (Kraus.block (A x) L) =
      Kraus.block (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A x)) L := by
    simp only [GroupFamily.block, ← blockOp_mulTensor, ← blockOp_actTensor]
  have hprop : MPTensor.IsDressedProportional
      (actTensor (mulTensor ((F.block L).tensor g) ((F.block L).tensor h)) (Kraus.block (A x) L))
      ((ad.block L).actV g h x) ((ad.block L).fuseV (fd.block L) g h x)
      ((twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) := by
    rw [hact, show (ad.block L).actV g h x = ad.actV g h x from rfl,
      show (ad.block L).fuseV (fd.block L) g h x = ad.fuseV fd g h x from rfl]
    exact isDressedProportional_block
      (BlockActionData.isDressedProportional_lSymbol (fd := fd) (ad := ad) hA hperm x g h) hL
  exact Units.ext
    (BlockActionData.eq_lSymbol_of_isDressedProportional (fd := fd.block L) (ad := ad.block L)
      (fun y ↦ (hA y).block hL) hD (carriesMPV_block hperm hL) hprop).symm

/-- For fixed fusion tensors on any finite alphabet `α`, any two choices of action tensors yield
L-symbols in the same action-gauge class.
Source: arXiv:2502.20257, `eq:Lsymbgauge`, lines 1915--1918; arXiv:2203.12563, line 761. -/
theorem BlockActionData.lSymbol_sub_mem_coboundaries₂
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (fd : FusionData F) (ad ad' : BlockActionData F A) :
    ad'.lSymbol fd - ad.lSymbol fd ∈ groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  let c : G → representation G X ℂˣ := oneCochainEquiv fun g x ↦
    MPSTensor.dressedScalar (actTensor (F.tensor g) (A x)) (ad.V g x) (ad'.V g x)
  have hγ : ∀ g x, MPTensor.IsDressedProportional (actTensor (F.tensor g) (A x))
      (ad.V g x) (ad'.V g x) ((oneCochainEquiv.symm c g x : ℂˣ) : ℂ) := fun g x ↦ by
    simp only [c, Equiv.symm_apply_apply]
    exact MPSTensor.isDressedProportional_dressedScalar
      ((ad.isReduction g x).exists_isDressedProportional (ad'.isReduction g x) (hA _)
        ((hperm g x).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl (A x))))
  refine ⟨-c, ?_⟩
  apply twoCochainEquiv.symm.injective
  funext x g h
  have hSame : ∀ (a : G) {n : ℕ} (C : MPTensor α (Fin n)) (y : X),
      MPTensor.SameMPV₂Pos C (A y) →
        MPTensor.SameMPV₂Pos (actTensor (F.tensor a) C) (A (a • y)) :=
    fun a _ C y hC ↦ (hperm a y).sameMPV₂Pos_actTensor hC
  have hact : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A x)) (ad.actV g h x) (ad'.actV g h x)
      (((oneCochainEquiv.symm c h x : ℂˣ) : ℂ) *
        ((oneCochainEquiv.symm c g (h • x) : ℂˣ) : ℂ)) := by
    have h₁ := ((hγ h x).actTensor_idKron (F.tensor g)).mul_left (ad.V g (h • x))
    have h₂ := (hγ g (h • x)).pullback ((ad'.isReduction h x).actTensor_idKron (F.tensor g))
      ((hSame g _ (h • x) (hSame h _ x (MPTensor.SameMPV₂Pos.refl (A x)))).trans
        (hSame g _ (h • x) (MPTensor.SameMPV₂Pos.refl _)).symm)
    exact (h₁.trans h₂).of_intertwine (mulTensorAssocMatrix_mul_invMatrix _ _ _)
      (mulTensorAssocInvMatrix_mul_matrix _ _ _)
      (actTensor_mulTensor_mul_assocMatrix (F.tensor g) (F.tensor h) (A x))
  have hfuse : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A x))
      (ad.fuseV fd g h x) (ad'.fuseV fd g h x)
      ((oneCochainEquiv.symm c (g * h) x : ℂˣ) : ℂ) := by
    have hSameB : MPTensor.SameMPV₂Pos (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A x))
        (actTensor (F.tensor (g * h)) (A x)) := fun N hN σ ↦ by
      rw [(((hperm g _).mulTensor (hperm h x)).sameMPV₂Pos_actTensor
          (MPTensor.SameMPV₂Pos.refl (A x))) N hN σ,
        (hSame (g * h) _ x (MPTensor.SameMPV₂Pos.refl (A x))) N hN σ, mul_smul]
    exact ((hγ (g * h) x).pullback ((fd.isReduction g h).actTensor_kronId (A x)) hSameB).mul_left
      (castIndex D (mul_smul g h x))
  have key := (hact.trans (BlockActionData.isDressedProportional_lSymbol
      (fd := fd) (ad := ad') hA hperm x g h)).eq_of_forall_exists_ne_zero
    ((BlockActionData.isDressedProportional_lSymbol (fd := fd) (ad := ad) hA hperm x g h).trans
      hfuse)
    (by obtain ⟨_, hW⟩ := ad.exists_isReduction_actV g h x
        exact hW.exists_mul_evalWord_ne_zero (hA _) (hD _))
  rw [map_neg, PermutationCochains.twoCochainEquiv_symm_neg,
    PermutationCochains.twoCochainEquiv_symm_d₁₂, PermutationCochains.twoCochainEquiv_symm_sub]
  apply Units.ext
  simp only [Units.val_inv_eq_inv_val, Units.val_div_eq_div_val, Units.val_mul]
  have h₁ := (oneCochainEquiv.symm c g (h • x)).ne_zero
  have h₂ := (oneCochainEquiv.symm c h x).ne_zero
  have h₃ := (oneCochainEquiv.symm c (g * h) x).ne_zero
  have h₄ := (twoCochainEquiv.symm (ad.lSymbol fd) x g h).ne_zero
  field_simp; linear_combination -key

/-- **Blocking invariance of the L-symbol action-gauge class for arbitrary blocked action tensors:**
for any `L > 0` and any `ad'` on `F.block L`, `ad'.lSymbol (fd.block L)` lies in the same
action-gauge class as `ad.lSymbol fd`. Source: arXiv:2502.20257, lines 1870--1924. -/
theorem BlockActionData.lSymbol_block_sub_mem_coboundaries₂
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (fd : FusionData F) (ad : BlockActionData F A) {L : ℕ} (hL : 0 < L)
    (ad' : BlockActionData (F.block L) (fun x ↦ Kraus.block (A x) L)) :
    ad'.lSymbol (fd.block L) - ad.lSymbol fd ∈
      groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  rw [← ad.lSymbol_block hA hD hperm fd hL]
  exact BlockActionData.lSymbol_sub_mem_coboundaries₂
    (fun y ↦ (hA y).block hL) hD (carriesMPV_block hperm hL) (fd.block L) (ad.block L) ad'

end BlockingInvariance

/-! ### Simultaneous common blocking of fusion and action reductions -/

section SimultaneousBlocking

variable {G : Type} [Group G] {α : Type*} [Fintype α] {F : GroupFamily G α}
  {X : Type v} [MulAction G X] {D : X → ℕ} {A : (x : X) → MPTensor α (Fin (D x))}

/-- One positive common blocking length bounding the residual nilpotency lengths of all fusion and
action reductions simultaneously. Source: arXiv:2502.20257, `main.tex` lines 1498 and 1870. -/
noncomputable def jointCommonBufferLength [Fintype G] [Fintype X]
    (rf : F.ReductionFamily) (ad : BlockActionData F A) : ℕ :=
  max rf.commonBufferLength ad.commonBufferLength

/-- The joint common blocking length is positive. -/
theorem jointCommonBufferLength_pos [Fintype G] [Fintype X]
    (rf : F.ReductionFamily) (ad : BlockActionData F A) :
    0 < jointCommonBufferLength rf ad :=
  lt_of_lt_of_le rf.commonBufferLength_pos (le_max_left _ _)

/-- A pretransitive action of a finite group forces the acted-on set `X` to be finite. -/
private theorem finite_of_isPretransitive [Finite G] [MulAction.IsPretransitive G X] :
    Finite X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · let _ := hX; infer_instance
  · exact Finite.of_surjective (fun g : G ↦ g • Classical.choice hX)
      (fun x ↦ MulAction.exists_smul_eq G (Classical.choice hX) x)

/-- Simultaneous common blocking for a given pair `(fd, ad)` of fusion and action reductions of a
simple injective MPU representation, preserving `IsRepresentation`, injectivity of `A`,
`CarriesMPV`, `ω`, the anomaly class in `H³(G, ℂˣ)`, and `lSymbol`.
Source: arXiv:2502.20257, `main.tex` lines 1498 and 1782--1924. -/
theorem IsRepresentation.block_jointCommonBufferLength [Fintype G] [DecidableEq α] [Fintype X]
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (fd : FusionData F) (ad : BlockActionData F A) :
    let L := jointCommonBufferLength fd.toReductionFamily ad
    let hL := jointCommonBufferLength_pos fd.toReductionFamily ad
    0 < L ∧ (F.block L).IsRepresentation ∧
      (∀ x, Kraus.IsInjective (Kraus.block (A x) L)) ∧
      (∀ g x, CarriesMPV ((F.block L).tensor g) (Kraus.block (A x) L)
        (Kraus.block (A (g • x)) L)) ∧
      (fd.block L).toReductionFamily.HasExteriorBufferLength 1 ∧
      (ad.block L).HasExteriorBufferLength 1 ∧
      (fd.block L).omega = fd.omega ∧
      ((hF.block F L hL).isNormalRepresentation).anomalyClass =
        hF.isNormalRepresentation.anomalyClass ∧
      (ad.block L).lSymbol (fd.block L) = ad.lSymbol fd := by
  intro L hL
  have hrf : (fd.block L).toReductionFamily.HasExteriorBufferLength 1 :=
    fd.toReductionFamily.block_hasExteriorBufferLength_one hF hL fun g h ↦
      le_trans (fd.toReductionFamily.nilpotencyLength_le_commonBufferLength_add_one g h)
        (Nat.add_le_add_right (le_max_left _ _) 1)
  have had : (ad.block L).HasExteriorBufferLength 1 :=
    ad.block_hasExteriorBufferLength_one hperm hL fun g x ↦
      le_trans (ad.nilpotencyLength_le_commonBufferLength_add_one g x)
        (Nat.add_le_add_right (le_max_right _ _) 1)
  refine ⟨hL, hF.block F L hL, fun x ↦ isInjective_block_of_isInjective (hA x) hL,
    carriesMPV_block hperm hL, hrf, had,
    fd.omega_block hF.isNormalRepresentation hL,
    hF.isNormalRepresentation.anomalyClass_block hL,
    ad.lSymbol_block (fun x ↦ (hA x).isNormal) hD hperm fd hL⟩

/-- **Simultaneous common blocking of fusion and action reductions** for a finite-group simple
injective MPU representation acting transitively on injective MPS blocks under `CarriesMPV`:
constructs one positive `L` and reductions `(fd, ad)` with one-site exterior buffers, all-word
interior identities, preserved `IsRepresentation` / injectivity / `CarriesMPV`, and preserved
anomaly class, `ω`, L-symbols, and action-gauge class for arbitrary blocked action tensors.
Source: arXiv:2502.20257, lines 1403--1924; arXiv:2203.12563, line 1064. -/
theorem IsRepresentation.exists_simultaneous_common_blocking [Finite G] [DecidableEq α]
    [MulAction.IsPretransitive G X]
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) :
    ∃ (L : ℕ) (hL : 0 < L) (fd : FusionData F) (ad : BlockActionData F A),
      (F.block L).IsRepresentation ∧
      (∀ x, Kraus.IsInjective (Kraus.block (A x) L)) ∧
      (∀ g x, CarriesMPV ((F.block L).tensor g) (Kraus.block (A x) L)
        (Kraus.block (A (g • x)) L)) ∧
      (fd.block L).toReductionFamily.HasExteriorBufferLength 1 ∧
      (ad.block L).HasExteriorBufferLength 1 ∧
      (fd.block L).omega = fd.omega ∧
      ((hF.block F L hL).isNormalRepresentation).anomalyClass =
        hF.isNormalRepresentation.anomalyClass ∧
      (ad.block L).lSymbol (fd.block L) = ad.lSymbol fd ∧
      ∀ ad' : BlockActionData (F.block L) (fun x ↦ Kraus.block (A x) L),
        ad'.lSymbol (fd.block L) - ad.lSymbol fd ∈
          groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  classical
  let _ := Fintype.ofFinite G
  have _ : Finite X := finite_of_isPretransitive (G := G) (X := X)
  let _ := Fintype.ofFinite X
  obtain ⟨rf⟩ := hF.nonempty_reductionFamily F
  obtain ⟨ad⟩ := nonempty_blockActionData (fun x ↦ (hA x).isNormal) hD hperm
  let fd := rf.toFusionData
  obtain ⟨hL, hFblk, hAblk, hpermBlk, hrf1, had1, hωblk, hclBlk, hLblk⟩ :=
    hF.block_jointCommonBufferLength hA hD hperm fd ad
  exact ⟨_, hL, fd, ad, hFblk, hAblk, hpermBlk, hrf1, had1, hωblk, hclBlk, hLblk,
    fun ad' ↦ ad.lSymbol_block_sub_mem_coboundaries₂
      (fun x ↦ (hA x).isNormal) hD hperm fd hL ad'⟩

end SimultaneousBlocking

/-! ### Basepoint-conjugacy transport on stabilizer cohomology and torsors -/

section BasepointConjugacy

variable {G X : Type} [Group G] [MulAction G X]

/-- Inner conjugation of a scalar two-cocycle on any group is cohomologous to the original cocycle.
No finiteness or normalization assumption is required. -/
private theorem isMulCoboundary₂_div_conj {H : Type} [Group H] {ψ : ScalarCocycle H}
    (hψ : groupCohomology.IsMulCocycle₂ ψ) (u : H) :
    groupCohomology.IsMulCoboundary₂ ((ψ.comap (MulAut.conj u).toMonoidHom) / ψ) := by
  rw [ScalarCohomology.isMulCoboundary₂_div_iff]
  have hcoc := (ScalarCohomology.isMulCocycle₂_iff ψ).1 hψ
  refine ⟨fun a ↦ ψ (1, 1) * ψ (u⁻¹, u) / (ψ (u, a) * ψ (u * a, u⁻¹)), fun a b ↦ ?_⟩
  have h0 : ψ (u * a, 1) = ψ (1, 1) :=
    mul_left_cancel (by simpa only [mul_one] using hcoc (u * a) 1 1)
  have h1 := hcoc (u * a * u⁻¹) (u * b) u⁻¹; have h2 := hcoc (u * a * u⁻¹) u b
  have h3 := hcoc u a b; have h4 := hcoc (u * a) u⁻¹ u
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, h0] at h1 h2 h3 h4
  have e1 := congrArg Units.val h1; have e2 := congrArg Units.val h2
  have e3 := congrArg Units.val h3; have e4 := congrArg Units.val h4
  simp only [Units.val_mul] at e1 e2 e3 e4
  change ψ (u * a * u⁻¹, u * b * u⁻¹) = _
  rw [mul_assoc u a u⁻¹, mul_assoc u b u⁻¹]
  apply Units.ext; push_cast; field_simp
  linear_combination
    -(ψ (u, b) : ℂ) * (ψ (u, a) : ℂ) * (ψ (u * a, u⁻¹) : ℂ) * e1 -
      (ψ (u * (a * b), u⁻¹) : ℂ) * (ψ (u, a) : ℂ) * (ψ (u * a, u⁻¹) : ℂ) * e2 +
      (ψ (u * (a * u⁻¹), u) : ℂ) * (ψ (u * a, u⁻¹) : ℂ) * (ψ (u * (a * b), u⁻¹) : ℂ) * e3 +
      (ψ (u, a * b) : ℂ) * (ψ (a, b) : ℂ) * (ψ (u * (a * b), u⁻¹) : ℂ) * e4

/-- Functoriality of `H²(-, ℂˣ)` along mutually inverse group isomorphisms. -/
private theorem map_mulEquiv_comp_symm {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    groupCohomology.map e.symm.toMonoidHom (scalarRepresentationRes e.symm.toMonoidHom) 2 ≫
        groupCohomology.map e.toMonoidHom (scalarRepresentationRes e.toMonoidHom) 2 = 𝟙 _ := by
  rw [← groupCohomology.map_comp]
  exact (groupCohomology.map_congr (g := MonoidHom.id _) (ψ := 𝟙 _)
    (by ext h; exact e.symm_apply_apply h) (by ext; rfl) 2).trans (groupCohomology.map_id 2)

/-- Conjugation isomorphism `H²(Stab_G(x₀), ℂˣ) ≃+ H²(Stab_G(g • x₀), ℂˣ)` induced by basepoint
change `x₀ ↦ g • x₀`, pulling back cocycles along `h' ↦ g⁻¹ h' g`.
Source: arXiv:2203.12563, Section 4.1, lines 731--761;
`docs/paper-gaps/fbc25_mpu_action_stabilizer_source_audit.tex`, Section 5. -/
noncomputable def basepointH2Equiv (g : G) (x₀ : X) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ) ≃+
      groupCohomology.H2
        (Rep.ofMulDistribMulAction (MulAction.stabilizer G (g • x₀)) ℂˣ) :=
  let e := MulAction.stabilizerEquivStabilizer (rfl : g • x₀ = g • x₀)
  { toFun := groupCohomology.map e.symm.toMonoidHom (scalarRepresentationRes e.symm.toMonoidHom) 2
    invFun := groupCohomology.map e.toMonoidHom (scalarRepresentationRes e.toMonoidHom) 2
    left_inv := fun a ↦ ConcreteCategory.congr_hom (map_mulEquiv_comp_symm e) a
    right_inv := fun a ↦ ConcreteCategory.congr_hom (map_mulEquiv_comp_symm e.symm) a
    map_add' := fun _ _ ↦ map_add _ _ _ }

/-- Action of `basepointH2Equiv g x₀` on the cohomology class of a stabilizer two-cocycle `ψ`. -/
@[simp]
theorem basepointH2Equiv_H2π (g : G) (x₀ : X)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)} (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    basepointH2Equiv g x₀
        (groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ hψ)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_comap hψ
          (MulAction.stabilizerEquivStabilizer
            (rfl : g • x₀ = g • x₀)).symm.toMonoidHom)) :=
  ScalarCocycle.map_H2π hψ _

/-- **Basepoint-conjugacy invariance of induced L-symbols:** for representatives `K₀` at `x₀` and
`K₁` at `g • x₀`, the L-symbol induced at `g • x₀` by the conjugated cocycle differs by an
action-tensor coboundary from `K₀.inducedLSymbol ψ`. Source: arXiv:2203.12563, Section 4.1. -/
theorem inducedLSymbol_comap_basepoint_sub_mem_coboundaries₂ {x₀ : X} (g : G)
    (K₀ : StabilizerRepresentatives G X x₀) (K₁ : StabilizerRepresentatives G X (g • x₀))
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)} (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    K₁.inducedLSymbol
        (ψ.comap
          (MulAction.stabilizerEquivStabilizer (rfl : g • x₀ = g • x₀)).symm.toMonoidHom) -
        K₀.inducedLSymbol ψ ∈
      groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  let e := MulAction.stabilizerEquivStabilizer (rfl : g • x₀ = g • x₀)
  let R := K₀.inducedLSymbol ψ
  let ψ₁ : ScalarCocycle (MulAction.stabilizer G (g • x₀)) :=
    fun p ↦ twoCochainEquiv.symm R (g • x₀) (p.1 : G) (p.2 : G)
  have hsub₁ := K₁.sub_inducedLSymbol_mem_coboundaries₂
    (K₀.inducedLSymbol_mem_cocycles₂ hψ)
  let u : MulAction.stabilizer G x₀ :=
    ⟨(K₀.k (g • x₀))⁻¹ * g, by
      rw [MulAction.mem_stabilizer_iff, mul_smul]
      conv_lhs => rhs; rw [← K₀.k_smul_x₀ (g • x₀)]
      exact inv_smul_smul (K₀.k (g • x₀)) x₀⟩
  have hψ₁_eq : ψ₁ = (ψ.comap (MulAut.conj u).toMonoidHom).comap e.symm.toMonoidHom := by
    funext ⟨a, b⟩
    have hb : (b : G) • (g • x₀) = g • x₀ := MulAction.mem_stabilizer_iff.mp b.property
    have htr : ∀ c : MulAction.stabilizer G (g • x₀),
        K₀.transitionElement (c : G) (g • x₀) = MulAut.conj u (e.symm c) := fun c ↦ by
      have hc : (c : G) • (g • x₀) = g • x₀ := MulAction.mem_stabilizer_iff.mp c.property
      apply Subtype.ext
      simp only [StabilizerRepresentatives.coe_transitionElement, hc, MulAut.conj_apply,
        Subgroup.coe_mul, Subgroup.coe_inv, u, e,
        MulAction.stabilizerEquivStabilizer_symm_apply]
      group
    change twoCochainEquiv.symm (K₀.inducedLSymbol ψ) (g • x₀) a b = _
    rw [K₀.twoCochainEquiv_symm_inducedLSymbol, hb, htr a, htr b]; rfl
  have hsub₂ := (K₁.isMulCoboundary₂_div_iff_inducedLSymbol_sub_mem_coboundaries₂ ψ₁
    (ψ.comap e.symm.toMonoidHom)).1 (hψ₁_eq ▸ ScalarCohomology.isMulCoboundary₂_div_comap
      (isMulCoboundary₂_div_conj hψ u) e.symm.toMonoidHom)
  have hcomb : K₁.inducedLSymbol (ψ.comap e.symm.toMonoidHom) - R =
      -((R - K₁.inducedLSymbol ψ₁) +
        (K₁.inducedLSymbol ψ₁ - K₁.inducedLSymbol (ψ.comap e.symm.toMonoidHom))) := by abel
  exact hcomb ▸ (groupCohomology.coboundaries₂ _).neg_mem
    ((groupCohomology.coboundaries₂ _).add_mem hsub₁ hsub₂)

/-- **Basepoint-conjugacy transport of the `H²`-torsor action:** acting by
`basepointH2Equiv g x₀ a` via `K₁` at `g • x₀` equals acting by `a` via `K₀` at `x₀`.
Source: arXiv:2203.12563, line 761. -/
theorem solutionAddAction_basepointH2Equiv {x₀ : X} (g : G)
    (K₀ : StabilizerRepresentatives G X x₀) (K₁ : StabilizerRepresentatives G X (g • x₀))
    (ω : G × G × G → ℂˣ)
    (a : groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ))
    (c : Quotient (StabilizerRepresentatives.solutionSetoid (X := X) ω)) :
    (letI := K₁.solutionAddAction ω; basepointH2Equiv g x₀ a +ᵥ c) =
      (letI := K₀.solutionAddAction ω; a +ᵥ c) := by
  obtain ⟨ψ, hψ, rfl⟩ := ScalarCocycle.exists_H2π_eq a
  induction c using Quotient.ind with
  | _ F =>
    rw [← K₁.h2EquivSolutionClasses_apply F.2, ← K₀.h2EquivSolutionClasses_apply F.2,
      basepointH2Equiv_H2π g x₀ hψ, K₁.h2EquivSolutionClasses_H2π,
      K₀.h2EquivSolutionClasses_H2π]
    apply Quotient.sound
    change (F.1 + K₁.inducedLSymbol _) - (F.1 + K₀.inducedLSymbol ψ) ∈ _
    rw [add_sub_add_left_eq_sub]
    exact inducedLSymbol_comap_basepoint_sub_mem_coboundaries₂ g K₀ K₁ hψ

/-- **Basepoint-conjugacy transport of the `H²`-torsor bijection:** `basepointH2Equiv g x₀`
intertwines the torsor bijections at `x₀` and `g • x₀` anchored at `F₀`. -/
theorem h2EquivSolutionClasses_basepointH2Equiv {x₀ : X} (g : G)
    (K₀ : StabilizerRepresentatives G X x₀) (K₁ : StabilizerRepresentatives G X (g • x₀))
    {ω : G × G × G → ℂˣ} {F₀ : G × G → representation G X ℂˣ}
    (hF₀ : groupCohomology.d₂₃ (representation G X ℂˣ) F₀ = constCochain (G := G) (X := X) ω)
    (a : groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ)) :
    K₁.h2EquivSolutionClasses hF₀ (basepointH2Equiv g x₀ a) =
      K₀.h2EquivSolutionClasses hF₀ a := by
  rw [K₁.h2EquivSolutionClasses_apply hF₀, K₀.h2EquivSolutionClasses_apply hF₀]
  exact solutionAddAction_basepointH2Equiv g K₀ K₁ ω a _

/-- Independence of the `H²(Stab_G(x₀), ℂˣ)`-torsor bijection from the choice of coset
representatives `K` at a fixed basepoint `x₀`. -/
theorem h2EquivSolutionClasses_eq_of_representatives {x₀ : X}
    (K₀ K₀' : StabilizerRepresentatives G X x₀) {ω : G × G × G → ℂˣ}
    {F₀ : G × G → representation G X ℂˣ}
    (hF₀ : groupCohomology.d₂₃ (representation G X ℂˣ) F₀ = constCochain (G := G) (X := X) ω)
    (a : groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ)) :
    K₀'.h2EquivSolutionClasses hF₀ a = K₀.h2EquivSolutionClasses hF₀ a := by
  obtain ⟨ψ, hψ, rfl⟩ := ScalarCocycle.exists_H2π_eq a
  rw [K₀'.h2EquivSolutionClasses_H2π hF₀ hψ, K₀.h2EquivSolutionClasses_H2π hF₀ hψ]
  apply Quotient.sound
  change (F₀ + K₀'.inducedLSymbol ψ) - (F₀ + K₀.inducedLSymbol ψ) ∈ _
  rw [add_sub_add_left_eq_sub]
  have hsub := K₀'.sub_inducedLSymbol_mem_coboundaries₂
    (K₀.inducedLSymbol_mem_cocycles₂ hψ)
  have hbase : (fun p : MulAction.stabilizer G x₀ × MulAction.stabilizer G x₀ ↦
      twoCochainEquiv.symm (K₀.inducedLSymbol ψ) x₀ (p.1 : G) (p.2 : G)) = ψ :=
    funext fun ⟨a, b⟩ ↦ K₀.inducedLSymbol_base ψ a b
  rw [hbase] at hsub
  simpa only [neg_sub] using (groupCohomology.coboundaries₂ _).neg_mem hsub

end BasepointConjugacy

/-! ### End-to-end stabilizer classification directly on `F.IsRepresentation` -/

section StabilizerClassification

variable {d : ℕ} {G X : Type} [Group G] [MulAction G X]
  {F : GroupFamily G (Fin d)} {D : X → ℕ} {A : (x : X) → MPSTensor d (D x)}

/-- **Existence of fusion and action tensors, L-symbol compatibility, and tensor gauge law directly
on `F.IsRepresentation`.**
Source: arXiv:2502.20257, `eq:Lsymbgauge` and `eq:omega_and_Ls`, lines 1782--1924. -/
theorem IsRepresentation.exists_fusion_and_action_lSymbol
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) :
    ∃ (fd : FusionData F) (ad : BlockActionData F A),
      groupCohomology.IsMulCocycle₃ fd.omega ∧
      groupCohomology.d₂₃ (representation G X ℂˣ) (ad.lSymbol fd) =
        constCochain (G := G) (X := X) fd.omega ∧
      ∀ (fd' : FusionData F) (ad' : BlockActionData F A),
        ad'.lSymbol fd' =
          ad.lSymbol fd + constCochain (G := G) (X := X) (fd.relativeScalar fd') -
            groupCohomology.d₁₂ (representation G X ℂˣ) (ad.relativeScalar ad') := by
  obtain ⟨rf⟩ := hF.nonempty_reductionFamily F
  obtain ⟨ad⟩ := nonempty_blockActionData (fun x ↦ (hA x).isNormal) hD hperm
  let fd := rf.toFusionData
  exact ⟨fd, ad, fd.isMulCocycle₃_omega hF.isNormalRepresentation,
    ad.d₂₃_lSymbol hF.isNormalRepresentation (fun x ↦ (hA x).isNormal) hD hperm,
    fun fd' ad' ↦ ad.lSymbol_eq_gauge hF.isNormalRepresentation (fun x ↦ (hA x).isNormal)
      hD hperm fd fd' ad'⟩

/-- **Triviality of the restricted anomaly on a stabilizer directly from `F.IsRepresentation`:**
the restriction of `anomalyClass ∈ H³(G, ℂˣ)` to `H = Stab_G(x₀)` vanishes in `H³(H, ℂˣ)`.
Source: arXiv:2203.12563, Section 4.1, lines 740--745, and `sec:PBC`, lines 1064--1129. -/
theorem IsRepresentation.map_anomalyClass_stabilizer_eq_zero
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (x₀ : X) :
    groupCohomology.map (MulAction.stabilizer G x₀).subtype
        (scalarRepresentationRes (MulAction.stabilizer G x₀).subtype) 3
        hF.isNormalRepresentation.anomalyClass = 0 := by
  obtain ⟨fd⟩ := hF.isNormalRepresentation.nonempty_fusionData
  have hcob := hF.isNormalRepresentation.isMulCoboundary₃_comap_omega_of_fixed fd
    (fun x ↦ (hA x).isNormal) hD hperm (MulAction.stabilizer G x₀).subtype x₀
    (fun h ↦ MulAction.mem_stabilizer_iff.mp h.property)
  rw [← FusionData.H3π_omega hF.isNormalRepresentation fd,
    ScalarCohomology.map_H3π (fd.isMulCocycle₃_omega hF.isNormalRepresentation)]
  exact (ScalarCohomology.H3π_eq_zero_iff_isMulCoboundary₃ _).2 hcob

/-- **Equation (20) reconstruction realized by rescaled fusion and action tensors (possibly
anomalous):** rescaled fusion and action tensors achieve `ω|_H = 1` and
`L = K.reconstructedLSymbol ω ψ` for a stabilizer two-cocycle `ψ`.
Source: arXiv:2203.12563, Equation (20), lines 740--761, in the trivializing fusion gauge of
<https://sirui-lu.com/QICLean/paper-gaps/glm23_eq20_fusion_gauge.pdf>. -/
theorem IsRepresentation.exists_rescale_reconstructedLSymbol
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) {x₀ : X}
    (K : StabilizerRepresentatives G X x₀) (fd : FusionData F) (ad : BlockActionData F A) :
    ∃ (β : ScalarCocycle G) (c : G → representation G X ℂˣ)
      (ψ : ScalarCocycle (MulAction.stabilizer G x₀)),
      (∀ a b c' : MulAction.stabilizer G x₀,
        (fd.rescale β).omega ((a : G), (b : G), (c' : G)) = 1) ∧
      groupCohomology.IsMulCocycle₂ ψ ∧
      (ad.rescale c).lSymbol (fd.rescale β) =
        K.reconstructedLSymbol (fd.rescale β).omega ψ := by
  have hcob := hF.isNormalRepresentation.isMulCoboundary₃_comap_omega_of_fixed fd
    (fun x ↦ (hA x).isNormal) hD hperm (MulAction.stabilizer G x₀).subtype x₀
    (fun h ↦ MulAction.mem_stabilizer_iff.mp h.property)
  obtain ⟨β, hβ⟩ :=
    ScalarCohomology.exists_d₂₃_mul_eq_one_of_isMulCoboundary₃_comap hcob
  have hH : ∀ a b c' : MulAction.stabilizer G x₀,
      (fd.rescale β).omega ((a : G), (b : G), (c' : G)) = 1 := fun a b c' ↦ by
    rw [fd.omega_rescale hF.isNormalRepresentation β]; exact hβ a b c'
  obtain ⟨ψ, hψ, c, hc⟩ := K.exists_sub_reconstructedLSymbol_mem_coboundaries₂
    ((fd.rescale β).isMulCocycle₃_omega hF.isNormalRepresentation) hH
    (ad.d₂₃_lSymbol (fd := fd.rescale β) hF.isNormalRepresentation
      (fun x ↦ (hA x).isNormal) hD hperm)
  refine ⟨β, c, ψ, hH, hψ, ?_⟩
  have h0 : ad.lSymbol (fd.rescale β) =
      ad.lSymbol fd + constCochain (G := G) (X := X) β := by
    simpa only [BlockActionData.rescale_zero, map_zero, sub_zero] using
      ad.lSymbol_rescale hF.isNormalRepresentation (fun x ↦ (hA x).isNormal) hD hperm fd β 0
  rw [ad.lSymbol_rescale hF.isNormalRepresentation (fun x ↦ (hA x).isNormal) hD hperm fd β c,
    ← h0, hc]
  abel

/-- **Canonical action-gauge class of tensor-derived L-symbols** for a simple injective MPU
representation acting on injective blocks, with fixed fusion tensors `fd`.
Source: arXiv:2203.12563, line 761; arXiv:2502.20257, `eq:Lsymbgauge`. -/
noncomputable def IsRepresentation.tensorLSymbolClass
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (fd : FusionData F) :
    Quotient (StabilizerRepresentatives.solutionSetoid (X := X) fd.omega) :=
  let ad := (nonempty_blockActionData (fun x ↦ (hA x).isNormal) hD hperm).some
  Quotient.mk (StabilizerRepresentatives.solutionSetoid (X := X) fd.omega)
    ⟨ad.lSymbol fd,
      ad.d₂₃_lSymbol hF.isNormalRepresentation (fun x ↦ (hA x).isNormal) hD hperm⟩

/-- Every choice of action tensors `ad : BlockActionData F A` represents `tensorLSymbolClass`. -/
theorem IsRepresentation.tensorLSymbolClass_eq_mk
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (fd : FusionData F)
    (ad : BlockActionData F A) :
    hF.tensorLSymbolClass hA hD hperm fd =
      Quotient.mk (StabilizerRepresentatives.solutionSetoid (X := X) fd.omega)
        ⟨ad.lSymbol fd,
          ad.d₂₃_lSymbol hF.isNormalRepresentation (fun x ↦ (hA x).isNormal) hD hperm⟩ :=
  Quotient.sound <| BlockActionData.lSymbol_sub_mem_coboundaries₂
    (fun x ↦ (hA x).isNormal) hD hperm fd ad _

/-- **Blocking invariance of `tensorLSymbolClass`:** for every `L > 0` and every `ad'` on
`F.block L`, the blocked L-symbols represent the same class as `tensorLSymbolClass`. -/
theorem IsRepresentation.tensorLSymbolClass_eq_mk_block
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (fd : FusionData F)
    {L : ℕ} (hL : 0 < L)
    (ad' : BlockActionData (F.block L) (fun x ↦ Kraus.block (A x) L)) :
    Quotient.mk (StabilizerRepresentatives.solutionSetoid (X := X) fd.omega)
        ⟨ad'.lSymbol (fd.block L), by
          rw [← fd.omega_block hF.isNormalRepresentation hL]
          exact ad'.d₂₃_lSymbol (hF.block F L hL).isNormalRepresentation
            (fun x ↦ (isInjective_block_of_isInjective (hA x) hL).isNormal) hD
            (carriesMPV_block hperm hL)⟩ =
      hF.tensorLSymbolClass hA hD hperm fd := by
  obtain ⟨ad⟩ := nonempty_blockActionData (fun x ↦ (hA x).isNormal) hD hperm
  rw [hF.tensorLSymbolClass_eq_mk hA hD hperm fd ad]
  exact Quotient.sound
    (ad.lSymbol_block_sub_mem_coboundaries₂ (fun x ↦ (hA x).isNormal) hD hperm fd hL ad')

/-- **`H²(Stab_G(x₀), ℂˣ)`-torsor classification anchored at `tensorLSymbolClass`:** for a
transitive action of a simple injective MPU representation on injective blocks with fixed fusion
tensors `fd`, `[ψ] ↦ [L_tensor + L[ψ]]` is a bijection from `H²(Stab_G(x₀), ℂˣ)` onto all
action-gauge classes of compatible L-symbols. Source: arXiv:2203.12563, line 761. -/
noncomputable def IsRepresentation.h2EquivSolutionClasses [MulAction.IsPretransitive G X]
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (fd : FusionData F) (x₀ : X) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ) ≃
      Quotient (StabilizerRepresentatives.solutionSetoid (X := X) fd.omega) :=
  (StabilizerRepresentatives.ofPretransitive x₀).h2EquivSolutionClasses
    ((nonempty_blockActionData (fun x ↦ (hA x).isNormal) hD hperm).some.d₂₃_lSymbol
      hF.isNormalRepresentation (fun x ↦ (hA x).isNormal) hD hperm)

/-- **Basepoint-conjugacy transport of the tensor-anchored `H²`-torsor:** basepoint change
`x₀ ↦ g • x₀` intertwines `h2EquivSolutionClasses` via `basepointH2Equiv g x₀`. -/
theorem IsRepresentation.h2EquivSolutionClasses_basepoint [MulAction.IsPretransitive G X]
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (fd : FusionData F)
    (x₀ : X) (g : G)
    (a : groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ)) :
    hF.h2EquivSolutionClasses hA hD hperm fd (g • x₀) (basepointH2Equiv g x₀ a) =
      hF.h2EquivSolutionClasses hA hD hperm fd x₀ a :=
  h2EquivSolutionClasses_basepointH2Equiv g
    (StabilizerRepresentatives.ofPretransitive x₀)
    (StabilizerRepresentatives.ofPretransitive (g • x₀)) _ a

/-- **Unique relative `H²(Stab_G(x₀), ℂˣ)` invariant** separating two permuted-block realizations
of the same simple injective MPU representation `F` with fixed fusion tensors `fd`.
Source: arXiv:2203.12563, Section 4.1, line 761. -/
theorem IsRepresentation.existsUnique_relative_h2_of_permutedBlocks
    {D' : X → ℕ} {A' : (x : X) → MPSTensor d (D' x)}
    (hF : F.IsRepresentation)
    (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hA' : ∀ x, Kraus.IsInjective (A' x)) (hD' : ∀ x, 0 < D' x)
    (hperm' : ∀ g x, CarriesMPV (F.tensor g) (A' x) (A' (g • x)))
    (fd : FusionData F) {x₀ : X} (K : StabilizerRepresentatives G X x₀) :
    letI := K.solutionAddAction fd.omega
    ∃! a : groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ),
      a +ᵥ hF.tensorLSymbolClass hA hD hperm fd = hF.tensorLSymbolClass hA' hD' hperm' fd :=
  K.existsUnique_vadd_eq (hF.tensorLSymbolClass hA hD hperm fd)
    (hF.tensorLSymbolClass hA' hD' hperm' fd)

/-- **End-to-end nonanomalous stabilizer classification and block-independence capstone on
`F.IsRepresentation`:** for a finite-group simple injective MPU representation with vanishing
anomaly class acting transitively on injective MPS blocks under `CarriesMPV`, constructs `(fd, ad)`
and a `U(1)`-valued stabilizer two-cocycle `ψ` achieving:
(1) `fd.omega = 1` and `ad.lSymbol fd = K.inducedLSymbol ψ` (arXiv:2502.20257, `lemma:h1h2`,
lines 7028--7042);
(2) block independence iff `[ψ] ∈ H²(H, U(1))` extends to `H²(G, U(1))` (arXiv:2502.20257,
`prop:BI_psi`, lines 7042--7064);
(3) basepoint-conjugacy transport `x₀ ↦ g • x₀` via action-tensor rescaling;
(4) simultaneous common blocking `L > 0` with one-site exterior buffers for `fd.block L` and
`ad.block L`, preserving `IsRepresentation`, injectivity, `CarriesMPV`, `ω = 1`, and `L[ψ]`. -/
theorem IsRepresentation.exists_stabilizer_u1_form_and_blockIndependent_iff [Finite G]
    [MulAction.IsPretransitive G X]
    (hF : F.IsRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hω : hF.isNormalRepresentation.anomalyClass = 0) {x₀ : X}
    (K : StabilizerRepresentatives G X x₀) :
    ∃ (fd : FusionData F) (ad : BlockActionData F A)
      (ψ : ScalarCocycle (MulAction.stabilizer G x₀)) (hψ : groupCohomology.IsMulCocycle₂ ψ),
      fd.omega = 1 ∧ (∀ p, ‖(ψ p : ℂ)‖ = 1) ∧ ad.lSymbol fd = K.inducedLSymbol ψ ∧
      (IsBlockIndependent (ad.lSymbol fd) ↔
        groupCohomology.H2π _
            (ScalarCocycle.circlePhaseMathlibCocycle
              (groupCohomology.cocyclesOfIsMulCocycle₂ hψ)) ∈
          Set.range (groupCohomology.map (MulAction.stabilizer G x₀).subtype
            (circleRepresentationRes (MulAction.stabilizer G x₀).subtype) 2)) ∧
      (∀ (g : G) (K' : StabilizerRepresentatives G X (g • x₀)),
        ∃ c : G → representation G X ℂˣ,
          (ad.rescale c).lSymbol fd =
            K'.inducedLSymbol (ψ.comap
              (MulAction.stabilizerEquivStabilizer
                (rfl : g • x₀ = g • x₀)).symm.toMonoidHom)) ∧
      ∃ (L : ℕ), 0 < L ∧ (F.block L).IsRepresentation ∧
        (∀ x, Kraus.IsInjective (Kraus.block (A x) L)) ∧
        (∀ g x, CarriesMPV ((F.block L).tensor g) (Kraus.block (A x) L)
          (Kraus.block (A (g • x)) L)) ∧
        (fd.block L).toReductionFamily.HasExteriorBufferLength 1 ∧
        (ad.block L).HasExteriorBufferLength 1 ∧
        (fd.block L).omega = 1 ∧
        (ad.block L).lSymbol (fd.block L) = K.inducedLSymbol ψ := by
  classical
  let _ := Fintype.ofFinite G
  have _ : Finite X := finite_of_isPretransitive (G := G) (X := X)
  let _ := Fintype.ofFinite X
  obtain ⟨rf₀⟩ := hF.nonempty_reductionFamily F
  obtain ⟨ad₀⟩ := nonempty_blockActionData (fun x ↦ (hA x).isNormal) hD hperm
  obtain ⟨β, c₀, hω₁, ψ, hψ, hψ_norm, hL₀⟩ :=
    ad₀.exists_rescale_lSymbol_eq_inducedLSymbol_of_finite hF.isNormalRepresentation
      (fun x ↦ (hA x).isNormal) hD hperm hω K rf₀.toFusionData
  let fd := rf₀.toFusionData.rescale β
  let ad := ad₀.rescale c₀
  have hconj : ∀ (g : G) (K' : StabilizerRepresentatives G X (g • x₀)),
      ∃ c : G → representation G X ℂˣ,
        (ad.rescale c).lSymbol fd =
          K'.inducedLSymbol (ψ.comap
            (MulAction.stabilizerEquivStabilizer
              (rfl : g • x₀ = g • x₀)).symm.toMonoidHom) := fun g K' ↦ by
    obtain ⟨c, hc⟩ := inducedLSymbol_comap_basepoint_sub_mem_coboundaries₂ g K K' hψ
    refine ⟨-c, ?_⟩
    have hres := ad.lSymbol_rescale hF.isNormalRepresentation (fun x ↦ (hA x).isNormal)
      hD hperm fd 1 (-c)
    have hfd1 : fd.rescale 1 = fd := by cases fd; simp [FusionData.rescale]
    rw [hfd1, PermutationCochains.constCochain_one, add_zero, map_neg, sub_neg_eq_add,
      hL₀] at hres
    rw [hres, hc]; abel
  obtain ⟨hL, hFblk, hAblk, hpermBlk, hrf1, had1, hωblk, _, hLblk⟩ :=
    hF.block_jointCommonBufferLength hA hD hperm fd ad
  exact ⟨fd, ad, ψ, hψ, hω₁, hψ_norm, hL₀,
    hL₀.symm ▸ K.inducedLSymbol_isBlockIndependent_iff_circle hψ, hconj,
    _, hL, hFblk, hAblk, hpermBlk, hrf1, had1, hωblk.trans hω₁, hLblk.trans hL₀⟩

end StabilizerClassification

end GroupFamily

end MPOTensor
