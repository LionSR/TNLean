/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm
public import TNLean.MPS.Operator.Unitary.StaircaseGates
public import TNLean.MPS.MPU.Simple.CanonicalFormBlocking
public import TNLean.MPS.MPU.Simple.SourceFactorsPhysicalAdjoint
import TNLean.MPS.MPU.StandardForm.EvenFamilySourceGauges
import TNLean.MPS.MPU.Index.Index
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.Index.BlockingRanks
import TNLean.MPS.MPU.Simple.SourceFactorContraction
import TNLean.MPS.MPU.Simple.SourceVCompleteNetwork

/-!
# Source cuts of an actual supplied two-site standard form

The two cuts of the supplied tensor itself have explicit factors. Their
intermediate spaces pair a physical spin with an original source leg. Contracting
the right factors gives exactly `v₂₃ (u₁₂ ⊗ u₃₄)`; contracting the left
factors gives exactly `v₂₃`. These act on four original spins. The tensor
has not been blocked again before taking its cuts.

These identities isolate the source-factor construction needed in the
forward local time-reversal argument. They assert actual cut equalities,
not the existence of comparison gauges or a local symmetry certificate.
For the standard form constructed from simple canonical source data, the
coarse left normalizations are proved by Kronecker products. Existing
blocking-rank saturation identifies the actual cut dimensions. Full row
rank then supplies the right inverses, yielding an actual normalized
source-factor record at the original canonical boundary.

**Scope restriction (canonical source construction):** The normalization
and record constructions use the actual standard form constructed from a
reduced canonical-form-II tensor. They do not normalize arbitrary supplied
half factors. See `docs/paper-gaps/mpu_canonical_form_full_support.tex`.

Source: arXiv:1703.09188, proof of `PropChiral`, `eq:block-twosites`,
lines 1237–1252; cut conventions are `eq:sf-svd`, lines 479–506.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

namespace MPOTensor.TwoSiteStandardFormData

variable {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
  {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
  {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
  {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}

/-- Left factor of the first cut of the supplied tensor: retain its first
output spin and the original right half factor. Source: arXiv:1703.09188,
`eq:block-twosites`, lines 1237–1244, and `eq:sf-svd`, lines 479–506. -/
noncomputable def cutX₁ (S : TwoSiteStandardFormData W u v) :
    Matrix ((Fin 2 → α) × Fin D) (α × Fin r) ℂ :=
  fun (i, γ) (a, s) ↦
    (1 : Matrix α α ℂ) (i 0) a * S.X₁ (i 1, γ) s

/-- Right factor of the first cut, obtained by joining the unshifted gate
to the original left half factor. Source: arXiv:1703.09188,
`eq:block-twosites`, lines 1237–1244, and `eq:sf-svd`, lines 479–506. -/
noncomputable def cutY₁ (S : TwoSiteStandardFormData W u v) :
    Matrix (α × Fin r) (Fin D × (Fin 2 → α)) ℂ :=
  fun (a, s) (c, j) ↦ ∑ t : Fin ℓ,
    S.X₂ (c, a) t * u (t, s) (j 0, j 1)

/-- Left factor of the second cut: retain its second output spin and the
original left half factor. Source: arXiv:1703.09188,
`eq:block-twosites`, lines 1237–1244, and `eq:sf-svd`, lines 479–506. -/
noncomputable def cutX₂ (S : TwoSiteStandardFormData W u v) :
    Matrix (Fin D × (Fin 2 → α)) (Fin ℓ × α) ℂ :=
  fun (c, i) (t, b) ↦ S.X₂ (c, i 0) t *
    (1 : Matrix α α ℂ) (i 1) b

/-- Right factor of the second cut, joining the unshifted gate to the
original right half factor. Source: arXiv:1703.09188,
`eq:block-twosites`, lines 1237–1244, and `eq:sf-svd`, lines 479–506. -/
noncomputable def cutY₂ (S : TwoSiteStandardFormData W u v) :
    Matrix (Fin ℓ × α) ((Fin 2 → α) × Fin D) ℂ :=
  fun (t, b) (j, γ) ↦ ∑ s : Fin r,
    u (t, s) (j 0, j 1) * S.X₁ (b, γ) s

/-- The first actual cut factors through the displayed pair space. Source:
arXiv:1703.09188, `eq:block-twosites`, lines 1237–1244. -/
theorem sourceCutM₁_eq_cutX₁_mul_cutY₁ (S : TwoSiteStandardFormData W u v) :
    sourceCutM₁ W = S.cutX₁ * S.cutY₁ := by
  classical
  ext ⟨i, γ⟩ ⟨c, j⟩
  rw [sourceCutM₁_apply, S.W_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cutX₁, cutY₁,
    Matrix.one_apply, ite_mul, zero_mul, Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, ↓reduceIte, one_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr₂
  intro t _ s _
  ring

/-- The second actual cut factors through the displayed pair space. Source:
arXiv:1703.09188, `eq:block-twosites`, lines 1237–1244. -/
theorem sourceCutM₂_eq_cutX₂_mul_cutY₂ (S : TwoSiteStandardFormData W u v) :
    sourceCutM₂ W = S.cutX₂ * S.cutY₂ := by
  classical
  ext ⟨c, i⟩ ⟨j, γ⟩
  rw [sourceCutM₂_apply, S.W_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cutX₂, cutY₂,
    Matrix.one_apply, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Contracting the two right cut factors gives the literal four-spin
three-gate expression, with no additional blocking. Source:
arXiv:1703.09188, `eq:block-twosites` and `UUdaggertrick`, lines 1237–1252. -/
theorem cutY₂_cutY₁_eq_staircaseMiddle_mul_kronecker
    (S : TwoSiteStandardFormData W u v) :
    (fun (l : (Fin ℓ × α) × (α × Fin r))
      (r : (α × α) × (α × α)) ↦
      ∑ β : Fin D, S.cutY₂ l.1 ((finTwoArrowEquiv α).symm r.1, β) *
        S.cutY₁ l.2 (β, (finTwoArrowEquiv α).symm r.2)) =
      staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u) := by
  classical
  apply Matrix.ext
  rintro ⟨⟨a, b⟩, c, e⟩ ⟨i, j⟩
  simp only [cutY₁, cutY₂, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.eta]
  change _ = ∑ k : (Fin ℓ × Fin r) × (Fin ℓ × Fin r),
    ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) a k.1.1 *
      v (b, c) (k.1.2, k.2.1) * (1 : Matrix (Fin r) (Fin r) ℂ) e k.2.2) *
        (u k.1 i * u k.2 j)
  simp only [Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mem_univ, ↓reduceIte, one_mul, mul_one]
  simp_rw [S.v_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr₂
  intro t _ β _
  ring

/-- Contracting the two left cut factors gives the middle gate on four
original spins. Source: arXiv:1703.09188, `eq:block-twosites` and
`UUdaggertrick`, lines 1237–1252. -/
theorem cutX₁_cutX₂_eq_staircaseMiddle
    (S : TwoSiteStandardFormData W u v) :
    (fun (l : (α × α) × (α × α))
      (r : (α × Fin r) × (Fin ℓ × α)) ↦
      ∑ β : Fin D, S.cutX₁ ((finTwoArrowEquiv α).symm l.1, β) r.1 *
        S.cutX₂ (β, (finTwoArrowEquiv α).symm l.2) r.2) =
      staircaseMiddle (A := α) (E := α) v := by
  classical
  apply Matrix.ext
  rintro ⟨⟨a, b⟩, c, e⟩ ⟨⟨a', b'⟩, c', e'⟩
  simp only [cutX₁, cutX₂, Matrix.one_apply, finTwoArrowEquiv_symm_apply]
  change (∑ β : Fin D,
      (1 : Matrix α α ℂ) a a' * S.X₁ (b, β) b' *
        (S.X₂ (β, c) c' * (1 : Matrix α α ℂ) e e')) =
    (1 : Matrix α α ℂ) a a' * v (b, c) (b', c') *
      (1 : Matrix α α ℂ) e e'
  rw [S.v_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem cutX₂_isIsometry_of_normalized_half_factor
    (S : TwoSiteStandardFormData W u v) (hX : S.X₂.IsIsometry) :
    S.cutX₂.IsIsometry := by
  classical
  let e : ((Fin D × α) × α) ≃ (Fin D × (Fin 2 → α)) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv α).symm)
  have hI : (1 : Matrix α α ℂ).IsIsometry := by
    simp [Matrix.IsIsometry]
  have h := Matrix.IsIsometry.kronecker S.X₂ (1 : Matrix α α ℂ) hX hI
  have h' := Matrix.IsIsometry.reindex _ h e (Equiv.refl _)
  have hfactor : S.cutX₂ = Matrix.reindex e (Equiv.refl _)
      (S.X₂ ⊗ₖ (1 : Matrix α α ℂ)) := by
    ext ⟨c, i⟩ ⟨t, b⟩
    simp [cutX₂, e, finTwoArrowEquiv, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  rw [hfactor]
  exact h'

private theorem cutX₁_weighted_isometry_of_normalized_half_factor
    (S : TwoSiteStandardFormData W u v) (ρ : Matrix (Fin D) (Fin D) ℂ)
    (hX : S.X₁ᴴ * sourceWeight (α := α) ρ * S.X₁ = 1) :
    S.cutX₁ᴴ * sourceWeight (α := Fin 2 → α) ρ * S.cutX₁ = 1 := by
  classical
  let e : (α × (α × Fin D)) ≃ ((Fin 2 → α) × Fin D) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (finTwoArrowEquiv α).symm (Equiv.refl _))
  let I : Matrix α α ℂ := 1
  have hfactor : S.cutX₁ = Matrix.reindex e (Equiv.refl _) (I ⊗ₖ S.X₁) := by
    ext ⟨i, γ⟩ ⟨a, s⟩
    simp [cutX₁, e, I, finTwoArrowEquiv, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  have hweight : sourceWeight (α := Fin 2 → α) ρ =
      Matrix.reindex e e (I ⊗ₖ sourceWeight (α := α) ρ) := by
    ext ⟨i, c⟩ ⟨j, β⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv α).symm.surjective i
    obtain ⟨⟨a', b'⟩, rfl⟩ := (finTwoArrowEquiv α).symm.surjective j
    by_cases haa : a = a' <;> by_cases hbb : b = b' <;>
      simp [sourceWeight, e, I, Matrix.reindex_apply, Matrix.kroneckerMap_apply, haa, hbb]
  have hprod : (I ⊗ₖ S.X₁)ᴴ * (I ⊗ₖ sourceWeight (α := α) ρ) * (I ⊗ₖ S.X₁) = 1 := by
    rw [Matrix.conjTranspose_kronecker]
    change ((1 : Matrix α α ℂ)ᴴ ⊗ₖ S.X₁ᴴ) *
        (1 ⊗ₖ sourceWeight (α := α) ρ) * (1 ⊗ₖ S.X₁) = 1
    rw [Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, hX, Matrix.one_kronecker_one]
  rw [hfactor, hweight, Matrix.conjTranspose_reindex]
  change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) e (I ⊗ₖ S.X₁)ᴴ *
      Matrix.reindexLinearEquiv ℂ ℂ e e (I ⊗ₖ sourceWeight (α := α) ρ) *
      Matrix.reindexLinearEquiv ℂ ℂ e (Equiv.refl _) (I ⊗ₖ S.X₁) = 1
  rw [Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul, hprod,
    Matrix.reindexLinearEquiv_one]

end MPOTensor.TwoSiteStandardFormData

namespace MPOTensor

/-- The coarse first cut factor of the actual canonical source standard form
has its required weighted normalization, at the original canonical boundary.
The normalization is derived from the source-factor construction, not supplied
as a new witness. Source: arXiv:1703.09188, `eq:block-twosites`, lines 1237–1244,
and `Y1Y1X1X1`, lines 487–494. -/
theorem IsMPUCanonicalFormII.twoSite_cutX₁_weighted_isometry
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    (hU.twoSiteStandardFormData hsimple).cutX₁ᴴ *
        sourceWeight (α := Fin 2 → α) hU.ρ * (hU.twoSiteStandardFormData hsimple).cutX₁ = 1 :=
  TwoSiteStandardFormData.cutX₁_weighted_isometry_of_normalized_half_factor
    (hU.twoSiteStandardFormData hsimple) hU.ρ
    (sourceFactors U hU.ρ hU.ρ_posDef).X₁_weighted_isometry

/-- The coarse second cut factor of the actual canonical source standard form
is an isometry. No extra normalization witness is assumed. Source:
arXiv:1703.09188, `eq:block-twosites`, lines 1237–1244, and
`Y1Y1X1X1`, lines 487–494. -/
theorem IsMPUCanonicalFormII.twoSite_cutX₂_isIsometry
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    (hU.twoSiteStandardFormData hsimple).cutX₂.IsIsometry :=
  TwoSiteStandardFormData.cutX₂_isIsometry_of_normalized_half_factor
    (hU.twoSiteStandardFormData hsimple)
    (sourceFactors U hU.ρ hU.ρ_posDef).X₂_isometry

/-- The actual cut ranks of the two-site standard-form tensor are the
cardinalities of its coarse pair spaces. They follow from simplicity and
blocking rank saturation; no endpoint-rank identity is assumed. Source:
arXiv:1703.09188, `index-well-defined`, lines 697–704, and
`eq:block-twosites`, lines 1237–1244. -/
theorem IsMPUCanonicalFormII.twoSite_sourceRanks
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    r[U.blockOp 2] = Fintype.card α * r[U] ∧ ℓ[U.blockOp 2] = ℓ[U] * Fintype.card α := by
  have hone := MPOTensor.blockOp_one_eq_reindexPhysical U
  have hSone : IsMPUSimple (U.blockOp 1) := by
    rw [hone]
    exact hsimple.reindexPhysical _
  have hStwo : IsMPUSimple (U.blockOp 2) :=
    hU.isMPU.blockOp_isMPUSimple_of_le (by decide) (by decide) hSone
  have hranks := blockingRanks_eq_pow_mul_of_products U (by decide : 1 ≤ 2)
    (Fintype.card_pos_iff.mpr hU.nonempty_phys)
    (hU.rightRank_mul_leftRank_blockOp (by decide) hSone)
    (hU.rightRank_mul_leftRank_blockOp (by decide) hStwo)
  simp only [hone, rightRank_reindexPhysical, leftRank_reindexPhysical,
    Nat.reduceSub, pow_one] at hranks
  exact ⟨hranks.1, hranks.2.trans (Nat.mul_comm _ _)⟩

/-- Simplicity of the actual two-site block follows from the derived
source ranks and the canonical rank-product criterion. Source:
arXiv:1703.09188, `blockingsimple`, lines 442–446, and `ThmFund1`, lines 563–601. -/
theorem IsMPUCanonicalFormII.isMPUSimple_blockOp_two
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    IsMPUSimple (U.blockOp 2) := by
  have hone := MPOTensor.blockOp_one_eq_reindexPhysical U
  have hSone : IsMPUSimple (U.blockOp 1) := by
    rw [hone]
    exact hsimple.reindexPhysical _
  exact hU.isMPU.blockOp_isMPUSimple_of_le (by decide) (by decide) hSone

theorem exists_right_inverse_of_rank_eq_card
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    (M : Matrix a b ℂ) (hM : M.rank = Fintype.card a) :
    ∃ Z : Matrix b a ℂ, M * Z = 1 := by
  have hrange : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa only [← Matrix.finrank_range_mulVecLin, Module.finrank_pi] using hM
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (LinearMap.range_eq_top.mp hrange)

/-- Normalized coarse source factors of the actual two-site canonical source
standard form. Both cut-rank identifications and both right inverses are
derived; the original recorded canonical boundary is retained. Source:
arXiv:1703.09188, `eq:block-twosites`, lines 1237–1244, using the
normalizations `Y1Y1X1X1` and right inverses `YZ=1`, lines 487–506. -/
noncomputable def IsMPUCanonicalFormII.twoSiteSourceFactors
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    SourceFactors (U.blockOp 2) hU.ρ := by
  classical
  let S := hU.twoSiteStandardFormData hsimple
  obtain ⟨hr, hl⟩ := hU.twoSite_sourceRanks hsimple
  let er : (α × Fin r[U]) ≃ Fin r[U.blockOp 2] :=
    ((Fintype.equivFin α).prodCongr (Equiv.refl _)).trans
      (finProdFinEquiv.trans (finCongr hr.symm))
  let el : (Fin ℓ[U] × α) ≃ Fin ℓ[U.blockOp 2] :=
    ((Equiv.refl _).prodCongr (Fintype.equivFin α)).trans
      (finProdFinEquiv.trans (finCongr hl.symm))
  have hY₁ : S.cutY₁.rank = Fintype.card (α × Fin r[U]) := by
    apply le_antisymm S.cutY₁.rank_le_card_height
    calc
      Fintype.card (α × Fin r[U]) = Fintype.card (Fin r[U.blockOp 2]) :=
        Fintype.card_congr er
      _ = (sourceCutM₁ (U.blockOp 2)).rank := by rw [Fintype.card_fin]; rfl
      _ = (S.cutX₁ * S.cutY₁).rank := congrArg Matrix.rank S.sourceCutM₁_eq_cutX₁_mul_cutY₁
      _ ≤ S.cutY₁.rank := Matrix.rank_mul_le_right _ _
  have hY₂ : S.cutY₂.rank = Fintype.card (Fin ℓ[U] × α) := by
    apply le_antisymm S.cutY₂.rank_le_card_height
    calc
      Fintype.card (Fin ℓ[U] × α) = Fintype.card (Fin ℓ[U.blockOp 2]) :=
        Fintype.card_congr el
      _ = (sourceCutM₂ (U.blockOp 2)).rank := by rw [Fintype.card_fin]; rfl
      _ = (S.cutX₂ * S.cutY₂).rank := congrArg Matrix.rank S.sourceCutM₂_eq_cutX₂_mul_cutY₂
      _ ≤ S.cutY₂.rank := Matrix.rank_mul_le_right _ _
  let Z₁ := Classical.choose (exists_right_inverse_of_rank_eq_card S.cutY₁ hY₁)
  let Z₂ := Classical.choose (exists_right_inverse_of_rank_eq_card S.cutY₂ hY₂)
  have hZ₁ := Classical.choose_spec (exists_right_inverse_of_rank_eq_card S.cutY₁ hY₁)
  have hZ₂ := Classical.choose_spec (exists_right_inverse_of_rank_eq_card S.cutY₂ hY₂)
  refine {
    X₁ := Matrix.reindex (Equiv.refl _) er S.cutX₁
    Y₁ := Matrix.reindex er (Equiv.refl _) S.cutY₁
    Z₁ := Matrix.reindex (Equiv.refl _) er Z₁
    X₂ := Matrix.reindex (Equiv.refl _) el S.cutX₂
    Y₂ := Matrix.reindex el (Equiv.refl _) S.cutY₂
    Z₂ := Matrix.reindex (Equiv.refl _) el Z₂
    sourceCutM₁_eq := ?_
    sourceCutM₂_eq := ?_
    X₁_weighted_isometry := ?_
    X₂_isometry := ?_
    Y₁_mul_Z₁ := ?_
    Y₂_mul_Z₂ := ?_ }
  · change sourceCutM₁ (U.blockOp 2) =
      Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) er S.cutX₁ *
        Matrix.reindexLinearEquiv ℂ ℂ er (Equiv.refl _) S.cutY₁
    rw [Matrix.reindexLinearEquiv_mul]
    exact S.sourceCutM₁_eq_cutX₁_mul_cutY₁
  · change sourceCutM₂ (U.blockOp 2) =
      Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) el S.cutX₂ *
        Matrix.reindexLinearEquiv ℂ ℂ el (Equiv.refl _) S.cutY₂
    rw [Matrix.reindexLinearEquiv_mul]
    exact S.sourceCutM₂_eq_cutX₂_mul_cutY₂
  · rw [Matrix.conjTranspose_reindex]
    change Matrix.reindexLinearEquiv ℂ ℂ er (Equiv.refl _) S.cutX₁ᴴ *
        Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) (Equiv.refl _)
          (sourceWeight (α := Fin 2 → α) hU.ρ) *
        Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) er S.cutX₁ = 1
    rw [Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul,
      hU.twoSite_cutX₁_weighted_isometry hsimple, Matrix.reindexLinearEquiv_one]
  · exact Matrix.IsIsometry.reindex S.cutX₂
      (hU.twoSite_cutX₂_isIsometry hsimple) (Equiv.refl _) el
  · change Matrix.reindexLinearEquiv ℂ ℂ er (Equiv.refl _) S.cutY₁ *
      Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) er Z₁ = 1
    rw [Matrix.reindexLinearEquiv_mul, hZ₁, Matrix.reindexLinearEquiv_one]
  · change Matrix.reindexLinearEquiv ℂ ℂ el (Equiv.refl _) S.cutY₂ *
      Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) el Z₂ = 1
    rw [Matrix.reindexLinearEquiv_mul, hZ₂, Matrix.reindexLinearEquiv_one]

/-- The normalized coarse record has the literal four-spin unshifted gate,
with only its canonical rank and physical-pair identifications. Source:
arXiv:1703.09188, `eq:block-twosites`, lines 1237–1249. -/
theorem IsMPUCanonicalFormII.twoSiteSourceFactors_sourceU
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    let er := ((Fintype.equivFin α).prodCongr (Equiv.refl _)).trans
      (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).1.symm))
    let el := ((Equiv.refl _).prodCongr (Fintype.equivFin α)).trans
      (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).2.symm))
    SourceFactors.sourceU (U.blockOp 2) (hU.twoSiteSourceFactors hsimple) =
      Matrix.reindex (Equiv.prodCongr el er)
        (Equiv.prodCongr (finTwoArrowEquiv α).symm (finTwoArrowEquiv α).symm)
        (staircaseMiddle (A := Fin ℓ[U]) (E := Fin r[U])
          (sourceV U hU.ρ hU.ρ_posDef) *
            (sourceU U hU.ρ hU.ρ_posDef ⊗ₖ sourceU U hU.ρ hU.ρ_posDef)) := by
  let S := hU.twoSiteStandardFormData hsimple
  let er := ((Fintype.equivFin α).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).1.symm))
  let el := ((Equiv.refl _).prodCongr (Fintype.equivFin α)).trans
    (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).2.symm))
  change SourceFactors.sourceU (U.blockOp 2) (hU.twoSiteSourceFactors hsimple) =
    Matrix.reindex (Equiv.prodCongr el er)
      (Equiv.prodCongr (finTwoArrowEquiv α).symm (finTwoArrowEquiv α).symm) _
  rw [← S.cutY₂_cutY₁_eq_staircaseMiddle_mul_kronecker]
  apply Matrix.ext
  rintro ⟨l, r⟩ ⟨i, j⟩
  change (∑ β : Fin D, S.cutY₂ (el.symm l) (i, β) * S.cutY₁ (er.symm r) (β, j)) =
    ∑ β : Fin D,
      S.cutY₂ (el.symm l) ((finTwoArrowEquiv α).symm ((finTwoArrowEquiv α) i), β) *
        S.cutY₁ (er.symm r) (β, (finTwoArrowEquiv α).symm ((finTwoArrowEquiv α) j))
  simp only [Equiv.symm_apply_apply]

/-- The normalized coarse record has the literal middle shifted gate on
four original spins. Source: arXiv:1703.09188, `eq:block-twosites`, lines 1237–1249. -/
theorem IsMPUCanonicalFormII.twoSiteSourceFactors_sourceV
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    let er := ((Fintype.equivFin α).prodCongr (Equiv.refl _)).trans
      (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).1.symm))
    let el := ((Equiv.refl _).prodCongr (Fintype.equivFin α)).trans
      (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).2.symm))
    SourceFactors.sourceV (U.blockOp 2) (hU.twoSiteSourceFactors hsimple) =
      Matrix.reindex (Equiv.prodCongr (finTwoArrowEquiv α).symm (finTwoArrowEquiv α).symm)
        (Equiv.prodCongr er el)
        (staircaseMiddle (A := α) (E := α) (sourceV U hU.ρ hU.ρ_posDef)) := by
  let S := hU.twoSiteStandardFormData hsimple
  let er := ((Fintype.equivFin α).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).1.symm))
  let el := ((Equiv.refl _).prodCongr (Fintype.equivFin α)).trans
    (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).2.symm))
  change SourceFactors.sourceV (U.blockOp 2) (hU.twoSiteSourceFactors hsimple) =
    Matrix.reindex (Equiv.prodCongr (finTwoArrowEquiv α).symm (finTwoArrowEquiv α).symm)
      (Equiv.prodCongr er el) _
  rw [← S.cutX₁_cutX₂_eq_staircaseMiddle]
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨r, l⟩
  change (∑ β : Fin D, S.cutX₁ (i, β) (er.symm r) * S.cutX₂ (β, j) (el.symm l)) =
    ∑ β : Fin D,
      S.cutX₁ ((finTwoArrowEquiv α).symm ((finTwoArrowEquiv α) i), β) (er.symm r) *
        S.cutX₂ (β, (finTwoArrowEquiv α).symm ((finTwoArrowEquiv α) j)) (el.symm l)
  simp only [Equiv.symm_apply_apply]

/-- Adjoint symmetry at the even lengths of the actual standard-form tensor
forces the original source ranks to equal the original physical dimension.
The virtual sign from the even-family comparison does not change cut ranks;
no further blocking is used. Source: arXiv:1703.09188, the zero-index
observation and `PropChiral`, lines 1201–1252. -/
theorem IsMPUCanonicalFormII.sourceRanks_eq_phys_of_standardForm_even_mpo_eq_adjoint
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    r[U] = Fintype.card α ∧ ℓ[U] = Fintype.card α := by
  let W := U.blockOp 2
  have hW : IsMPUCanonicalFormII W := hU.blockOp 2 (by decide)
  have hEq : ∀ N : ℕ, 1 < N → Even N →
      mpo W N = mpo (MPOTensor.physicalAdjointTensor W) N :=
    fun N hN heven ↦ (hTR N hN heven).trans (mpo_physicalAdjointTensor_eq_conjTranspose W N).symm
  have hsame := hW.source_ranks_eq_of_mpo_eq_even hW.physicalAdjointTensor hEq
  have hbalanced : ℓ[W] = r[W] := by
    simpa only [rightRank_physicalAdjointTensor] using hsame.1
  obtain ⟨hr, hl⟩ := hU.twoSite_sourceRanks hsimple
  have hcard_ne : Fintype.card α ≠ 0 := (Fintype.card_pos_iff.mpr hU.nonempty_phys).ne'
  have hrℓ : r[U] = ℓ[U] := by
    apply mul_left_cancel₀ hcard_ne
    calc
      Fintype.card α * r[U] = r[W] := hr.symm
      _ = ℓ[W] := hbalanced.symm
      _ = Fintype.card α * ℓ[U] := hl.trans (Nat.mul_comm _ _)
  have hprod := (hU.isMPUSimple_tfae.out 1 2).mp hsimple
  rw [hrℓ] at hprod
  have hℓ : ℓ[U] = Fintype.card α :=
    (mul_self_inj (Nat.zero_le _) (Nat.zero_le _)).mp hprod
  exact ⟨hrℓ.trans hℓ, hℓ⟩

/-- The actual adjoint coarse record, with every normalization, simplicity
and square-rank condition derived from the simple canonical source and its
adjoint invariance at even standard-form lengths. No local certificate or
normalization is an input. Source: arXiv:1703.09188,
`eq:block-twosites` in the proof of `PropChiral`, lines 1237–1252. -/
noncomputable def IsMPUCanonicalFormII.twoSiteSourceFactors_physicalAdjoint
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    SourceFactors (MPOTensor.physicalAdjointTensor (U.blockOp 2)) hU.ρ := by
  obtain ⟨hr, hl⟩ := hU.sourceRanks_eq_phys_of_standardForm_even_mpo_eq_adjoint hsimple hTR
  obtain ⟨hrB, hlB⟩ := hU.twoSite_sourceRanks hsimple
  have hcard2 : Fintype.card (Fin 2 → α) = Fintype.card α * Fintype.card α := by
    simp [sq]
  have hrank : r[U.blockOp 2] = Fintype.card (Fin 2 → α) := by
    rw [hrB, hr, hcard2]
  have hlank : ℓ[U.blockOp 2] = Fintype.card (Fin 2 → α) := by
    rw [hlB, hl, hcard2]
  exact SourceFactors.physicalAdjoint (hU.blockOp 2 (by decide))
    (hU.isMPUSimple_blockOp_two hsimple) (hU.twoSiteSourceFactors hsimple) hrank hlank

end MPOTensor
