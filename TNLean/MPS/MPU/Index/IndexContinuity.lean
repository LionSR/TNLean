/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Index.Index
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.Operator.Product.BlockOp
import QICLean.Analysis.Topology.MatrixRankClosed

/-!
# Constancy of the MPU index along canonical-form-II paths

For a continuous path of fixed physical and bond dimensions whose tensors
each have canonical-form-II data, the common block of length `D ^ 4` is
simple. Its two source ranks are lower semicontinuous and have the same
positive product at every point. Both ranks, and hence the index, are
constant along the path. No continuous choice of canonical data is required.

**Scope restriction (canonical-form-II paths):** Proposition IV.5 of the
source allows the path to leave canonical form and compares ranks of reduced
representatives. The results here apply to the tensors of the path themselves
under a canonical-form-II hypothesis at each point. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. The unrestricted
proposition is proved in `TNLean.MPS.MPU.GeneralIndexContinuity` from the
general fixed-product constancy theorem `sourceRanks_const_of_fixed_product`
stated here.

## References

Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188,
Proposition `prop:continuity-index`, lines 733--818.
-/

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

omit [Fintype α] in
private theorem continuous_sourceCutM₁ :
    Continuous (sourceCutM₁ : MPTensor (α × α) (Fin D) →
      Matrix (α × Fin D) (Fin D × α) ℂ) := by
  unfold sourceCutM₁
  fun_prop

omit [Fintype α] in
private theorem continuous_sourceCutM₂ :
    Continuous (sourceCutM₂ : MPTensor (α × α) (Fin D) →
      Matrix (Fin D × α) (α × Fin D) ℂ) := by
  unfold sourceCutM₂
  fun_prop

/-- The right source rank is lower semicontinuous along a continuous family of
tensors. Source: arXiv:1703.09188, Proposition `prop:continuity-index`,
lines 813--814. -/
theorem lowerSemicontinuous_rightRank
    {X : Type*} [TopologicalSpace X] {V : X → MPTensor (α × α) (Fin D)} (hV : Continuous V) :
    LowerSemicontinuous (fun x => r[V x]) := by
  change LowerSemicontinuous (fun x => (sourceCutM₁ (V x)).rank)
  exact (continuous_sourceCutM₁.comp hV).lowerSemicontinuous_matrix_rank

/-- The left source rank is lower semicontinuous along a continuous family of
tensors. Source: arXiv:1703.09188, Proposition `prop:continuity-index`,
lines 813--814. -/
theorem lowerSemicontinuous_leftRank
    {X : Type*} [TopologicalSpace X] {V : X → MPTensor (α × α) (Fin D)} (hV : Continuous V) :
    LowerSemicontinuous (fun x => ℓ[V x]) := by
  change LowerSemicontinuous (fun x => (sourceCutM₂ (V x)).rank)
  exact (continuous_sourceCutM₂.comp hV).lowerSemicontinuous_matrix_rank

/-- A continuous path of tensors has constant source ranks when their product
is a fixed positive number. Source: arXiv:1703.09188,
Proposition `prop:continuity-index`, lines 813--818. -/
theorem sourceRanks_const_of_fixed_product
    {V : unitInterval → MPTensor (α × α) (Fin D)} (hV : Continuous V)
    (c : ℕ) (hc : 0 < c) (hprod : ∀ x, r[V x] * ℓ[V x] = c)
    (x y : unitInterval) :
    r[V x] = r[V y] ∧ ℓ[V x] = ℓ[V y] :=
  unitInterval_eq_of_lowerSemicontinuous_nat_mul_eq
    (lowerSemicontinuous_rightRank hV) (lowerSemicontinuous_leftRank hV) hc hprod x y

/-- A continuous path of blocked tensors has constant source ranks when their
product is a fixed positive number. Source: arXiv:1703.09188,
Proposition `prop:continuity-index`, lines 809--818. -/
theorem sourceRanks_blockOp_const_of_fixed_product
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W)
    (k c : ℕ) (hc : 0 < c)
    (hprod : ∀ x, r[(W x).blockOp k] * ℓ[(W x).blockOp k] = c)
    (x y : unitInterval) :
    r[(W x).blockOp k] = r[(W y).blockOp k] ∧
      ℓ[(W x).blockOp k] = ℓ[(W y).blockOp k] :=
  sourceRanks_const_of_fixed_product (hW.blockOp k) c hc hprod x y

/-- The source ranks of the common simple block of length `D ^ 4` are
constant along a continuous path of canonical-form-II tensors.
Source: arXiv:1703.09188, Proposition `prop:continuity-index`, lines 739--818.
The source does not require the path itself to remain in canonical form. -/
theorem IsMPUCanonicalFormII.sourceRanks_blockOp_pow_four_const [DecidableEq α]
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W)
    (hCFII : ∀ x, IsMPUCanonicalFormII (W x))
    (x y : unitInterval) :
    r[(W x).blockOp (D ^ 4)] = r[(W y).blockOp (D ^ 4)] ∧
      ℓ[(W x).blockOp (D ^ 4)] = ℓ[(W y).blockOp (D ^ 4)] := by
  have := (hCFII 0).nonempty_phys
  have := (hCFII 0).neZero_bond
  exact sourceRanks_blockOp_const_of_fixed_product hW (D ^ 4)
    (Fintype.card α ^ (2 * (D ^ 4))) (Nat.pow_pos (Fintype.card_pos (α := α)))
    (fun z => (hCFII z).rightRank_mul_leftRank_blockOp
      (Nat.pow_pos (NeZero.pos D))
      ((hCFII z).isMPU.blockOp_pow_four_isMPUSimple)) x y

/-- The MPU index is constant along a continuous path of canonical-form-II
tensors of fixed physical and bond dimensions. Source: arXiv:1703.09188,
Proposition `prop:continuity-index`, lines 739--818, specialized to a path
already in canonical form II. -/
theorem IsMPUCanonicalFormII.index_const_of_continuous [DecidableEq α]
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W)
    (hCFII : ∀ x, IsMPUCanonicalFormII (W x))
    (x y : unitInterval) : (hCFII x).index = (hCFII y).index := by
  have := (hCFII 0).nonempty_phys
  have := (hCFII 0).neZero_bond
  have hk : 0 < D ^ 4 := Nat.pow_pos (NeZero.pos D)
  have hSx : IsMPUSimple ((W x).blockOp (D ^ 4)) :=
    (hCFII x).isMPU.blockOp_pow_four_isMPUSimple
  have hSy : IsMPUSimple ((W y).blockOp (D ^ 4)) :=
    (hCFII y).isMPU.blockOp_pow_four_isMPUSimple
  rw [(hCFII x).index_eq_logb_of_isMPUSimple_blockOp hk hSx,
    (hCFII y).index_eq_logb_of_isMPUSimple_blockOp hk hSy]
  obtain ⟨hr, hℓ⟩ :=
    IsMPUCanonicalFormII.sourceRanks_blockOp_pow_four_const hW hCFII x y
  rw [hr, hℓ]

end MPOTensor
