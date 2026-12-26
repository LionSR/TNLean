/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ViableSet.Basic
public import QICLean.ManyBody.Entropy.Cut.RegionalRightContraction

/-!
# Cut decompositions with bounded left-factor bonds

One operator with simultaneous cut-rank bounds admits a product decomposition at any
chosen cut whose left factors retain those bounds at every earlier cut. The factors are
the named `cutLeftFactor` and `cutRightFactor`, the right contractions of the cut
operator along chosen linear functionals on its right operator-block span. No matrix
product presentation or prescribed family of suitable factors is assumed.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, Claim
`c:errorreduction`, decomposition `e:decomp`, lines 584--591.
-/

@[expose] public section

open Matrix
open scoped Kronecker
open ManyBody (interval interval_mono mem_interval)

namespace TNLean.MPS.AreaLaw

/-- Internal cut ranks of a left operator agree in the chain and regional coordinates.
LVV13, `algo53.tex`, the internal bond assertion in Claim `c:errorreduction`, line 591. -/
theorem operatorSchmidtRank_cutOperator_leftConfigOfFin {L q i k : ℕ}
    (hi : i ≤ L) (hk : k ≤ i) (A : LeftBlockMatrix L q i) :
    operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
      (A.submatrix leftConfigOfFin leftConfigOfFin)) =
    operatorSchmidtRank (A.reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) hk))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) hk))) := by
  classical
  let eL : {v : Fin i // v ∈ interval i 0 k} ≃ {v : Fin L // v ∈ interval L 0 k} :=
    { toFun := fun v ↦ ⟨⟨v.val.val, lt_of_lt_of_le v.val.isLt hi⟩,
        mem_interval.mpr ((mem_interval (L := i)).mp v.property)⟩
      invFun := fun v ↦ ⟨⟨v.val.val, lt_of_lt_of_le (mem_interval.mp v.property).2 hk⟩,
        mem_interval.mpr ((mem_interval (L := L)).mp v.property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eR : {v : Fin i // v ∉ interval i 0 k} ≃
      {v : Fin L // v ∈ interval L 0 i \ interval L 0 k} :=
    { toFun := fun v ↦ ⟨⟨v.val.val, lt_of_lt_of_le v.val.isLt hi⟩,
        Finset.mem_sdiff.mpr ⟨mem_interval.mpr ⟨Nat.zero_le _, v.val.isLt⟩,
          fun h ↦ v.property (mem_interval.mpr ((mem_interval (L := L)).mp h))⟩⟩
      invFun := fun v ↦ ⟨⟨v.val.val, (mem_interval.mp (Finset.mem_sdiff.mp v.property).1).2⟩,
        fun h ↦ (Finset.mem_sdiff.mp v.property).2
          (mem_interval.mpr ((mem_interval (L := i)).mp h))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let fL := eL.arrowCongr (Equiv.refl (Fin q))
  let fR := eR.arrowCongr (Equiv.refl (Fin q))
  let e := ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (L := L) (le_refl 0) hk)
  let c := ManyBody.cutEquiv (fun _ ↦ Fin q) (interval i 0 k)
  have hcoord : (leftConfigOfFinEquiv hi).trans e = c.trans (fL.prodCongr fR) := by
    ext x <;> rfl
  have hinv (x) : leftConfigOfFin (c.symm ((fL.prodCongr fR).symm x)) = e.symm x := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change ((leftConfigOfFinEquiv hi).trans e)
      (c.symm ((fL.prodCongr fR).symm x)) = x
    rw [hcoord, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (fL.prodCongr fR).apply_symm_apply x
  have hmat : (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
      (A.submatrix leftConfigOfFin leftConfigOfFin)).reindex
      (fL.prodCongr fR) (fL.prodCongr fR) = A.reindex e e := by
    ext x y
    change A (leftConfigOfFin (c.symm ((fL.prodCongr fR).symm x)))
      (leftConfigOfFin (c.symm ((fL.prodCongr fR).symm y))) = A (e.symm x) (e.symm y)
    rw [hinv, hinv]
  rw [← hmat]
  exact (operatorSchmidtRank_reindex_prodCongr _ fL fR).symm

/-- The chosen linear functionals on the right operator-block span of an operator at the
cut after `i` sites; the right contractions along them are the left factors of a shortest
cut decomposition. LVV13, `algo53.tex`, `e:decomp`, lines 584--591. -/
noncomputable def cutDecompositionFunctional {L q i : ℕ}
    (K : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (j : Fin (operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K))) :
    Matrix ((v : {v : Fin L // v ∉ interval L 0 i}) → Fin q)
      ((v : {v : Fin L // v ∉ interval L 0 i}) → Fin q) ℂ →ₗ[ℂ] ℂ :=
  Classical.choose (exists_operatorRightContraction_decomposition
    (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K)) j

/-- **The left factors of the chosen cut decomposition** of an operator at the cut after
`i` sites: the right contractions of the cut operator along the chosen functionals.
LVV13, `algo53.tex`, `e:decomp`, lines 584--591. -/
noncomputable def cutLeftFactor {L q i : ℕ} (K : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (j : Fin (operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K))) :
    LeftBlockMatrix L q i :=
  operatorRightContraction (cutDecompositionFunctional K j)
    (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K)

/-- The right factors of the chosen cut decomposition. -/
noncomputable def cutRightFactor {L q i : ℕ} (K : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (j : Fin (operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K))) :
    Matrix ((v : {v : Fin L // v ∉ interval L 0 i}) → Fin q)
      ((v : {v : Fin L // v ∉ interval L 0 i}) → Fin q) ℂ :=
  Classical.choose (Classical.choose_spec (exists_operatorRightContraction_decomposition
    (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K))) j

/-- The chosen factors decompose the cut operator. -/
theorem cutOperator_eq_sum_cutLeftFactor_kronecker {L q i : ℕ}
    (K : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K =
      ∑ j, cutLeftFactor K j ⊗ₖ cutRightFactor K j :=
  Classical.choose_spec (Classical.choose_spec (exists_operatorRightContraction_decomposition
    (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K)))

/-- Every chosen left factor retains a simultaneous global cut-rank bound at its internal
cuts. LVV13, `algo53.tex`, the internal bond assertion in Claim `c:errorreduction`,
line 591. -/
theorem operatorSchmidtRank_cutLeftFactor_le {L q i R : ℕ} (hi : i ≤ L)
    (K : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hK : ∀ k : ℕ, operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k) K) ≤ R)
    (j : Fin (operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K)))
    (k : ℕ) (hki : k < i) :
    operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
      ((cutLeftFactor K j).submatrix leftConfigOfFin leftConfigOfFin)) ≤ R := by
  classical
  rw [operatorSchmidtRank_cutOperator_leftConfigOfFin hi hki.le]
  exact (Entropy.operatorSchmidtRank_rightContraction_subset_le
    (interval_mono (le_refl 0) hki.le) K (cutDecompositionFunctional K j)).trans (hK k)

/-- A simultaneous global cut-rank bound gives a shortest decomposition at the chosen
cut, and every left factor retains the same bound at its internal cuts: the existence
form of the chosen factors `cutLeftFactor` and `cutRightFactor`. The all-cuts hypothesis
includes endpoints and therefore also covers chains of length at most one and the bound
zero. LVV13, `algo53.tex`, `e:decomp`, lines 584--591. -/
theorem exists_cutDecomposition_of_operatorSchmidtRank_le {L q i R : ℕ}
    (hi : i ≤ L) (K : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hK : ∀ k : ℕ, operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k) K) ≤ R) :
    ∃ (N : ℕ) (A : Fin N → LeftBlockMatrix L q i)
      (B : Fin N → Matrix ((v : {v : Fin L // v ∉ interval L 0 i}) → Fin q)
        ((v : {v : Fin L // v ∉ interval L 0 i}) → Fin q) ℂ),
      N ≤ R ∧ ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) K =
        ∑ j, A j ⊗ₖ B j ∧
      ∀ j k, 0 < k → k < i → operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
          ((A j).submatrix leftConfigOfFin leftConfigOfFin)) ≤ R :=
  ⟨_, cutLeftFactor K, cutRightFactor K, hK i, cutOperator_eq_sum_cutLeftFactor_kronecker K,
    fun j k _ hki ↦ operatorSchmidtRank_cutLeftFactor_le hi K hK j k hki⟩

end TNLean.MPS.AreaLaw
