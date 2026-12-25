/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TNLean.MPS.MPU.Equivalence.Equivalence
public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
public import QICLean.Algebra.Kronecker.PiKronecker
import TNLean.MPS.MPU.Symmetry.Phases.SameMPOSetReduction
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
import QICLean.Analysis.Topology.OrthogonalGroupJoined
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# Case I even-rank sign-flip path under complex conjugation

Builds the shared MPO sandwich and conjugated-diagonal commutator toolkit together with the
bond-`ℓ²` real unitary commutator path (`exists_caseISignFlipPath`) that flips both signs
`(det u, det v) ↦ (-det u, -det v)` in Case I (real two-site standard forms) whenever `r` is even
(`caseISignFlip_strictlyEquivalent`).
See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

section SandwichAndCommutatorToolkit

variable {α β : Type*}

/-- Right-multiplying the bra physical index of an MPO tensor by `P` multiplies every periodic MPO
by the sitewise tensor power `P^{\otimes N}`. -/
theorem mpo_braRightMul_piKronecker [Fintype β] {D : ℕ}
    (T : MPTensor (β × β) (Fin D)) (P : Matrix β β ℂ) (N : ℕ) :
    mpo (braRightMul T P) N = mpo T N * Matrix.piKronecker (fun _ : Fin N ↦ P) := by
  have hev : ∀ (A : MPTensor (β × β) (Fin D)) (is js : List β), is.length = js.length →
      evalWord (fun (i, j) ↦ A (j, i)) is js = evalWord A js is := by
    intro A is; induction is with
    | nil => intro js h; cases js <;> simp_all [evalWord]
    | cons i is ih => intro js h; cases js with
      | nil => simp at h | cons j js => simp [evalWord_cons, ih js (by simpa using h)]
  have hTr (A : MPTensor (β × β) (Fin D)) : mpo (fun (i, j) ↦ A (j, i)) N = (mpo A N)ᵀ := by
    ext σ τ; simp only [mpo_apply, mpoMatrixEntry, Matrix.transpose_apply]; rw [hev A _ _ (by simp)]
  have heq : braRightMul T P = fun (i, j) ↦ ketLeftMul (fun (a, b) ↦ T (b, a)) Pᵀ (j, i) := by
    funext ⟨i, j⟩; simp [braRightMul, ketLeftMul]
  rw [heq, hTr, mpo_ketLeftMul, hTr, Matrix.transpose_mul, Matrix.transpose_transpose]; congr 1

/-- Continuity of the MPO product tensor `mulTensor`. -/
theorem continuous_mulTensor [Fintype β] {T : Type*} [TopologicalSpace T] {D₁ D₂ : ℕ}
    {A : T → MPTensor (β × β) (Fin D₁)} {B : T → MPTensor (β × β) (Fin D₂)}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun t ↦ mulTensor (A t) (B t) :=
  continuous_pi fun ⟨i, k⟩ ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ by
    simp only [mulTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    fun_prop

/-- Nearest-neighbor diagonal MPO tensor of bond dimension `D`: site `x` reads `idx (σ x)` on its
left bond, emits weight `w (σ x) b` on its right bond `b`, and leaves the physical index diagonal.
-/
def diagBondTensor [DecidableEq β] {D : ℕ} (idx : β → Fin D) (w : β → Fin D → ℂ) :
    MPTensor (β × β) (Fin D) :=
  fun (u, v) a b ↦ if u = v ∧ idx u = a then w u b else 0

/-- At every positive chain length `N`, `diagBondTensor idx w` generates the diagonal operator
whose `σ`-entry is the cyclic nearest-neighbor product `∏ x, w (σ x) (idx (σ (x + 1)))`. -/
theorem mpo_diagBondTensor [DecidableEq β] {D : ℕ} (idx : β → Fin D) (w : β → Fin D → ℂ)
    (N : ℕ) [NeZero N] :
    mpo (diagBondTensor idx w) N = Matrix.diagonal fun σ : Fin N → β ↦
      ∏ x : Fin N, w (σ x) (idx (σ (x + 1))) := by
  ext σ τ; rw [mpo_apply, mpoMatrixEntry, evalWord_ofFn, ← MPSTensor.evalWord_ofFn_eq_prod,
    MPSTensor.trace_evalWord_eq_sum_cyclic, Matrix.diagonal_apply]
  by_cases hστ : σ = τ
  · subst hστ
    rw [ite_eq_left rfl, Fintype.sum_eq_single (fun x ↦ idx (σ x)) (fun g hg ↦ ?_)]
    · exact Finset.prod_congr rfl fun x _ ↦ by simp [diagBondTensor]
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hg
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [diagBondTensor, Ne.symm hx])
  · rw [ite_eq_right hστ]; obtain ⟨x, hx⟩ := Function.ne_iff.mp hστ
    refine Finset.sum_eq_zero fun g _ ↦ Finset.prod_eq_zero (Finset.mem_univ x) ?_
    dsimp only [diagBondTensor]; exact ite_eq_right fun h ↦ hx h.1

/-- Sandwich tensor inserting a middle MPO `Z` between the shifted layer `v` and the unshifted
layer `u` of a two-site standard form. -/
noncomputable def twoSiteSandwich [Fintype α] [DecidableEq α] {ℓ r E : ℕ}
    (e : Fin ℓ × Fin r ≃ α × α) (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (Z : MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin E)) :
    MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin (Fintype.card α * r * E)) :=
  mulTensor (standardFormTensorOfGates (Matrix.reindex (Equiv.refl _) e 1) v)
    (braRightMul (reindexPhysical ((finTwoArrowEquiv α).trans e.symm) Z)
      (Matrix.reindex (finTwoArrowEquiv α).symm (finTwoArrowEquiv α).symm (u.submatrix e.symm id)))

/-- Continuity of `twoSiteSandwich` in the shifted gate `v` and middle MPO `Z`. -/
theorem continuous_twoSiteSandwich [Fintype α] [DecidableEq α] {T : Type*} [TopologicalSpace T]
    {ℓ r E : ℕ} (e : Fin ℓ × Fin r ≃ α × α) (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    {v : T → Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    {Z : T → MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin E)}
    (hv : Continuous v) (hZ : Continuous Z) :
    Continuous fun t ↦ twoSiteSandwich e u (v t) (Z t) :=
  continuous_mulTensor (continuous_standardFormTensorOfGates continuous_const hv)
    (by unfold braRightMul reindexPhysical; fun_prop)

/-- Periodic operator generated by `twoSiteSandwich e u v Z`: under the two-site pairing
equivalence it equals `twoSiteShiftedLayer v * mpo Z N * twoSiteUnshiftedLayer u`. -/
theorem mpo_twoSiteSandwich [Fintype α] [DecidableEq α] [Nonempty α] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]
    {E N : ℕ} [NeZero N] (e : Fin ℓ × Fin r ≃ α × α)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hv : v.IsUnitaryBetween) (Z : MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin E)) :
    Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
        (mpo (twoSiteSandwich e u v Z) N) =
      twoSiteShiftedLayer (N := N) v * mpo Z N * twoSiteUnshiftedLayer (N := N) u := by
  let re : (Fin 2 → α) ≃ Fin ℓ × Fin r := (finTwoArrowEquiv α).trans e.symm
  let eN : (Fin N → Fin ℓ × Fin r) ≃ (Fin N → α × α) := Equiv.arrowCongr (Equiv.refl (Fin N)) e
  have hpu : (Matrix.reindex (Equiv.refl _) e (1 : Matrix (Fin ℓ × Fin r) _ ℂ)).IsUnitaryBetween :=
    Matrix.isUnitaryBetween_one.reindex _ (Equiv.refl _) e
  have hU0 : twoSiteUnshiftedLayer (N := N) (Matrix.reindex (Equiv.refl _) e 1) =
      Matrix.reindex (Equiv.refl _) eN (1 : Matrix (Fin N → Fin ℓ × Fin r) _ ℂ) := by
    ext x y; simp [twoSiteUnshiftedLayer, Matrix.reindex_apply, Matrix.one_apply, eN,
      Finset.prod_boole, funext_iff]
  have hre : Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
      (mpo (reindexPhysical re Z) N) = Matrix.reindex eN eN (mpo Z N) := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, twoSitePairConfigEquiv, re,
      eN, mpo_reindexPhysical, mpo_apply, reindexPhysicalConfigEquiv, Equiv.symm_symm]
    congr 1
  have hright : Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
      (Matrix.piKronecker fun _ : Fin N ↦ Matrix.reindex (finTwoArrowEquiv α).symm
        (finTwoArrowEquiv α).symm (u.submatrix e.symm id)) =
      Matrix.reindex eN (Equiv.refl _) (twoSiteUnshiftedLayer (N := N) u) := by
    ext i j; simp [Matrix.reindex_apply, Matrix.piKronecker_apply, twoSitePairConfigEquiv,
      twoSiteUnshiftedLayer, eN]
  rw [twoSiteSandwich, mpo_mulTensor, mpo_braRightMul_piKronecker, Matrix.reindex_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ (twoSitePairConfigEquiv α N) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (twoSitePairConfigEquiv α N) _]
  change Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
      (mpo (standardFormTensorOfGates (Matrix.reindex (Equiv.refl _) e 1) v) N) *
    (Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
      (mpo (reindexPhysical re Z) N) *
      Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
        (Matrix.piKronecker fun _ : Fin N ↦ Matrix.reindex (finTwoArrowEquiv α).symm
          (finTwoArrowEquiv α).symm (u.submatrix e.symm id))) = _
  rw [mpo_standardFormTensorOfGates _ v hpu hv N, hU0, hre, hright, Matrix.mul_assoc,
    Matrix.mul_assoc]; congr 1
  ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single (eN i) (fun k hk ↦ by
    simp [show i ≠ eN.symm k from fun h ↦ hk (by simp [h])])]
  simp only [Equiv.symm_apply_apply, ↓reduceIte, one_mul]; rw [← Equiv.sum_comp eN]; simp

/-- When `u, v` are real unitaries and `Z` generates a real unitary MPO at every positive length,
`twoSiteSandwich e u v Z` is a conjugation-invariant MPU. -/
theorem isMPU_and_isInv_twoSiteSandwich [Fintype α] [DecidableEq α] [Nonempty α]
    {ℓ r : ℕ} [NeZero ℓ] [NeZero r] {E : ℕ} (e : Fin ℓ × Fin r ≃ α × α)
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    {Z : MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin E)}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (hur : u.map (starRingEnd ℂ) = u) (hvr : v.map (starRingEnd ℂ) = v)
    (hZ : ∀ N : ℕ, 0 < N → mpo Z N ∈ Matrix.unitaryGroup _ ℂ ∧
      (mpo Z N).map (starRingEnd ℂ) = mpo Z N) :
    IsMPU (twoSiteSandwich e u v Z) ∧
      IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → α)) (twoSiteSandwich e u v Z) := by
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · have : NeZero N := ⟨by omega⟩
    rw [← Matrix.isUnitaryBetween_iff_mem_unitaryGroup]
    have h1 := ((twoSiteShiftedLayer_isUnitaryBetween (N := N) v hv).mul _ _
      ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr (hZ N (by omega)).1)).mul _ _
      (twoSiteUnshiftedLayer_isUnitaryBetween u hu)
    rw [← mpo_twoSiteSandwich e u v hv Z] at h1
    simpa [Matrix.reindex_apply] using h1.reindex _
      (twoSitePairConfigEquiv α N) (twoSitePairConfigEquiv α N)
  · have : NeZero N := ⟨hN.ne'⟩
    change (mpo (twoSiteSandwich e u v Z) N).map (starRingEnd ℂ) = mpo (twoSiteSandwich e u v Z) N
    apply (Matrix.reindex (twoSitePairConfigEquiv α N).symm
      (twoSitePairConfigEquiv α N).symm).injective
    change (Matrix.reindex (twoSitePairConfigEquiv α N).symm (twoSitePairConfigEquiv α N).symm
      (mpo (twoSiteSandwich e u v Z) N)).map (starRingEnd ℂ) = _
    rw [mpo_twoSiteSandwich e u v hv Z, Matrix.map_mul, Matrix.map_mul, (hZ N hN).2]
    congr 1
    · congr 1; ext σ τ; simp only [Matrix.map_apply, twoSiteShiftedLayer, map_prod]
      exact Finset.prod_congr rfl fun x _ ↦ congrFun (congrFun hvr _) _
    · ext σ τ; simp only [Matrix.map_apply, twoSiteUnshiftedLayer, map_prod]
      exact Finset.prod_congr rfl fun x _ ↦ congrFun (congrFun hur _) _

private theorem piKronecker_map_star_self (M : Matrix β β ℂ) (hMr : M.map (starRingEnd ℂ) = M)
    (N : ℕ) : (Matrix.piKronecker fun _ : Fin N ↦ M).map (starRingEnd ℂ) =
      Matrix.piKronecker fun _ : Fin N ↦ M := by
  ext σ τ; simp only [Matrix.map_apply, Matrix.piKronecker_apply, map_prod]
  exact Finset.prod_congr rfl fun x _ ↦ congrFun (congrFun hMr (σ x)) (τ x)

/-- Conjugating a diagonal operator on `Fin N → β` by the sitewise tensor power of a permutation
matrix `P_π` yields the diagonal operator with entries `d (π ∘ σ)`. -/
theorem piKronecker_perm_conj_diag [Fintype β] [DecidableEq β] {N : ℕ} (π : Equiv.Perm β)
    (d : (Fin N → β) → ℂ) :
    (Matrix.piKronecker fun _ : Fin N ↦ Equiv.Perm.permMatrix ℂ π) * Matrix.diagonal d *
        (Matrix.piKronecker fun _ : Fin N ↦ Equiv.Perm.permMatrix ℂ π)ᴴ =
      Matrix.diagonal fun σ ↦ d (π ∘ σ) := by
  have hP (σ τ : Fin N → β) : (Matrix.piKronecker fun _ : Fin N ↦ Equiv.Perm.permMatrix ℂ π) σ τ =
      if (π ∘ σ) = τ then 1 else 0 := by
    simp only [Matrix.piKronecker_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Finset.prod_boole]
    congr 1; exact propext ⟨fun h ↦ funext fun x ↦ (h x (Finset.mem_univ x)),
      fun h x _ ↦ by rw [← h]; rfl⟩
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hP,
    apply_ite star, star_one, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  by_cases h : σ = τ
  · subst h; simp
  · simp [h, show π ∘ σ ≠ π ∘ τ from fun h' ↦ h (funext fun x ↦ π.injective (congrFun h' x))]

/-- Cyclic regrouping equivalence pairing the right bond of site `x` with the left bond of site
`x + 1`. -/
def shiftPair {ℓ r N : ℕ} [NeZero N] :
    (Fin N → Fin ℓ × Fin r) ≃ (Fin N → Fin r × Fin ℓ) where
  toFun σ x := ((σ x).2, (σ (x + 1)).1)
  invFun τ x := ((τ (x - 1)).2, (τ x).1)
  left_inv σ := funext fun x ↦ Prod.ext (by simp) rfl
  right_inv τ := funext fun x ↦ Prod.ext rfl (by simp)

/-- Right-multiplying the shifted gate `v` by `A` factors out the shifted tensor power of `A` on
the right of `twoSiteShiftedLayer v`. -/
theorem twoSiteShiftedLayer_mul_gen {ℓ r N : ℕ} [NeZero ℓ] [NeZero r] [NeZero N]
    (v v' : Matrix (α × α) (Fin r × Fin ℓ) ℂ) (A : Matrix (Fin r × Fin ℓ) (Fin r × Fin ℓ) ℂ)
    (hv' : ∀ i k, v' i k = ∑ j, v i j * A j k) :
    twoSiteShiftedLayer (N := N) v' = twoSiteShiftedLayer (N := N) v *
      Matrix.reindex shiftPair.symm shiftPair.symm (Matrix.piKronecker fun _ : Fin N ↦ A) := by
  ext i h; rw [Matrix.mul_apply, ← Equiv.sum_comp (shiftPair (ℓ := ℓ) (r := r) (N := N)).symm]
  simp only [twoSiteShiftedLayer, hv', Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.piKronecker_apply, shiftPair, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    add_sub_cancel_right, Prod.mk.eta, ← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- Left-multiplying the unshifted gate `u` by `B` factors out `B^{\otimes N}` on the left of
`twoSiteUnshiftedLayer u`. -/
theorem twoSiteUnshiftedLayer_mul_gen {ℓ r N : ℕ} [NeZero ℓ] [NeZero r] [NeZero N]
    (u u' : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (B : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ)
    (hu' : ∀ i j, u' i j = ∑ k, B i k * u k j) :
    twoSiteUnshiftedLayer (N := N) u' =
      (Matrix.piKronecker fun _ : Fin N ↦ B) * twoSiteUnshiftedLayer (N := N) u := by
  ext i j; simp only [Matrix.mul_apply, twoSiteUnshiftedLayer, hu', Matrix.piKronecker_apply,
    ← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- If `A` and `B` generate real unitary MPOs and `M` is a real unitary site matrix, then the
commutator-shaped product `A M^{\otimes N} B (M^\dagger)^{\otimes N}` is a real unitary MPO. -/
theorem commutator_mpo_real_unitary [Fintype β] [DecidableEq β] {D : ℕ}
    (A B : MPTensor (β × β) (Fin D)) (M : Matrix β β ℂ) (N : ℕ) [NeZero N]
    (hA : mpo A N ∈ Matrix.unitaryGroup _ ℂ ∧ (mpo A N).map (starRingEnd ℂ) = mpo A N)
    (hB : mpo B N ∈ Matrix.unitaryGroup _ ℂ ∧ (mpo B N).map (starRingEnd ℂ) = mpo B N)
    (hMu : M.IsUnitaryBetween) (hMr : M.map (starRingEnd ℂ) = M) :
    mpo (mulTensor (braRightMul A M) (braRightMul B Mᴴ)) N ∈ Matrix.unitaryGroup _ ℂ ∧
    (mpo (mulTensor (braRightMul A M) (braRightMul B Mᴴ)) N).map (starRingEnd ℂ) =
      mpo (mulTensor (braRightMul A M) (braRightMul B Mᴴ)) N := by
  rw [mpo_mulTensor, mpo_braRightMul_piKronecker, mpo_braRightMul_piKronecker]
  have hMH : Mᴴ.IsUnitaryBetween :=
    ⟨by unfold Matrix.IsIsometry; rw [Matrix.conjTranspose_conjTranspose]; exact hMu.2,
     by unfold Matrix.IsCoisometry; rw [Matrix.conjTranspose_conjTranspose]; exact hMu.1⟩
  have hMHr : Mᴴ.map (starRingEnd ℂ) = Mᴴ := by
    ext i j; simp only [Matrix.map_apply, Matrix.conjTranspose_apply, ← RCLike.star_def, star_star]
    exact (congrFun (congrFun hMr j) i).symm
  exact ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hA.1
      ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
        (Matrix.IsUnitaryBetween.piKronecker fun _ : Fin N ↦ hMu)))
      (Submonoid.mul_mem _ hB.1 ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
        (Matrix.IsUnitaryBetween.piKronecker fun _ : Fin N ↦ hMH))),
    by simp [Matrix.map_mul, hA.2, hB.2, piKronecker_map_star_self M hMr N,
        piKronecker_map_star_self Mᴴ hMHr N]⟩

/-- Real unitarity criterion for a nearest-neighbor diagonal phase MPO conjugated sitewise by a
unitary `U` satisfying `Uᴴ \overline U = P_{flip}`: when the weights have unit modulus and the
cyclic product is invariant under `flip` plus complex conjugation, the resulting MPO is real and
unitary. -/
theorem mpo_diagConj_real_unitary [Fintype β] [DecidableEq β] {D N : ℕ} [NeZero N]
    (U : Matrix β β ℂ) (flip : Equiv.Perm β) (idx : β → Fin D) (w : β → Fin D → ℂ)
    (hUu : U.IsUnitaryBetween) (hUflip : Uᴴ * U.map (starRingEnd ℂ) = Equiv.Perm.permMatrix ℂ flip)
    (hwu : ∀ p d, w p d * star (w p d) = 1)
    (hwr : ∀ σ : Fin N → β, (∏ x : Fin N, star (w (flip (σ x)) (idx (flip (σ (x + 1)))))) =
      ∏ x : Fin N, w (σ x) (idx (σ (x + 1)))) :
    let T := ketLeftMul (braRightMul (diagBondTensor idx w) Uᴴ) U
    mpo T N = (Matrix.piKronecker fun _ : Fin N ↦ U) *
        (Matrix.diagonal fun σ : Fin N → β ↦ ∏ x : Fin N, w (σ x) (idx (σ (x + 1)))) *
        (Matrix.piKronecker fun _ : Fin N ↦ U)ᴴ ∧
    mpo T N ∈ Matrix.unitaryGroup _ ℂ ∧ (mpo T N).map (starRingEnd ℂ) = mpo T N := by
  intro T
  have hmpo : mpo T N = (Matrix.piKronecker fun _ : Fin N ↦ U) *
      (Matrix.diagonal fun σ : Fin N → β ↦ ∏ x : Fin N, w (σ x) (idx (σ (x + 1)))) *
      (Matrix.piKronecker fun _ : Fin N ↦ U)ᴴ := by
    rw [mpo_ketLeftMul, mpo_braRightMul_piKronecker, mpo_diagBondTensor,
      ← Matrix.conjTranspose_piKronecker, Matrix.mul_assoc]
  have hPU := (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
    (Matrix.IsUnitaryBetween.piKronecker fun _ : Fin N ↦ hUu)
  have hDu : (Matrix.diagonal fun σ : Fin N → β ↦ ∏ x : Fin N, w (σ x) (idx (σ (x + 1)))) ∈
      Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr; funext σ; simp only [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ ↦ hwu _ _
  have hUstar : U.map (starRingEnd ℂ) = U * Equiv.Perm.permMatrix ℂ flip := by
    rw [← hUflip, ← Matrix.mul_assoc, hUu.2, Matrix.one_mul]
  have hPUH : (Matrix.piKronecker fun _ : Fin N ↦ U)ᴴ ∈ Matrix.unitaryGroup _ ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr <| by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hPU
  refine ⟨hmpo, hmpo ▸ Submonoid.mul_mem _ (Submonoid.mul_mem _ hPU hDu) hPUH, ?_⟩
  rw [hmpo, Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_piKronecker]
  have h1 : (Matrix.piKronecker fun _ : Fin N ↦ U).map (starRingEnd ℂ) =
      (Matrix.piKronecker fun _ : Fin N ↦ U) *
        (Matrix.piKronecker fun _ : Fin N ↦ Equiv.Perm.permMatrix ℂ flip) := by
    rw [Matrix.piKronecker_mul, ← hUstar]; ext σ τ; simp [Matrix.piKronecker_apply, map_prod]
  have h2 : (Matrix.piKronecker fun _ : Fin N ↦ Uᴴ).map (starRingEnd ℂ) =
      (Matrix.piKronecker fun _ : Fin N ↦ Equiv.Perm.permMatrix ℂ flip)ᴴ *
        (Matrix.piKronecker fun _ : Fin N ↦ U)ᴴ := by
    rw [← Matrix.conjTranspose_mul, ← h1]; ext σ τ
    simp [Matrix.piKronecker_apply, Matrix.conjTranspose_apply, map_prod]
  rw [h1, h2, show (Matrix.diagonal fun σ : Fin N → β ↦ ∏ x : Fin N, w (σ x) (idx (σ (x + 1)))).map
      (starRingEnd ℂ) = Matrix.diagonal fun σ ↦ ∏ x, star (w (σ x) (idx (σ (x + 1)))) by
    ext σ τ; simp [Matrix.diagonal_apply, apply_ite (starRingEnd ℂ), map_prod]]
  calc _ = (Matrix.piKronecker fun _ : Fin N ↦ U) *
        ((Matrix.piKronecker fun _ : Fin N ↦ Equiv.Perm.permMatrix ℂ flip) *
          (Matrix.diagonal fun σ ↦ ∏ x, star (w (σ x) (idx (σ (x + 1))))) *
          (Matrix.piKronecker fun _ : Fin N ↦ Equiv.Perm.permMatrix ℂ flip)ᴴ) *
        (Matrix.piKronecker fun _ : Fin N ↦ U)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [piKronecker_perm_conj_diag flip, ← Matrix.conjTranspose_piKronecker]; congr 3; funext σ
      exact hwr σ

end SandwichAndCommutatorToolkit

section CaseISignFlip

variable {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}

private def caseISignFlipT : MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin ℓ) :=
  diagBondTensor Prod.fst fun (a, b) β ↦ if (a : ℕ) < (β : ℕ) ∧ (b : ℕ) = 0 then (-1 : ℂ) else 1

/-- Single-entry diagonal reflection on `Fin ℓ × Fin r` with `-1` at `(ℓ - 1, 0)` and `1`
elsewhere. -/
def caseISignFlipDiagU : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ :=
  Matrix.diagonal fun (a, b) ↦ if (a : ℕ) + 1 = ℓ ∧ (b : ℕ) = 0 then (-1 : ℂ) else 1

/-- Single-entry diagonal reflection on `Fin r × Fin ℓ` with `-1` at `(0, ℓ - 1)` and `1`
elsewhere. -/
def caseISignFlipDiagV : Matrix (Fin r × Fin ℓ) (Fin r × Fin ℓ) ℂ :=
  Matrix.diagonal fun (b, a) ↦ if (b : ℕ) = 0 ∧ (a : ℕ) + 1 = ℓ then (-1 : ℂ) else 1

/-- `caseISignFlipDiagU` and `caseISignFlipDiagV` are real unitary matrices of determinant `-1`. -/
theorem caseISignFlipDiag_props [NeZero ℓ] [NeZero r] :
    caseISignFlipDiagU (ℓ := ℓ) (r := r) ∈ Matrix.unitaryGroup (Fin ℓ × Fin r) ℂ ∧
    (caseISignFlipDiagU (ℓ := ℓ) (r := r)).map (starRingEnd ℂ) = caseISignFlipDiagU ∧
    (caseISignFlipDiagU (ℓ := ℓ) (r := r)).det = -1 ∧
    caseISignFlipDiagV (ℓ := ℓ) (r := r) ∈ Matrix.unitaryGroup (Fin r × Fin ℓ) ℂ ∧
    (caseISignFlipDiagV (ℓ := ℓ) (r := r)).map (starRingEnd ℂ) = caseISignFlipDiagV ∧
    (caseISignFlipDiagV (ℓ := ℓ) (r := r)).det = -1 := by
  have hdiag {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] (i₀ : ι)
      (h0 : p i₀) (hu : ∀ i, p i → i = i₀) :
      Matrix.diagonal (fun i ↦ if p i then (-1 : ℂ) else 1) ∈ Matrix.unitaryGroup ι ℂ ∧
      (Matrix.diagonal (fun i ↦ if p i then (-1 : ℂ) else 1)).map (starRingEnd ℂ) =
        Matrix.diagonal (fun i ↦ if p i then (-1 : ℂ) else 1) ∧
      (Matrix.diagonal (fun i ↦ if p i then (-1 : ℂ) else 1)).det = -1 :=
    ⟨by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr; funext i; dsimp only [Pi.star_apply]; split_ifs <;> simp,
      by ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp,
      by rw [Matrix.det_diagonal, Finset.prod_eq_single i₀ (fun i _ hi ↦ ite_eq_right fun h ↦
          hi (hu i h)) (by simp)]; exact ite_eq_left h0⟩
  have hℓp : 0 < ℓ := NeZero.pos ℓ
  obtain ⟨a1, a2, a3⟩ := hdiag (fun p : Fin ℓ × Fin r ↦ (p.1 : ℕ) + 1 = ℓ ∧ (p.2 : ℕ) = 0)
    (⟨ℓ - 1, Nat.sub_lt hℓp Nat.one_pos⟩, 0) ⟨Nat.sub_add_cancel hℓp, rfl⟩
    (fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ Prod.ext (Fin.ext <| by dsimp only at ha ⊢; omega) (Fin.ext hb))
  obtain ⟨b1, b2, b3⟩ := hdiag (fun q : Fin r × Fin ℓ ↦ (q.1 : ℕ) = 0 ∧ (q.2 : ℕ) + 1 = ℓ)
    (0, ⟨ℓ - 1, Nat.sub_lt hℓp Nat.one_pos⟩) ⟨rfl, Nat.sub_add_cancel hℓp⟩
    (fun ⟨b, a⟩ ⟨hb, ha⟩ ↦ Prod.ext (Fin.ext hb) (Fin.ext <| by dsimp only at ha ⊢; omega))
  exact ⟨a1, a2, a3, b1, b2, b3⟩

private theorem caseISignFlip_mod2 [NeZero ℓ] (a β : Fin ℓ) (b : Fin r) :
    (if (a : ℕ) < (β : ℕ) ∧ (b : ℕ) = 0 then (-1 : ℂ) else 1) *
      (if ((a + 1 : Fin ℓ) : ℕ) < ((β + 1 : Fin ℓ) : ℕ) ∧ (b : ℕ) = 0 then (-1 : ℂ) else 1) =
    (if (a : ℕ) + 1 = ℓ ∧ (b : ℕ) = 0 then (-1 : ℂ) else 1) *
      (if (β : ℕ) + 1 = ℓ ∧ (b : ℕ) = 0 then (-1 : ℂ) else 1) := by
  by_cases h1 : ℓ = 1
  · subst h1; fin_cases a; fin_cases β; by_cases hb : (b : ℕ) = 0 <;> simp [hb]
  · have hℓ2 : 2 ≤ ℓ := by have := NeZero.pos ℓ; omega
    have h1v : ((1 : Fin ℓ) : ℕ) = 1 := by change 1 % ℓ = 1; exact Nat.mod_eq_of_lt (by omega)
    have hval (x : Fin ℓ) :
        ((x + 1 : Fin ℓ) : ℕ) = if (x : ℕ) + 1 = ℓ then 0 else (x : ℕ) + 1 := by
      rw [Fin.val_add, h1v]; split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hval a, hval β]
    by_cases hb : (b : ℕ) = 0
    · by_cases ha : (a : ℕ) + 1 = ℓ <;> by_cases hβ : (β : ℕ) + 1 = ℓ
      · simp [hb, ha, hβ, show ¬ ((a : ℕ) < (β : ℕ)) by omega]
      · simp [hb, ha, hβ, show ¬ ((a : ℕ) < (β : ℕ)) by omega]
      · simp [hb, ha, hβ, show (a : ℕ) < (β : ℕ) by omega]
      · have : (a : ℕ) < (β : ℕ) ↔ (a : ℕ) + 1 < (β : ℕ) + 1 := by omega
        by_cases hab : (a : ℕ) < (β : ℕ) <;> simp [hb, ha, hβ, hab, this.mp, this.not.mp]
    · simp [hb]

/-- **Case I bond-`ℓ²` real commutator path.** Whenever `r` is even, there is a continuous path of
real unitary MPO tensors of bond dimension `ℓ * ℓ` joining the identity to the product of the
shifted `caseISignFlipDiagV` layer and the unshifted `caseISignFlipDiagU` layer. -/
theorem exists_caseISignFlipPath [NeZero ℓ] [NeZero r] (hr : Even r) :
    ∃ (X : unitInterval → MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin (ℓ * ℓ))),
      Continuous X ∧
      (∀ t N, 0 < N → mpo (X t) N ∈ Matrix.unitaryGroup _ ℂ ∧
        (mpo (X t) N).map (starRingEnd ℂ) = mpo (X t) N) ∧
      (∀ N, 0 < N → mpo (X 0) N = 1) ∧
      (∀ (N : ℕ) [NeZero N], mpo (X 1) N =
        Matrix.reindex shiftPair.symm shiftPair.symm
            (Matrix.piKronecker fun _ : Fin N ↦ caseISignFlipDiagV (ℓ := ℓ) (r := r)) *
          (Matrix.piKronecker fun _ : Fin N ↦ caseISignFlipDiagU (ℓ := ℓ) (r := r))) := by
  let π : Equiv.Perm (Fin ℓ) := Equiv.addRight (1 : Fin ℓ)
  let σp : Equiv.Perm (Fin ℓ × Fin r) := Equiv.prodCongr π (Equiv.refl (Fin r))
  let M : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ := Equiv.Perm.permMatrix ℂ σp
  have hM_kron : M = Equiv.Perm.permMatrix ℂ π ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [M, σp, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
    by_cases h1 : a' = π a <;> by_cases h2 : b = b' <;> simp [h1, h2]
  have hMu : M.IsUnitaryBetween := (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr <| by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_eq_single (σp p)
      (fun x hx ↦ by simp [M, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hx])]
    simp [M, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.conjTranspose_apply, eq_comm]
  have hMr : M.map (starRingEnd ℂ) = M := by
    ext p q; simp only [M, Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> simp
  have hMdet : M.det = 1 := by
    rw [hM_kron, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Matrix.det_permutation]
    obtain ⟨k, rfl⟩ := hr; simp only [Fintype.card_fin]; rw [show k + k = 2 * k by omega, pow_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  obtain ⟨γM, hγM⟩ := Matrix.IsUnitaryBetween.joinedIn_real_of_det_eq (Equiv.refl _)
    Matrix.isUnitaryBetween_one hMu
    (Matrix.map_one _ (map_zero _) (map_one _)) hMr (by simpa using hMdet.symm)
  let X : unitInterval → MPTensor ((Fin ℓ × Fin r) × (Fin ℓ × Fin r)) (Fin (ℓ * ℓ)) := fun t ↦
    mulTensor (braRightMul caseISignFlipT (γM t)) (braRightMul caseISignFlipT (γM t)ᴴ)
  have hT (N : ℕ) [NeZero N] : mpo (caseISignFlipT (ℓ := ℓ) (r := r)) N ∈ Matrix.unitaryGroup _ ℂ ∧
      (mpo (caseISignFlipT (ℓ := ℓ) (r := r)) N).map (starRingEnd ℂ) =
        mpo (caseISignFlipT (ℓ := ℓ) (r := r)) N := by
    rw [caseISignFlipT, mpo_diagBondTensor]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr; funext σ; dsimp only [Pi.star_apply]; rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun x _ ↦ by split_ifs <;> simp
    · ext σ τ; simp only [Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs <;> [rw [map_prod]; simp]
      exact Finset.prod_congr rfl fun x _ ↦ by split_ifs <;> simp
  have hMH : Continuous (fun t ↦ (γM t)ᴴ) := continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_conj.comp ((continuous_apply i).comp
      ((continuous_apply j).comp γM.continuous))
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · exact continuous_mulTensor (by unfold braRightMul; fun_prop)
      (by unfold braRightMul; fun_prop)
  · intro t N hN; have : NeZero N := ⟨hN.ne'⟩
    exact commutator_mpo_real_unitary _ _ (γM t) N (hT N) (hT N) (hγM t).1 (hγM t).2
  · intro N hN; have : NeZero N := ⟨hN.ne'⟩
    rw [show X 0 = mulTensor (braRightMul caseISignFlipT 1) (braRightMul caseISignFlipT 1) by
      simp [X, γM.source], mpo_mulTensor, mpo_braRightMul_piKronecker, Matrix.piKronecker_one,
      Matrix.mul_one, caseISignFlipT, mpo_diagBondTensor, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr; funext σ; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ ↦ by dsimp only; split_ifs <;> simp
  · intro N _
    have hD_V : Matrix.reindex shiftPair.symm shiftPair.symm
        (Matrix.piKronecker fun _ : Fin N ↦ caseISignFlipDiagV (ℓ := ℓ) (r := r)) =
        Matrix.diagonal fun σ : Fin N → Fin ℓ × Fin r ↦
          ∏ x : Fin N, if ((σ x).2 : ℕ) = 0 ∧ ((σ (x + 1)).1 : ℕ) + 1 = ℓ then -1 else 1 := by
      rw [caseISignFlipDiagV, Matrix.piKronecker_diagonal]
      ext σ τ
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
        Equiv.symm_symm, (shiftPair (ℓ := ℓ) (r := r) (N := N)).injective.eq_iff]; rfl
    rw [show X 1 = mulTensor (braRightMul caseISignFlipT M) (braRightMul caseISignFlipT Mᴴ) by
      simp [X, γM.target], mpo_mulTensor, mpo_braRightMul_piKronecker, mpo_braRightMul_piKronecker,
      caseISignFlipT, mpo_diagBondTensor, ← Matrix.conjTranspose_piKronecker, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.piKronecker _), piKronecker_perm_conj_diag σp, hD_V,
      caseISignFlipDiagU, Matrix.piKronecker_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext σ; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    change (if ((σ x).1 : ℕ) < ((σ (x + 1)).1 : ℕ) ∧ ((σ x).2 : ℕ) = 0 then (-1 : ℂ) else 1) *
      (if (((σ x).1 + 1 : Fin ℓ) : ℕ) < (((σ (x + 1)).1 + 1 : Fin ℓ) : ℕ) ∧ ((σ x).2 : ℕ) = 0
        then (-1 : ℂ) else 1) = _
    rw [caseISignFlip_mod2 (σ x).1 (σ (x + 1)).1 (σ x).2, mul_comm]
    congr 1; exact if_congr and_comm rfl rfl

/-- **Case I simultaneous sign flip preserves strict conjugation equivalence.** When `r` is even
and `u, v` are real gates of a two-site standard form, replacing `(u, v)` by
`(caseISignFlipDiagU * u, v * caseISignFlipDiagV)` stays in the same unrestricted strict
conjugation equivalence class. -/
theorem caseISignFlip_strictlyEquivalent [Nonempty α] [NeZero ℓ] [NeZero r]
    (hr : Even r) {D₁ D₂ : ℕ}
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ u v)
    (S₂ : TwoSiteStandardFormData W₂ (caseISignFlipDiagU * u) (v * caseISignFlipDiagV))
    (hur : u.map (starRingEnd ℂ) = u) (hvr : v.map (starRingEnd ℂ) = v) :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α)) W₁ W₂ (Equiv.refl _) := by
  let e : Fin ℓ × Fin r ≃ α × α := Fintype.equivOfCardEq <| by
    simpa [Fintype.card_prod, Fintype.card_fin] using S₁.left_mul_right
  obtain ⟨X, hXc, hXm, hX0, hX1⟩ := exists_caseISignFlipPath (ℓ := ℓ) (r := r) hr
  refine strictlyEquivalentUnderSymmetry_of_mpo_path (fun _ hN ↦ hN) hcf₁ hcf₂
    (fun t ↦ twoSiteSandwich e u v (X t)) (continuous_twoSiteSandwich e u continuous_const hXc)
    (fun t ↦ (isMPU_and_isInv_twoSiteSandwich e S₁.u_unitary S₁.v_unitary hur hvr (hXm t)).1)
    (fun t ↦ (isMPU_and_isInv_twoSiteSandwich e S₁.u_unitary S₁.v_unitary hur hvr (hXm t)).2)
    (fun N hN ↦ ?_) (fun N hN ↦ ?_)
  · have : NeZero N := ⟨hN.ne'⟩
    apply (Matrix.reindex (twoSitePairConfigEquiv α N).symm
      (twoSitePairConfigEquiv α N).symm).injective
    rw [mpo_twoSiteSandwich e u v S₁.v_unitary, hX0 N hN, Matrix.mul_one,
      S₁.mpo_eq_shifted_mul_unshifted]
  · have : NeZero N := ⟨hN.ne'⟩
    apply (Matrix.reindex (twoSitePairConfigEquiv α N).symm
      (twoSitePairConfigEquiv α N).symm).injective
    rw [mpo_twoSiteSandwich e u v S₁.v_unitary, hX1 N, S₂.mpo_eq_shifted_mul_unshifted]; symm
    rw [twoSiteShiftedLayer_mul_gen v _ caseISignFlipDiagV ?_,
      twoSiteUnshiftedLayer_mul_gen u _ caseISignFlipDiagU ?_]
    · simp only [Matrix.mul_assoc]
    · exact fun _ _ ↦ rfl
    · exact fun _ _ ↦ rfl

end CaseISignFlip

end MPOTensor
