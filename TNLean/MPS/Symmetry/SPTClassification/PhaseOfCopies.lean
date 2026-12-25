/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.SPTClassification.GappedPhaseClassification
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Algebra.Kronecker.PiKroneckerProducts
import TNLean.MPS.Symmetry.OnSite.ProjectiveSymmetry
import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
import TNLean.MPS.Symmetry.QuasiLocalFlow.ArcEdgeFamily
import TNLean.MPS.Tensor.Words.Basic

/-!
# Several copies of symmetric states are in one phase

The classification of phases under a symmetry is not stable under copies. The bonds of `k` copies of
a normal tensor carry the `k`-th tensor power of the projective representation `V` of the group, and
for `k = D` this power is linear up to scalars: its factor system is the coboundary of `det V`.
Hence `D₀` copies of any symmetric state of bond dimension `D₀` are in the same phase as `D₁` copies
of any other symmetric state of bond dimension `D₁`.

## Main definitions

* `MPSTensor.copies`: the tensor of `k` copies of a matrix product state.
* `MPSTensor.copiesAction`: the on-site action on `k` copies.

## Main results

* `MPSTensor.isSameSymmetricGappedPhase_of_isMulCoboundary₂`: tensors whose factor systems are
  coboundaries are in the same phase.
* `MPSTensor.isSameSymmetricGappedPhase_copies`: several copies of any two states are in the same
  phase.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1981–2002.
-/

@[expose] public section

open Matrix MPTensor
open scoped ScalarCohomology

namespace MPSTensor

variable {d D : ℕ}

/-- The matrix product tensor of `k` copies of the state of `A`. A letter is a `k`-tuple of letters,
and its matrix is the tensor product of their matrices. -/
noncomputable def copies (A : MPSTensor d D) (k : ℕ) : MPSTensor (d ^ k) (D ^ k) :=
  fun i ↦ reindex finFunctionFinEquiv finFunctionFinEquiv
    (piKronecker fun j ↦ A (finFunctionFinEquiv.symm i j))

private theorem evalWord_piKronecker (A : MPSTensor d D) (k : ℕ) (w : List (Fin (d ^ k))) :
    Kraus.evalWord (fun i ↦ piKronecker fun j : Fin k ↦ A (finFunctionFinEquiv.symm i j)) w =
      piKronecker fun j ↦ Kraus.evalWord A (w.map fun i ↦ finFunctionFinEquiv.symm i j) := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons, Kraus.evalWord_cons, ih, piKronecker_mul]

private theorem evalWord_copies (A : MPSTensor d D) (k : ℕ) (w : List (Fin (d ^ k))) :
    Kraus.evalWord (copies A k) w = reindex finFunctionFinEquiv finFunctionFinEquiv
      (piKronecker fun j ↦ Kraus.evalWord A (w.map fun i ↦ finFunctionFinEquiv.symm i j)) := by
  rw [← evalWord_piKronecker]
  exact evalWord_reindex finFunctionFinEquiv _ w

/-- The state of `copies A k` is the product of `k` copies of the state of `A`. -/
theorem mpv_copies (A : MPSTensor d D) (k : ℕ) {N : ℕ} (s : Fin N → Fin (d ^ k)) :
    mpv (copies A k) s = ∏ j, mpv A fun n ↦ finFunctionFinEquiv.symm (s n) j := by
  simp only [mpv, coeff, evalWord_copies, List.map_ofFn, Function.comp_def]
  rw [Matrix.trace_reindex, trace_piKronecker]

private theorem piKronecker_smul_family {k : ℕ} (c : Fin k → ℂ)
    (K : Fin k → Matrix (Fin D) (Fin D) ℂ) :
    (piKronecker fun j ↦ c j • K j) = (∏ j, c j) • piKronecker K := by
  ext x y
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Copies of a tensor which is injective on `N` sites are injective on `N` sites. -/
theorem isNBlkInjective_copies {A : MPSTensor d D} {N : ℕ} (hA : Kraus.IsNBlkInjective A N)
    (k : ℕ) : Kraus.IsNBlkInjective (copies A k) N := by
  let R : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ ≃ₗ[ℂ] Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
    reindexLinearEquiv ℂ ℂ finFunctionFinEquiv finFunctionFinEquiv
  have key (K : Fin k → Matrix (Fin D) (Fin D) ℂ) :
      R (piKronecker K) ∈ Kraus.wordSpan (copies A k) N := by
    choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hA.span_eq_top ▸ Submodule.mem_top (x := K j))
    have hK : K = fun j ↦ ∑ w, c j w • Kraus.evalWord A (List.ofFn w) := funext fun j ↦ (hc j).symm
    rw [hK, ← sum_piKronecker, map_sum]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    rw [piKronecker_smul_family, map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨fun n ↦ finFunctionFinEquiv fun j ↦ J j n, ?_⟩
    simp only [evalWord_copies, List.map_ofFn, Function.comp_def, Equiv.symm_apply_apply]
    rfl
  refine eq_top_iff.mpr fun X _ ↦ ?_
  rw [← R.apply_symm_apply X, Matrix.matrix_eq_sum_single (R.symm X), map_sum]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  have h : Matrix.single x y (R.symm X x y) =
      R.symm X x y • piKronecker fun j ↦ Matrix.single (x j) (y j) (1 : ℂ) := by
    ext a b
    simp only [Matrix.single_apply, Matrix.smul_apply, piKronecker_apply, Finset.prod_ite_zero,
      Finset.prod_const_one, funext_iff, Finset.mem_univ, forall_true_left, forall_and, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  rw [h, map_smul]
  exact Submodule.smul_mem _ _ (key _)

/-- Copies of a normal tensor are normal. -/
theorem isNormal_copies {A : MPSTensor d D} (hA : Kraus.IsNormal A) (k : ℕ) :
    Kraus.IsNormal (copies A k) :=
  let ⟨N, hN, h⟩ := hA
  ⟨N, hN, isNBlkInjective_copies h k⟩

variable {G : Type} [Group G]

/-- The on-site action of a group on `k` copies: the tensor power of the action on one copy. -/
noncomputable def copiesAction (U : G →* unitaryGroup (Fin d) ℂ) (k : ℕ) :
    G →* unitaryGroup (Fin (d ^ k)) ℂ where
  toFun g := ⟨reindex finFunctionFinEquiv finFunctionFinEquiv
      (piKronecker fun _ : Fin k ↦ (U g : Matrix (Fin d) (Fin d) ℂ)),
    reindex_mem_unitaryGroup _ _ (piKronecker_mem_unitaryGroup fun _ ↦ (U g).property)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [← piKronecker_mul, Matrix.submatrix_mul_equiv])

/-- The tensor power of the representation on the bonds. -/
private noncomputable def copiesVirtual {ω : ScalarCocycle G}
    (ρ : ProjectiveRepresentation (D := D) ω) (k : ℕ) :
    ProjectiveRepresentation (D := D ^ k) (ω ^ k) where
  X g :=
    { val := reindex finFunctionFinEquiv finFunctionFinEquiv
        (piKronecker fun _ : Fin k ↦ (ρ.X g : Matrix (Fin D) (Fin D) ℂ))
      inv := reindex finFunctionFinEquiv finFunctionFinEquiv
        (piKronecker fun _ : Fin k ↦ invMat (ρ.X g))
      val_inv := by simp [Matrix.submatrix_mul_equiv, piKronecker_mul]
      inv_val := by simp [Matrix.submatrix_mul_equiv, piKronecker_mul] }
  map_mul' g h := by
    simp [Matrix.submatrix_mul_equiv, piKronecker_mul, ρ.map_mul, piKronecker_smul,
      Matrix.submatrix_smul]

private theorem twistedTensor_copies {A : MPSTensor d D} {U : G →* unitaryGroup (Fin d) ℂ}
    {ω : ScalarCocycle G} (ρ : ProjectiveRepresentation (D := D) ω) (χ : G →* ℂ)
    (hρ : ∀ g i, twistedTensor A ((unitaryGroup (Fin d) ℂ).subtype.comp U) g i =
      χ g • ((ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A i * invMat (ρ.X (g⁻¹)))) (k : ℕ)
    (g : G) (i : Fin (d ^ k)) :
    twistedTensor (copies A k)
        ((unitaryGroup (Fin (d ^ k)) ℂ).subtype.comp (copiesAction U k)) g i =
      (χ ^ k) g • (((copiesVirtual ρ k).X (g⁻¹) : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ) *
        copies A k i * invMat ((copiesVirtual ρ k).X (g⁻¹))) := by
  let e : (Fin k → Fin d) ≃ Fin (d ^ k) := finFunctionFinEquiv
  let R : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ ≃ₗ[ℂ] Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
    reindexLinearEquiv ℂ ℂ finFunctionFinEquiv finFunctionFinEquiv
  have hl : twistedTensor (copies A k)
      ((unitaryGroup (Fin (d ^ k)) ℂ).subtype.comp (copiesAction U k)) g i =
      R (piKronecker fun j ↦ twistedTensor A ((unitaryGroup (Fin d) ℂ).subtype.comp U) g
        (e.symm i j)) := by
    simp only [twistedTensor]
    rw [← sum_piKronecker, map_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [piKronecker_smul_family, map_smul]
    simp [copiesAction, copies, e, R]
  have hr : ((copiesVirtual ρ k).X (g⁻¹) : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ) * copies A k i *
        invMat ((copiesVirtual ρ k).X (g⁻¹)) =
      R (piKronecker fun j ↦ (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A (e.symm i j) *
        invMat (ρ.X (g⁻¹))) := by
    have hinv : invMat ((copiesVirtual ρ k).X (g⁻¹)) =
        R (piKronecker fun _ ↦ invMat (ρ.X (g⁻¹))) := rfl
    rw [← piKronecker_mul, ← piKronecker_mul, hinv]
    simp [copiesVirtual, copies, e, R, Matrix.submatrix_mul_equiv]
  rw [hl, hr]
  simp only [hρ, piKronecker_smul, map_smul, Fintype.card_fin, MonoidHom.pow_apply]

/-- Normal tensors whose virtual representations have trivial classes are in the same symmetric
gapped phase. -/
theorem isSameSymmetricGappedPhase_of_isMulCoboundary₂ {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁) {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀) (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (χ₀ χ₁ : G →* ℂ)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      χ₀ g • ((ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i * invMat (ρ₀.X (g⁻¹))))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      χ₁ g • ((ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i * invMat (ρ₁.X (g⁻¹))))
    (h₀ : groupCohomology.IsMulCoboundary₂ ω₀) (h₁ : groupCohomology.IsMulCoboundary₂ ω₁) :
    IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁ :=
  (isSameSymmetricGappedPhase_iff_cohomologous hA₀ hA₁ ρ₀ ρ₁ χ₀ χ₁
    (fun g ↦ norm_eq_one_of_rotatePhysical_eq_smul hA₀ (U₀ g).property (funext (hρ₀ g)))
    (fun g ↦ norm_eq_one_of_rotatePhysical_eq_smul hA₁ (U₁ g).property (funext (hρ₁ g)))
    hρ₀ hρ₁).mpr
    (((ScalarCohomology.H2π_eq_zero_iff_isMulCoboundary₂ _).mpr h₁).trans
      ((ScalarCohomology.H2π_eq_zero_iff_isMulCoboundary₂ _).mpr h₀).symm)

/-- **Several copies of any two states are in the same phase.** Let `A₀` and `A₁` be normal tensors
of bond dimensions `D₀` and `D₁` whose states are invariant, up to phases, under on-site unitary
representations of a group `G`. Then `D₀` copies of the first state and `D₁` copies of the second
are in the same symmetric gapped phase. Source: arXiv:1010.3732, lines 1981–1991. -/
theorem isSameSymmetricGappedPhase_copies {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hU₀ : IsOnSiteSymmetricUpToPhase A₀ ((unitaryGroup (Fin d₀) ℂ).subtype.comp U₀))
    (hU₁ : IsOnSiteSymmetricUpToPhase A₁ ((unitaryGroup (Fin d₁) ℂ).subtype.comp U₁)) :
    IsSameSymmetricGappedPhase (copies A₀ D₀) (copies A₁ D₁) (copiesAction U₀ D₀)
      (copiesAction U₁ D₁) := by
  obtain ⟨χ₀, ω₀, ρ₀, hρ₀⟩ := exists_projectiveRepresentation_of_isOnSiteSymmetricUpToPhase hA₀ hU₀
  obtain ⟨χ₁, ω₁, ρ₁, hρ₁⟩ := exists_projectiveRepresentation_of_isOnSiteSymmetricUpToPhase hA₁ hU₁
  have hdet {D : ℕ} {ω : ScalarCocycle G} (ρ : ProjectiveRepresentation (D := D) ω) :
      groupCohomology.IsMulCoboundary₂ (ω ^ D) := by
    refine ⟨fun g ↦ GeneralLinearGroup.det (ρ.X g), fun g h ↦ ?_⟩
    have h1 := TNLean.factorSystem_pow_mul_det ρ g h
    change GeneralLinearGroup.det (ρ.X h) / GeneralLinearGroup.det (ρ.X (g * h)) *
      GeneralLinearGroup.det (ρ.X g) = ω (g, h) ^ D
    rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, h1, mul_comm]
  exact isSameSymmetricGappedPhase_of_isMulCoboundary₂ (isNormal_copies hA₀ D₀)
    (isNormal_copies hA₁ D₁) (copiesVirtual ρ₀ D₀) (copiesVirtual ρ₁ D₁) (χ₀ ^ D₀) (χ₁ ^ D₁)
    (twistedTensor_copies ρ₀ χ₀ hρ₀ D₀) (twistedTensor_copies ρ₁ χ₁ hρ₁ D₁) (hdet ρ₀) (hdet ρ₁)

end MPSTensor
