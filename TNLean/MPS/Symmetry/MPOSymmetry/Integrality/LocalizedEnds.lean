/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Homogeneity
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.StationaryCut

/-!
# Localized forms give exact support bounds

Inamura's Definition IV.1 asks for four identities on two sites.
For each of them the extra site acts as the identity beyond the first one. Localization
lengths add under stacking. After tracing out that many sites, the boundary forms are
stationary. Their kernels control the ends of long words. For two layers with fixed
forms, the average stabilizes at their maximum range already.

## References

Inamura, arXiv:2602.12053v3, Definition IV.1, (IV.6), (IV.10) and (IV.11).
-/

@[expose] public section

open Matrix MPTensor
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {d D D₁ D₂ k l : ℕ}

/-- A two-site identity suffices for localization after one site. -/
theorem IsLocalizedAt.of_pair {W : Type*} [AddCommGroup W] [Module ℂ W]
    {E : Fin d × Fin d → Module.End ℂ W} {x : W}
    (h : ∀ p q, E p (E q x) = if q.1 = q.2 then E p x else 0) : IsLocalizedAt E x 1 := by
  refine IsLocalizedAt.of_snoc fun w hw q => ?_
  obtain ⟨v, p, rfl⟩ : ∃ v p, w = v ++ [p] :=
    ⟨w.dropLast, w.getLast (by rintro rfl; simp at hw), (List.dropLast_append_getLast _).symm⟩
  rw [List.append_assoc, wordMap_append, wordMap_append E v [p]]
  by_cases hq : q.1 = q.2 <;> simp [h, hq]

/-- The four localized strings, with their common length bound. Here `X` closes the
right bond and `Y` closes the left bond. -/
structure HasLocalizedEnds (A : MPOTensor d D) (X Y : Matrix (Fin D) (Fin D) ℂ)
    (k : ℕ) : Prop where
  posX : X.PosDef
  posY : Y.PosDef
  left : IsLocalizedAt (gramEnd A) X k
  right : IsLocalizedAt (gramEnd (daggerTensor A)) Y k
  left' : IsLocalizedAt (gramEnd (physicalAdjointTensor A)) (conjMat X) k
  right' : IsLocalizedAt (gramEnd (daggerTensor (physicalAdjointTensor A))) (conjMat Y) k

/-- The weaker averaged equations suffice to split a tensor. The averaged
matrices may have kernels even though `X` and `Y` are positive definite. -/
structure HasStableEnds (A : MPOTensor d D) (X Y : Matrix (Fin D) (Fin D) ℂ)
    (k : ℕ) : Prop where
  posX : X.PosDef
  posY : Y.PosDef
  left : IsStableAt (gramEnd A) X k
  right : IsStableAt (gramEnd (daggerTensor A)) Y k
  left' : IsStableAt (gramEnd (physicalAdjointTensor A)) (conjMat X) k
  right' : IsStableAt (gramEnd (daggerTensor (physicalAdjointTensor A))) (conjMat Y) k

theorem HasLocalizedEnds.stable {A : MPOTensor d D} {X Y : Matrix (Fin D) (Fin D) ℂ}
    (h : HasLocalizedEnds A X Y k) : HasStableEnds A X Y k :=
  ⟨h.posX, h.posY, h.left.stable, h.right.stable, h.left'.stable, h.right'.stable⟩

/-- Localized strings whose boundary forms are themselves fixed. -/
structure HasFixedEnds (A : MPOTensor d D) (X Y : Matrix (Fin D) (Fin D) ℂ)
    (k : ℕ) : Prop extends HasLocalizedEnds A X Y k where
  fixedX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X
  fixedY : ∑ p, (A p)ᴴ * Y * A p = (d : ℂ) • Y

/-- The four two-site equations of Inamura (IV.10)–(IV.11), in component form,
with the fixed points of (IV.6). The letter next to the boundary is `q`. -/
def HasTopologicalEnds (A : MPOTensor d D) (X Y : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  let test := fun (B : MPOTensor d D) (Z : Matrix (Fin D) (Fin D) ℂ) =>
    ∀ p q, gramEnd B p (gramEnd B q Z) = if q.1 = q.2 then gramEnd B p Z else 0
  X.PosDef ∧ Y.PosDef ∧ test A X ∧ test (daggerTensor A) Y ∧
    test (physicalAdjointTensor A) (conjMat X) ∧
    test (daggerTensor (physicalAdjointTensor A)) (conjMat Y) ∧
    ∃ μ : ℂ, μ ≠ 0 ∧ (∑ p, A p * X * (A p)ᴴ = μ • X) ∧
      ∑ p, (A p)ᴴ * Y * A p = μ • Y

/-- The eigenvalue need not be normalized in advance. -/
private theorem fixed_of_eigen [NeZero d] {A : MPOTensor d D} {X : Matrix (Fin D) (Fin D) ℂ}
    {μ : ℂ} (h : IsLocalizedAt (gramEnd A) X 1) (hμ : μ ≠ 0)
    (he : ∑ i, gramEnd A (i, i) X = μ • X) :
    ∑ i, gramEnd A (i, i) X = (d : ℂ) • X := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h₁ := (h.stable.fixed 1 le_rfl).1
  have ht : ((siteAverage A ^ 1) X) = ((d : ℂ)⁻¹ * μ) • X := by
    rw [pow_one, siteAverage, LinearMap.smul_apply, LinearMap.sum_apply, he, smul_smul]
  unfold siteAverage at ht
  rw [ht, smul_comm (d : ℂ)] at h₁
  simp only [map_smul, ← Finset.smul_sum] at h₁
  exact (smul_right_inj (mul_ne_zero (inv_ne_zero hd) hμ)).mp h₁

theorem HasTopologicalEnds.fixed [NeZero d] {A : MPOTensor d D}
    {X Y : Matrix (Fin D) (Fin D) ℂ} (h : HasTopologicalEnds A X Y) : HasFixedEnds A X Y 1 := by
  obtain ⟨hp, hq, h₁, h₂, h₃, h₄, μ, hμ, hx, hy⟩ := h
  rw [← sum_gramEnd] at hx
  rw [← sum_gramEnd_daggerTensor] at hy
  refine ⟨⟨hp, hq, .of_pair h₁, .of_pair h₂, .of_pair h₃, .of_pair h₄⟩, ?_, ?_⟩
  · rw [← sum_gramEnd]
    exact fixed_of_eigen (.of_pair h₁) hμ hx
  · rw [← sum_gramEnd_daggerTensor]
    exact fixed_of_eigen (.of_pair h₂) hμ hy

/-- Localization lengths add. Both orientations occur because the adjoint of
a stack reverses its order. -/
theorem HasLocalizedEnds.mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {X Y : Matrix (Fin D₁) (Fin D₁) ℂ} {U V : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hA : HasLocalizedEnds A X Y k) (hB : HasLocalizedEnds B U V l) :
    HasLocalizedEnds (MPOTensor.mulTensor A B) (productBoundary X U) (productBoundary Y V) (k + l)
        where
  posX := (hA.posX.kronecker hB.posX).submatrix finProdFinEquiv.symm.injective
  posY := (hA.posY.kronecker hB.posY).submatrix finProdFinEquiv.symm.injective
  left := hA.left.mulTensor hB.left
  right := by rw [Nat.add_comm]; exact hA.right.daggerTensor_mulTensor hB.right
  left' := by
    rw [physicalAdjointTensor_mulTensor, conjMat_pairMatrix, Nat.add_comm]
    exact (hB.left'.mulTensor hA.left').submatrix _
  right' := by
    rw [physicalAdjointTensor_mulTensor, conjMat_pairMatrix]
    exact (hB.right'.daggerTensor_mulTensor hA.right').submatrix _

/-- Only the range of the inner factor is needed to stabilize a given end.
With a common range bound, stacking two layers costs no additional sites. -/
theorem HasFixedEnds.mulTensor {A : MPOTensor d D₁} {B : MPOTensor d D₂}
    {X Y : Matrix (Fin D₁) (Fin D₁) ℂ} {U V : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hA : HasFixedEnds A X Y k) (hB : HasFixedEnds B U V k) :
    HasStableEnds (MPOTensor.mulTensor A B) (productBoundary X U) (productBoundary Y V) k where
  posX := (hA.posX.kronecker hB.posX).submatrix finProdFinEquiv.symm.injective
  posY := (hA.posY.kronecker hB.posY).submatrix finProdFinEquiv.symm.injective
  left := IsStableAt.mulTensor (by rw [sum_gramEnd, hA.fixedX]) hB.left
  right := IsStableAt.daggerTensor_mulTensor hA.right
    (by rw [sum_gramEnd_daggerTensor, hB.fixedY])
  left' := by
    rw [physicalAdjointTensor_mulTensor, conjMat_pairMatrix]
    refine (IsStableAt.mulTensor (A := physicalAdjointTensor B) (X := conjMat U)
      ?_ hA.left').submatrix _
    rw [sum_gramEnd_physicalAdjointTensor, sum_gramEnd, hB.fixedX]
    ext; simp
  right' := by
    rw [physicalAdjointTensor_mulTensor, conjMat_pairMatrix]
    refine (IsStableAt.daggerTensor_mulTensor (B := physicalAdjointTensor A) (Y' := conjMat Y)
      hB.right' ?_).submatrix _
    rw [daggerTensor_physicalAdjointTensor, sum_gramEnd_physicalAdjointTensor,
      sum_gramEnd_daggerTensor, hA.fixedY]
    ext; simp

variable {A : MPOTensor d D} {X Y : Matrix (Fin D) (Fin D) ℂ}

/-- An averaged left form detects the common kernel of
all words of the averaging length. -/
private theorem annihilate_right [NeZero d] (hY : Y.PosDef)
    {r : ℕ} (M : Matrix (Fin D) (Fin r) ℂ)
    (h : ((siteAverage (daggerTensor A) ^ k) Y) * M = 0)
    (w : List (Fin d × Fin d)) (hw : k ≤ w.length) : Kraus.evalWord A w * M = 0 := by
  induction k generalizing w M with
  | zero =>
    have h0 : M = 0 := by
      have hu := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
      change Y * M = 0 at h
      rw [← Matrix.nonsing_inv_mul_cancel_left Y M hu, h, Matrix.mul_zero]
    rw [h0, Matrix.mul_zero]
  | succ k ih =>
    obtain ⟨v, p, rfl⟩ : ∃ v p, w = v ++ [p] :=
      ⟨w.dropLast, w.getLast (by rintro rfl; simp at hw), (List.dropLast_append_getLast _).symm⟩
    rw [pow_succ', mul_apply_eq_comp, siteAverage, LinearMap.smul_apply, LinearMap.sum_apply,
      sum_gramEnd_daggerTensor, Matrix.smul_mul] at h
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
    have hp := posSemidef_siteAverage_pow (daggerTensor A) hY.posSemidef k
    have hz := hp.mul_mul_eq_zero_of_sum_mul_eq_zero (U := A) (M := M)
        ((smul_eq_zero.mp h).resolve_left (inv_ne_zero hd)) p
    rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
      Matrix.mul_assoc]
    exact ih _ hz v (by simpa using hw)

theorem evalWord_daggerTensor (A : MPOTensor d D) (w : List (Fin d × Fin d)) :
    (Kraus.evalWord A w)ᴴ = Kraus.evalWord (daggerTensor A) (w.reverse.map Prod.swap) := by
  rw [Kraus.evalWord_conjTranspose, ← Kraus.evalWord_reindexPhysical]
  rfl

/-- Both supports of the averaged forms contain the respective ends of every long word. -/
theorem isSupportedAfter_siteAverage [NeZero d] (hX : X.PosDef) (hY : Y.PosDef)
    (A : MPOTensor d D) (k : ℕ) :
    IsSupportedAfter A ((siteAverage A ^ k) X) ((siteAverage (daggerTensor A) ^ k) Y) k where
  right := annihilate_right hY
  left := by
    intro r M hM w hw
    have h : ((siteAverage (daggerTensor (daggerTensor A)) ^ k) X) * Mᴴ = 0 := by
      have he : daggerTensor (daggerTensor A) = A := by ext ⟨i, j⟩ a b; simp [daggerTensor,
        bondTranspose, physicalAdjointTensor]
      rw [he]
      have h := congrArg Matrix.conjTranspose hM
      rwa [conjTranspose_mul, (posSemidef_siteAverage_pow A hX.posSemidef k).isHermitian.eq,
        conjTranspose_zero] at h
    rw [← Matrix.conjTranspose_eq_zero, Matrix.conjTranspose_mul, evalWord_daggerTensor]
    exact annihilate_right hX _ h _ (by simpa using hw)

/-- A matrix `L` intertwines the words after multiplication by the end form `X`. -/
def PullsThrough {r : ℕ} (A : MPOTensor d D) (C : MPOTensor d r)
    (X : Matrix (Fin D) (Fin D) ℂ) (L : Matrix (Fin r) (Fin D) ℂ) : Prop :=
  ∀ w, L * Kraus.evalWord A w * X = Kraus.evalWord C w * L * X

namespace PullsThrough

variable {r : ℕ} {C : MPOTensor d r} {L : Matrix (Fin r) (Fin D) ℂ}

/-- Pulling through the right end of the reflected adjoint is equivalent to
pushing through the left end of the original string. -/
theorem dagger {R : Matrix (Fin D) (Fin r) ℂ} (hY : Y.IsHermitian)
    (h : ∀ w, Y * Kraus.evalWord A w * R = Y * R * Kraus.evalWord C w) :
    PullsThrough (daggerTensor A) (daggerTensor C) Y Rᴴ := by
  intro w
  have he := congrArg Matrix.conjTranspose (h (w.reverse.map Prod.swap))
  simpa only [conjTranspose_mul, hY.eq, evalWord_daggerTensor, ← Matrix.mul_assoc,
    ← List.map_reverse, List.reverse_reverse, List.map_map, Prod.swap_swap_eq, List.map_id]
    using he

theorem adjoint (h : PullsThrough A C X L) :
    PullsThrough (physicalAdjointTensor A) (physicalAdjointTensor C) (conjMat X) (conjMat L) := by
  intro w
  rw [evalWord_physicalAdjointTensor_eq_conjMat, evalWord_physicalAdjointTensor_eq_conjMat]
  simp only [← conjMat_mul, h _]

/-- The Gram contraction is exact also for two different physical strings. -/
theorem gram (h : PullsThrough A C X L) (hX : X.IsHermitian) (w : List (Fin d × Fin d)) :
    L * wordMap (gramEnd A) w X * Lᴴ = wordMap (gramEnd C) w (L * X * Lᴴ) := by
  suffices ∀ u v, L * Kraus.evalWord A u * wordMap (gramEnd A) w X *
      (Kraus.evalWord A v)ᴴ * Lᴴ =
      Kraus.evalWord C u * wordMap (gramEnd C) w (L * X * Lᴴ) * (Kraus.evalWord C v)ᴴ by
    simpa using this [] []
  induction w with
  | nil =>
    intro u v
    have hv := congrArg Matrix.conjTranspose (h v)
    simp only [conjTranspose_mul, hX.eq] at hv
    rw [wordMap_nil, wordMap_nil, one_apply_eq_self, one_apply_eq_self, h]
    simp only [Matrix.mul_assoc, hv]
  | cons p w ih =>
    intro u v
    rw [wordMap_cons, wordMap_cons, gramEnd_apply, gramEnd_apply]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
      conjTranspose_mul, Matrix.mul_assoc] using ih (u ++ [(p.1, i)]) (v ++ [(p.2, i)])

/-- Averaging a site gives stationarity of the transported form. -/
theorem fixed (h : PullsThrough A C X L) (hX : X.IsHermitian)
    (hA : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X) :
    ∑ p, C p * (L * X * Lᴴ) * (C p)ᴴ = (d : ℂ) • (L * X * Lᴴ) := by
  rw [← sum_gramEnd, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hA, ← sum_gramEnd,
    Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simpa using (h.gram hX [(i, i)]).symm

end PullsThrough
end MPOTensor
