/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfAxioms

/-!
# One-site sector-isometry reduction for multi-block joint mixed weak Hopf data

Eliminates the opaque spanning-length (`D.spanLength`) blocked-word sector-isometry hypothesis on
`JointMixedFusionData`:

* `jointMixedMPO_mul_mixedSectorProj` and `mixedSectorProj_mul_jointMixedMPO` prove that
  single-site `jointMixedMPO` letters automatically respect right- and left-side sector projections.
* `isJointWordRowIsometry_blockOp_of_oneSite` and `isJointWordColIsometry_blockOp_of_oneSite` prove
  inductively that single-site sector compatibility together with one-site (`L = 1`) sector row or
  column isometry implies `IsJointWordRowIsometry` and `IsJointWordColIsometry` at every positive
  block length `L > 0`.
* `JointMixedFusionData.weakHopfAxioms_of_oneSiteIsometry` discharges all 15 Böhm--Nill--Szlachányi
  C\*-weak-Hopf axioms on `JointMixedFusionData` from purely single-site conditions.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
* Molnár et al., arXiv:2204.05940v1, Sections 4 and 6.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker TensorProduct ComplexOrder
open MPOTensor (physicalAdjointTensor)

noncomputable section

namespace MPSTensor.MPOSymmetry

/-- A sum over a composite index, taken over the pairs with the second component outermost. -/
theorem sum_finProdFinEquiv {m n : ℕ} (f : Fin (m * n) → ℂ) :
    ∑ j, f j = ∑ k : Fin n, ∑ α : Fin m, f (finProdFinEquiv (α, k)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

/-- The trace of `(A B)ᴴ (A' B')` written in entries, for `A p μ = w μ p`, `B = v`,
`A' p ν = w' ν p` and `B' = v'`. It separates the two factors in a sum of products of the
isometry coefficients of two endpoints. -/
theorem sum_star_sum_mul_sum {P Q ι κ : Type*} [Fintype P] [Fintype Q] [Fintype ι] [Fintype κ]
    (w : ι → P → ℂ) (w' : κ → P → ℂ) (v : ι → Q → ℂ) (v' : κ → Q → ℂ) :
    (∑ p, ∑ q, star (∑ μ, w μ p * v μ q) * ∑ ν, w' ν p * v' ν q) =
      ∑ μ, ∑ ν, (∑ p, star (w μ p) * w' ν p) * ∑ q, v' ν q * star (v μ q) := by
  let A : Matrix P ι ℂ := fun p μ ↦ w μ p
  let A' : Matrix P κ ℂ := fun p ν ↦ w' ν p
  calc _ = ((A * Matrix.of v)ᴴ * (A' * Matrix.of v')).trace := Finset.sum_comm
    _ = (Aᴴ * A' * (Matrix.of v' * (Matrix.of v)ᴴ)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := rfl

/-- Splitting a word of length \(m + 1\) into its first letter and the remaining word. -/
def finSuccFunEquiv (α : Type*) (m : ℕ) : α × (Fin m → α) ≃ (Fin (m + 1) → α) where
  toFun p := Fin.cases p.1 p.2
  invFun w := (w 0, w ∘ Fin.succ)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)

private theorem isJointChainCompatible_succ_iff {s d₀ d₁ m : ℕ} {D₀ D₁ : Fin s → ℕ}
    (u : Fin (m + 2) → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    IsJointChainCompatible d₀ d₁ D₀ D₁ u ↔
      (jointPhysRightSide ((Fintype.equivFin _).symm (u 0)) =
          jointPhysLeftSide ((Fintype.equivFin _).symm (u (Fin.succ 0))) ∧
        IsJointChainCompatible d₀ d₁ D₀ D₁ (u ∘ Fin.succ)) :=
  ⟨fun h ↦ ⟨h ⟨0, by omega⟩, fun ⟨t, ht⟩ ↦ h ⟨t + 1, by omega⟩⟩,
   fun ⟨h0, ht⟩ ⟨t, hlt⟩ ↦ by cases t with | zero => exact h0 | succ t => exact ht ⟨t, by omega⟩⟩

private theorem jointMixedMPOLetter_side_of_ne_zero {d₀ d₁ s χ₀ χ₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} {T₀ : MPOTensor d₀ χ₀} {T₁ : MPOTensor d₁ χ₁}
    {V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ}
    {V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ}
    {W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ}
    {p q : JointMixedPhysical d₀ d₁ D₀ D₁} {x y : Fin χ₀ ⊕ Fin χ₁}
    (h : jointMixedMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ p q x y ≠ 0) :
    x.isRight = jointPhysLeftSide p ∧ y.isRight = jointPhysRightSide p ∧
    x.isRight = jointPhysLeftSide q ∧ y.isRight = jointPhysRightSide q := by
  rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
    try (simp only [jointMixedMPOLetter] at h; exact absurd rfl h)
  all_goals rcases x with _ | _ <;> rcases y with _ | _ <;>
    simp [jointMixedMPOLetter, jointPhysLeftSide, jointPhysRightSide] at h ⊢

/-- Single-site `jointMixedMPO` letters automatically respect right-side `mixedSectorProj`. -/
theorem jointMixedMPO_mul_mixedSectorProj {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (a : Fin r) (i j : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (b : Bool) :
    jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) (i, j) *
        mixedSectorProj χ₀ χ₁ b a =
      if jointPhysRightSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i) = b then
        jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) (i, j)
      else 0 := by
  obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
  obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j
  ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv y) fun z hz ↦ by
    simp [mixedSectorProj_apply, hz]]
  simp only [jointMixedMPO_equivFin, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    mixedSectorProj_apply, and_true, Matrix.ite_apply, Matrix.zero_apply]
  by_cases h0 : jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) p q x y = 0
  · simp [h0]
  · rw [(jointMixedMPOLetter_side_of_ne_zero h0).2.1]; split_ifs <;> simp

/-- Single-site `jointMixedMPO` letters automatically respect left-side `mixedSectorProj`. -/
theorem mixedSectorProj_mul_jointMixedMPO {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (a : Fin r) (i j : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (b : Bool) :
    mixedSectorProj χ₀ χ₁ b a *
        jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) (i, j) =
      if jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm j) = b then
        jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) (i, j)
      else 0 := by
  obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
  obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j
  ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv x) fun z hz ↦ by
    simp [mixedSectorProj_apply, Ne.symm hz]]
  simp only [jointMixedMPO_equivFin, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    mixedSectorProj_apply, and_true, Matrix.ite_apply, Matrix.zero_apply]
  by_cases h0 : jointMixedMPOLetter (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) p q x y = 0
  · simp [h0]
  · rw [(jointMixedMPOLetter_side_of_ne_zero h0).2.2.1]; split_ifs <;> simp

/-- Single-site `weightedJointMixedMPO` letters automatically respect right-side
`mixedSectorProj`. -/
theorem weightedJointMixedMPO_mul_mixedSectorProj {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) (a : Fin r)
    (i j : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (b : Bool) :
    weightedJointMixedMPO B w a (i, j) * mixedSectorProj B.χ₀ B.χ₁ b a =
      if jointPhysRightSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i) = b then
        weightedJointMixedMPO B w a (i, j)
      else 0 := by
  change (jointWeightScale w i j • jointMixedMPO (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a) (B.WA₀ a)
      (B.WA₁ a) (i, j)) * mixedSectorProj B.χ₀ B.χ₁ b a = _
  rw [Matrix.smul_mul, jointMixedMPO_mul_mixedSectorProj]
  split_ifs <;> simp [weightedJointMixedMPO]

/-- Single-site `weightedJointMixedMPO` letters automatically respect left-side
`mixedSectorProj`. -/
theorem mixedSectorProj_mul_weightedJointMixedMPO {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) (a : Fin r)
    (i j : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (b : Bool) :
    mixedSectorProj B.χ₀ B.χ₁ b a * weightedJointMixedMPO B w a (i, j) =
      if jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm j) = b then
        weightedJointMixedMPO B w a (i, j)
      else 0 := by
  change mixedSectorProj B.χ₀ B.χ₁ b a * (jointWeightScale w i j •
      jointMixedMPO (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a) (B.WA₀ a) (B.WA₁ a) (i, j)) = _
  rw [Matrix.mul_smul, mixedSectorProj_mul_jointMixedMPO]
  split_ifs <;> simp [weightedJointMixedMPO]

/-- **Inductive one-site reduction for blocked-word sector row-isometry:**
single-site right-sector compatibility and one-site sector row-isometry imply
`IsJointWordRowIsometry` at every positive block length `L > 0`.
Source: GLM23, Section 5; Böhm--Nill--Szlachányi Def. 2.1. -/
theorem isJointWordRowIsometry_blockOp_of_oneSite {r s d₀ d₁ L : ℕ} {D₀ D₁ : Fin s → ℕ}
    {χ : Fin r → ℕ} (hL : 0 < L) (P : Bool → ∀ a : Fin r, Matrix (Fin (χ a)) (Fin (χ a)) ℂ)
    (T : ∀ a : Fin r, MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (χ a))
    (hRight : ∀ a i j b, T a (i, j) * P b a =
      if jointPhysRightSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i) = b then
        T a (i, j) else 0)
    (hRow1 : ∀ a i j, ∑ k, T a (i, k) * (T a (j, k))ᴴ =
      if i = j then
        P (jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i)) a
      else 0) :
    IsJointWordRowIsometry hL P (fun a ↦ (T a).blockOp L) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  induction n with
  | zero =>
    intro a u v
    rw [show (∑ w, (T a).blockOp 1 (u, w) * ((T a).blockOp 1 (v, w))ᴴ) =
        ∑ k, T a (u 0, k) * (T a (v 0, k))ᴴ from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun w ↦ by simp]
    rw [hRow1 a (u 0) (v 0)]
    have hc : IsJointChainCompatible d₀ d₁ D₀ D₁ u := fun t ↦ t.elim0
    have huv : u = v ↔ u 0 = v 0 := ⟨(congrFun · 0), fun h ↦ funext fun i ↦ Fin.eq_zero i ▸ h⟩
    simp [hc, huv]
  | succ n ih =>
    intro a u v
    have hsplit : (∑ w, (T a).blockOp (n + 2) (u, w) * ((T a).blockOp (n + 2) (v, w))ᴴ) =
        ∑ w₀, T a (u 0, w₀) *
          (∑ w', (T a).blockOp (n + 1) (u ∘ Fin.succ, w') *
            ((T a).blockOp (n + 1) (v ∘ Fin.succ, w'))ᴴ) * (T a (v 0, w₀))ᴴ := by
      rw [← (finSuccFunEquiv _ (n + 1)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      change (T a).blockOp (n + 2) (u, Fin.cases w₀ w') *
          ((T a).blockOp (n + 2) (v, Fin.cases w₀ w'))ᴴ = _
      rw [MPTensor.blockOp_succ_apply (T a) (n + 1) u, MPTensor.blockOp_succ_apply (T a) (n + 1) v,
        Fin.cases_zero, show Fin.cases w₀ w' ∘ Fin.succ = w' from funext fun _ ↦ rfl,
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, ih (Nat.succ_pos n) a (u ∘ Fin.succ) (v ∘ Fin.succ)]
    have hcomp_iff := isJointChainCompatible_succ_iff u
    have huv_iff : u = v ↔ u 0 = v 0 ∧ u ∘ Fin.succ = v ∘ Fin.succ :=
      ⟨(· ▸ ⟨rfl, rfl⟩), fun ⟨h0, ht⟩ ↦ funext (Fin.cases h0 (congrFun ht))⟩
    by_cases htail : u ∘ Fin.succ = v ∘ Fin.succ ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ (u ∘ Fin.succ)
    · rw [ite_eq_left htail]
      have h0eq : (u ∘ Fin.succ) ⟨0, Nat.succ_pos n⟩ = (u ∘ Fin.succ) 0 := rfl
      rw [h0eq]
      by_cases hlink : jointPhysRightSide ((Fintype.equivFin _).symm (u 0)) =
          jointPhysLeftSide ((Fintype.equivFin _).symm ((u ∘ Fin.succ) 0))
      · have hmul (w₀) : T a (u 0, w₀) *
            P (jointPhysLeftSide ((Fintype.equivFin _).symm ((u ∘ Fin.succ) 0))) a =
            T a (u 0, w₀) := by rw [hRight a (u 0) w₀, ite_eq_left hlink]
        simp_rw [hmul]; rw [hRow1 a (u 0) (v 0)]
        have hc : IsJointChainCompatible d₀ d₁ D₀ D₁ u := hcomp_iff.2 ⟨hlink, htail.2⟩
        by_cases h0 : u 0 = v 0 <;> simp [huv_iff, h0, htail.1, hc]
      · have hmul (w₀) : T a (u 0, w₀) *
            P (jointPhysLeftSide ((Fintype.equivFin _).symm ((u ∘ Fin.succ) 0))) a = 0 := by
          rw [hRight a (u 0) w₀, ite_eq_right hlink]
        have hnc : ¬ IsJointChainCompatible d₀ d₁ D₀ D₁ u := fun hc ↦ hlink (hcomp_iff.1 hc).1
        simp_rw [hmul]; simp [hnc]
    · have hnot : ¬ (u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u) := fun ⟨he, hc⟩ ↦
        htail ⟨(huv_iff.1 he).2, (hcomp_iff.1 hc).2⟩
      simp [htail, hnot]

/-- **Inductive one-site reduction for blocked-word sector column-isometry:**
single-site left-sector compatibility and one-site sector column-isometry imply
`IsJointWordColIsometry` at every positive block length `L > 0`.
Source: GLM23, Section 5; Böhm--Nill--Szlachányi Def. 2.1. -/
theorem isJointWordColIsometry_blockOp_of_oneSite {r s d₀ d₁ L : ℕ} {D₀ D₁ : Fin s → ℕ}
    {χ : Fin r → ℕ} (hL : 0 < L) (P : Bool → ∀ a : Fin r, Matrix (Fin (χ a)) (Fin (χ a)) ℂ)
    (T : ∀ a : Fin r, MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (χ a))
    (hLeft : ∀ a i j b, P b a * T a (i, j) =
      if jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm j) = b then
        T a (i, j) else 0)
    (hCol1 : ∀ a i j, ∑ k, (T a (k, i))ᴴ * T a (k, j) =
      if i = j then
        P (jointPhysRightSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i)) a
      else 0) :
    IsJointWordColIsometry hL P (fun a ↦ (T a).blockOp L) := by
  have hLeftBlock : ∀ (m : ℕ) (a : Fin r) (w v : Fin (m + 1) → _) (b : Bool),
      P b a * (T a).blockOp (m + 1) (w, v) =
        if jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm (v 0)) = b
          then (T a).blockOp (m + 1) (w, v) else 0 := by
    intro m a w v b
    cases m with
    | zero => simpa [MPTensor.blockOp_one] using hLeft a (w 0) (v 0) b
    | succ m =>
      rw [MPTensor.blockOp_succ_apply, ← Matrix.mul_assoc, hLeft a (w 0) (v 0) b]
      split_ifs <;> simp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  induction n with
  | zero =>
    intro a u v
    rw [show (∑ w, ((T a).blockOp 1 (w, u))ᴴ * (T a).blockOp 1 (w, v)) =
        ∑ k, (T a (k, u 0))ᴴ * T a (k, v 0) from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun w ↦ by simp]
    rw [hCol1 a (u 0) (v 0)]
    have hc : IsJointChainCompatible d₀ d₁ D₀ D₁ u := fun t ↦ t.elim0
    have huv : u = v ↔ u 0 = v 0 := ⟨(congrFun · 0), fun h ↦ funext fun i ↦ Fin.eq_zero i ▸ h⟩
    simp [hc, huv]
  | succ n ih =>
    intro a u v
    have hsplit : (∑ w, ((T a).blockOp (n + 2) (w, u))ᴴ * (T a).blockOp (n + 2) (w, v)) =
        ∑ w', ((T a).blockOp (n + 1) (w', u ∘ Fin.succ))ᴴ *
          ((∑ w₀, (T a (w₀, u 0))ᴴ * T a (w₀, v 0)) *
            (T a).blockOp (n + 1) (w', v ∘ Fin.succ)) := by
      rw [← (finSuccFunEquiv _ (n + 1)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
      change ((T a).blockOp (n + 2) (Fin.cases w₀ w', u))ᴴ *
          (T a).blockOp (n + 2) (Fin.cases w₀ w', v) = _
      rw [MPTensor.blockOp_succ_apply (T a) (n + 1) _ u,
        MPTensor.blockOp_succ_apply (T a) (n + 1) _ v, Fin.cases_zero,
        show Fin.cases w₀ w' ∘ Fin.succ = w' from funext fun _ ↦ rfl, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, hCol1 a (u 0) (v 0)]
    have hcomp_iff := isJointChainCompatible_succ_iff u
    have huv_iff : u = v ↔ u 0 = v 0 ∧ u ∘ Fin.succ = v ∘ Fin.succ :=
      ⟨(· ▸ ⟨rfl, rfl⟩), fun ⟨h0, ht⟩ ↦ funext (Fin.cases h0 (congrFun ht))⟩
    by_cases h0 : u 0 = v 0
    · rw [ite_eq_left h0]
      by_cases hlink : jointPhysLeftSide ((Fintype.equivFin _).symm ((v ∘ Fin.succ) 0)) =
          jointPhysRightSide ((Fintype.equivFin _).symm (u 0))
      · have hmul (w') : P (jointPhysRightSide ((Fintype.equivFin _).symm (u 0))) a *
            (T a).blockOp (n + 1) (w', v ∘ Fin.succ) =
            (T a).blockOp (n + 1) (w', v ∘ Fin.succ) := by
          rw [hLeftBlock n a w' (v ∘ Fin.succ), ite_eq_left hlink]
        simp_rw [hmul]; rw [ih (Nat.succ_pos n) a (u ∘ Fin.succ) (v ∘ Fin.succ)]
        by_cases htail : u ∘ Fin.succ = v ∘ Fin.succ ∧
            IsJointChainCompatible d₀ d₁ D₀ D₁ (u ∘ Fin.succ)
        · have huv : u = v := huv_iff.2 ⟨h0, htail.1⟩
          have hc : IsJointChainCompatible d₀ d₁ D₀ D₁ u :=
            hcomp_iff.2 ⟨by rw [← hlink, huv]; rfl, htail.2⟩
          rw [ite_eq_left htail, ite_eq_left ⟨huv, hc⟩]; rfl
        · have hnot : ¬ (u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u) := fun ⟨he, hc⟩ ↦
            htail ⟨(huv_iff.1 he).2, (hcomp_iff.1 hc).2⟩
          simp [htail, hnot]
      · have hmul (w') : P (jointPhysRightSide ((Fintype.equivFin _).symm (u 0))) a *
            (T a).blockOp (n + 1) (w', v ∘ Fin.succ) = 0 := by
          rw [hLeftBlock n a w' (v ∘ Fin.succ), ite_eq_right hlink]
        have hnot : ¬ (u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u) := fun ⟨he, hc⟩ ↦
          hlink (by rw [← he]; exact (hcomp_iff.1 hc).1.symm)
        simp_rw [hmul]; simp [hnot]
    · have hnot : ¬ (u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u) := fun ⟨he, _⟩ ↦
        h0 (huv_iff.1 he).1
      simp [h0, hnot]

namespace JointMixedFusionData
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (D : JointMixedFusionData r s d₀ d₁ D₀ D₁)

/-- **Full multi-block BNS C\*-weak-Hopf axioms from purely one-site (`L = 1`) conditions:**
eliminates the blocked-word hypothesis at `D.spanLength` via
`isJointWordRowIsometry_blockOp_of_oneSite` and `isJointWordColIsometry_blockOp_of_oneSite`.
Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Section 5 and Appendix B. -/
theorem weakHopfAxioms_of_oneSiteIsometry
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1)
    (U : ∀ a, Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ)
    (hUnit : ∀ a, (U a)ᴴ * U a = 1)
    (hAdjU : ∀ a i k, physicalAdjointTensor (D.jointMPO a) (i, k) =
      U a * D.jointMPO (D.dual a) (i, k) * (U a)ᴴ)
    (hIsoF₀ : ∀ a b c μ, D.VF₀ a b c μ = (D.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, D.VF₁ a b c μ = (D.WF₁ a b c μ)ᴴ)
    (hRow1 : ∀ a i j, ∑ k, D.jointMPO a (i, k) * (D.jointMPO a (j, k))ᴴ =
      if i = j then
        mixedSectorProj D.χ₀ D.χ₁
          (jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i)) a
      else 0)
    (hCol1 : ∀ a i j, ∑ k, (D.jointMPO a (k, i))ᴴ * D.jointMPO a (k, j) =
      if i = j then
        mixedSectorProj D.χ₀ D.χ₁
          (jointPhysRightSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i)) a
      else 0) :
    IsBNSWeakHopfData D.boundaryStar D.weakHopfRepresentation.pullThrough
      D.weakHopfRepresentation.integral :=
  D.weakHopfAxioms hComp₀ hComp₁ U hUnit hAdjU hIsoF₀ hIsoF₁
    (isJointWordRowIsometry_blockOp_of_oneSite D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      D.jointMPO (weightedJointMixedMPO_mul_mixedSectorProj D.toJointMixedFusionBase D.w) hRow1)
    (isJointWordColIsometry_blockOp_of_oneSite D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      D.jointMPO (mixedSectorProj_mul_weightedJointMixedMPO D.toJointMixedFusionBase D.w) hCol1)

/-- Reindexing a sum basis commutes with the product \(A B^\dagger\). -/
theorem submatrix_mul_conjTranspose_submatrix {m n : ℕ}
    (A B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ =
      (A * Bᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

/-- Reindexing a sum basis commutes with the product \(A^\dagger B\). -/
theorem conjTranspose_submatrix_mul_submatrix {m n : ℕ}
    (A B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    (A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ *
      B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (Aᴴ * B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

end JointMixedFusionData

end MPSTensor.MPOSymmetry
