/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCyclicWordSpan

/-!
# Dimension of a periodic boundary space

The opposite cyclic degree pairs the sector at \(u\) with that at \(u+R\).
The trace of the projection onto these matrix corners sums their dimensions.
This gives equality for a resolution of the identity and a lower bound for an
incomplete family of orthogonal projections.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace MPSTensor

/-- The subspace of `Fin D → ℂ` equal to the range of `Matrix.toLin' P`. -/
abbrev projRange {D : ℕ} (P : Matrix (Fin D) (Fin D) ℂ) : Submodule ℂ (Fin D → ℂ) :=
  LinearMap.range (Matrix.toLin' P)

/-- A nonzero projector has positive rank. -/
theorem finrank_projRange_pos {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hne : P ≠ 0) : 0 < Module.finrank ℂ (projRange P) :=
  Nat.pos_of_ne_zero fun h ↦ hne <| Matrix.toLin'.injective <|
    (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)).trans (map_zero _).symm

/-- The trace of an orthogonal projection is the dimension of its range. -/
theorem trace_eq_finrank_projRange {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hP : IsOrthogonalProjection P) : Matrix.trace P = Module.finrank ℂ (projRange P) := by
  have h : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hP.right]
  exact (Matrix.trace_mulVecLin_eq P).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ h).trace

/-- The sector ranks of a resolution of the identity sum to the bond dimension. -/
theorem sum_finrank_projRange_eq {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hSum : ∑ u : ZMod m, Q u = 1) :
    ∑ u : ZMod m, Module.finrank ℂ (projRange (Q u)) = D := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum, ← Finset.sum_congr rfl fun u _ ↦ trace_eq_finrank_projRange (hProj u),
    ← Matrix.trace_sum, hSum, Matrix.trace_one, Fintype.card_fin]

private theorem cyclic_projection_rank {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hOrtho : ∀ u v, u ≠ v → Q u * Q v = 0)
    (R : ℕ) :
    ∃ V : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ), V ≤ cyclicBoundarySpace Q R ∧
      (∑ u, Q u = 1 → cyclicBoundarySpace Q R ≤ V) ∧
    ∑ u : ZMod m, Module.finrank ℂ (projRange (Q u)) *
        Module.finrank ℂ (projRange (Q (u + (R : ZMod m)))) =
      Module.finrank ℂ V := by
  -- `Φ X = ∑ u, Q (u + R) * X * Q u` is idempotent with range in the cyclic boundary space.
  let Φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    ∑ u : ZMod m, LinearMap.mulLeft ℂ (Q (u + R)) ∘ₗ LinearMap.mulRight ℂ (Q u)
  have hΦ (X : Matrix (Fin D) (Fin D) ℂ) : Φ X = ∑ u : ZMod m, Q (u + R) * (X * Q u) := by
    simp [Φ]
  have hQ (u v : ZMod m) : Q u * Q v = if u = v then Q u else 0 := by
    split_ifs with h
    · rw [← h, (hProj u).right]
    · exact hOrtho u v h
  have hleft (X : Matrix (Fin D) (Fin D) ℂ) (v : ZMod m) :
      Q (v + R) * Φ X = Q (v + R) * (X * Q v) := by
    simp [hΦ, Matrix.mul_sum, ← Matrix.mul_assoc, hQ, ite_mul]
  have hright (X : Matrix (Fin D) (Fin D) ℂ) (v : ZMod m) :
      Φ X * Q v = Q (v + R) * (X * Q v) := by
    simp [hΦ, Matrix.sum_mul, Matrix.mul_assoc, hQ, mul_ite]
  have hidem : IsIdempotentElem Φ := by
    refine LinearMap.ext fun X ↦ ?_
    rw [mul_apply_eq_comp, hΦ (Φ X), hΦ X]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hΦ X, hright, ← Matrix.mul_assoc, (hProj _).right]
  have hrange : LinearMap.range Φ ≤ cyclicBoundarySpace Q R := by
    rintro _ ⟨X, rfl⟩ v
    rw [hleft, hright]
  refine ⟨_, hrange, ?_, Nat.cast_injective (R := ℂ) ?_⟩
  · intro hSum X hX
    refine ⟨X, ?_⟩
    rw [hΦ]
    have hterm (u : ZMod m) : Q (u + R) * (X * Q u) = X * Q u := by
      rw [← mul_assoc, hX u, mul_assoc, (hProj u).2]
    simp only [hterm, ← Matrix.mul_sum, hSum, mul_one]
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace, Nat.cast_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Nat.cast_mul, ← trace_eq_finrank_projRange (hProj _), ← trace_eq_finrank_projRange (hProj _),
    Matrix.linearMap_trace_eq_sum_apply_single]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    ← Matrix.mul_assoc, Matrix.entry_mul_single_mul, Matrix.trace, Matrix.diag_apply,
    Finset.sum_mul_sum, mul_comm]
  exact Finset.sum_comm

/-- The dimension of `cyclicBoundarySpace Q R` is at least the sum of the products
`dim(im Q_u) * dim(im Q_{u + R})` across all cyclic sectors `u : ZMod m`. -/
theorem sum_mul_finrank_projRange_le_dualCyclic {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hOrtho : ∀ u v, u ≠ v → Q u * Q v = 0)
    (R : ℕ) :
    ∑ u : ZMod m, Module.finrank ℂ (projRange (Q u)) *
        Module.finrank ℂ (projRange (Q (u + (R : ZMod m)))) ≤
      Module.finrank ℂ (cyclicBoundarySpace Q R) := by
  obtain ⟨_, hV, _, he⟩ := cyclic_projection_rank hProj hOrtho R
  exact he.trans_le (Submodule.finrank_mono hV)

/-- Exact sector-pair count for the opposite cyclic degree. -/
theorem finrank_cyclicBoundarySpace {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hOrtho : ∀ u v, u ≠ v → Q u * Q v = 0)
    (hSum : ∑ u, Q u = 1) (R : ℕ) :
    Module.finrank ℂ (cyclicBoundarySpace Q R) =
      ∑ u, Module.finrank ℂ (projRange (Q u)) * Module.finrank ℂ (projRange (Q (u + R))) := by
  obtain ⟨_, hV, hV', he⟩ := cyclic_projection_rank hProj hOrtho R
  rw [he, le_antisymm hV (hV' hSum)]

/-- Every periodic boundary space has at least as many degrees of freedom as its bond. -/
theorem PeriodicCyclicSpanData.bond_le_finrank_cyclicBoundarySpace
    {α : Type*} [Fintype α] {D m L₀ : ℕ} [NeZero m] {A : MPTensor α (Fin D)}
    (C : PeriodicCyclicSpanData A m L₀) (R : ℕ) :
    D ≤ Module.finrank ℂ (cyclicBoundarySpace C.Q R) := by
  refine (sum_finrank_projRange_eq C.proj C.sum_eq_one).symm.trans_le
    (le_trans ?_ (sum_mul_finrank_projRange_le_dualCyclic C.proj C.ortho R))
  exact Finset.sum_le_sum fun _ _ ↦ Nat.le_mul_of_pos_right _ (finrank_projRange_pos (C.ne_zero _))

/-- Choosing coordinates on the range of an idempotent gives a rectangular
factorization with the identity in the reverse order. -/
theorem exists_factorization_of_finrank_projRange {D r : ℕ}
    {P : Matrix (Fin D) (Fin D) ℂ} (hP : P * P = P) (hr : Module.finrank ℂ (projRange P) = r) :
    ∃ (L : Matrix (Fin D) (Fin r) ℂ) (R : Matrix (Fin r) (Fin D) ℂ), L * R = P ∧ R * L = 1 := by
  subst r
  let V := projRange P
  let e := (Module.finBasis ℂ V).equivFun
  let l := V.subtype ∘ₗ e.symm.toLinearMap
  let p := e.toLinearMap ∘ₗ (P.mulVecLin).rangeRestrict
  let L := LinearMap.toMatrix' l
  let R := LinearMap.toMatrix' p
  have hRL : R * L = 1 := by
    have hfix (x : V) : (P.mulVecLin).rangeRestrict x.val = x := by
      apply Subtype.ext
      obtain ⟨v, hv⟩ := x.property
      change P.mulVecLin v = x.val at hv
      change P.mulVecLin x.val = x.val
      rw [← hv, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hP]
    have he : p ∘ₗ l = LinearMap.id := by
      refine LinearMap.ext fun x ↦ ?_
      exact (congrArg e (hfix (e.symm x))).trans (e.apply_symm_apply x)
    rw [show R = LinearMap.toMatrix' p from rfl, show L = LinearMap.toMatrix' l from rfl,
      ← LinearMap.toMatrix'_comp, he, LinearMap.toMatrix'_id]
  have hLR : L * R = P := by
    have he : l ∘ₗ p = P.mulVecLin := by
      refine LinearMap.ext fun x ↦ ?_
      exact congrArg Subtype.val (e.symm_apply_apply (P.mulVecLin.rangeRestrict x))
    rw [show R = LinearMap.toMatrix' p from rfl, show L = LinearMap.toMatrix' l from rfl,
      ← LinearMap.toMatrix'_comp, he, Matrix.toMatrix'_mulVecLin]
  exact ⟨L, R, hLR, hRL⟩

end MPSTensor
