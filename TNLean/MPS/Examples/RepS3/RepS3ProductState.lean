/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.RepS3.RepS3RegularModule
import QICLean.Algebra.Matrix.MatrixSingleSpan

/-!
# A product state symmetric under `Rep(S₃)`

The product state `|e…e⟩` over the group elements of `S₃` is an eigenvector of the operators of
`Rep(S₃)` on every closed chain, although no choice of exact fusion maps makes all their
`F`-symbols one.

* `repS3MPO_isMPOSymmetric_repS3UnitState`: the eigenvalues are the dimensions `1`, `2`, `1`.
* `exists_fusionFMatrix_ne_one_repS3MPO`: the `F`-symbols are not trivial.

Source: arXiv:2011.12127, lines 1399--1417. The statement there needs the action multiplicities
to be one; see `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.
-/

@[expose] public section

open scoped Matrix
open MPTensor
open MPOTensor (mulTensor actTensor mpo_mulVec_mpv fusionFMatrix FusionRightMultiplicity
  IsMPOSymmetric)

namespace MPSTensor.MPOSymmetry

/-- A tensor whose only nonzero letter is the identity generates a multiple of one product
state. -/
private theorem mpv_ite_one (D : ℕ) {N : ℕ} (σ : Fin N → Fin 6) :
    mpv (fun i ↦ if i = 0 then 1 else 0 : MPSTensor 6 D) σ = D * if σ = 0 then 1 else 0 := by
  have h : ∀ w : List (Fin 6),
      Kraus.evalWord (fun i ↦ if i = 0 then 1 else 0 : MPSTensor 6 D) w =
        if ∀ i ∈ w, i = 0 then 1 else 0 := by
    intro w
    induction w with
    | nil => simp
    | cons i w ih => by_cases hi : i = 0 <;> simp [ih, hi]
  rw [mpv_eq, coeff_eq, h]
  by_cases hσ : σ = 0
  · simp [hσ]
  · have : ¬ ∀ i, σ i = 0 := fun h ↦ hσ (funext h)
    simp [hσ, this]

/-- The product state `|e…e⟩` over the group elements of `S₃`, with bond dimension one. -/
def repS3UnitState : MPSTensor 6 1 := fun g ↦ if g = 0 then 1 else 0

/-- The product state `|e…e⟩` is normal. -/
theorem repS3UnitState_isNormal : Kraus.IsNormal repS3UnitState := by
  refine Kraus.IsInjective.isNormal (Submodule.eq_top_of_forall_single_mem _ fun i j ↦ ?_)
  refine Submodule.subset_span ⟨0, ?_⟩
  ext k l
  fin_cases i; fin_cases j; fin_cases k; fin_cases l
  simp [repS3UnitState]

/-- **A normal state symmetric under all of `Rep(S₃)`.** On every closed chain the product state
`|e…e⟩` is an eigenvector of the operators, with the dimensions `1`, `2`, `1` as eigenvalues. -/
theorem repS3MPO_isMPOSymmetric_repS3UnitState :
    IsMPOSymmetric repS3MPO repS3UnitState fun a ↦ (repS3Dim a : ℂ) := by
  intro a L _
  have hact : actTensor (repS3MPO a) repS3UnitState =
      (fun g ↦ if g = 0 then 1 else 0 : MPSTensor 6 (repS3Dim a * 1)) := by
    funext g
    have h0 : repS3Irrep a 0 = 1 := by
      fin_cases a <;> simp [repS3Irrep, repS3Std, diag2, Matrix.one_fin_two]
    rw [MPOTensor.actTensor_apply, Fintype.sum_eq_single g fun k hk ↦ by simp [repS3MPO, hk.symm]]
    by_cases hg : g = 0
    · subst hg; simp [repS3MPO, repS3UnitState, h0]
    · simp [repS3UnitState, hg]
  rw [mpo_mulVec_mpv, hact]
  funext σ
  have h1 := mpv_ite_one 1 σ
  rw [mpv_ite_one, Pi.smul_apply, show mpv repS3UnitState σ = _ from h1]
  simp

/-- **The `F`-symbols of `Rep(S₃)` are not gauge equivalent to one.** No choice of exact fusion
maps makes every `F` coefficient one, which is what rescaling by scalars `λ` would achieve. This
does not contradict the fibre functor of `Rep(S₃)`, whose multiplicities are the dimensions. All
fusion multiplicities are at most one, and `repS3MPO_isMPOSymmetric_repS3UnitState` gives a normal
state symmetric under the operators, so arXiv:2011.12127, lines 1399--1417, needs action
multiplicities equal to one, as in `MPOTensor.fusionFMatrix_rescale_eq_one_of_singleBlock`. See
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`. -/
theorem exists_fusionFMatrix_ne_one_repS3MPO
    (VF : ∀ a b c, Fin (repS3Mult a b c) →
      Matrix (Fin (repS3Dim c)) (Fin (repS3Dim a * repS3Dim b)) ℂ)
    (WF : ∀ a b c, Fin (repS3Mult a b c) →
      Matrix (Fin (repS3Dim a * repS3Dim b)) (Fin (repS3Dim c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (repS3MPO a) (repS3MPO b))
      (fun q : (c : Fin 3) × Fin (repS3Mult a b c) ↦ repS3MPO q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    ∃ p q, fusionFMatrix VF WF 1 1 1 1 p q ≠ 1 := by
  by_contra! h
  obtain ⟨G, -, hG⟩ := exists_fusionFMatrix_inverse_of_isNormal_separated repS3MPO_isNormal
    repS3Dim_pos repS3MPO_blocksNotGaugePhaseEquiv VF WF hF 1 1 1 1
  let q : Fin 3 → FusionRightMultiplicity repS3Mult 1 1 1 1 := fun f ↦
    ⟨f, 0, ⟨0, by fin_cases f <;> decide⟩⟩
  have h00 := congrFun₂ hG (q 0) (q 0)
  have h01 := congrFun₂ hG (q 0) (q 1)
  have hq : q 0 ≠ q 1 := fun h ↦ absurd (congrArg Sigma.fst h) (by decide)
  simp only [Matrix.mul_apply, h, Matrix.one_apply_eq, Matrix.one_apply_ne hq] at h00 h01
  exact one_ne_zero (h00.symm.trans h01)

end MPSTensor.MPOSymmetry
