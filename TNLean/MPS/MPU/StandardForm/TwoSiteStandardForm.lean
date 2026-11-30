/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Simple.CanonicalFormBlocking
import TNLean.MPS.MPU.Simple.SourceVCompleteNetwork
import TNLean.MPS.Operator.Unitary.StandardForm

/-!
# Two-site standard form with supplied gates

A two-site standard form consists of two unitary gates and two half factors
whose open-leg contraction is the blocked tensor. The gates are supplied: they
need not be a prescribed choice of source-cut factorization. In particular,
the definition does not assume that the tensor already generates a unitary
family of periodic operators.

For a simple tensor in canonical form II, the paper's source factors give
such a standard form. The two gate unitarity statements are consequences of
the simple-tensor equivalence, not assumptions on the source factors.

**Scope restriction (reduced full support):** The source constructions in this
module use a chosen canonical-form-II representative with full ambient
support; bare `IsMPU` does not provide that same-tensor presentation. This is
the admissible reading of arXiv:1703.09188, Definition `SF`, lines 619--622.
See `docs/paper-gaps/mpu_canonical_form_full_support.tex`.

## References

- arXiv:1703.09188, equations `uuvv` and `StandardForm`, and Definition `SF`,
  lines 532--543 and 603--622.
-/

open scoped Matrix BigOperators
open Matrix

namespace MPOTensor

/-- The open two-site standard form with specified gates
`u : d² → ℓ × r` and `v : r × ℓ → d²`.

The first two tensor letters carry physical output indices `i₁,i₂` and input
indices `j₁,j₂` in their original order. Contracting the virtual ends then
places `v` on the shifted physical pair; no reflected input pair is imposed
on arbitrary supplied gates.

Source: arXiv:1703.09188, equations `uuvv`, `uu`, `vdagger`, and
`StandardForm`, lines 532--543 and 603--617. -/
structure TwoSiteStandardFormData
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D))
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) where
  /-- The physical alphabet is nonempty. -/
  phys_nonempty : Nonempty α
  /-- The bond dimension is positive. -/
  bond_pos : 0 < D
  /-- The left intermediate dimension is positive. -/
  left_pos : 0 < ℓ
  /-- The right intermediate dimension is positive. -/
  right_pos : 0 < r
  /-- The half factor joining the second output leg to the right virtual end. -/
  X₁ : Matrix (α × Fin D) (Fin r) ℂ
  /-- The half factor joining the left virtual end to the first output leg. -/
  X₂ : Matrix (Fin D × α) (Fin ℓ) ℂ
  /-- The gate on the unshifted pair is unitary. -/
  u_unitary : u.IsUnitaryBetween
  /-- The gate on the shifted pair is unitary. -/
  v_unitary : v.IsUnitaryBetween
  /-- The shifted gate is the contraction of the two half factors. -/
  v_apply (i₁ i₂ : α) (s : Fin r) (t : Fin ℓ) :
    v (i₁, i₂) (s, t) = ∑ β : Fin D, X₁ (i₁, β) s * X₂ (β, i₂) t
  /-- The tensor is the open contraction through the unshifted gate. -/
  W_apply (i j : Fin 2 → α) (a c : Fin D) :
    W (i, j) a c = ∑ t : Fin ℓ, ∑ s : Fin r,
      X₂ (a, i 0) t * u (t, s) (j 0, j 1) * X₁ (i 1, c) s

/-- The supplied unshifted unitary identifies the physical pair with its
left and right intermediate spaces, so their matrix sizes multiply to d².
Source: arXiv:1703.09188, StandardForm/SF, lines 603–622. -/
theorem TwoSiteStandardFormData.left_mul_right
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) : ℓ * r = Fintype.card α * Fintype.card α := by
  have h₁ := S.u_unitary.1.card_le u
  have h₂ := S.u_unitary.2.card_le u
  simpa only [Fintype.card_prod, Fintype.card_fin] using Nat.le_antisymm h₂ h₁

/-- The two-site block of a simple MPU in canonical form II has the standard
form supplied by its source cuts, with both gates unitary.

Source: arXiv:1703.09188, equation `StandardForm` and Definition `SF`, lines
603--622. -/
noncomputable def IsMPUCanonicalFormII.twoSiteStandardFormData
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    TwoSiteStandardFormData (U.blockOp 2)
      (sourceU U hU.ρ hU.ρ_posDef) (sourceV U hU.ρ hU.ρ_posDef) := by
  haveI : Nonempty α := hU.nonempty_phys
  letI : NeZero D := hU.neZero_bond
  have hprod : r[U] * ℓ[U] = Fintype.card α * Fintype.card α :=
    (hU.isMPUSimple_tfae.out 1 2).mp hsimple
  have hrl : 0 < r[U] * ℓ[U] := by
    rw [hprod]
    exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let S := sourceFactors U hU.ρ hU.ρ_posDef
  refine {
    X₁ := S.X₁
    X₂ := S.X₂
    phys_nonempty := hU.nonempty_phys
    bond_pos := NeZero.pos D
    left_pos := Nat.pos_of_mul_pos_left hrl
    right_pos := Nat.pos_of_mul_pos_right hrl
    u_unitary := (hU.isMPUSimple_tfae.out 1 3).mp hsimple
    v_unitary := (hU.isMPUSimple_tfae.out 1 4).mp hsimple
    v_apply := by
      intro i₁ i₂ s t
      rfl
    W_apply := by
      intro i j a c
      exact SourceFactors.blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁ U S i j a c
  }

/-- The physical-index equivalence from a direct block of length `2 * k`
to the two-site block of a length-`k` tensor. -/
noncomputable def twoSiteDirectBlockEquiv (α : Type*) (k : ℕ) :
    (Fin (2 * k) → α) ≃ (Fin 2 → Fin k → α) :=
  (Kraus.blockConfigEquiv α 2 k).symm

/-- Decoding the actual two-site physical identification concatenates the
original two block words in their given order. Source: CPSV17, StandardForm,
lines 603–617; this is the original-site blocking convention. -/
theorem ofFn_twoSiteDirectBlockEquiv_symm (α : Type*) (k : ℕ)
    (i : Fin 2 → Fin k → α) :
    List.ofFn ((twoSiteDirectBlockEquiv α k).symm i) =
      List.ofFn (i 0) ++ List.ofFn (i 1) := by
  change List.ofFn (Kraus.blockConfigEquiv α 2 k i) = _
  rw [Kraus.ofFn_blockConfigEquiv]
  simp [List.ofFn_succ]

/-- In the source's length convention, the two-site block of a length-`k`
block is direct blocking by `2 * k`, after its physical-index relabeling.

Source: arXiv:1703.09188, lines 603--617. -/
theorem reindexPhysical_blockOp_two_blockOp_two_mul
    {α : Type*} {D : ℕ} (U : MPTensor (α × α) (Fin D)) (k : ℕ) :
    reindexPhysical (twoSiteDirectBlockEquiv α k)
        ((U.blockOp k).blockOp 2) = U.blockOp (2 * k) := by
  funext ⟨i, j⟩
  simp only [reindexPhysical, MPTensor.blockOp_blockOp, twoSiteDirectBlockEquiv]
  congr 1
  refine Prod.ext ?_ ?_ <;>
    · funext r
      exact congrFun ((Kraus.blockConfigEquiv α 2 k).apply_symm_apply _) r

/-- A canonical-form-II MPU has a positive simple block of length at most
`D * D` whose two-site block has the supplied source standard form. Its
physical coordinates agree with direct blocking by `2 * k` through the
displayed equivalence. The source cuts and gates are formed on the same
length-`k` block, with the fixed matrix recorded by the original datum.

Source: arXiv:1703.09188, Proposition III.3(ii), Theorem `ThmFund1`, and
Definition `SF`, lines 378--427 and 563--622. -/
theorem IsMPUCanonicalFormII.exists_twoSiteStandardFormData_blockOp
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    ∃ k : ℕ, 0 < k ∧ k ≤ D * D ∧
      IsMPUSimple (U.blockOp k) ∧
      Nonempty (TwoSiteStandardFormData ((U.blockOp k).blockOp 2)
        (sourceU (U.blockOp k) hU.ρ hU.ρ_posDef)
        (sourceV (U.blockOp k) hU.ρ hU.ρ_posDef)) ∧
      MPOTensor.reindexPhysical (twoSiteDirectBlockEquiv α k)
        ((U.blockOp k).blockOp 2) = U.blockOp (2 * k) := by
  have := hU.nonempty_phys
  have := hU.neZero_bond
  have hk : 0 < D * D := Nat.mul_pos (NeZero.pos D) (NeZero.pos D)
  have hsimple := hU.isMPU.blockOp_sq_isMPUSimple
  refine ⟨D * D, hk, le_rfl, hsimple, ?_,
    reindexPhysical_blockOp_two_blockOp_two_mul U (D * D)⟩
  exact ⟨(hU.blockOp (D * D) hk).twoSiteStandardFormData hsimple⟩

end MPOTensor
