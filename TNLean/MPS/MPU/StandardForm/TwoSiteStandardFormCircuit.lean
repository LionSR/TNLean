/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm
public import TNLean.MPS.Operator.Periodic.OperatorCyclicSum
public import QICLean.Algebra.Combinatorics.FinSumPermutation
public import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Periodic circuit of a two-site standard form

For a tensor with supplied two-site standard-form data, the periodic operator
at every positive length is the product of an unshifted layer of the gate `u`
and a cyclically shifted layer of the gate `v`. Both layers are unitary between
their indicated coordinate spaces. Consequently the periodic operator is
unitary, without assuming that the tensor is already an MPU.

The first factor applied to a physical input is `u`; the second is `v`.
At length one the cyclic successor fixes the single site; the displayed pair
order remains in force. Length zero is excluded because the
empty virtual trace is the bond dimension, independently of the two gates.

Source context: arXiv:1703.09188, equations `uuvv`, `uu`, `vdagger`, and
`StandardForm`, and Definition `SF`, lines 532--543 and 603--622. The closed
positive-length identity is derived here from the supplied open contraction.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r N : ℕ}

/-- The product of the supplied gate $u$ on each unshifted pair. Its entries are
$\prod_x u_{h_x,j_x}$, with row pairs in $(\ell,r)$ order.

Source context: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
noncomputable def twoSiteUnshiftedLayer
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) :
    Matrix (Fin N → Fin ℓ × Fin r) (Fin N → α × α) ℂ :=
  fun h j => ∏ x : Fin N, u (h x) (j x)

/-- The product of the supplied gate $v$ on the cyclic pairs joining adjacent
two-site blocks. Its entry is
$\prod_x v_{(i_{x,2},i_{x+1,1}),(h_{x,2},h_{x+1,1})}$.

Source context: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
noncomputable def twoSiteShiftedLayer
    [NeZero N] (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    Matrix (Fin N → α × α) (Fin N → Fin ℓ × Fin r) ℂ :=
  fun i h => ∏ x : Fin N,
    v ((i x).2, (i (x + 1)).1) ((h x).2, (h (x + 1)).1)

/-- Relabel a pair configuration by its second coordinate at site $x$ and
its first coordinate at site $x+1$. The inverse reads the first coordinate
from site $x-1$ and the second from site $x$.

Source context: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
def twoSiteShiftedPairEquiv {β γ : Type*} [NeZero N] :
    (Fin N → β × γ) ≃ (Fin N → γ × β) where
  toFun h x := ((h x).2, (h (x + 1)).1)
  invFun q x := ((q (x - 1)).2, (q x).1)
  left_inv h := by
    funext x
    simp
  right_inv q := by
    funext x
    simp

/-- The unshifted layer is unitary between the physical-pair and
intermediate-pair configuration spaces.

Source context: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
theorem twoSiteUnshiftedLayer_isUnitaryBetween
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (hu : u.IsUnitaryBetween) :
    (twoSiteUnshiftedLayer (N := N) u).IsUnitaryBetween :=
  Matrix.IsUnitaryBetween.piKronecker (fun _ : Fin N ↦ hu)

/-- The shifted layer is unitary between the intermediate-pair and
physical-pair configuration spaces.

Source context: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
theorem twoSiteShiftedLayer_isUnitaryBetween [NeZero N]
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hv : v.IsUnitaryBetween) :
    (twoSiteShiftedLayer (N := N) v).IsUnitaryBetween := by
  have h := Matrix.IsUnitaryBetween.piKronecker (fun _ : Fin N ↦ hv)
  have h' := h.reindex (Matrix.piKronecker fun _ : Fin N ↦ v)
    (twoSiteShiftedPairEquiv (N := N) (β := α) (γ := α)).symm
    (twoSiteShiftedPairEquiv (N := N) (β := Fin ℓ) (γ := Fin r)).symm
  convert h' using 1
  ext i j
  rfl

private theorem cyclic_sum_product [NeZero N]
    (A B : Fin N → Fin D → ℂ) :
    (∑ g : Fin N → Fin D, ∏ x : Fin N, A x (g x) * B x (g (x + 1))) =
      ∏ x : Fin N, ∑ β : Fin D, A x β * B (x - 1) β := by
  have hshift (g : Fin N → Fin D) :
      (∏ x : Fin N, B x (g (x + 1))) =
        ∏ x : Fin N, B (x - 1) (g x) := by
    exact Fintype.prod_equiv (Equiv.addRight 1)
      (fun x : Fin N => B x (g (x + 1)))
      (fun x : Fin N => B (x - 1) (g x)) (by intro x; simp)
  calc
    _ = ∑ g : Fin N → Fin D,
          (∏ x : Fin N, A x (g x)) * (∏ x : Fin N, B x (g (x + 1))) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [Finset.prod_mul_distrib]
    _ = ∑ g : Fin N → Fin D,
          (∏ x : Fin N, A x (g x)) * (∏ x : Fin N, B (x - 1) (g x)) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [hshift g]
    _ = ∑ g : Fin N → Fin D,
          ∏ x : Fin N, A x (g x) * B (x - 1) (g x) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [Finset.prod_mul_distrib]
    _ = _ := (Fintype.prod_sum fun x β => A x β * B (x - 1) β).symm

private theorem cyclic_sum_product_forward [NeZero N]
    (A B : Fin N → Fin D → ℂ) :
    (∑ g : Fin N → Fin D, ∏ x : Fin N, A x (g x) * B x (g (x + 1))) =
      ∏ x : Fin N, ∑ β : Fin D, B x β * A (x + 1) β := by
  rw [cyclic_sum_product A B]
  exact (Fintype.prod_equiv (Equiv.addRight 1)
    (fun x : Fin N => ∑ β : Fin D, B x β * A (x + 1) β)
    (fun x : Fin N => ∑ β : Fin D, A x β * B (x - 1) β)
    (by intro x; simp [mul_comm])).symm

/-- At every positive length, a periodic coefficient is the contraction of
the unshifted $u$ layer with the shifted $v$ layer. The second physical output
of site $x$ joins the first output of site $x+1$, including across the seam.

Source context: arXiv:1703.09188, equations `uuvv` and `StandardForm`,
lines 532--543 and 603--617. -/
theorem TwoSiteStandardFormData.mpo_apply_eq_shifted_mul_unshifted
    [NeZero N] (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D))
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (S : TwoSiteStandardFormData W u v)
    (i j : Fin N → α × α) :
    mpo W N (fun x => (finTwoArrowEquiv α).symm (i x))
        (fun x => (finTwoArrowEquiv α).symm (j x)) =
      (twoSiteShiftedLayer (N := N) v * twoSiteUnshiftedLayer (N := N) u) i j := by
  have hmpo : mpo W N (fun x => (finTwoArrowEquiv α).symm (i x))
      (fun x => (finTwoArrowEquiv α).symm (j x)) =
      ∑ g : Fin N → Fin D,
        ∏ x : Fin N, W ((finTwoArrowEquiv α).symm (i x), (finTwoArrowEquiv α).symm (j x))
          (g x) (g (x + 1)) := by
    rw [mpo_apply, mpoMatrixEntry, evalWord_ofFn]
    have h := MPSTensor.trace_evalWord_eq_sum_cyclic W
      (fun x ↦ ((finTwoArrowEquiv α).symm (i x), (finTwoArrowEquiv α).symm (j x)))
    rw [MPSTensor.evalWord_ofFn_eq_prod] at h
    exact h
  rw [hmpo, Matrix.mul_apply]
  simp only [S.W_apply, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, twoSiteShiftedLayer, twoSiteUnshiftedLayer]
  have hletter (g : Fin N → Fin D) (x : Fin N) :
      (∑ t : Fin ℓ, ∑ s : Fin r,
        S.X₂ (g x, (i x).1) t * u (t, s) (j x) *
          S.X₁ ((i x).2, g (x + 1)) s) =
      ∑ h : Fin ℓ × Fin r,
        (S.X₂ (g x, (i x).1) h.1 *
          S.X₁ ((i x).2, g (x + 1)) h.2) * u h (j x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr₂ fun t _ s _ ↦ ?_
    ring
  simp_rw [hletter]
  simp only [Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  let A : Fin N → Fin D → ℂ := fun x β => S.X₂ (β, (i x).1) (h x).1
  let B : Fin N → Fin D → ℂ := fun x β => S.X₁ ((i x).2, β) (h x).2
  have hbond :
      (∑ g : Fin N → Fin D, ∏ x : Fin N, A x (g x) * B x (g (x + 1))) =
        ∏ x : Fin N,
          v ((i x).2, (i (x + 1)).1) ((h x).2, (h (x + 1)).1) := by
    rw [cyclic_sum_product_forward]
    apply Finset.prod_congr rfl
    intro x _
    rw [S.v_apply]
  calc
    _ = (∑ g : Fin N → Fin D,
          ∏ x : Fin N, A x (g x) * B x (g (x + 1))) *
          ∏ x : Fin N, u (h x) (j x) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro g _
            rw [Finset.prod_mul_distrib]
    _ = _ := by rw [hbond]

/-- Identify a chain of physical pairs with the alphabet of the two-site MPO
tensor, without changing the order of either physical coordinate.

Source context: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
noncomputable def twoSitePairConfigEquiv (α : Type*) (N : ℕ) :
    (Fin N → α × α) ≃ (Fin N → Fin 2 → α) :=
  Equiv.arrowCongr (Equiv.refl (Fin N)) (finTwoArrowEquiv α).symm

/-- At every positive length, the periodic operator in pair coordinates is
the shifted $v$ layer after the unshifted $u$ layer.

Source context: arXiv:1703.09188, equations `uuvv` and `StandardForm`,
lines 532--543 and 603--617. -/
theorem TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted
    [NeZero N] (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D))
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (S : TwoSiteStandardFormData W u v) :
    Matrix.reindex (twoSitePairConfigEquiv α N).symm
        (twoSitePairConfigEquiv α N).symm (mpo W N) =
      twoSiteShiftedLayer (N := N) v * twoSiteUnshiftedLayer (N := N) u := by
  ext i j
  simpa [Matrix.reindex_apply, twoSitePairConfigEquiv, Equiv.arrowCongr,
    Function.comp_def] using
    TwoSiteStandardFormData.mpo_apply_eq_shifted_mul_unshifted W u v S i j

/-- The periodic operator of a supplied two-site standard form is unitary
at every positive length, including length one.

Source context: arXiv:1703.09188, equation `StandardForm` and Definition
`SF`, lines 603--622. -/
theorem TwoSiteStandardFormData.mpo_mem_unitaryGroup
    [NeZero N] (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D))
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (S : TwoSiteStandardFormData W u v) :
    mpo W N ∈ Matrix.unitaryGroup (Fin N → Fin 2 → α) ℂ := by
  have hcircuit :
      (Matrix.reindex (twoSitePairConfigEquiv α N).symm
        (twoSitePairConfigEquiv α N).symm
        (mpo W N)).IsUnitaryBetween := by
    rw [TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted W u v S]
    exact (twoSiteShiftedLayer_isUnitaryBetween v S.v_unitary).mul _ _
      (twoSiteUnshiftedLayer_isUnitaryBetween u S.u_unitary)
  have h := hcircuit.reindex _ (twoSitePairConfigEquiv α N)
    (twoSitePairConfigEquiv α N)
  apply (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
  convert h using 1
  ext i j
  simp [Matrix.reindex_apply]

/-- A supplied two-site standard form generates unitary periodic MPOs at
all lengths required by the MPU predicate.

Source context: arXiv:1703.09188, equation `StandardForm`, Definition `SF`,
and the MPU length convention, lines 319--335 and 603--622. -/
theorem TwoSiteStandardFormData.isMPU
    (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D))
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (S : TwoSiteStandardFormData W u v) : IsMPU W := by
  intro N hN
  let _ : NeZero N := ⟨by omega⟩
  exact TwoSiteStandardFormData.mpo_mem_unitaryGroup W u v S

/-- Flatten ordered pairs into consecutive sites of the original chain.

Source: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
noncomputable def twoSiteChainConfigEquiv (α : Type*) (N : ℕ) :
    (Fin N → α × α) ≃ (Fin (N * 2) → α) :=
  (twoSitePairConfigEquiv α N).trans (Kraus.blockConfigEquiv α N 2)

/-- On every positive even chain, a simple canonical-form-II MPU is the
shifted source-gate layer after the unshifted source-gate layer. At four
original sites this is $v_{23}v_{41}u_{12}u_{34}$.

Source: arXiv:1703.09188, equation `StandardForm` and Definition `SF`,
lines 603--622.

**Scope restriction (canonical form II):** This source-gate corollary uses a
supplied reduced full-support canonical-form-II presentation. Constructing a
simple representative from an arbitrary simple MPU remains the separate
problem documented in `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
The supplied-gate circuit theorems above do not require this presentation. -/
theorem IsMPUCanonicalFormII.mpo_even_eq_source_circuit
    {α : Type*} [Fintype α] [DecidableEq α] {D N : ℕ} [NeZero N]
    {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hS : IsMPUSimple U) :
    Matrix.reindex (twoSiteChainConfigEquiv α N).symm
        (twoSiteChainConfigEquiv α N).symm (mpo U (N * 2)) =
      twoSiteShiftedLayer (N := N) (sourceV U hU.ρ hU.ρ_posDef) *
        twoSiteUnshiftedLayer (N := N) (sourceU U hU.ρ hU.ρ_posDef) := by
  have h := TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted
    (N := N) (U.blockOp 2) (sourceU U hU.ρ hU.ρ_posDef)
    (sourceV U hU.ρ hU.ρ_posDef) (hU.twoSiteStandardFormData hS)
  rw [mpo_blockOp] at h
  exact h

end MPOTensor
