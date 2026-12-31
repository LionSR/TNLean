/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
public import TNLean.MPS.Operator.Unitary.Simple
public import TNLean.MPS.Operator.Unitary.SourceUV
public import TNLean.MPS.Operator.Unitary.StandardForm
public import TNLean.MPS.MPU.Simple.SourceVCompleteNetwork
public import QICLean.Analysis.Isometry.UnitaryKronecker
import TNLean.MPS.MPU.Index.CompositionIndex
import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative
import TNLean.MPS.MPU.Simple.SimpleReduction
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking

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
Canonical reduction also preserves simplicity at the given physical scale, so
every simple MPU admits a reduced simple canonical-form-II representative and
corresponding two-site standard form without preliminary blocking.

**Scope restriction (reduced full support):**
`IsMPUCanonicalFormII.twoSiteStandardFormData` and
`IsMPUCanonicalFormII.exists_twoSiteStandardFormData_blockOp` use a chosen
canonical-form-II representative with full ambient support; bare `IsMPU` does
not provide that same-tensor presentation. This is the admissible reading of
arXiv:1703.09188, Definition `SF`, lines 619--622. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.

## References

- arXiv:1703.09188, canonical-form discussion, Definition III.2, Theorem III.8,
  equations `uuvv` and `StandardForm`, and Definition `SF`, lines 257--374 and
  532--622.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators
open Matrix

/-- The identity matrix is unitary between its row and column spaces. -/
theorem Matrix.isUnitaryBetween_one {m : Type*} [Fintype m] [DecidableEq m] :
    (1 : Matrix m m ℂ).IsUnitaryBetween :=
  (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr (one_mem _)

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

/-- The slice of a gate at one physical output pair, as an `ℓ × r` matrix. -/
def gateSlice {α : Type*} {ℓ r : ℕ} (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (j : α × α) :
    Matrix (Fin ℓ) (Fin r) ℂ :=
  fun t s => u (t, s) j

namespace TwoSiteStandardFormData

variable {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
  {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
  {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
  {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}

/-- The left half factor at one physical input, a `D × ℓ` matrix. -/
def halfLeft (T : TwoSiteStandardFormData W u v) (i : α) : Matrix (Fin D) (Fin ℓ) ℂ :=
  fun a t => T.X₂ (a, i) t

/-- The right half factor at one physical input, an `r × D` matrix. -/
def halfRight (T : TwoSiteStandardFormData W u v) (i : α) : Matrix (Fin r) (Fin D) ℂ :=
  fun s c => T.X₁ (i, c) s

end TwoSiteStandardFormData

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

/-- Two-site standard-form data for gates $u$, $v$ give data for the gauged gates
$(x\otimes y)u$ and $v(y^\dagger\otimes x^\dagger)$, with half factors $X_1y^\dagger$ and
$X_2x^\dagger$ (ME.tex, proof of Corollary 1.4(c); arXiv:1703.09188, `StandardForm` and
Definition `SF`, lines 603--622). -/
noncomputable def TwoSiteStandardFormData.ofGateGauges
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (data : TwoSiteStandardFormData W u v) (x : unitaryGroup (Fin ℓ) ℂ)
    (y : unitaryGroup (Fin r) ℂ) :
    TwoSiteStandardFormData W ((x : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ (y : Matrix (Fin r) (Fin r) ℂ) * u)
      (v * (star (y : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ star (x : Matrix (Fin ℓ) (Fin ℓ) ℂ))) where
  phys_nonempty := data.phys_nonempty
  bond_pos := data.bond_pos
  left_pos := data.left_pos
  right_pos := data.right_pos
  X₁ := data.X₁ * star (y : Matrix (Fin r) (Fin r) ℂ)
  X₂ := data.X₂ * star (x : Matrix (Fin ℓ) (Fin ℓ) ℂ)
  u_unitary := ((Matrix.isUnitaryBetween_coe_unitaryGroup x).kronecker _ _
    (Matrix.isUnitaryBetween_coe_unitaryGroup y)).mul _ _ data.u_unitary
  v_unitary := data.v_unitary.mul _ _ ((Matrix.isUnitaryBetween_star_coe_unitaryGroup y).kronecker
    _ _ (Matrix.isUnitaryBetween_star_coe_unitaryGroup x))
  v_apply := by
    intro i₁ i₂ s t
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, data.v_apply,
      Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, s']
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  W_apply := by
    intro i j a c
    rw [data.W_apply]
    exact (Matrix.sum_sum_vecMul_star_mul_kronecker_mul (data.X₂ (a, _)) (data.X₁ (_, c))
      u x y _).symm

/-- Source factors with unitary gates $u$ and $v$ supply the standard form of the two-site block,
the half factors being the left factors $X_1$ and $X_2$ of the two cuts.

Source: arXiv:1703.09188, equation `StandardForm` and Definition `SF`, lines
603--622. -/
noncomputable def SourceFactors.twoSiteStandardFormData
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {D : ℕ} [NeZero D]
    {U : MPTensor (α × α) (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (hu : (S.sourceU U).IsUnitaryBetween) (hv : (S.sourceV U).IsUnitaryBetween) :
    TwoSiteStandardFormData (U.blockOp 2) (S.sourceU U) (S.sourceV U) :=
  have hlr : 0 < ℓ[U] * r[U] := by
    have h := hu.1.card_le _
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact (Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le h
  { X₁ := S.X₁
    X₂ := S.X₂
    phys_nonempty := inferInstance
    bond_pos := NeZero.pos D
    left_pos := Nat.pos_of_mul_pos_right hlr
    right_pos := Nat.pos_of_mul_pos_left hlr
    u_unitary := hu
    v_unitary := hv
    v_apply := fun _ _ _ _ ↦ rfl
    W_apply := S.blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁ U }

/-- The two-site block of a simple MPU in canonical form II has the standard
form supplied by its source cuts, with both gates unitary.

Source: arXiv:1703.09188, equation `StandardForm` and Definition `SF`, lines
603--622. -/
noncomputable def IsMPUCanonicalFormII.twoSiteStandardFormData
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    TwoSiteStandardFormData (U.blockOp 2)
      (sourceU U hU.ρ hU.ρ_posDef) (sourceV U hU.ρ hU.ρ_posDef) :=
  have := hU.nonempty_phys
  have := hU.neZero_bond
  (sourceFactors U hU.ρ hU.ρ_posDef).twoSiteStandardFormData
    ((hU.isMPUSimple_tfae.out 1 3).mp hsimple) ((hU.isMPUSimple_tfae.out 1 4).mp hsimple)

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

section SimpleCanonicalRepresentative

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A simple MPU has a simple canonical-form-II representative of no larger
bond dimension, generating exactly the same positive-length periodic family.
Simplicity is transported through the normal-target full-word reduction, not
inferred from periodic equality alone.

Source: arXiv:1703.09188, canonical-form discussion and Definition III.2,
lines 257--374. -/
theorem IsMPUSimple.exists_reduced_cfii_representative
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U) :
    ∃ (E : ℕ) (_hE : 0 < E) (V : MPTensor (α × α) (Fin E))
      (_hV : IsMPUCanonicalFormII V),
      IsMPUSimple V ∧ E ≤ D ∧
        (∀ N : ℕ, 0 < N → mpo V N = mpo U N) := by
  obtain ⟨E, hE, V, hV, hdim, hsame⟩ := hU.isMPU.exists_reduced_cfii_representative
  obtain ⟨A, B, hred⟩ := exists_isReduction_of_mpo_eq_cfii hV
    (fun N hN ↦ (hsame N hN).symm)
  exact ⟨E, hE, V, hV, hV.isMPUSimple_of_isReduction hU hred, hdim, hsame⟩

/-- Every simple MPU admits a reduced standard-form representative whose two
gates are literally the corrected source gates of that representative.
The representative is already simple before the single two-site blocking
appearing in the source standard form. There is no canonical-form, full-support,
or prescribed-factor hypothesis on the input tensor.

Source: arXiv:1703.09188, Theorem III.8 (`ThmFund1`), equation `StandardForm`,
and Definition III.9 (`SF`), lines 563--622. -/
theorem IsMPUSimple.exists_reduced_twoSiteStandardFormData
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U) :
    ∃ (E : ℕ) (_hE : 0 < E) (V : MPTensor (α × α) (Fin E))
      (hV : IsMPUCanonicalFormII V),
      IsMPUSimple V ∧ E ≤ D ∧
        (∀ N : ℕ, 0 < N → mpo V N = mpo U N) ∧
        Nonempty (TwoSiteStandardFormData (V.blockOp 2)
          (sourceU V hV.ρ hV.ρ_posDef) (sourceV V hV.ρ hV.ρ_posDef)) := by
  obtain ⟨E, hE, V, hV, hsimple, hdim, hsame⟩ := hU.exists_reduced_cfii_representative
  exact ⟨E, hE, V, hV, hsimple, hdim, hsame, ⟨hV.twoSiteStandardFormData hsimple⟩⟩

end SimpleCanonicalRepresentative

end MPOTensor
