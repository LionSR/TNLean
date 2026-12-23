/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import QICLean.Algebra.Kronecker.MaximallyEntangled
import QICLean.Algebra.Unitary.SymplecticOrthogonalFour
import TNLean.MPS.MPU.Symmetry.Phases.PointwiseStandardFormPath
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
import TNLean.MPS.Operator.Product.OperatorProduct

/-!
# Conjugation obstructions: multiplicative extensions, real three-layer circuits, and examples

Sharpens the even-rank conjugation frontier (arXiv:1703.09188,
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`):

1. **No multiplicative extension of `det u` or `det v`:** `firstQubitRightShiftTensor` conjugates
   `(czGate, 1)` into `(1, czGate)`, obstructing multiplicative extensions into commutative monoids.
2. **Real three-layer `on-site · inter-site · on-site` circuits:** single-spin outer layers absorb
   into `HasTwoSiteStandardForm`; even with entangling interior gates `U₁, V, U₂ ∈ O(4)` whose
   endpoint satisfies `U₂(1)ᴴ = (P ⊗ Q) * D` (`P, Q ∈ O(2)`, `D` diagonal), no path joins `Id` to
   brickwork `CZ`.
3. **Pointwise-standard-form companions to `ex:all-phases-under-conjugation` and
   `prop:eqiv-U1-U2-conjugate`:** exact even-rank 8-phase classification, exact `d % 4 ≠ 2`
   classification for `(swapMatrix d, 1)` vs. `(1, swapMatrix d)`, and the `d = 4k + 2` obstruction.

**Scope restriction (pointwise-standard-form and real-three-layer loci):** Section 2 restricts to
real three-layer circuits and Section 3 to `StrictlyEquivalentUnderSymmetryPointwiseStandardForm`;
neither asserts the unrestricted "only if" direction of Theorem `prop:conjsym-strict-equiv` or the
unrestricted `d = 4k + 2` separation of Proposition `prop:eqiv-U1-U2-conjugate`. See
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.
-/

open scoped Matrix Kronecker BigOperators
open Matrix

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

/-! ### Auxiliary lemmas on layers, `czGate`, and tensor composition -/

private theorem czGate_props :
    czGate.IsUnitaryBetween ∧ czGate.map (starRingEnd ℂ) = czGate ∧ czGate.det = -1 := by
  refine ⟨(isUnitaryBetween_iff_mem_unitaryGroup _).mpr <| mem_unitaryGroup_iff'.mpr <| by
      rw [star_eq_conjTranspose, czGate, diagonal_conjTranspose, diagonal_mul_diagonal,
        ← diagonal_one]; congr; funext p; split_ifs with h <;> simp [h],
    by ext p q; simp only [map_apply, czGate, diagonal_apply]; split_ifs <;> simp,
    by rw [czGate, det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two]
       norm_num⟩

private theorem map_star_one_mat {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map (starRingEnd ℂ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
private theorem map_star_swapMatrix {d : ℕ} :
    (Matrix.swapMatrix d).map (starRingEnd ℂ) = Matrix.swapMatrix d := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp only [Matrix.map_apply, Matrix.swapMatrix_apply]; split_ifs <;> simp
private theorem isUnitaryBetween_one_mat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).IsUnitaryBetween := (isUnitaryBetween_iff_mem_unitaryGroup _).mpr (one_mem _)
private theorem reindex_mul_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A B : Matrix ι ι ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
private theorem reindexPhysical_refl {α : Type*} {D : ℕ} (W : MPTensor (α × α) (Fin D)) :
    reindexPhysical (Equiv.refl α) W = W := by funext ⟨_, _⟩; rfl

private theorem twoSiteUnshiftedLayer_one {d N : ℕ} :
    twoSiteUnshiftedLayer (N := N) (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 := by
  ext x y; simp [twoSiteUnshiftedLayer, Matrix.one_apply, Finset.prod_boole, funext_iff]
private theorem twoSiteShiftedLayer_one {d N : ℕ} [NeZero N] :
    twoSiteShiftedLayer (N := N) (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 := by
  ext x y; simp only [twoSiteShiftedLayer, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ,
    true_implies, Prod.mk.injEq]
  congr 1; exact propext ⟨fun h ↦ funext fun k ↦ Prod.ext (by simpa using (h (k - 1)).2) (h k).1,
    fun h ↦ h ▸ fun _ ↦ ⟨rfl, rfl⟩⟩
private theorem twoSiteUnshiftedLayer_mul {d ℓ r N : ℕ}
    (A : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ) (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    twoSiteUnshiftedLayer (N := N) A * twoSiteUnshiftedLayer (N := N) B =
      twoSiteUnshiftedLayer (N := N) (A * B) := by
  ext i j; simp only [twoSiteUnshiftedLayer, Matrix.mul_apply]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm).trans
    (Fintype.prod_sum fun x c ↦ A (i x) c * B c (j x)).symm
private theorem twoSiteShiftedLayer_mul {d ℓ r N : ℕ} [NeZero N]
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (B : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ) :
    twoSiteShiftedLayer (N := N) A * twoSiteShiftedLayer (N := N) B =
      twoSiteShiftedLayer (N := N) (A * B) := by
  ext i j; simp only [twoSiteShiftedLayer, Matrix.mul_apply]
  rw [← Equiv.sum_comp (twoSiteShiftedPairEquiv (N := N) (β := Fin d) (γ := Fin d)).symm]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
    simp [twoSiteShiftedPairEquiv]).trans
    (Fintype.prod_sum fun x k ↦ A ((i x).2, (i (x + 1)).1) k * B k ((j x).2, (j (x + 1)).1)).symm
private theorem isInv_realStandardForm {d ℓ r : ℕ} [NeZero d] [NeZero ℓ] [NeZero r]
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (hur : u.map (starRingEnd ℂ) = u) (hvr : v.map (starRingEnd ℂ) = v) :
    IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
      (standardFormTensorOfGates u v) := by
  simpa only [reindexPhysical_refl] using
    isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _) hu hv 1 1
      (by simpa using hur) (by simpa using hvr)
private theorem isMPU_mulTensor {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
    {W₁ : MPTensor (α × α) (Fin D₁)} {W₂ : MPTensor (α × α) (Fin D₂)}
    (h₁ : IsMPU W₁) (h₂ : IsMPU W₂) : IsMPU (mulTensor W₁ W₂) := fun N hN ↦ by
  rw [mpo_mulTensor]; exact Submonoid.mul_mem _ (h₁ N hN) (h₂ N hN)
private theorem isInv_mulTensor {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    {W₁ : MPTensor (α × α) (Fin D₁)} {W₂ : MPTensor (α × α) (Fin D₂)}
    (h₁ : IsInvariantUnderSymmetry (conjugationSymmetry α) W₁)
    (h₂ : IsInvariantUnderSymmetry (conjugationSymmetry α) W₂) :
    IsInvariantUnderSymmetry (conjugationSymmetry α) (mulTensor W₁ W₂) := fun {N} hN ↦ by
  change (mpo (mulTensor W₁ W₂) N).map (starRingEnd ℂ) = mpo (mulTensor W₁ W₂) N
  rw [mpo_mulTensor, Matrix.map_mul, show (mpo W₁ N).map (starRingEnd ℂ) = mpo W₁ N from h₁ hN,
    show (mpo W₂ N).map (starRingEnd ℂ) = mpo W₂ N from h₂ hN]

/-! ### Section 1: No multiplicative extension of `det u` or `det v` -/

/-- Bond-2 MPU tensor on paired qubits shifting only the first qubit by one site.
Source context: `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`, "The open question". -/
def firstQubitRightShiftTensor : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin 2) :=
  fun (i, j) a b ↦ if i 0 = a ∧ j 0 = b ∧ i 1 = j 1 then 1 else 0

private def firstQubitShiftPerm (N : ℕ) [NeZero N] : Equiv.Perm (Fin N → Fin 2 → Fin 2) :=
  ⟨fun σ x ↦ ![σ (x + 1) 0, σ x 1], fun τ x ↦ ![τ (x - 1) 0, τ x 1],
    fun _ ↦ by funext x k; fin_cases k <;> simp, fun _ ↦ by funext x k; fin_cases k <;> simp⟩

/-- `firstQubitRightShiftTensor` generates the first-qubit cyclic shift permutation matrix. -/
theorem mpo_firstQubitRightShiftTensor (N : ℕ) [NeZero N] :
    mpo firstQubitRightShiftTensor N = Equiv.Perm.permMatrix ℂ (firstQubitShiftPerm N) := by
  ext σ τ; rw [mpo_apply, mpoMatrixEntry, evalWord_ofFn]
  have h := MPSTensor.trace_evalWord_eq_sum_cyclic firstQubitRightShiftTensor (fun x ↦ (σ x, τ x))
  rw [MPSTensor.evalWord_ofFn_eq_prod] at h; rw [h]
  simp_rw [show ∀ g : Fin N → Fin 2,
      (∏ x, firstQubitRightShiftTensor (σ x, τ x) (g x) (g (x + 1))) =
        if g = (fun x ↦ σ x 0) ∧ firstQubitShiftPerm N σ = τ then 1 else 0 from fun g ↦ by
    simp only [firstQubitRightShiftTensor, Finset.prod_boole, Finset.mem_univ, true_implies]
    congr 1; exact propext ⟨fun h1 ↦ by
        have hg : g = fun x ↦ σ x 0 := funext fun x ↦ (h1 x).1.symm
        exact ⟨hg, funext fun x ↦ funext fun k ↦ by
          fin_cases k <;> [simpa [firstQubitShiftPerm, hg] using (h1 x).2.1.symm;
            simpa [firstQubitShiftPerm] using (h1 x).2.2]⟩,
      fun ⟨h0, hτ⟩ x ↦ ⟨(congrFun h0 x).symm,
        by simpa [firstQubitShiftPerm, h0] using (congrFun (congrFun hτ x) 0).symm,
        by simpa [firstQubitShiftPerm] using congrFun (congrFun hτ x) 1⟩⟩]
  by_cases hp : firstQubitShiftPerm N σ = τ <;> simp [hp, Equiv.Perm.permMatrix, PEquiv.toMatrix]

/-- `firstQubitRightShiftTensor` is an MPU. -/
theorem isMPU_firstQubitRightShiftTensor : IsMPU firstQubitRightShiftTensor := fun N hN ↦ by
  have : NeZero N := ⟨by omega⟩; rw [mpo_firstQubitRightShiftTensor]
  exact Equiv.Perm.permMatrix_mem_unitaryGroup (firstQubitShiftPerm N)

/-- `firstQubitRightShiftTensor` is real and hence conjugation-invariant. -/
theorem isInvariantUnderSymmetry_conjugation_firstQubitRightShiftTensor :
    IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2))
      firstQubitRightShiftTensor := fun {N} hN ↦ by
  change 0 < N at hN; have : NeZero N := ⟨hN.ne'⟩
  change (mpo firstQubitRightShiftTensor N).map (starRingEnd ℂ) = mpo firstQubitRightShiftTensor N
  rw [mpo_firstQubitRightShiftTensor]; ext σ τ
  simp only [Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix, Matrix.of_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]; split_ifs <;> simp

/-- **Exact shift conjugation between on-site and inter-site `CZ`.** Conjugating `(czGate, 1)` by
`firstQubitRightShiftTensor` yields `(1, czGate)` at every positive chain length.
Source context: `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`, "The open question". -/
theorem mpo_firstQubitRightShift_conj_onSiteCZ (N : ℕ) (hN : 0 < N) :
    mpo (mulTensor (mulTensor firstQubitRightShiftTensor (standardFormTensorOfGates czGate 1))
        (physicalAdjointTensor firstQubitRightShiftTensor)) N =
      mpo (standardFormTensorOfGates 1 czGate) N := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [mpo_mulTensor, mpo_mulTensor, mpo_physicalAdjointTensor_eq_conjTranspose,
    mpo_firstQubitRightShiftTensor]
  let e := (twoSitePairConfigEquiv (Fin 2) N).symm
  let π : Equiv.Perm (Fin N → Fin 2 × Fin 2) :=
    ⟨fun σ x ↦ ((σ (x + 1)).1, (σ x).2), fun τ x ↦ ((τ (x - 1)).1, (τ x).2),
      fun _ ↦ by funext x; simp, fun _ ↦ by funext x; simp⟩
  apply (Matrix.reindex e e).injective
  rw [reindex_mul_eq, reindex_mul_eq,
    mpo_standardFormTensorOfGates czGate 1 czGate_props.1 isUnitaryBetween_one_mat N,
    mpo_standardFormTensorOfGates 1 czGate isUnitaryBetween_one_mat czGate_props.1 N,
    twoSiteShiftedLayer_one, Matrix.one_mul, twoSiteUnshiftedLayer_one, Matrix.mul_one]
  have hP (i j : Fin N → Fin 2 × Fin 2) :
      Matrix.reindex e e (Equiv.Perm.permMatrix ℂ (firstQubitShiftPerm N)) i j =
        if π i = j then 1 else 0 := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix,
      Matrix.of_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    congr 1; exact propext ⟨fun h ↦ funext fun x ↦ have hx := congrFun h x; Prod.ext
        (by simpa [e, π, twoSitePairConfigEquiv, firstQubitShiftPerm] using congrFun hx 0)
        (by simpa [e, π, twoSitePairConfigEquiv, firstQubitShiftPerm] using congrFun hx 1),
      fun h ↦ funext fun x ↦ funext fun k ↦ by
        have hx := congrFun h x; fin_cases k <;>
          [simpa [e, π, twoSitePairConfigEquiv, firstQubitShiftPerm] using congrArg Prod.fst hx;
           simpa [e, π, twoSitePairConfigEquiv, firstQubitShiftPerm] using congrArg Prod.snd hx]⟩
  have hPh (i j : Fin N → Fin 2 × Fin 2) :
      Matrix.reindex e e (Equiv.Perm.permMatrix ℂ (firstQubitShiftPerm N))ᴴ i j =
        if π j = i then 1 else 0 := by
    change star (Matrix.reindex e e (Equiv.Perm.permMatrix ℂ (firstQubitShiftPerm N)) j i) = _
    rw [hP]; split_ifs <;> simp
  ext i j
  simp only [Matrix.mul_apply, hPh, hP, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, twoSiteUnshiftedLayer, twoSiteShiftedLayer,
    czGate, Matrix.diagonal_apply]
  refine Finset.prod_congr rfl fun x _ ↦ ?_; simp only [π, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h1 : (i x).2 = (j x).2 ∧ (i (x + 1)).1 = (j (x + 1)).1
  · simp [h1.1, h1.2, and_comm]
  · simp [h1, show ¬ ((i (x + 1)).1 = (j (x + 1)).1 ∧ (i x).2 = (j x).2) from fun h ↦ h1 ⟨h.2, h.1⟩]

/-- A multiplicative invariant from conjugation-invariant paired-qubit MPUs into a commutative
monoid `G`, depending only on the generated positive-length MPO family. -/
structure RealPairedQubitMPUHom (G : Type*) [CommMonoid G] where
  /-- Value on a conjugation-invariant paired-qubit MPU. -/
  toFun : ∀ {D : ℕ} (W : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D)),
    IsMPU W → IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2)) W → G
  /-- Extensionality with respect to positive-length MPOs. -/
  map_eq_of_mpo_eq : ∀ {D₁ D₂ : ℕ}
    {W₁ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₂)} (h₁ : IsMPU W₁)
    (hi₁ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2)) W₁) (h₂ : IsMPU W₂)
    (hi₂ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2)) W₂),
    (∀ N, 0 < N → mpo W₁ N = mpo W₂ N) → toFun W₁ h₁ hi₁ = toFun W₂ h₂ hi₂
  /-- Multiplicativity under tensor composition `mulTensor`. -/
  map_mul : ∀ {D₁ D₂ : ℕ}
    {W₁ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₂)} (h₁ : IsMPU W₁)
    (hi₁ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2)) W₁) (h₂ : IsMPU W₂)
    (hi₂ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2)) W₂)
    (h₁₂ : IsMPU (mulTensor W₁ W₂))
    (hi₁₂ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2)) (mulTensor W₁ W₂)),
    toFun (mulTensor W₁ W₂) h₁₂ hi₁₂ = toFun W₁ h₁ hi₁ * toFun W₂ h₂ hi₂

/-- **No multiplicative extension of `det u` or `det v`.** Every multiplicative invariant `χ` into
a commutative monoid `G` agrees on `(czGate, 1)` and `(1, czGate)`.
Source context: `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`, "The open question". -/
theorem multiplicative_realMPU_invariant_eq_onSiteCZ_interSiteCZ {G : Type*} [CommMonoid G]
    (χ : RealPairedQubitMPUHom G) :
    χ.toFun (standardFormTensorOfGates czGate 1)
        (isMPU_standardFormTensorOfGates czGate 1 czGate_props.1 isUnitaryBetween_one_mat)
        (isInv_realStandardForm czGate_props.1 isUnitaryBetween_one_mat
          czGate_props.2.1 map_star_one_mat) =
      χ.toFun (standardFormTensorOfGates 1 czGate)
        (isMPU_standardFormTensorOfGates 1 czGate isUnitaryBetween_one_mat czGate_props.1)
        (isInv_realStandardForm isUnitaryBetween_one_mat czGate_props.1
          map_star_one_mat czGate_props.2.1) := by
  set S := firstQubitRightShiftTensor; have hS := isMPU_firstQubitRightShiftTensor
  have hiS := isInvariantUnderSymmetry_conjugation_firstQubitRightShiftTensor
  have hS' : IsMPU (physicalAdjointTensor S) := fun N hN ↦ by
    rw [mpo_physicalAdjointTensor_eq_conjTranspose]; exact Unitary.star_mem (hS N hN)
  have hiS' : IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2))
      (physicalAdjointTensor S) := fun {N} hN ↦ by
    change (mpo (physicalAdjointTensor S) N).map (starRingEnd ℂ) = _
    rw [mpo_physicalAdjointTensor_eq_conjTranspose]; ext σ τ
    simpa [Matrix.conjTranspose_apply] using congrArg (starRingEnd ℂ)
      (congrFun (congrFun (show (mpo S N).map (starRingEnd ℂ) = mpo S N from hiS hN) τ) σ)
  have hon := isMPU_standardFormTensorOfGates czGate 1 czGate_props.1 isUnitaryBetween_one_mat
  have hion := isInv_realStandardForm czGate_props.1 isUnitaryBetween_one_mat czGate_props.2.1
    map_star_one_mat
  have hin := isMPU_standardFormTensorOfGates 1 czGate isUnitaryBetween_one_mat czGate_props.1
  have hiin := isInv_realStandardForm isUnitaryBetween_one_mat czGate_props.1 map_star_one_mat
    czGate_props.2.1
  have h1 := χ.map_eq_of_mpo_eq (isMPU_mulTensor (isMPU_mulTensor hS hS') hon)
    (isInv_mulTensor (isInv_mulTensor hiS hiS') hion) hon hion fun N hN ↦ by
      have : NeZero N := ⟨hN.ne'⟩
      rw [mpo_mulTensor, mpo_mulTensor, mpo_physicalAdjointTensor_eq_conjTranspose,
        mpo_firstQubitRightShiftTensor, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp (Equiv.Perm.permMatrix_mem_unitaryGroup _), Matrix.one_mul]
  have h2 := χ.map_eq_of_mpo_eq (isMPU_mulTensor (isMPU_mulTensor hS hon) hS')
    (isInv_mulTensor (isInv_mulTensor hiS hion) hiS') hin hiin
    mpo_firstQubitRightShift_conj_onSiteCZ
  rw [χ.map_mul (isMPU_mulTensor hS hS') (isInv_mulTensor hiS hiS') hon hion,
    χ.map_mul hS hiS hS' hiS'] at h1
  rw [χ.map_mul (isMPU_mulTensor hS hon) (isInv_mulTensor hiS hion) hS' hiS',
    χ.map_mul hS hiS hon hion] at h2; rw [← h1, ← h2]; ac_rfl

/-- Corollary: no multiplicative `ℂˣ`-valued invariant agrees with `det u` or `det v` on real
two-site standard forms of ranks `(2, 2)`. -/
theorem not_exists_multiplicative_realMPU_extension_detU_or_detV :
    ¬ ∃ χ : RealPairedQubitMPUHom ℂˣ,
      ((∀ (u v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hu : u.IsUnitaryBetween)
          (hv : v.IsUnitaryBetween) (hur : u.map (starRingEnd ℂ) = u)
          (hvr : v.map (starRingEnd ℂ) = v),
          (χ.toFun (standardFormTensorOfGates u v) (isMPU_standardFormTensorOfGates u v hu hv)
            (isInv_realStandardForm hu hv hur hvr) : ℂ) = u.det) ∨
       (∀ (u v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hu : u.IsUnitaryBetween)
          (hv : v.IsUnitaryBetween) (hur : u.map (starRingEnd ℂ) = u)
          (hvr : v.map (starRingEnd ℂ) = v),
          (χ.toFun (standardFormTensorOfGates u v) (isMPU_standardFormTensorOfGates u v hu hv)
            (isInv_realStandardForm hu hv hur hvr) : ℂ) = v.det)) := by
  rintro ⟨χ, h | h⟩ <;>
  · have hEq := congrArg Units.val (multiplicative_realMPU_invariant_eq_onSiteCZ_interSiteCZ χ)
    rw [h czGate 1 czGate_props.1 isUnitaryBetween_one_mat czGate_props.2.1 map_star_one_mat,
      h 1 czGate isUnitaryBetween_one_mat czGate_props.1 map_star_one_mat czGate_props.2.1,
      czGate_props.2.2, Matrix.det_one] at hEq; norm_num at hEq

/-! ### Section 2: Real three-layer `on-site · inter-site · on-site` circuit obstruction -/

/-- A factorized single-spin on-site layer `A ⊗ₖ B` equals the shifted layer `B ⊗ₖ A`. -/
theorem twoSiteUnshiftedLayer_kronecker_eq_twoSiteShiftedLayer
    {d N : ℕ} [NeZero N] (A B : Matrix (Fin d) (Fin d) ℂ) :
    twoSiteUnshiftedLayer (N := N) (A ⊗ₖ B) = twoSiteShiftedLayer (N := N) (B ⊗ₖ A) := by
  ext i j; simp only [twoSiteUnshiftedLayer, twoSiteShiftedLayer, Matrix.kroneckerMap_apply,
    Finset.prod_mul_distrib]
  rw [← (Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl :
    (∏ x : Fin N, A (i (x + 1)).1 (j (x + 1)).1) = ∏ x : Fin N, A (i x).1 (j x).1), mul_comm]

/-- **Single-spin outer layer absorption into `HasTwoSiteStandardForm`.** A three-layer circuit
with a single-spin outer layer `A ⊗ₖ B` lies in `HasTwoSiteStandardForm` with gates
`u * U₁` and `(B ⊗ₖ A) * v`.
Source context: `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`, "Where it is an
invariant". -/
theorem hasTwoSiteStandardForm_of_singleSpin_interSite_onSite
    {d D ℓ r : ℕ} [NeZero d] (hℓ : 0 < ℓ) (hr : 0 < r)
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {U₁ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hU₁ : U₁.IsUnitaryBetween) (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (hA : A.IsUnitaryBetween) (hB : B.IsUnitaryBetween)
    (hEq : ∀ (N : ℕ) [NeZero N],
      Matrix.reindex (twoSitePairConfigEquiv (Fin d) N).symm
          (twoSitePairConfigEquiv (Fin d) N).symm (mpo W N) =
        twoSiteUnshiftedLayer (N := N) (A ⊗ₖ B) * twoSiteShiftedLayer (N := N) v *
          twoSiteUnshiftedLayer (N := N) u * twoSiteUnshiftedLayer (N := N) U₁) :
    HasTwoSiteStandardForm W := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩; have : NeZero r := ⟨hr.ne'⟩
  have hu' := hu.mul _ _ hU₁; have hv' := (hB.kronecker _ _ hA).mul _ _ hv
  refine ⟨ℓ, r, u * U₁, (B ⊗ₖ A) * v, hℓ, hr, hu', hv', fun N hN ↦ ?_⟩
  have : NeZero N := ⟨hN.ne'⟩; have h1 := hEq N
  rw [twoSiteUnshiftedLayer_kronecker_eq_twoSiteShiftedLayer, twoSiteShiftedLayer_mul,
    Matrix.mul_assoc, twoSiteUnshiftedLayer_mul, ← mpo_standardFormTensorOfGates _ _ hu' hv' N]
    at h1
  exact (Matrix.reindex (twoSitePairConfigEquiv (Fin d) N).symm
    (twoSitePairConfigEquiv (Fin d) N).symm).injective h1

/-- Bond-4 MPO tensor for the three-layer `on-site · inter-site · on-site` circuit. -/
noncomputable def threeLayerCircuitTensor
    (U₁ V U₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin (Fintype.card (Fin 2) * 2)) :=
  ketLeftMul (standardFormTensorOfGates U₁ V)
    (Matrix.reindex (finTwoArrowEquiv (Fin 2)).symm (finTwoArrowEquiv (Fin 2)).symm U₂)

/-- Positive-length MPO of `threeLayerCircuitTensor U₁ V U₂`. -/
theorem mpo_threeLayerCircuitTensor (U₁ V U₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU₁ : U₁.IsUnitaryBetween) (hV : V.IsUnitaryBetween) (N : ℕ) [NeZero N] :
    Matrix.reindex (twoSitePairConfigEquiv (Fin 2) N).symm
        (twoSitePairConfigEquiv (Fin 2) N).symm (mpo (threeLayerCircuitTensor U₁ V U₂) N) =
      twoSiteUnshiftedLayer (N := N) U₂ * twoSiteShiftedLayer (N := N) V *
        twoSiteUnshiftedLayer (N := N) U₁ := by
  let e := (twoSitePairConfigEquiv (Fin 2) N).symm
  rw [threeLayerCircuitTensor, mpo_ketLeftMul, reindex_mul_eq e,
    show Matrix.reindex e e (Matrix.piKronecker fun _ : Fin N ↦
        Matrix.reindex (finTwoArrowEquiv (Fin 2)).symm (finTwoArrowEquiv (Fin 2)).symm U₂) =
      twoSiteUnshiftedLayer (N := N) U₂ by
        ext i j; simp [e, Matrix.reindex_apply, Matrix.piKronecker_apply, twoSiteUnshiftedLayer,
          twoSitePairConfigEquiv],
    mpo_standardFormTensorOfGates U₁ V hU₁ hV N, Matrix.mul_assoc]

private theorem twoSiteUnshiftedLayer_comm_cz {N : ℕ} [NeZero N]
    {D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hD : ∀ p q, p ≠ q → D p q = 0) :
    twoSiteUnshiftedLayer (N := N) D * twoSiteShiftedLayer (N := N) czGate =
      twoSiteShiftedLayer (N := N) czGate * twoSiteUnshiftedLayer (N := N) D := by
  have hU {i j : Fin N → Fin 2 × Fin 2} (hne : i ≠ j) :
      twoSiteUnshiftedLayer (N := N) D i j = 0 := by
    obtain ⟨x, hx⟩ : ∃ x, i x ≠ j x := by by_contra h; push Not at h; exact hne (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ x) (hD _ _ hx)
  ext i j; simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by rw [hU h.symm, zero_mul]) (by simp),
    Finset.sum_eq_single j (fun _ _ h ↦ by rw [hU h, mul_zero]) (by simp)]
  by_cases hij : i = j; · subst hij; ring
  · obtain ⟨x, hx⟩ : ∃ x, ((i x).2, (i (x + 1)).1) ≠ ((j x).2, (j (x + 1)).1) := by
      by_contra h; push Not at h; apply hij; funext x
      exact Prod.ext (by simpa using congrArg Prod.snd (h (x - 1))) (congrArg Prod.fst (h x))
    rw [twoSiteShiftedLayer, Finset.prod_eq_zero (Finset.mem_univ x) (by simp [czGate, hx]),
      mul_zero, zero_mul]

private theorem det_eq_of_real_twoSite_mpo_eq
    {u₁ v₁ u₂ v₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hu₁ : u₁.IsUnitaryBetween) (hv₁ : v₁.IsUnitaryBetween) (hu₂ : u₂.IsUnitaryBetween)
    (hv₂ : v₂.IsUnitaryBetween) (hur₁ : u₁.map (starRingEnd ℂ) = u₁)
    (hvr₁ : v₁.map (starRingEnd ℂ) = v₁) (hur₂ : u₂.map (starRingEnd ℂ) = u₂)
    (hvr₂ : v₂.map (starRingEnd ℂ) = v₂)
    (hEq : ∀ (N : ℕ) [NeZero N],
      twoSiteShiftedLayer (N := N) v₁ * twoSiteUnshiftedLayer (N := N) u₁ =
        twoSiteShiftedLayer (N := N) v₂ * twoSiteUnshiftedLayer (N := N) u₂) :
    u₁.det = u₂.det ∧ v₁.det = v₂.det := by
  obtain ⟨-, hdu, hdv⟩ :=
    (exists_conjugation_pointwiseStandardForm_path_iff_same_case_and_det_eq_of_even
      ⟨1, rfl⟩ ⟨1, rfl⟩ (standardFormTensorOfGatesData u₁ v₁ hu₁ hv₁)
      (standardFormTensorOfGatesData u₂ v₂ hu₂ hv₂)
      (Or.inl ⟨hur₁, hvr₁⟩) (Or.inl ⟨hur₂, hvr₂⟩) (Equiv.refl _)).mp
      ⟨Fintype.card (Fin 2) * 2, fun _ ↦ standardFormTensorOfGates u₁ v₁, continuous_const,
        fun _ ↦ (standardFormTensorOfGatesData u₁ v₁ hu₁ hv₁).hasTwoSiteStandardForm,
        fun _ ↦ isInv_realStandardForm hu₁ hv₁ hur₁ hvr₁, fun _ _ ↦ rfl, fun N hN ↦ by
          have : NeZero N := ⟨hN.ne'⟩; have h1 := mpo_standardFormTensorOfGates u₁ v₁ hu₁ hv₁ N
          rw [hEq N, ← mpo_standardFormTensorOfGates u₂ v₂ hu₂ hv₂ N] at h1
          exact (Matrix.reindex (twoSitePairConfigEquiv (Fin 2) N).symm
            (twoSitePairConfigEquiv (Fin 2) N).symm).injective h1⟩
  have hsub (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      (M.submatrix id (Equiv.prodComm (Fin 2) (Fin 2))).det =
        (Equiv.Perm.sign (Equiv.prodComm (Fin 2) (Fin 2)) : ℂ) * M.det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
  simp only [Equiv.refl_symm, Equiv.refl_trans, hsub] at hdv
  exact ⟨hdu, mul_left_cancel₀ (by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.prodComm (Fin 2) (Fin 2))) with h | h <;>
      simp [h]) hdv⟩

/-- **Real three-layer `on-site · inter-site · on-site` circuit obstruction between `Id` and
brickwork `CZ`.** Let `U₁(p), V(p), U₂(p) ∈ O(4)` be a continuous path of real orthogonal gates
whose brickwork `CZ` endpoint satisfies `U₂(1)ᴴ = (P ⊗ₖ Q) * D` with real orthogonal `P, Q ∈ O(2)`
and real diagonal orthogonal `D` (in particular `U₂(1) = 1`, `A ⊗ₖ B`, or `czGate`). Then no such
three-layer path joins `Id` to brickwork `CZ`.
Source context: `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`, "Where it is an
invariant". -/
theorem not_exists_real_threeLayer_circuit_path_id_cz
    {U₁ V U₂ : unitInterval → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hVc : Continuous V)
    (hU₁u : ∀ p, (U₁ p).IsUnitaryBetween) (hVu : ∀ p, (V p).IsUnitaryBetween)
    (hU₂u : ∀ p, (U₂ p).IsUnitaryBetween) (hU₁r : ∀ p, (U₁ p).map (starRingEnd ℂ) = U₁ p)
    (hVr : ∀ p, (V p).map (starRingEnd ℂ) = V p) (hU₂r : ∀ p, (U₂ p).map (starRingEnd ℂ) = U₂ p)
    {P Q : Matrix (Fin 2) (Fin 2) ℂ} {D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hPu : P.IsUnitaryBetween) (hQu : Q.IsUnitaryBetween) (hDu : D.IsUnitaryBetween)
    (hPr : P.map (starRingEnd ℂ) = P) (hQr : Q.map (starRingEnd ℂ) = Q)
    (hDr : D.map (starRingEnd ℂ) = D) (hDdiag : ∀ p q, p ≠ q → D p q = 0)
    (hU₂1 : (U₂ 1)ᴴ = (P ⊗ₖ Q) * D)
    (h0 : ∀ (N : ℕ) [NeZero N],
      twoSiteUnshiftedLayer (N := N) (U₂ 0) * twoSiteShiftedLayer (N := N) (V 0) *
          twoSiteUnshiftedLayer (N := N) (U₁ 0) = 1)
    (h1 : ∀ (N : ℕ) [NeZero N],
      twoSiteUnshiftedLayer (N := N) (U₂ 1) * twoSiteShiftedLayer (N := N) (V 1) *
          twoSiteUnshiftedLayer (N := N) (U₁ 1) =
        twoSiteShiftedLayer (N := N) czGate * twoSiteUnshiftedLayer (N := N) czGate) :
    False := by
  have hdetPM {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
      (hu : M.IsUnitaryBetween) (hr : M.map (starRingEnd ℂ) = M) : M.det = 1 ∨ M.det = -1 :=
    Matrix.det_eq_one_or_neg_one_of_map_star_eq ((isUnitaryBetween_iff_mem_unitaryGroup _).mp hu) hr
  have hdet0 : (V 0).det = 1 := by
    simpa using (det_eq_of_real_twoSite_mpo_eq ((hU₁u 0).mul _ _ (hU₂u 0)) (hVu 0)
      isUnitaryBetween_one_mat isUnitaryBetween_one_mat
      (by rw [Matrix.map_mul, hU₁r 0, hU₂r 0]) (hVr 0) map_star_one_mat map_star_one_mat
      fun N _ ↦ by
        have h := congrArg (fun M ↦ twoSiteUnshiftedLayer (N := N) (U₂ 0)ᴴ * M *
          twoSiteUnshiftedLayer (N := N) (U₂ 0)) (h0 N)
        simp only [Matrix.mul_one, ← Matrix.mul_assoc, twoSiteUnshiftedLayer_mul] at h
        rw [show (U₂ 0)ᴴ * U₂ 0 = 1 from (hU₂u 0).1, twoSiteUnshiftedLayer_one, Matrix.one_mul] at h
        simpa [Matrix.mul_assoc, twoSiteUnshiftedLayer_mul, twoSiteShiftedLayer_one,
          twoSiteUnshiftedLayer_one] using h).2
  have hdet1 : (V 1).det = -1 := by
    have hV1 := (det_eq_of_real_twoSite_mpo_eq (hU₁u 1) (hVu 1) (hDu.mul _ _ czGate_props.1)
      ((hQu.kronecker _ _ hPu).mul _ _ czGate_props.1) (hU₁r 1) (hVr 1)
      (by rw [Matrix.map_mul, hDr, czGate_props.2.1])
      (by rw [Matrix.map_mul, czGate_props.2.1, map_star_kronecker, hQr, hPr]) fun N _ ↦ by
        have h := congrArg (twoSiteUnshiftedLayer (N := N) (U₂ 1)ᴴ * ·) (h1 N)
        simp only [← Matrix.mul_assoc, twoSiteUnshiftedLayer_mul] at h
        rw [show (U₂ 1)ᴴ * U₂ 1 = 1 from (hU₂u 1).1, twoSiteUnshiftedLayer_one, Matrix.one_mul] at h
        rw [h, hU₂1, ← twoSiteUnshiftedLayer_mul]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (twoSiteUnshiftedLayer D), twoSiteUnshiftedLayer_comm_cz hDdiag,
          twoSiteUnshiftedLayer_kronecker_eq_twoSiteShiftedLayer]; simp only [← Matrix.mul_assoc]
        rw [twoSiteShiftedLayer_mul, Matrix.mul_assoc, twoSiteUnshiftedLayer_mul]).2
    rw [hV1, Matrix.det_mul, Matrix.det_kronecker, Fintype.card_fin, czGate_props.2.2]
    rcases hdetPM Q hQu hQr with hQ | hQ <;> rcases hdetPM P hPu hPr with hP | hP <;> simp [hQ, hP]
  obtain ⟨p, hp⟩ := intermediate_value_univ (1 : unitInterval) 0
    (Complex.continuous_re.comp hVc.matrix_det)
    (show (0 : ℝ) ∈ Set.Icc ((V 1).det).re ((V 0).det).re by rw [hdet0, hdet1]; norm_num)
  rcases hdetPM (V p) (hVu p) (hVr p) with h | h <;> simp [h] at hp

/-- Corollary: no continuous real three-layer path `(A ⊗ₖ B) · V_shift · U_unshift` with a
single-spin outer layer joins `Id` to brickwork `CZ`. -/
theorem not_exists_real_singleSpin_threeLayer_path_id_cz
    {U₁ V : unitInterval → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {A B : unitInterval → Matrix (Fin 2) (Fin 2) ℂ} (hVc : Continuous V)
    (hU₁u : ∀ p, (U₁ p).IsUnitaryBetween) (hVu : ∀ p, (V p).IsUnitaryBetween)
    (hAu : ∀ p, (A p).IsUnitaryBetween) (hBu : ∀ p, (B p).IsUnitaryBetween)
    (hU₁r : ∀ p, (U₁ p).map (starRingEnd ℂ) = U₁ p) (hVr : ∀ p, (V p).map (starRingEnd ℂ) = V p)
    (hAr : ∀ p, (A p).map (starRingEnd ℂ) = A p) (hBr : ∀ p, (B p).map (starRingEnd ℂ) = B p)
    (h0 : ∀ (N : ℕ) [NeZero N],
      twoSiteUnshiftedLayer (N := N) (A 0 ⊗ₖ B 0) * twoSiteShiftedLayer (N := N) (V 0) *
          twoSiteUnshiftedLayer (N := N) (U₁ 0) = 1)
    (h1 : ∀ (N : ℕ) [NeZero N],
      twoSiteUnshiftedLayer (N := N) (A 1 ⊗ₖ B 1) * twoSiteShiftedLayer (N := N) (V 1) *
          twoSiteUnshiftedLayer (N := N) (U₁ 1) =
        twoSiteShiftedLayer (N := N) czGate * twoSiteUnshiftedLayer (N := N) czGate) : False :=
  have hArH {M : Matrix (Fin 2) (Fin 2) ℂ} (hr : M.map (starRingEnd ℂ) = M) :
      Mᴴ.map (starRingEnd ℂ) = Mᴴ := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg (starRingEnd ℂ) (congrFun (congrFun hr j) i)
  not_exists_real_threeLayer_circuit_path_id_cz hVc hU₁u hVu
    (fun p ↦ (hAu p).kronecker _ _ (hBu p)) hU₁r hVr
    (fun p ↦ by rw [map_star_kronecker, hAr p, hBr p])
    ((hAu 1).conjTranspose _) ((hBu 1).conjTranspose _) isUnitaryBetween_one_mat
    (hArH (hAr 1)) (hArH (hBr 1)) map_star_one_mat (fun _ _ h ↦ by simp [h])
    (by rw [Matrix.conjTranspose_kronecker, Matrix.mul_one]) h0 h1

/-! ### Section 3: Pointwise-standard-form companions for `ch28_mpu_symmetry_examples` -/

/-- **Complete even-rank conjugation classification for
`StrictlyEquivalentUnderSymmetryPointwiseStandardForm`.**
Pointwise-standard-form companion to Theorem `prop:conjsym-strict-equiv` (arXiv:1703.09188,
lines 1480--1546). See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ ℓ r : ℕ}
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u₁ u₂ : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v₁ v₂ : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (hℓ : Even ℓ) (hr : Even r)
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ u₁ v₁) (S₂ : TwoSiteStandardFormData W₂ u₂ v₂)
    (hnf₁ : IsOrthogonalNormalForm u₁ v₁ ∨ IsSymplecticNormalForm hℓ hr u₁ v₁)
    (hnf₂ : IsOrthogonalNormalForm u₂ v₂ ∨ IsSymplecticNormalForm hℓ hr u₂ v₂)
    (e : Fin ℓ × Fin r ≃ α × α) :
    StrictlyEquivalentUnderSymmetryPointwiseStandardForm
        (conjugationSymmetry (Fin 2 → α)) W₁ W₂ ↔
      (((IsOrthogonalNormalForm u₁ v₁ ∧ IsOrthogonalNormalForm u₂ v₂) ∨
        (IsSymplecticNormalForm hℓ hr u₁ v₁ ∧ IsSymplecticNormalForm hℓ hr u₂ v₂)) ∧
        (u₁.submatrix id e).det = (u₂.submatrix id e).det ∧
        (v₁.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det =
          (v₂.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det) := by
  rw [strictlyEquivalentUnderSymmetry_pointwiseStandardForm_iff_exists_gate_path
    (fun _ hN ↦ hN) hcf₁ hcf₂ S₁ S₂]
  refine (exists_unblocked_conjugation_gate_path_iff_same_case_and_det_eq_of_even
    hℓ hr S₁ S₂ hnf₁ hnf₂ e).trans ?_
  exact ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨hc.imp (fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
      (fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩), h1, h2⟩,
    fun ⟨hc, h1, h2⟩ ↦ ⟨hc.imp (fun h ↦ ⟨h.1.1, h.1.2, h.2⟩) (fun h ↦ ⟨h.1.1, h.1.2, h.2⟩),
      h1, h2⟩⟩

/-! #### Even-rank companion to `ex:all-phases-under-conjugation` (8 phases) -/

private def diagSignMat {d : ℕ} [NeZero d] (s : Bool) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  if s then 1 else Matrix.diagonal fun b ↦ if b = 0 then -1 else 1
private theorem diagSignMat_props {d : ℕ} [NeZero d] (s : Bool) :
    diagSignMat (d := d) s ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ ∧
    (diagSignMat (d := d) s).map (starRingEnd ℂ) = diagSignMat s ∧
    (diagSignMat (d := d) s).det = if s then 1 else -1 := by
  cases s
  · refine ⟨by rw [diagSignMat, ite_eq_right (by decide), Matrix.mem_unitaryGroup_iff,
        Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]; congr; funext b; by_cases h : b = 0 <;> simp [h],
      by ext i j; simp only [diagSignMat, Bool.false_eq_true, ↓reduceIte, Matrix.map_apply,
        Matrix.diagonal_apply]; split_ifs <;> simp,
      by simp only [diagSignMat, Bool.false_eq_true, ↓reduceIte, Matrix.det_diagonal]
         rw [Finset.prod_ite_eq' Finset.univ (0 : Fin d × Fin d)]; simp⟩
  · exact ⟨by simp [diagSignMat], by simp [diagSignMat], by simp [diagSignMat]⟩
private noncomputable def sympRegroupR {ℓ r : ℕ} (hℓ : Even ℓ) (hr : Even r) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ :=
  Matrix.reindex (Matrix.evenPairRegroupEquiv hℓ hr).symm (Matrix.evenPairRegroupEquiv hℓ hr).symm
    ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ Matrix.symplecticOrthogonalR)
private theorem sympRegroupR_props {ℓ r : ℕ} (hℓ : Even ℓ) (hr : Even r) :
    (sympRegroupR hℓ hr).IsUnitaryBetween ∧
    (sympRegroupR hℓ hr).map (starRingEnd ℂ) =
      (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) * sympRegroupR hℓ hr ∧
    (sympRegroupR hℓ hr).map (starRingEnd ℂ) =
      sympRegroupR hℓ hr * (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) ∧
    ((sympRegroupR hℓ hr).det = 1 ∨ (sympRegroupR hℓ hr).det = -1) := by
  let e := (Matrix.evenPairRegroupEquiv hℓ hr).symm
  have hYYT : (Matrix.symplecticY ⊗ₖ Matrix.symplecticY)ᵀ =
      Matrix.symplecticY ⊗ₖ Matrix.symplecticY := by
    rw [← Matrix.kroneckerMap_transpose, show Matrix.symplecticYᵀ = -Matrix.symplecticY by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.symplecticY]]
    ext ⟨_, _⟩ ⟨_, _⟩; simp
  obtain ⟨-, hR1, hR2⟩ := Matrix.symplecticOrthogonalR_aux
  have hconjT : Matrix.symplecticOrthogonalRᴴᵀ =
      Matrix.symplecticOrthogonalR.map (starRingEnd ℂ) := rfl
  have hside (M₁ M₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (hM : Matrix.symplecticOrthogonalR.map (starRingEnd ℂ) = M₁ * M₂) :
      (sympRegroupR hℓ hr).map (starRingEnd ℂ) =
        Matrix.reindex e e ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ M₁) *
        Matrix.reindex e e ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ M₂) := by
    rw [sympRegroupR]; change Matrix.reindex e e
      (((1 : Matrix _ _ ℂ) ⊗ₖ Matrix.symplecticOrthogonalR).map (starRingEnd ℂ)) = _
    rw [Matrix.map_star_kronecker, map_star_one_mat, hM, ← reindex_mul_eq,
      ← Matrix.mul_kronecker_mul, one_mul]
  have hYY : Matrix.reindex e e ((1 : Matrix (Fin (ℓ / 2) × Fin (r / 2)) _ ℂ) ⊗ₖ
        (Matrix.symplecticY ⊗ₖ Matrix.symplecticY)) =
      Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr := by
    rw [← Matrix.reindex_sourceSkewForm_kronecker hℓ hr]; simp [e]
  have hu : (sympRegroupR hℓ hr).IsUnitaryBetween :=
    (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr <| Matrix.reindex_mem_unitaryGroup _ _
      (Matrix.kronecker_mem_unitary (one_mem _) <| Matrix.mem_unitaryGroup_iff'.mpr <| by
        rw [Matrix.star_eq_conjTranspose]; exact Matrix.symplecticOrthogonalR_identities.1)
  have hL : (sympRegroupR hℓ hr).map (starRingEnd ℂ) =
      (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) * sympRegroupR hℓ hr := by
    rw [hside _ _ (by simpa [Matrix.transpose_mul, hYYT, hconjT] using
      (congrArg Matrix.transpose hR1).symm), hYY]; rfl
  refine ⟨hu, hL, by rw [hside _ _ (by simpa [Matrix.transpose_mul, hYYT, hconjT] using
      (congrArg Matrix.transpose hR2).symm), hYY]; rfl, sq_eq_one_iff.mp ?_⟩
  have hdet_real : star (sympRegroupR hℓ hr).det = (sympRegroupR hℓ hr).det := by
    have hd := congrArg Matrix.det hL
    rw [show ((sympRegroupR hℓ hr).map (starRingEnd ℂ)).det = star (sympRegroupR hℓ hr).det from
      (RingHom.map_det (starRingEnd ℂ) _).symm, Matrix.det_mul, Matrix.det_kronecker,
      det_sourceSkewForm, det_sourceSkewForm] at hd; simpa using hd
  have h1 := congrArg Matrix.det (show (sympRegroupR hℓ hr)ᴴ * sympRegroupR hℓ hr = 1 from hu.1)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, hdet_real, Matrix.det_one, ← sq] at h1; exact h1

/-- **Eight-phase classification for even ranks on the pointwise-standard-form locus.**
Pointwise-standard-form companion to Example `ex:all-phases-under-conjugation`
(arXiv:1703.09188, lines 1845--1876): for even positive ranks `ℓ, r`, 4 Case I and 4 Case II
representatives yield eight canonical-form conjugation-invariant tensors pairwise inequivalent
under `StrictlyEquivalentUnderSymmetryPointwiseStandardForm`, and every canonical-form
conjugation-invariant tensor admitting a standard form of ranks `(ℓ, r)` lies in a unique
class. -/
theorem conjugation_evenRank_eight_phases_pointwiseStandardForm
    {d ℓ r : ℕ} [NeZero d] [NeZero ℓ] [NeZero r]
    (hℓ : Even ℓ) (hr : Even r) (e : Fin ℓ × Fin r ≃ Fin d × Fin d) :
    ∃ (K : Bool → Bool → Bool → ℕ)
      (W : ∀ c s₁ s₂ : Bool,
        MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin (K c s₁ s₂))),
      (∀ c s₁ s₂, MPTensor.IsMPUCanonicalForm (W c s₁ s₂)) ∧
      (∀ c s₁ s₂,
        IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) (W c s₁ s₂)) ∧
      (∀ c₁ s₁ t₁ c₂ s₂ t₂,
        StrictlyEquivalentUnderSymmetryPointwiseStandardForm
            (conjugationSymmetry (Fin 2 → Fin d)) (W c₁ s₁ t₁) (W c₂ s₂ t₂) ↔
          c₁ = c₂ ∧ s₁ = s₂ ∧ t₁ = t₂) ∧
      (∀ {D : ℕ} (X : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D))
        {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
        {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ},
        TwoSiteStandardFormData X u v → MPTensor.IsMPUCanonicalForm X →
        IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) X →
        ∃! p : Bool × Bool × Bool, StrictlyEquivalentUnderSymmetryPointwiseStandardForm
          (conjugationSymmetry (Fin 2 → Fin d)) (W p.1 p.2.1 p.2.2) X) := by
  let f : Fin d × Fin d ≃ Fin r × Fin ℓ := e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r))
  let gU (c s : Bool) : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ :=
    if c then sympRegroupR hℓ hr * (diagSignMat (d := d) s).submatrix e id
    else (diagSignMat (d := d) s).submatrix e id
  let gV (c s : Bool) : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ :=
    if c then (diagSignMat (d := d) s).submatrix id f.symm * sympRegroupR hr hℓ
    else (diagSignMat (d := d) s).submatrix id f.symm
  obtain ⟨hR1u, hR1L, -, hR1d⟩ := sympRegroupR_props hℓ hr
  obtain ⟨hR2u, -, hR2R, hR2d⟩ := sympRegroupR_props hr hℓ
  have hgUu c s : (gU c s).IsUnitaryBetween := by
    have h0 := ((isUnitaryBetween_iff_mem_unitaryGroup _).mpr
      (diagSignMat_props (d := d) s).1).reindex _ e.symm (Equiv.refl _)
    cases c <;> [simpa [gU] using h0; simpa [gU] using hR1u.mul _ _ h0]
  have hgVu c s : (gV c s).IsUnitaryBetween := by
    have h0 := ((isUnitaryBetween_iff_mem_unitaryGroup _).mpr
      (diagSignMat_props (d := d) s).1).reindex _ (Equiv.refl _) f
    cases c <;> [simpa [gV] using h0; simpa [gV] using h0.mul _ _ hR2u]
  have hnf c s₁ s₂ : (c = false → IsOrthogonalNormalForm (gU c s₁) (gV c s₂)) ∧
      (c = true → IsSymplecticNormalForm hℓ hr (gU c s₁) (gV c s₂)) := by
    have hu0 : ((diagSignMat (d := d) s₁).submatrix e id).map (starRingEnd ℂ) = _ :=
      congrArg (fun M ↦ M.submatrix e id) (diagSignMat_props s₁).2.1
    have hv0 : ((diagSignMat (d := d) s₂).submatrix id f.symm).map (starRingEnd ℂ) = _ :=
      congrArg (fun M ↦ M.submatrix id f.symm) (diagSignMat_props s₂).2.1
    cases c
    · exact ⟨fun _ ↦ ⟨hu0, hv0⟩, Bool.noConfusion⟩
    · exact ⟨Bool.noConfusion, fun _ ↦
        ⟨by simp only [gU, ↓reduceIte, Matrix.map_mul, hR1L, hu0, Matrix.mul_assoc],
         by simp only [gV, ↓reduceIte, Matrix.map_mul, hR2R, hv0, Matrix.mul_assoc]⟩⟩
  have hdetU c s : ((gU c s).submatrix id e).det =
      (if c then (sympRegroupR hℓ hr).det else 1) * (if s then 1 else -1) := by
    cases c
    · simp [gU, Matrix.det_submatrix_equiv_self, (diagSignMat_props s).2.2]
    · change (sympRegroupR hℓ hr * (diagSignMat (d := d) s).submatrix e e).det = _
      simp [Matrix.det_mul, Matrix.det_submatrix_equiv_self, (diagSignMat_props s).2.2]
  have hdetV c s : ((gV c s).submatrix id f).det =
      (if c then (sympRegroupR hr hℓ).det else 1) * (if s then 1 else -1) := by
    cases c
    · simp [gV, Matrix.submatrix_submatrix, (diagSignMat_props s).2.2]
    · simp [gV, show ((diagSignMat (d := d) s).submatrix id f.symm * sympRegroupR hr hℓ).submatrix
        id f = diagSignMat (d := d) s * (sympRegroupR hr hℓ).submatrix f f by
          ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
          rw [← Equiv.sum_comp f]; simp,
        Matrix.det_mul, Matrix.det_submatrix_equiv_self, (diagSignMat_props s).2.2, mul_comm]
  have hskH : (Matrix.sourceSkewForm hr)ᴴ ⊗ₖ (Matrix.sourceSkewForm hℓ)ᴴ =
      Matrix.sourceSkewForm hr ⊗ₖ Matrix.sourceSkewForm hℓ := by
    have hst {n : ℕ} (hn : Even n) : (Matrix.sourceSkewForm hn)ᴴ = -Matrix.sourceSkewForm hn := by
      rw [Matrix.conjTranspose, Matrix.transpose_sourceSkewForm]
      ext i j; simpa using congrFun (congrFun (Matrix.map_star_sourceSkewForm hn) i) j
    rw [hst hr, hst hℓ]; ext i j; simp
  have hex c s₁ s₂ : ∃ (K : ℕ) (W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin K)),
      MPTensor.IsMPUCanonicalForm W ∧ Nonempty (TwoSiteStandardFormData W (gU c s₁) (gV c s₂)) ∧
      IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) W := by
    obtain ⟨K, W, hcf, ⟨S⟩, hmpo⟩ := exists_isMPUCanonicalForm_twoSiteStandardFormData
      (gU c s₁) (gV c s₂) (hgUu c s₁) (hgVu c s₂)
    refine ⟨K, W, hcf, ⟨S⟩, (isMPU_and_isInvariant_of_mpo_eq (fun _ h ↦ h) hmpo
      (isMPU_standardFormTensorOfGates _ _ (hgUu c s₁) (hgVu c s₂)) ?_).2⟩
    cases c
    · exact isInv_realStandardForm (hgUu false s₁) (hgVu false s₂)
        ((hnf false s₁ s₂).1 rfl).1 ((hnf false s₁ s₂).1 rfl).2
    · obtain ⟨hu, hv⟩ := (hnf true s₁ s₂).2 rfl
      simpa only [reindexPhysical_refl] using
        isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
          (hgUu true s₁) (hgVu true s₂) ⟨_, Matrix.sourceSkewForm_mem_unitaryGroup hℓ⟩
          ⟨_, Matrix.sourceSkewForm_mem_unitaryGroup hr⟩ hu
          (by simpa only [Matrix.star_eq_conjTranspose, hskH] using hv)
  choose K W hcf hS hinv using hex
  have hnotBoth {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v} (hu : u.IsUnitaryBetween) :
      ¬ (IsOrthogonalNormalForm u v ∧ IsSymplecticNormalForm hℓ hr u v) := by
    rintro ⟨⟨ho, -⟩, ⟨hs, -⟩⟩
    have hK := (gateConjugationMatrix_eq hu.2 (x := 1) (y := 1)
      (by simpa [Matrix.one_kronecker_one] using ho)).symm.trans (gateConjugationMatrix_eq hu.2 hs)
    have h0 : Matrix.sourceSkewForm hℓ 0 0 = 0 := by
      have hT : Matrix.sourceSkewForm hℓ 0 0 = -Matrix.sourceSkewForm hℓ 0 0 :=
        congrFun (congrFun (Matrix.transpose_sourceSkewForm hℓ) 0) 0
      linear_combination hT / 2
    simpa [Matrix.kroneckerMap_apply, h0] using congrFun (congrFun hK (0, 0)) (0, 0)
  have hnfOr c s₁ s₂ := show IsOrthogonalNormalForm (gU c s₁) (gV c s₂) ∨
      IsSymplecticNormalForm hℓ hr (gU c s₁) (gV c s₂) by
    cases c <;> [exact Or.inl ((hnf false s₁ s₂).1 rfl); exact Or.inr ((hnf true s₁ s₂).2 rfl)]
  have huniq {c₁ s₁ t₁ c₂ s₂ t₂ : Bool}
      (hc : (IsOrthogonalNormalForm (gU c₁ s₁) (gV c₁ t₁) ∧
            IsOrthogonalNormalForm (gU c₂ s₂) (gV c₂ t₂)) ∨
          (IsSymplecticNormalForm hℓ hr (gU c₁ s₁) (gV c₁ t₁) ∧
            IsSymplecticNormalForm hℓ hr (gU c₂ s₂) (gV c₂ t₂)))
      (hdu : ((gU c₁ s₁).submatrix id e).det = ((gU c₂ s₂).submatrix id e).det)
      (hdv : ((gV c₁ t₁).submatrix id f).det = ((gV c₂ t₂).submatrix id f).det) :
      c₁ = c₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
    have hcc : c₁ = c₂ := by
      cases c₁ <;> cases c₂
      · rfl
      · rcases hc with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact absurd ⟨h2, (hnf true _ _).2 rfl⟩ (hnotBoth (hgUu true _))
        · exact absurd ⟨(hnf false _ _).1 rfl, h1⟩ (hnotBoth (hgUu false _))
      · rcases hc with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd ⟨h1, (hnf true _ _).2 rfl⟩ (hnotBoth (hgUu true _))
        · exact absurd ⟨(hnf false _ _).1 rfl, h2⟩ (hnotBoth (hgUu false _))
      · rfl
    subst hcc; rw [hdetU, hdetU] at hdu; rw [hdetV, hdetV] at hdv
    have hne (z : ℂ) (hz : z = 1 ∨ z = -1) : (if c₁ then z else 1) ≠ 0 := by
      cases c₁ <;> rcases hz with rfl | rfl <;> norm_num
    have hs := mul_left_cancel₀ (hne _ hR1d) hdu; have ht := mul_left_cancel₀ (hne _ hR2d) hdv
    exact ⟨rfl, by cases s₁ <;> cases s₂ <;> first | rfl | norm_num at hs,
      by cases t₁ <;> cases t₂ <;> first | rfl | norm_num at ht⟩
  refine ⟨K, W, hcf, hinv, fun c₁ s₁ t₁ c₂ s₂ t₂ ↦ ?_, fun {_} X {_ _} SX hcfX hinvX ↦ ?_⟩
  · obtain ⟨S₁⟩ := hS c₁ s₁ t₁; obtain ⟨S₂⟩ := hS c₂ s₂ t₂
    rw [strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even hℓ hr
      (hcf c₁ s₁ t₁) (hcf c₂ s₂ t₂) S₁ S₂ (hnfOr c₁ s₁ t₁) (hnfOr c₂ s₂ t₂) e]
    exact ⟨fun ⟨hc, hdu, hdv⟩ ↦ huniq hc hdu hdv, fun ⟨h1, h2, h3⟩ ↦ by
      subst h1 h2 h3; refine ⟨?_, rfl, rfl⟩
      cases c₁ <;> [exact Or.inl ⟨(hnf false s₁ t₁).1 rfl, (hnf false s₁ t₁).1 rfl⟩;
        exact Or.inr ⟨(hnf true s₁ t₁).2 rfl, (hnf true s₁ t₁).2 rfl⟩]⟩
  · have hfin {u' v'} (SX' : TwoSiteStandardFormData X u' v') (c : Bool)
        (hnfX : (c = false → IsOrthogonalNormalForm u' v') ∧
          (c = true → IsSymplecticNormalForm hℓ hr u' v')) :
        ∃! p : Bool × Bool × Bool, StrictlyEquivalentUnderSymmetryPointwiseStandardForm
          (conjugationSymmetry (Fin 2 → Fin d)) (W p.1 p.2.1 p.2.2) X := by
      have hpm : ((u'.submatrix id e).det = 1 ∨ (u'.submatrix id e).det = -1) ∧
          ((v'.submatrix id f).det = 1 ∨ (v'.submatrix id f).det = -1) := by
        cases c
        · simpa [kronFactorDet] using kronFactorDet_mul_det_eq_one_or_neg_one hℓ hr
            SX'.u_unitary SX'.v_unitary (one_mem _) (one_mem _)
            (Or.inl ⟨Matrix.transpose_one, Matrix.transpose_one⟩)
            (by simpa [Matrix.one_kronecker_one] using (hnfX.1 rfl).1)
            (by simpa [Matrix.one_kronecker_one] using (hnfX.1 rfl).2) e f
        · simpa [kronFactorDet, det_sourceSkewForm] using kronFactorDet_mul_det_eq_one_or_neg_one
            hℓ hr SX'.u_unitary SX'.v_unitary (Matrix.sourceSkewForm_mem_unitaryGroup hℓ)
            (Matrix.sourceSkewForm_mem_unitaryGroup hr)
            (Or.inr ⟨Matrix.transpose_sourceSkewForm hℓ, Matrix.transpose_sourceSkewForm hr⟩)
            (hnfX.2 rfl).1 (by rw [hskH]; exact (hnfX.2 rfl).2) e f
      have hexSign (z w : ℂ) (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1) :
          ∃ s : Bool, (if c then w else 1) * (if s then 1 else -1) = z := by
        cases c <;> rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
          solve | (refine ⟨true, ?_⟩; norm_num) | (refine ⟨false, ?_⟩; norm_num)
      obtain ⟨s₁, hs₁⟩ := hexSign _ _ hpm.1 hR1d; obtain ⟨s₂, hs₂⟩ := hexSign _ _ hpm.2 hR2d
      obtain ⟨Sw⟩ := hS c s₁ s₂
      have hnfX' := show IsOrthogonalNormalForm u' v' ∨ IsSymplecticNormalForm hℓ hr u' v' by
        cases c <;> [exact Or.inl (hnfX.1 rfl); exact Or.inr (hnfX.2 rfl)]
      have hdu' : ((gU c s₁).submatrix id e).det = (u'.submatrix id e).det := by rw [hdetU, hs₁]
      have hdv' : ((gV c s₂).submatrix id f).det = (v'.submatrix id f).det := by rw [hdetV, hs₂]
      refine ⟨(c, s₁, s₂), ?_, fun ⟨c', s₁', s₂'⟩ hq ↦ ?_⟩
      · dsimp only
        rw [strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even hℓ hr
          (hcf c s₁ s₂) hcfX Sw SX' (hnfOr c s₁ s₂) hnfX' e]
        exact ⟨by cases c <;> [exact Or.inl ⟨(hnf false s₁ s₂).1 rfl, hnfX.1 rfl⟩;
          exact Or.inr ⟨(hnf true s₁ s₂).2 rfl, hnfX.2 rfl⟩], hdu', hdv'⟩
      · obtain ⟨Sq⟩ := hS c' s₁' s₂'; dsimp only at hq
        rw [strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even hℓ hr
          (hcf c' s₁' s₂') hcfX Sq SX' (hnfOr c' s₁' s₂') hnfX' e] at hq
        obtain ⟨rfl, rfl, rfl⟩ := huniq (by
          cases c <;> rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            first | exact Or.inl ⟨h1, (hnf false s₁ s₂).1 rfl⟩
                  | exact Or.inr ⟨h1, (hnf true s₁ s₂).2 rfl⟩
                  | exact absurd ⟨h2, hnfX.2 rfl⟩ (hnotBoth SX'.u_unitary)
                  | exact absurd ⟨hnfX.1 rfl, h2⟩ (hnotBoth SX'.u_unitary))
          (hq.2.1.trans hdu'.symm) (hq.2.2.trans hdv'.symm); rfl
    rcases SX.isConjugationCase_of_conjugation fun N hN ↦ (hinvX hN).symm with
        ⟨x, y, hx, hy, hxT, hyT, hcu, hcv⟩ | ⟨x, y, hx, hy, hxT, hyT, hcu, hcv⟩
    · obtain ⟨A, B, hA, hB, hAu, hBv⟩ :=
        Matrix.exists_orthogonal_gauge_of_symmetric hx hy hxT hyT hcu hcv
      exact hfin (SX.ofGateGauges ⟨A, hA⟩ ⟨B, hB⟩) false
        ⟨fun _ ↦ ⟨hAu, by simpa [Matrix.star_eq_conjTranspose] using hBv⟩, Bool.noConfusion⟩
    · obtain ⟨_, _, A, B, hA, hB, hAu, hBv⟩ :=
        Matrix.exists_symplectic_gauge_of_skew hx hy hxT hyT hcu hcv
      exact hfin (SX.ofGateGauges ⟨A, hA⟩ ⟨B, hB⟩) true
        ⟨Bool.noConfusion, fun _ ↦ ⟨hAu, by simpa [Matrix.star_eq_conjTranspose] using hBv⟩⟩

/-! #### Pointwise-standard-form companion to `prop:eqiv-U1-U2-conjugate` -/

-- Local copy: `Matrix.det_swapMatrix` is in `MPS/Examples/Shift/` (not importable from `MPS/MPU`).
private theorem det_swapMatrix_of_mod_four {d : ℕ} :
    (d % 4 = 0 → (Matrix.swapMatrix d).det = 1) ∧ (d % 4 = 2 → (Matrix.swapMatrix d).det = -1) := by
  have hdet : (Matrix.swapMatrix d).det = (-1 : ℂ) ^ (d * (d - 1) / 2) := by
    rw [show Matrix.swapMatrix d = (1 : Matrix (Fin d × Fin d) _ ℂ).submatrix
        (Equiv.prodComm (Fin d) (Fin d)) id by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.swapMatrix_apply, Matrix.one_apply, and_comm],
      Matrix.det_permute, Matrix.det_one, mul_one,
      Equiv.Perm.sign_of_pow_two_eq_one (by ext ⟨_, _⟩ <;> rfl),
      show Fintype.card (Function.fixedPoints (Equiv.prodComm (Fin d) (Fin d))) = d from
        (Fintype.card_congr ⟨fun p ↦ p.val.1, fun a ↦ ⟨(a, a), rfl⟩,
          fun ⟨⟨_, _⟩, hab⟩ ↦ Subtype.ext (Prod.ext rfl (congrArg Prod.fst hab).symm),
          fun _ ↦ rfl⟩).trans (Fintype.card_fin d), Fintype.card_prod, Fintype.card_fin,
      show d * d - d = d * (d - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]; simp
  rw [hdet]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, d = 4 * k := ⟨d / 4, by omega⟩
    exact Even.neg_one_pow ⟨k * (4 * k - 1), by
      rw [show 4 * k * (4 * k - 1) = 2 * (k * (4 * k - 1) + k * (4 * k - 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, d = 4 * k + 2 := ⟨d / 4, by omega⟩
    exact Odd.neg_one_pow ⟨4 * k * k + 3 * k, by
      rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega, show (4 * k + 2) * (4 * k + 1) =
        2 * (2 * (4 * k * k + 3 * k) + 1) by ring, Nat.mul_div_cancel_left _ two_pos]⟩

/-- **Exact pointwise-standard-form classification for `(S, 1)` vs. `(1, S)`.** Two canonical-form
tensors with real two-site forms `(swapMatrix d, 1)` and `(1, swapMatrix d)` are strictly
equivalent under conjugation on the pointwise-standard-form locus iff `d % 4 ≠ 2`.
Source context: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate` (lines 2158--2200) on
the pointwise-standard-form locus (`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`). -/
theorem swapStandardForm_strictlyEquivalentUnderSymmetryPointwiseStandardForm_iff
    {d D₁ D₂ : ℕ} [NeZero d]
    {W₁ : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D₂)}
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ (Matrix.swapMatrix d) 1)
    (S₂ : TwoSiteStandardFormData W₂ 1 (Matrix.swapMatrix d)) :
    StrictlyEquivalentUnderSymmetryPointwiseStandardForm
        (conjugationSymmetry (Fin 2 → Fin d)) W₁ W₂ ↔ d % 4 ≠ 2 := by
  rcases Nat.even_or_odd d with heven | hodd
  · rw [strictlyEquivalentUnderSymmetryPointwiseStandardForm_conjugation_iff_of_even heven heven
      hcf₁ hcf₂ S₁ S₂ (Or.inl ⟨map_star_swapMatrix, map_star_one_mat⟩)
      (Or.inl ⟨map_star_one_mat, map_star_swapMatrix⟩) (Equiv.refl _)]
    have hcases : d % 4 = 0 ∨ d % 4 = 2 := by obtain ⟨k, rfl⟩ := heven; omega
    refine ⟨fun ⟨_, hdu, _⟩ h2 ↦ ?_, fun hne ↦ ?_⟩
    · change (Matrix.swapMatrix d).det = (1 : Matrix (Fin d × Fin d) _ ℂ).det at hdu
      rw [det_swapMatrix_of_mod_four.2 h2, Matrix.det_one] at hdu; norm_num at hdu
    · have hdet := det_swapMatrix_of_mod_four.1 (hcases.resolve_right hne)
      refine ⟨Or.inl ⟨⟨map_star_swapMatrix, map_star_one_mat⟩,
        ⟨map_star_one_mat, map_star_swapMatrix⟩⟩, by
          change (Matrix.swapMatrix d).det = (1 : Matrix (Fin d × Fin d) _ ℂ).det
          rw [hdet, Matrix.det_one], ?_⟩
      rw [show ((1 : Matrix (Fin d × Fin d) _ ℂ).submatrix id ((Equiv.refl _).symm.trans
            (Equiv.prodComm (Fin d) (Fin d)))) = Matrix.swapMatrix d by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.one_apply, Matrix.swapMatrix_apply],
        show ((Matrix.swapMatrix d).submatrix id ((Equiv.refl _).symm.trans
            (Equiv.prodComm (Fin d) (Fin d)))) = 1 by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.one_apply, Matrix.swapMatrix_apply], hdet, Matrix.det_one]
  · refine ⟨fun _ ↦ by obtain ⟨k, rfl⟩ := hodd; omega, fun _ ↦ ?_⟩
    rw [strictlyEquivalentUnderSymmetry_pointwiseStandardForm_iff_exists_gate_path
      (fun _ hN ↦ hN) hcf₁ hcf₂ S₁ S₂]
    have hconj {D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
        {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (S : TwoSiteStandardFormData W u v)
        (hur : u.map (starRingEnd ℂ) = u) (hvr : v.map (starRingEnd ℂ) = v) (N : ℕ) (hN : 0 < N) :
        mpo W N = (mpo W N).map (starRingEnd ℂ) := by
      rw [S.mpo_eq_of_same_gates (standardFormTensorOfGatesData u v S.u_unitary S.v_unitary) N hN]
      exact (isInv_realStandardForm S.u_unitary S.v_unitary hur hvr (N := N) hN).symm
    obtain ⟨u, v, hu, hv, hu', hv', hur, hvr, hT₁, hT₂⟩ :=
      exists_real_gate_path_of_det_mul_eq (hconj S₁ map_star_swapMatrix map_star_one_mat)
        (hconj S₂ map_star_one_mat map_star_swapMatrix) S₁ S₂ (Or.inl hodd) (by simp)
    exact ⟨u, v, hu, hv, hu', hv', hT₁, hT₂, fun p ↦
      isInv_realStandardForm (hu' p) (hv' p) (hur p) (hvr p)⟩

/-- **Swap-pulled-back pointwise-standard-form obstruction between `U₁` and `U₂` at `d = 4k + 2`.**
Every continuous conjugation-invariant path `γ` joining `U₁` and `U₂` satisfies
`¬ HasTwoSiteStandardForm (ketLeftMul (γ p) S)` at some strictly interior point `p ∈ (0, 1)`.
Source context: arXiv:1703.09188, Proposition `prop:eqiv-U1-U2-conjugate` (lines 2158--2200) and
Lemma `lemma:sym-trafo-swap` (`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`). -/
theorem not_exists_conjugation_swapPointwiseStandardForm_path_u1_u2
    {d E : ℕ} [NeZero d] (hd : d % 4 = 2)
    {γ : unitInterval → MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin E)} (hγ : Continuous γ)
    (hinv : ∀ p, IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) (γ p))
    (hγ₀ : ∀ N, 0 < N → mpo (γ 0) N = 1)
    (hγ₁ : ∀ N, 0 < N → mpo (ketLeftMul (γ 1) (Matrix.reindex (finTwoArrowEquiv (Fin d)).symm
        (finTwoArrowEquiv (Fin d)).symm (Matrix.swapMatrix d))) N =
      mpo (standardFormTensorOfGates 1 (Matrix.swapMatrix d)) N) :
    ∃ p : unitInterval, (0 : ℝ) < p ∧ (p : ℝ) < 1 ∧
      ¬ HasTwoSiteStandardForm (ketLeftMul (γ p) (Matrix.reindex (finTwoArrowEquiv (Fin d)).symm
        (finTwoArrowEquiv (Fin d)).symm (Matrix.swapMatrix d))) := by
  let S : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ := Matrix.reindex
    (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm (Matrix.swapMatrix d)
  have hSr : S.map (starRingEnd ℂ) = S := by
    ext i j; exact congrFun (congrFun map_star_swapMatrix (finTwoArrowEquiv (Fin d) i)) _
  exact not_exists_conjugation_pointwiseStandardForm_path_of_ne_det ⟨d / 2, by omega⟩
    ⟨d / 2, by omega⟩ (standardFormTensorOfGatesData (Matrix.swapMatrix d) 1
      (Matrix.swapMatrix_isUnitaryBetween d) isUnitaryBetween_one_mat)
    (standardFormTensorOfGatesData 1 (Matrix.swapMatrix d) isUnitaryBetween_one_mat
      (Matrix.swapMatrix_isUnitaryBetween d))
    (Or.inl ⟨map_star_swapMatrix, map_star_one_mat⟩)
    (Or.inl ⟨map_star_one_mat, map_star_swapMatrix⟩) (Equiv.refl _) (Or.inl <| by
      change (Matrix.swapMatrix d).det ≠ (1 : Matrix (Fin d × Fin d) _ ℂ).det
      rw [det_swapMatrix_of_mod_four.2 hd, Matrix.det_one]; norm_num)
    (by unfold ketLeftMul; fun_prop)
    (fun p {N} hN ↦ by
      change (mpo (ketLeftMul (γ p) S) N).map (starRingEnd ℂ) = mpo (ketLeftMul (γ p) S) N
      rw [mpo_ketLeftMul, Matrix.map_mul,
        show (mpo (γ p) N).map (starRingEnd ℂ) = mpo (γ p) N from hinv p hN]
      congr 1; ext σ τ; simp only [Matrix.map_apply, Matrix.piKronecker_apply, map_prod]
      exact Finset.prod_congr rfl fun x _ ↦ congrFun (congrFun hSr (σ x)) (τ x))
    (fun N hN ↦ by
      have : NeZero N := ⟨hN.ne'⟩; rw [mpo_ketLeftMul, hγ₀ N hN, Matrix.mul_one]
      have hsf := mpo_standardFormTensorOfGates (Matrix.swapMatrix d) 1
        (Matrix.swapMatrix_isUnitaryBetween d) isUnitaryBetween_one_mat N
      rw [twoSiteShiftedLayer_one, Matrix.one_mul] at hsf
      apply (Matrix.reindex (twoSitePairConfigEquiv (Fin d) N).symm _).injective
      rw [hsf]; ext i j
      simp [Matrix.reindex_apply, Matrix.piKronecker_apply, twoSiteUnshiftedLayer,
        twoSitePairConfigEquiv]) hγ₁

end MPOTensor
