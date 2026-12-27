/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.NormalBlocks.CoordinateExtension
public import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# An orthogonal vacuum sector for matrix product operators

We add one vacuum index to the physical and virtual spaces simultaneously.
Rotation exchanges these spaces and commutes with the construction.
In either direction a single normal block of weight at most one becomes
a direct sum with a weight-one block, without rescaling the original tensor.

The normalization convention is that of arXiv:1606.00608, Section 2.3, line 246.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix MPSTensor MPTensor

namespace MPOTensor

namespace OrthogonalVacuum

variable {d D : ℕ}

/-- The new coordinate of a vacuum extension. -/
def head (d : ℕ) : Fin 1 ↪ Fin (d + 1) :=
  ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

@[simp] theorem head_apply (d : ℕ) (x : Fin 1) : head d x = 0 := rfl

/-- The scalar vacuum tensor on one letter. -/
def unit : MPOTensor 1 1 := fun _ ↦ 1

theorem unit_normal : unit.IsNormalTensor := by
  apply isNormalTensor_of_bondDim_one_of_transferMap_eq_id
  apply LinearMap.ext
  intro X
  simp [Kraus.map, unit]

/-- Vacuum then original bond. -/
def dim (D : ℕ) : Fin 2 → ℕ := Fin.cases 1 fun _ ↦ D

/-- Two coordinate inclusions, with mutually orthogonal images. -/
def V (D : ℕ) : (i : Fin 2) → Matrix (Fin (D + 1)) (Fin (dim D i)) ℂ :=
  Fin.cases (coordinateInclusion (head D)) fun _ ↦ coordinateInclusion (Fin.succEmb D)

theorem iso (D : ℕ) (i : Fin 2) : (V D i)ᴴ * V D i = 1 := by
  fin_cases i <;> exact coordinateInclusion_isometry _

theorem orth (D : ℕ) (i j : Fin 2) (h : i ≠ j) : (V D i)ᴴ * V D j = 0 := by
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  · change (coordinateInclusion (head D))ᴴ * coordinateInclusion (Fin.succEmb D) = 0
    rw [conjTranspose_coordinateInclusion_mul]
    ext
    simp [coordinateInclusion, Ne.symm (Fin.succ_ne_zero _)]
  · change (coordinateInclusion (Fin.succEmb D))ᴴ * coordinateInclusion (head D) = 0
    rw [conjTranspose_coordinateInclusion_mul]
    ext
    simp [coordinateInclusion]

/-- Both sector tensors use the common extended physical alphabet. -/
def block (A : MPOTensor d D) : (i : Fin 2) → MPOTensor (d + 1) (dim D i) :=
  Fin.cases (extendPhysical (head d) unit) fun _ ↦ extendPhysical (Fin.succEmb d) A

theorem block_normal {A : MPOTensor d D} (h : A.IsNormalTensor) (i : Fin 2) :
    (block A i).IsNormalTensor := by
  fin_cases i
  · exact isNormalTensor_extendPhysical (head d) unit_normal
  · exact isNormalTensor_extendPhysical (Fin.succEmb d) h

/-- Weight one on the vacuum. -/
def weights (w : ℂ) : Fin 2 → ℂ := Fin.cases 1 fun _ ↦ w

end OrthogonalVacuum

open OrthogonalVacuum

variable {d D : ℕ}

/-- Adjoin a vacuum which is orthogonal on the physical and virtual indices. -/
def withVacuum (A : MPOTensor d D) : MPOTensor (d + 1) (D + 1) :=
  fun p ↦ ∑ i, V D i * block A i p * (V D i)ᴴ

namespace OrthogonalVacuum

theorem extendPhysical_smul (e : Fin d ↪ Fin (d + 1)) (w : ℂ) (A : MPOTensor d D)
    (p : Fin (d + 1) × Fin (d + 1)) :
    extendPhysical e (w • A) p = w • extendPhysical e A p := by
  by_cases hp : p ∈ Set.range (e.prodMap e)
  · obtain ⟨⟨i, j⟩, rfl⟩ := hp
    simp [Function.Embedding.prodMap]
  · rw [extendPhysical_zero _ _ hp, extendPhysical_zero _ _ hp, smul_zero]

theorem reconstruct {A B : MPOTensor d D} {w : ℂ} (hw : A = w • B)
    (p : Fin (d + 1) × Fin (d + 1)) :
    withVacuum A p = ∑ i, V D i * (weights w i • block B i p) * (V D i)ᴴ := by
  subst A
  have aux (i : Fin 2) : block (w • B) i p = weights w i • block B i p := by
    fin_cases i
    · exact (one_smul ℂ (extendPhysical (head d) unit p)).symm
    · exact extendPhysical_smul (Fin.succEmb d) w B p
  exact Finset.sum_congr rfl fun i _ ↦ by rw [aux]

/-- Literal horizontal canonical form, with one copy of each block. -/
def canonical {A B : MPOTensor d D} {w : ℂ} (hw : A = w • B)
    (hne : w ≠ 0) (hB : B.IsNormalTensor) : CanonicalFormData (withVacuum A) where
  r := 2
  dim := dim D
  dim_pos := by
    intro i
    fin_cases i
    · exact Nat.one_pos
    · exact Nat.pos_of_ne_zero hB.bondDim_ne_zero
  weights := weights w
  weights_ne_zero := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact hne
  blocks := block B
  blocks_normal := block_normal hB
  total_dim_le := by
    rw [Fin.sum_univ_two]
    change 1 + D ≤ D + 1
    omega
  ambient_coisometry := sectorCoordinates (V D) finSigmaFinEquiv.symm
  coisometric := sectorCoordinates_mul_conjTranspose _ (iso D) (orth D)
  reconstruct := fun p ↦ (reconstruct hw p).trans
    (conjTranspose_sectorCoordinates_mul_mul (V D) finSigmaFinEquiv.symm
      (fun i ↦ weights w i • block B i p)).symm

theorem canonical_weightNormalized {A B : MPOTensor d D} {w : ℂ} (hw : A = w • B)
    (hne : w ≠ 0) (hB : B.IsNormalTensor) (hle : ‖w‖ ≤ 1) :
    (canonical hw hne hB).IsWeightNormalized := by
  refine ⟨fun i ↦ ?_, fun _ ↦ ⟨(0 : Fin 2), norm_one (α := ℂ)⟩⟩
  fin_cases i
  · exact (norm_one (α := ℂ)).le
  · exact hle

end OrthogonalVacuum



/-- Each positive-length ring is a sum of the two orthogonally embedded rings. -/
theorem mpo_withVacuum (A : MPOTensor d D) {L : ℕ} (hL : 0 < L) :
    mpo (withVacuum A) L =
      mpo (extendPhysical (head d) unit) L + mpo (extendPhysical (Fin.succEmb d) A) L := by
  have h := sameMPV₂Pos_of_coisometry_reconstruction (withVacuum A)
    (toTensorFromBlocks (fun _ ↦ 1) (block A)) (sectorCoordinates (V D) finSigmaFinEquiv.symm)
    (sectorCoordinates_mul_conjTranspose _ (iso D) (orth D)) (fun p ↦ by
      exact (conjTranspose_sectorCoordinates_mul_mul (V D) finSigmaFinEquiv.symm
        (fun i ↦ block A i p)).symm.trans (by simp [toTensorFromBlocks, Matrix.reindex_apply]))
  ext σ τ
  have he := h L hL (fun i ↦ (σ i, τ i))
  rw [mpv_toTensorFromBlocks_eq_sum, Fin.sum_univ_two] at he
  simp only [mpv_pair, one_pow, one_smul] at he
  exact he

namespace OrthogonalVacuum

theorem mpo_unit (L : ℕ) : mpo unit L = 1 := by
  ext σ τ
  rw [mpo_apply_eq_trace_kraus_evalWord, MPSTensor.evalWord_ofFn_eq_prod]
  simp [unit, Matrix.one_apply, Subsingleton.elim σ τ, Matrix.trace]

theorem isMPDO_withVacuum {A : MPOTensor d D} (hA : IsMPDO A) : IsMPDO (withVacuum A) := by
  intro L hL
  rw [mpo_withVacuum _ hL, mpo_extendPhysical, mpo_extendPhysical, mpo_unit]
  exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same _).add
    ((hA L hL).mul_mul_conjTranspose_same _)

theorem trace_mpo_withVacuum (A : MPOTensor d D) {L : ℕ} (hL : 0 < L) :
    (mpo (withVacuum A) L).trace = 1 + (mpo A L).trace := by
  rw [mpo_withVacuum _ hL, Matrix.trace_add, mpo_extendPhysical, mpo_extendPhysical,
    Matrix.trace_mul_cycle, Matrix.coordinateInclusion_isometry, Matrix.one_mul, mpo_unit,
    Matrix.trace_mul_cycle, Matrix.coordinateInclusion_isometry, Matrix.one_mul]
  simp

private theorem extendPhysical_entry {f : ℕ} (e : Fin d ↪ Fin f) (A : MPOTensor d D)
    (a b : Fin D) (i j : Fin f) :
    extendPhysical e A (i, j) a b =
      (coordinateInclusion e * verticalTensor A (a, b) * (coordinateInclusion e)ᴴ) i j := by
  by_cases h : (i, j) ∈ Set.range (e.prodMap e)
  · obtain ⟨⟨x, y⟩, h⟩ := h
    change (e x, e y) = (i, j) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [Matrix.mul_apply, coordinateInclusion, e.injective.eq_iff]
  · rw [extendPhysical_zero e A h]
    symm
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : j = e y
    · have hx : ∀ x, i ≠ e x := fun x hx ↦ h ⟨(x,y), Prod.ext hx.symm hy.symm⟩
      simp [Matrix.mul_apply, coordinateInclusion, hx]
    · simp [coordinateInclusion, hy]

private theorem rotate_corner {f F : ℕ} (e : Fin d ↪ Fin f) (u : Fin D ↪ Fin F)
    (A : MPOTensor d D) (a b : Fin F) (i j : Fin f) :
    (coordinateInclusion u * extendPhysical e A (i,j) * (coordinateInclusion u)ᴴ) a b =
      (coordinateInclusion e * extendPhysical u (verticalTensor A) (a,b) *
        (coordinateInclusion e)ᴴ) i j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  simp_rw [extendPhysical_entry]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, verticalTensor_apply]
  have swap (f : Fin D → Fin D → Fin d → Fin d → ℂ) :
      ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ z, ∑ w, ∑ x, ∑ y, f x y z w := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p : Fin D × Fin D) (q : Fin d × Fin d) ↦ f p.1 p.2 q.1 q.2))
  rw [swap]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem withVacuum_succ (A : MPOTensor d D) (i j : Fin d) :
    withVacuum A (i.succ, j.succ) =
      coordinateInclusion (Fin.succEmb D) * A (i,j) * (coordinateInclusion (Fin.succEmb D))ᴴ := by
  rw [withVacuum, Fin.sum_univ_two]
  have h : block A 0 (i.succ, j.succ) = 0 := by
    apply extendPhysical_zero (head d) unit
    rintro ⟨⟨x,y⟩, hx⟩
    exact i.succ_ne_zero (congrArg Prod.fst hx).symm
  rw [h, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  have h' : block A 1 (i.succ, j.succ) = A (i,j) :=
    extendPhysical_apply (Fin.succEmb d) A i j
  rw [h']
  rfl

theorem withVacuum_zero (A : MPOTensor d D) :
    withVacuum A (0, 0) = coordinateInclusion (head D) * (coordinateInclusion (head D))ᴴ := by
  rw [withVacuum, Fin.sum_univ_two]
  have h : block A 1 (0, 0) = 0 := by
    apply extendPhysical_zero (Fin.succEmb d) A
    rintro ⟨⟨x,y⟩, hx⟩
    exact x.succ_ne_zero (congrArg Prod.fst hx)
  have h' : block A 0 (0, 0) = 1 := extendPhysical_apply (head d) unit 0 0
  rw [h, Matrix.mul_zero, Matrix.zero_mul, add_zero, h', Matrix.mul_one]
  rfl

/-- Restricting the two-site marginal to the original alphabet recovers the old marginal.
Both sides are unnormalized. -/
theorem physClose2_withVacuum (A : MPOTensor d D) (i j k l : Fin d) :
    physClose2 (withVacuum A) (physTraceTransfer (withVacuum A))
      (i.succ, j.succ) (k.succ, l.succ) =
    physClose2 A (physTraceTransfer A) (i, j) (k, l) := by
  let U := coordinateInclusion (head D)
  let W := coordinateInclusion (Fin.succEmb D)
  have ho : Wᴴ * U = 0 := orth D 1 0 one_ne_zero
  have hi : Wᴴ * W = 1 := coordinateInclusion_isometry _
  have ht : physTraceTransfer (withVacuum A) = U * Uᴴ + W * physTraceTransfer A * Wᴴ := by
    simp only [physTraceTransfer, Fin.sum_univ_succ, withVacuum_zero, withVacuum_succ,
      Matrix.sum_mul, Matrix.mul_sum, U, W]
  simp only [physClose2_apply, ht, withVacuum_succ]
  change (W * A (i,k) * Wᴴ * (W * A (j,l) * Wᴴ) * (U * Uᴴ + W * physTraceTransfer A * Wᴴ)).trace =
    _
  rw [Matrix.mul_add]
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Wᴴ, hi, ho, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, zero_add]
  rw [Matrix.trace_mul_cycle]
  simp only [← Matrix.mul_assoc, hi, Matrix.one_mul]

/-- The extra sector is symmetric between the two directions. -/
theorem verticalTensor_withVacuum (A : MPOTensor d D) :
    verticalTensor (withVacuum A) = withVacuum (verticalTensor A) := by
  funext ⟨a, b⟩ i j
  simp only [verticalTensor_apply, withVacuum, Fin.sum_univ_two, Matrix.add_apply]
  have hu : verticalTensor unit = unit := by
    funext ⟨x,y⟩ s t
    simp [unit, Matrix.one_apply, Subsingleton.elim x y, Subsingleton.elim s t]
  have h := rotate_corner (head d) (head D) unit a b i j
  rw [hu] at h
  exact congrArg₂ (· + ·) h (rotate_corner (Fin.succEmb d) (Fin.succEmb D) A a b i j)

/-- If the original vertical tensor is a single normal block on at least two coordinates,
the vacuum extension has a two-label vertical canonical decomposition. -/
def vertical {A : MPOTensor d D} {B : MPOTensor D d} {w : ℂ}
    (hw : verticalTensor A = w • B) (hp : 0 < w) (hB : B.IsNormalTensor) (hd : d ≠ 1) :
    CPSVVerticalDecomposition (withVacuum A) :=
  CPSVVerticalDecomposition.ofSectors (g := 2) (dim := dim d) (mult := fun _ ↦ 1)
    (ω := fun i _ ↦ weights w i) (A := block B) (fun _ ↦ Nat.one_pos)
    (by
      intro i _
      fin_cases i
      · exact zero_lt_one
      · exact hp) (block_normal hB)
    (by
      intro i j hij h
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (hd h.symm).elim
      · exact (hd h).elim
      · exact (hij rfl).elim)
    (fun p ↦ V d p.1) (fun _ ↦ iso _ _) (by
      intro p q hpq
      apply orth
      exact fun h ↦ hpq ((Equiv.sigmaUnique (Fin 2) fun _ ↦ Fin 1).injective h))
    (by
      intro p
      rw [verticalTensor_withVacuum, Fintype.sum_sigma]
      simpa only [Finset.univ_unique, Finset.sum_singleton] using reconstruct hw p)

end OrthogonalVacuum

end MPOTensor

end
