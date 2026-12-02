/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Matrix.DependentBlockDiagonal
import TNLean.MPS.MPDO.BNTSectors.BNTSectorCoefficientPositivity
import TNLean.MPS.MPDO.CommutingForm.GSNNCHSectorRescaling
import TNLean.MPS.MPDO.PhysicalSector.PhysicalSectorActiveFactorSupport
import TNLean.MPS.Operator.PhysicalSector.NeighboringPreparation
import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorProductTransport

/-!
# Uncompressed support-projected commuting bonds for physical sectors

For an injective matrix product density operator tensor `K` admitting a
physical-sector factorization `F` with positive semidefinite neighboring
operators `η_{k,h}`, this file constructs the support-projected two-site bond
directly on the original uncompressed sector spaces of `F`.

Writing `Q_k^L = F.leftFactorSupportProj k` and
`Q_h^R = F.rightFactorSupportProj h`, the sector-coordinate bond has block
`(Q_k^L ⊗ Q_h^R) ⊗ η_{k,h}` on sector pair `(k, h)` and is transported to
`Fin 2 → Fin d` by `F.physicalCoordinateMatrixTwoᴴ`.  No coordinate-compression
isometries `V_k^L, V_k^R`, zero-dimensional inactive spaces, or auxiliary
restricted tensors are formed.  Positivity, automatic inactive-sector vanishing,
two-sided support absorption, pairwise commutativity for all `N ≥ 2`, and exact
all-length MPO realization hold directly in the ambient spaces, yielding
compression-free proofs of CPSV16 Proposition `prop3to4`.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, equations `AppUkU=rl`, `Appetakhetc`, `PjKiPj`, and
  `generateMPDO`, lines 1383--1450 and 1680--1770; Proposition `3to4`, lines
  1570--1594; Proposition `prop3to4`, lines 1786--1797.
-/

open scoped Matrix ComplexOrder Kronecker

open ManyBody

namespace MPOTensor

/-! ### Elementary support and ordered-product lemmas -/

private theorem reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B :=
  (Matrix.reindexLinearEquiv_mul ℂ ℂ e e e A B).symm

-- Local `[Fintype n]` form while QICLean's `isOrthogonalProjection_posSemidef` is
-- restricted to `Fin D`; upstream generalization in `LionSR/QICLean#1415` (tracked for
-- removal on the next QICLean pin bump in `#11191`).
private theorem isOrthogonalProjection_posSemidef {n : Type*} [Fintype n]
    {P : Matrix n n ℂ} (hP : IsOrthogonalProjection P) : P.PosSemidef := by
  have hEq : P = Pᴴ * P := by rw [hP.1.eq, hP.2]
  rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self P

private theorem familySupportProj_eq_zero_of_forall_eq_zero
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n]
    (A : ι → Matrix m n ℂ) (hA : ∀ a, A a = 0) : Matrix.familySupportProj A = 0 := by
  classical
  simpa using (Matrix.familySupportProj_mul_eq_self_of_forall_mul_eq A
    (0 : Matrix m m ℂ) (fun a ↦ by simp [hA a])).symm

private theorem list_prod_eq_of_idempotent_of_mem {α : Type*} [Monoid α] (q : α) (hq : q * q = q) :
    ∀ l : List α, (∀ x ∈ l, x = q ∨ x = 1) → q ∈ l → l.prod = q
  | [], _, hmem => by simp at hmem
  | a :: t, hall, hmem => by
    simp only [List.prod_cons]
    have ht : ∀ x ∈ t, x = q ∨ x = 1 := fun x hx ↦ hall x (by simp [hx])
    by_cases hqt : q ∈ t
    · rw [list_prod_eq_of_idempotent_of_mem q hq t ht hqt]
      rcases hall a (by simp) with rfl | rfl <;> simp [hq]
    · rw [((List.mem_cons.mp hmem).resolve_right hqt).symm,
        List.prod_eq_one fun x hx ↦ (ht x hx).resolve_left fun hxq ↦ hqt (hxq ▸ hx), mul_one]

private theorem list_prod_mul_eq_prod_mul_prod_of_commute {ι α : Type*} [Monoid α] (f g : ι → α)
    (hcomm : ∀ i j, f i * g j = g j * f i) :
    ∀ l : List ι, (l.map fun i ↦ f i * g i).prod = (l.map f).prod * (l.map g).prod
  | [] => by simp
  | i :: t => by
    simp only [List.map_cons, List.prod_cons,
      list_prod_mul_eq_prod_mul_prod_of_commute f g hcomm t, mul_assoc]
    rw [← mul_assoc (g i), (Commute.list_prod_right (t.map f) (g i) fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact (hcomm j i).symm).eq, mul_assoc]

private theorem twoSiteSectorProjection_mul_eq {d : ℕ}
    (P Q R : Matrix (Fin d) (Fin d) ℂ) (hPQR : P * Q = R) :
    twoSiteSectorProjection P * twoSiteSectorProjection Q = twoSiteSectorProjection R := by
  simp only [twoSiteSectorProjection, ← reindex_mul, ← Matrix.mul_kronecker_mul, hPQR]

private theorem placeAt_two_zero_eq_kronecker_one {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    placeAt (X := fun _ : Fin 2 ↦ Fin d) (0 : Fin 2) P =
      Matrix.reindex (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm (P ⊗ₖ 1) := by
  ext σ τ; rw [placeAt_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_symm, finTwoArrowEquiv_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fin.forall_fin_two, ne_eq, not_true_eq_false, IsEmpty.forall_iff, Fin.one_eq_zero_iff, true_and]
  by_cases h1 : σ 1 = τ 1 <;> simp [h1]

private theorem placeAt_two_one_eq_one_kronecker {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    placeAt (X := fun _ : Fin 2 ↦ Fin d) (1 : Fin 2) P =
      Matrix.reindex (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm (1 ⊗ₖ P) := by
  ext σ τ; rw [placeAt_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_symm, finTwoArrowEquiv_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fin.forall_fin_two, ne_eq, Fin.zero_eq_one_iff, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases h0 : σ 0 = τ 0 <;> simp [h0]

private theorem twoSiteSectorProjection_eq_placeAt_mul {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    twoSiteSectorProjection P = placeAt (X := fun _ : Fin 2 ↦ Fin d) (0 : Fin 2) P *
      placeAt (X := fun _ : Fin 2 ↦ Fin d) (1 : Fin 2) P := by
  rw [placeAt_two_zero_eq_kronecker_one, placeAt_two_one_eq_one_kronecker,
    ← reindex_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl

private theorem placeAlong_placeAt_eq {d N : ℕ} (w : Fin 2 ↪ Fin N)
    (u : Fin 2) (P : Matrix (Fin d) (Fin d) ℂ) :
    placeAlong (X := fun _ : Fin N ↦ Fin d) w (placeAt (X := fun _ : Fin 2 ↦ Fin d) u P) =
      placeAt (X := fun _ : Fin N ↦ Fin d) (w u) P := by
  rw [placeAt, placeAt, placeAlong_placeAlong]; rfl

namespace PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

private abbrev SecIdx (F : PhysicalSectorFactorization K) := Fin (Fintype.card (SectorSiteIndex F))

/-! ### Uncompressed support projections and support-projected bond -/

/-- The direct sum `⊕_k Q_k^L ⊗ Q_k^R` of left and right factor-support
projections in finite sector coordinates, without compressing inactive or
null directions.

Source context: arXiv:1606.00608, Appendix C.2, equation `AppUkU=rl`, lines
1381--1388. -/
noncomputable def sectorOneSiteSupportProj (F : PhysicalSectorFactorization K) :
    Matrix (SecIdx F) (SecIdx F) ℂ :=
  Matrix.reindex F.sectorFinEquiv.symm F.sectorFinEquiv.symm
    (Matrix.blockDiagonal' fun k ↦ F.leftFactorSupportProj k ⊗ₖ F.rightFactorSupportProj k)

/-- The uncompressed one-site sector support projection transported back to
`Fin d` by `F.physicalCoordinateMatrix`. -/
noncomputable def physicalSectorSupportProj (F : PhysicalSectorFactorization K) :
    Matrix (Fin d) (Fin d) ℂ :=
  F.physicalCoordinateMatrixᴴ * F.sectorOneSiteSupportProj * F.physicalCoordinateMatrix

/-- The uncompressed support-projected two-site bond in sector coordinates.
On each sector pair `(k, h)` it places `Q_k^L ⊗ Q_h^R` on `B_k^L ⊗ B_h^R` and
`η_{k,h}` directly on `B_k^R ⊗ B_h^L`.

Source: arXiv:1606.00608, Appendix C.2, Proposition `3to4`, lines 1581--1593,
and Proposition `prop3to4`, lines 1786--1797. -/
noncomputable def supportedSectorCoordinateBond (F : PhysicalSectorFactorization K) :
    Matrix (SecIdx F × SecIdx F) (SecIdx F × SecIdx F) ℂ :=
  Matrix.reindex F.twoSiteGlobalRegroupEquiv.symm F.twoSiteGlobalRegroupEquiv.symm
    (Matrix.blockDiagonal' fun kh : Fin F.sectorCount × Fin F.sectorCount ↦
      (F.leftFactorSupportProj kh.1 ⊗ₖ F.rightFactorSupportProj kh.2) ⊗ₖ
        F.neighboringOperator kh.1 kh.2)

/-- The uncompressed support-projected two-site bond transported directly to
physical configurations `Fin 2 → Fin d` via `F.physicalCoordinateMatrixTwoᴴ`.

Source: arXiv:1606.00608, Appendix C.2, Proposition `3to4`, lines 1581--1593,
and Proposition `prop3to4`, lines 1786--1797. -/
noncomputable def supportedPhysicalBond (F : PhysicalSectorFactorization K) :
    Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  Matrix.reindex (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
    (singleKrausMap F.physicalCoordinateMatrixTwoᴴ F.supportedSectorCoordinateBond)

/-! ### Positivity of the uncompressed support-projected bond -/

/-- The uncompressed support-projected sector bond is positive semidefinite
whenever every neighboring operator is positive semidefinite. -/
theorem supportedSectorCoordinateBond_pos (F : PhysicalSectorFactorization K)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    F.supportedSectorCoordinateBond.PosSemidef := by
  have hblock : (Matrix.blockDiagonal' fun kh : Fin F.sectorCount × Fin F.sectorCount ↦
      (F.leftFactorSupportProj kh.1 ⊗ₖ F.rightFactorSupportProj kh.2) ⊗ₖ
        F.neighboringOperator kh.1 kh.2).PosSemidef := by
    apply Matrix.PosSemidef.blockDiagonal'; intro kh
    exact Matrix.PosSemidef.kronecker (Matrix.PosSemidef.kronecker
      (isOrthogonalProjection_posSemidef (Matrix.isOrthogonalProjection_familySupportProj _))
      (isOrthogonalProjection_posSemidef (Matrix.isOrthogonalProjection_familySupportProj _)))
      (hη kh.1 kh.2)
  simpa only [supportedSectorCoordinateBond, Matrix.reindex_apply, Equiv.symm_symm] using
    hblock.submatrix F.twoSiteGlobalRegroupEquiv

/-- The uncompressed support-projected two-site bond on `Fin 2 → Fin d` is
positive semidefinite whenever every neighboring operator is positive
semidefinite.

Source: arXiv:1606.00608, Appendix C.2, lines 1446--1450 and Proposition
`3to4`, lines 1581--1593. -/
theorem supportedPhysicalBond_pos (F : PhysicalSectorFactorization K)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    F.supportedPhysicalBond.PosSemidef := by
  simpa only [supportedPhysicalBond, singleKrausMap_apply, Matrix.reindex_apply,
    Equiv.symm_symm] using ((F.supportedSectorCoordinateBond_pos hη).mul_mul_conjTranspose_same
      F.physicalCoordinateMatrixTwoᴴ).submatrix (finTwoArrowEquiv (Fin d))

/-! ### Inactive-sector vanishing and two-sided absorption -/

private theorem neighboringOperator_eq_sum_kronecker_local
    (F : PhysicalSectorFactorization K) (k h : Fin F.sectorCount) :
    F.neighboringOperator k h = ∑ a : Fin D, F.rightTensor k a ⊗ₖ F.leftTensor h a := by
  ext x y; simp [neighboringOperator, Matrix.sum_apply]

private theorem leftProj_or_neighboring_eq_zero (F : PhysicalSectorFactorization K)
    {k : Fin F.sectorCount} (hk : ¬ F.IsActiveSector k) (h : Fin F.sectorCount) :
    F.leftFactorSupportProj k = 0 ∨ F.neighboringOperator k h = 0 := by
  rcases (F.not_isActiveSector_iff_left_or_right_eq_zero k).mp hk with hL | hR
  · exact Or.inl (familySupportProj_eq_zero_of_forall_eq_zero (F.leftTensor k) hL)
  · exact Or.inr (by rw [F.neighboringOperator_eq_sum_kronecker_local]; simp [hR])

private theorem rightProj_or_neighboring_eq_zero (F : PhysicalSectorFactorization K)
    (k : Fin F.sectorCount) {h : Fin F.sectorCount} (hh : ¬ F.IsActiveSector h) :
    F.rightFactorSupportProj h = 0 ∨ F.neighboringOperator k h = 0 := by
  rcases (F.not_isActiveSector_iff_left_or_right_eq_zero h).mp hh with hL | hR
  · exact Or.inr (by rw [F.neighboringOperator_eq_sum_kronecker_local]; simp [hL])
  · exact Or.inl (familySupportProj_eq_zero_of_forall_eq_zero (F.rightTensor h) hR)

/-- Any block of the uncompressed support-projected bond involving an inactive
sector vanishes automatically, without removing inactive sectors from the
ambient direct sum. -/
theorem supportedSectorBlock_eq_zero_of_not_isActiveSector
    (F : PhysicalSectorFactorization K) {k h : Fin F.sectorCount}
    (hkh : ¬ F.IsActiveSector k ∨ ¬ F.IsActiveSector h) :
    (F.leftFactorSupportProj k ⊗ₖ F.rightFactorSupportProj h) ⊗ₖ
        F.neighboringOperator k h = 0 := by
  rcases hkh with hk | hh
  · rcases F.leftProj_or_neighboring_eq_zero hk h with h0 | h0 <;> simp [h0]
  · rcases F.rightProj_or_neighboring_eq_zero k hh with h0 | h0 <;> simp [h0]

private theorem kronecker_mul_neighboring (F : PhysicalSectorFactorization K)
    (k h : Fin F.sectorCount) {PR : Matrix (Fin (F.rightDim k)) (Fin (F.rightDim k)) ℂ}
    {PL : Matrix (Fin (F.leftDim h)) (Fin (F.leftDim h)) ℂ}
    (hR : ∀ a, PR * F.rightTensor k a = F.rightTensor k a ∧
      F.rightTensor k a * PR = F.rightTensor k a)
    (hL : ∀ a, PL * F.leftTensor h a = F.leftTensor h a ∧
      F.leftTensor h a * PL = F.leftTensor h a) :
    (PR ⊗ₖ PL) * F.neighboringOperator k h = F.neighboringOperator k h ∧
      F.neighboringOperator k h * (PR ⊗ₖ PL) = F.neighboringOperator k h := by
  rw [F.neighboringOperator_eq_sum_kronecker_local]; constructor
  · rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Matrix.mul_kronecker_mul, (hR a).1, (hL a).1]
  · rw [Matrix.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Matrix.mul_kronecker_mul, (hR a).2, (hL a).2]

/-- For active sectors `k` and `h`, the uncompressed factor-support projection
`Q_k^R ⊗ Q_h^L` absorbs `η_{k,h}` on both sides. -/
theorem neighboringOperator_absorbed_by_factorSupport_of_isActiveSector
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {k h : Fin F.sectorCount} (hk : F.IsActiveSector k) (hh : F.IsActiveSector h) :
    (F.rightFactorSupportProj k ⊗ₖ F.leftFactorSupportProj h) * F.neighboringOperator k h *
        (F.rightFactorSupportProj k ⊗ₖ F.leftFactorSupportProj h) = F.neighboringOperator k h := by
  have hAbs := F.kronecker_mul_neighboring k h
    (F.activeSector_factorSupport_twoSided hK hη hk).2
    (F.activeSector_factorSupport_twoSided hK hη hh).1
  rw [hAbs.1, hAbs.2]

private theorem reindex_blockDiagonal'_kronecker_blockDiagonal'
    (F : PhysicalSectorFactorization K)
    (AL BL : ∀ k, Matrix (Fin (F.leftDim k)) (Fin (F.leftDim k)) ℂ)
    (AR BR : ∀ k, Matrix (Fin (F.rightDim k)) (Fin (F.rightDim k)) ℂ) :
    Matrix.reindex F.twoSiteGlobalRegroupEquiv F.twoSiteGlobalRegroupEquiv
        (Matrix.reindex F.sectorFinEquiv.symm F.sectorFinEquiv.symm
            (Matrix.blockDiagonal' fun k ↦ AL k ⊗ₖ AR k) ⊗ₖ
          Matrix.reindex F.sectorFinEquiv.symm F.sectorFinEquiv.symm
            (Matrix.blockDiagonal' fun k ↦ BL k ⊗ₖ BR k)) =
      Matrix.blockDiagonal' fun kh : Fin F.sectorCount × Fin F.sectorCount ↦
        (AL kh.1 ⊗ₖ BR kh.2) ⊗ₖ (AR kh.1 ⊗ₖ BL kh.2) := by
  ext ⟨⟨k, h⟩, ⟨⟨lk, rh⟩, ⟨rk, lh⟩⟩⟩ ⟨⟨p, q⟩, ⟨⟨lp, rq⟩, ⟨rp, lq⟩⟩⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, twoSiteGlobalRegroupEquiv_symm_apply,
    twoSiteSectorEmbedding, twoSiteRegroupEquiv, Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  by_cases hkh : (k, h) = (p, q)
  · rcases Prod.mk.inj hkh with ⟨rfl, rfl⟩
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq,
      Matrix.blockDiagonal'_apply_eq]; simp only [Matrix.kroneckerMap_apply]; ring
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkh]
    by_cases hkp : k = p
    · subst p; rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun hh ↦ hkh (Prod.ext rfl hh)), mul_zero]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkp, zero_mul]

private theorem one_eq_reindex_blockDiagonal' (F : PhysicalSectorFactorization K) :
    (1 : Matrix (SecIdx F) (SecIdx F) ℂ) =
      Matrix.reindex F.sectorFinEquiv.symm F.sectorFinEquiv.symm
        (Matrix.blockDiagonal' fun k ↦ (1 : Matrix (Fin (F.leftDim k)) _ ℂ) ⊗ₖ 1) := by
  have h1 : (fun k ↦ (1 : Matrix (Fin (F.leftDim k)) _ ℂ) ⊗ₖ
      (1 : Matrix (Fin (F.rightDim k)) _ ℂ)) =
      (1 : ∀ k, Matrix (SectorIndex F k) (SectorIndex F k) ℂ) := by
    funext k; exact Matrix.one_kronecker_one
  rw [h1, Matrix.blockDiagonal'_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private theorem sectorSupport_side_comm_sectorBond (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    (F.sectorOneSiteSupportProj ⊗ₖ (1 : Matrix (SecIdx F) (SecIdx F) ℂ)) * F.sectorCoordinateBond =
        F.sectorCoordinateBond * (F.sectorOneSiteSupportProj ⊗ₖ 1) ∧
      ((1 : Matrix (SecIdx F) (SecIdx F) ℂ) ⊗ₖ F.sectorOneSiteSupportProj) *
          F.sectorCoordinateBond =
        F.sectorCoordinateBond * (1 ⊗ₖ F.sectorOneSiteSupportProj) := by
  have hB : Matrix.reindex F.twoSiteGlobalRegroupEquiv F.twoSiteGlobalRegroupEquiv
      F.sectorCoordinateBond = Matrix.blockDiagonal' fun kh : Fin F.sectorCount × _ ↦
        (1 : Matrix (BoundaryIndex F kh.1 kh.2) _ ℂ) ⊗ₖ F.neighboringOperator kh.1 kh.2 := by
    simp [sectorCoordinateBond]
  constructor <;>
  · apply (Matrix.reindex F.twoSiteGlobalRegroupEquiv F.twoSiteGlobalRegroupEquiv).injective
    rw [reindex_mul, reindex_mul, F.one_eq_reindex_blockDiagonal', sectorOneSiteSupportProj,
      F.reindex_blockDiagonal'_kronecker_blockDiagonal', hB, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_mul]
    congr 1; funext ⟨k, h⟩
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    first
    | (by_cases hk : F.IsActiveSector k
       · have hEq := F.kronecker_mul_neighboring k h (PL := 1)
           (F.activeSector_factorSupport_twoSided hK hη hk).2
           (fun _ ↦ ⟨Matrix.one_mul _, Matrix.mul_one _⟩)
         rw [hEq.1, hEq.2]
       · rcases F.leftProj_or_neighboring_eq_zero hk h with h0 | h0 <;> simp [h0])
    | (by_cases hh : F.IsActiveSector h
       · have hEq := F.kronecker_mul_neighboring k h (PR := 1)
           (fun _ ↦ ⟨Matrix.one_mul _, Matrix.mul_one _⟩)
           (F.activeSector_factorSupport_twoSided hK hη hh).1
         rw [hEq.1, hEq.2]
       · rcases F.rightProj_or_neighboring_eq_zero k hh with h0 | h0 <;> simp [h0])

/-- In sector coordinates, left multiplication of the ordinary sector bond by
`Q_sec ⊗ Q_sec` equals the uncompressed support-projected bond. -/
theorem sectorOneSiteSupportProj_kronecker_mul_sectorCoordinateBond
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    (F.sectorOneSiteSupportProj ⊗ₖ F.sectorOneSiteSupportProj) * F.sectorCoordinateBond =
      F.supportedSectorCoordinateBond := by
  apply (Matrix.reindex F.twoSiteGlobalRegroupEquiv F.twoSiteGlobalRegroupEquiv).injective
  rw [reindex_mul, sectorOneSiteSupportProj, F.reindex_blockDiagonal'_kronecker_blockDiagonal']
  simp only [sectorCoordinateBond, supportedSectorCoordinateBond, Matrix.reindex_apply,
    Equiv.symm_symm, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
    ← Matrix.blockDiagonal'_mul]
  congr 1; funext ⟨k, h⟩; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  by_cases hk : F.IsActiveSector k
  · by_cases hh : F.IsActiveSector h
    · rw [(F.kronecker_mul_neighboring k h (F.activeSector_factorSupport_twoSided hK hη hk).2
        (F.activeSector_factorSupport_twoSided hK hη hh).1).1]
    · rcases F.rightProj_or_neighboring_eq_zero k hh with h0 | h0 <;> simp [h0]
  · rcases F.leftProj_or_neighboring_eq_zero hk h with h0 | h0 <;> simp [h0]

/-! ### Identification with `physicalSupportProj K` and two-sided support -/

/-- The uncompressed sector one-site support projection is an orthogonal projection. -/
theorem isOrthogonalProjection_sectorOneSiteSupportProj (F : PhysicalSectorFactorization K) :
    IsOrthogonalProjection F.sectorOneSiteSupportProj := by
  constructor
  · rw [Matrix.IsHermitian, sectorOneSiteSupportProj, Matrix.conjTranspose_reindex,
      Matrix.blockDiagonal'_conjTranspose]
    congr 2; funext k; rw [Matrix.conjTranspose_kronecker,
      (Matrix.isOrthogonalProjection_familySupportProj _).1.eq,
      (Matrix.isOrthogonalProjection_familySupportProj _).1.eq]
  · rw [sectorOneSiteSupportProj, ← reindex_mul, ← Matrix.blockDiagonal'_mul]
    congr 2; funext k; rw [← Matrix.mul_kronecker_mul,
      (Matrix.isOrthogonalProjection_familySupportProj _).2,
      (Matrix.isOrthogonalProjection_familySupportProj _).2]

/-- The transported uncompressed sector support projection is an orthogonal
projection on `Fin d`. -/
theorem isOrthogonalProjection_physicalSectorSupportProj (F : PhysicalSectorFactorization K) :
    IsOrthogonalProjection F.physicalSectorSupportProj := by
  have hQ := F.isOrthogonalProjection_sectorOneSiteSupportProj
  exact ⟨by rw [Matrix.IsHermitian, physicalSectorSupportProj, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ.1.eq, Matrix.mul_assoc],
    by simp only [physicalSectorSupportProj, Matrix.mul_assoc]
       rw [← Matrix.mul_assoc F.physicalCoordinateMatrix F.physicalCoordinateMatrixᴴ,
         F.physicalCoordinateMatrix_coisometry, Matrix.one_mul,
         ← Matrix.mul_assoc F.sectorOneSiteSupportProj F.sectorOneSiteSupportProj, hQ.2]⟩

private theorem physicalSectorSupportProj_mul_physicalSlice
    (F : PhysicalSectorFactorization K) (β α : Fin D) :
    F.physicalSectorSupportProj * physicalSlice K β α = physicalSlice K β α := by
  let C := F.physicalCoordinateMatrix
  have hsecMul : F.sectorOneSiteSupportProj * physicalSlice F.sectorCoordinateTensor β α =
      physicalSlice F.sectorCoordinateTensor β α := by
    have hslice : physicalSlice F.sectorCoordinateTensor β α = Matrix.reindex F.sectorFinEquiv.symm
        F.sectorFinEquiv.symm (F.transformedPhysicalSlice β α) := by ext i j; rfl
    rw [hslice, sectorOneSiteSupportProj, ← reindex_mul, F.transformedPhysicalSlice_eq,
      ← Matrix.blockDiagonal'_mul]
    congr 2; funext k; rw [← F.sectorProductFamily_supportProj k]
    exact Matrix.familySupportProj_mul (F.sectorProductFamily k) (β, α)
  have hslice : physicalSlice K β α = Cᴴ * physicalSlice F.sectorCoordinateTensor β α * C := by
    rw [show physicalSlice F.sectorCoordinateTensor β α = C * physicalSlice K β α * Cᴴ by
      rw [F.sectorCoordinateTensor_eq_changePhysicalBasis]; rfl]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cᴴ C, F.physicalCoordinateMatrix_isometry, Matrix.one_mul,
      Matrix.mul_one]
  rw [hslice, physicalSectorSupportProj]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C Cᴴ, F.physicalCoordinateMatrix_coisometry, Matrix.one_mul,
    ← Matrix.mul_assoc F.sectorOneSiteSupportProj, hsecMul]

/-- The uncompressed sector support projection transported to `Fin d` equals
the canonical joint physical support `physicalSupportProj K`.

Source context: arXiv:1606.00608, Appendix C.2, equations `AppUkU=rl` and
`PjKiPj`, lines 1381--1388 and 1680--1691. -/
theorem physicalSectorSupportProj_eq_physicalSupportProj (F : PhysicalSectorFactorization K) :
    F.physicalSectorSupportProj = physicalSupportProj K := by
  classical
  let S := physicalSupportProj K; let Q := F.physicalSectorSupportProj
  let C := F.physicalCoordinateMatrix; let R := C * S * Cᴴ
  let Rσ := Matrix.reindex F.sectorFinEquiv F.sectorFinEquiv R
  let E := fun k ↦ Matrix.sigmaBlockInclusion (SectorIndex F) k
  have hQS : Q * S = S := mul_physicalSupportProj_eq_self_of_forall_mul_physicalSlice_eq K Q
    F.physicalSectorSupportProj_mul_physicalSlice
  have hRσ (β α : Fin D) :
      Rσ * F.transformedPhysicalSlice β α = F.transformedPhysicalSlice β α := by
    have hR : R * physicalSlice F.sectorCoordinateTensor β α =
        physicalSlice F.sectorCoordinateTensor β α := by
      rw [show physicalSlice F.sectorCoordinateTensor β α = C * physicalSlice K β α * Cᴴ by
        rw [F.sectorCoordinateTensor_eq_changePhysicalBasis]; rfl]
      dsimp only [R, S, C]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Cᴴ C, F.physicalCoordinateMatrix_isometry, Matrix.one_mul,
        ← Matrix.mul_assoc (physicalSupportProj K), physicalSupportProj_mul_physicalSlice]
    have hslice : Matrix.reindex F.sectorFinEquiv F.sectorFinEquiv
        (physicalSlice F.sectorCoordinateTensor β α) = F.transformedPhysicalSlice β α := by
      ext x y; simp [Matrix.reindex_apply, physicalSlice]
    simpa only [reindex_mul, Rσ, hslice] using
      congrArg (Matrix.reindex F.sectorFinEquiv F.sectorFinEquiv) hR
  have hRP : R * F.sectorOneSiteSupportProj = F.sectorOneSiteSupportProj := by
    apply (Matrix.reindex F.sectorFinEquiv F.sectorFinEquiv).injective
    have hQsec : Matrix.reindex F.sectorFinEquiv F.sectorFinEquiv F.sectorOneSiteSupportProj =
        Matrix.blockDiagonal' fun k ↦ F.leftFactorSupportProj k ⊗ₖ F.rightFactorSupportProj k := by
      simp [sectorOneSiteSupportProj]
    rw [reindex_mul, hQsec, Matrix.blockDiagonal'_eq_sum_sigmaBlockInclusion, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hGram : Rσ * E k * Matrix.familyColumnGram (F.sectorProductFamily k) =
        E k * Matrix.familyColumnGram (F.sectorProductFamily k) := by
      rw [Matrix.familyColumnGram_eq_sum, Matrix.mul_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hblk : F.transformedPhysicalSlice q.1 q.2 * E k = E k * F.sectorProductFamily k q := by
        rw [F.transformedPhysicalSlice_eq]; exact Matrix.blockDiagonal'_mul_sigmaBlockInclusion _ k
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Rσ, ← hblk, ← Matrix.mul_assoc, hRσ, hblk]
    obtain ⟨W, hW⟩ :=
      (Matrix.familyColumnGram_posSemidef (F.sectorProductFamily k)).exists_supportProj_eq_mul
    have hSup : Rσ * E k * (F.leftFactorSupportProj k ⊗ₖ F.rightFactorSupportProj k) =
        E k * (F.leftFactorSupportProj k ⊗ₖ F.rightFactorSupportProj k) := by
      rw [← F.sectorProductFamily_supportProj k, Matrix.familySupportProj, hW,
        ← Matrix.mul_assoc (Rσ * E k), hGram, Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using congrArg (fun X ↦ X * (E k)ᴴ) hSup
  have hSQ : S * Q = Q := by
    have h := congrArg (fun X ↦ Cᴴ * X * C) hRP
    dsimp only [R] at h; simp only [Matrix.mul_assoc] at h
    rw [← Matrix.mul_assoc Cᴴ C, F.physicalCoordinateMatrix_isometry, Matrix.one_mul] at h
    simpa only [Q, S, C, physicalSectorSupportProj, Matrix.mul_assoc] using h
  have hSHerm : Sᴴ = S := (Matrix.posSemidef_self_mul_conjTranspose
    (physicalSliceColumns K)).isOrthogonalProjection_supportProj.1.eq
  have hQSQ : Q * S = Q := by
    have h := congrArg Matrix.conjTranspose hSQ
    rwa [Matrix.conjTranspose_mul, F.isOrthogonalProjection_physicalSectorSupportProj.1.eq,
      hSHerm] at h
  exact hQSQ.symm.trans hQS

/-! ### Physical-coordinate factorization and sitewise commutation -/

private theorem singleKrausMap_two_mul (F : PhysicalSectorFactorization K)
    (A B : Matrix (SecIdx F × SecIdx F) (SecIdx F × SecIdx F) ℂ) :
    singleKrausMap F.physicalCoordinateMatrixTwoᴴ A *
        singleKrausMap F.physicalCoordinateMatrixTwoᴴ B =
      singleKrausMap F.physicalCoordinateMatrixTwoᴴ (A * B) := by
  simp only [singleKrausMap_apply, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc F.physicalCoordinateMatrixTwo F.physicalCoordinateMatrixTwoᴴ,
    F.physicalCoordinateMatrixTwo_coisometry, Matrix.one_mul]

private theorem singleKrausMap_two_kronecker (F : PhysicalSectorFactorization K)
    (A B : Matrix (SecIdx F) (SecIdx F) ℂ) :
    singleKrausMap F.physicalCoordinateMatrixTwoᴴ (A ⊗ₖ B) =
      (F.physicalCoordinateMatrixᴴ * A * F.physicalCoordinateMatrix) ⊗ₖ
        (F.physicalCoordinateMatrixᴴ * B * F.physicalCoordinateMatrix) := by
  simp only [singleKrausMap_apply, physicalCoordinateMatrixTwo, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul]

private theorem twoSiteSupport_mul_physicalBond (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    twoSiteSectorProjection F.physicalSectorSupportProj * F.physicalBond =
      F.supportedPhysicalBond := by
  rw [twoSiteSectorProjection, physicalBond, supportedPhysicalBond, physicalSectorSupportProj,
    ← F.singleKrausMap_two_kronecker, ← reindex_mul, physicalPairBond, F.singleKrausMap_two_mul,
    F.sectorOneSiteSupportProj_kronecker_mul_sectorCoordinateBond hK hη]

private theorem placeAt_two_support_comm_physicalBond (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) (u : Fin 2) :
    placeAt (X := fun _ : Fin 2 ↦ Fin d) u F.physicalSectorSupportProj * F.physicalBond =
      F.physicalBond * placeAt (X := fun _ : Fin 2 ↦ Fin d) u F.physicalSectorSupportProj := by
  have h1 : F.physicalCoordinateMatrixᴴ * (1 : Matrix (SecIdx F) (SecIdx F) ℂ) *
      F.physicalCoordinateMatrix = 1 := by rw [Matrix.mul_one, F.physicalCoordinateMatrix_isometry]
  have hComm := F.sectorSupport_side_comm_sectorBond hK hη
  match u with
  | 0 => rw [placeAt_two_zero_eq_kronecker_one, physicalBond, physicalPairBond,
      physicalSectorSupportProj, ← h1, ← F.singleKrausMap_two_kronecker, ← reindex_mul,
      ← reindex_mul, F.singleKrausMap_two_mul, F.singleKrausMap_two_mul, hComm.1]
  | 1 => rw [placeAt_two_one_eq_one_kronecker, physicalBond, physicalPairBond,
      physicalSectorSupportProj, ← h1, ← F.singleKrausMap_two_kronecker, ← reindex_mul,
      ← reindex_mul, F.singleKrausMap_two_mul, F.singleKrausMap_two_mul, hComm.2]

/-- The uncompressed support-projected bond is absorbed on both sides by
`physicalSupportProj K ⊗ physicalSupportProj K`. -/
theorem supportedPhysicalBond_supported_physicalSupportProj
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    twoSiteSectorProjection (physicalSupportProj K) * F.supportedPhysicalBond *
        twoSiteSectorProjection (physicalSupportProj K) = F.supportedPhysicalBond := by
  rw [← F.physicalSectorSupportProj_eq_physicalSupportProj]
  let Q2 := twoSiteSectorProjection F.physicalSectorSupportProj
  have hIdem : Q2 * Q2 = Q2 :=
    twoSiteSectorProjection_mul_eq _ _ _ F.isOrthogonalProjection_physicalSectorSupportProj.2
  have hComm : Q2 * F.physicalBond = F.physicalBond * Q2 := by
    rw [show Q2 = _ from twoSiteSectorProjection_eq_placeAt_mul _, Matrix.mul_assoc,
      F.placeAt_two_support_comm_physicalBond hK hη 1, ← Matrix.mul_assoc,
      F.placeAt_two_support_comm_physicalBond hK hη 0, Matrix.mul_assoc]
  change Q2 * F.supportedPhysicalBond * Q2 = F.supportedPhysicalBond
  rw [← F.twoSiteSupport_mul_physicalBond hK hη, ← Matrix.mul_assoc Q2, hIdem, Matrix.mul_assoc,
    ← hComm, ← Matrix.mul_assoc, hIdem]

/-- Every orthogonal one-site projection `P` absorbing all physical slices of
`K` on the left absorbs `supportedPhysicalBond` on both sides.

Source: arXiv:1606.00608, Appendix C.2, equations `PjKiPj` and `generateMPDO`,
lines 1680--1770. -/
theorem supportedPhysicalBond_supported (F : PhysicalSectorFactorization K)
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsOrthogonalProjection P) (hK : Kraus.IsInjective K)
    (hSupport : ∀ β α, P * physicalSlice K β α = physicalSlice K β α)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    twoSiteSectorProjection P * F.supportedPhysicalBond *
        twoSiteSectorProjection P = F.supportedPhysicalBond := by
  let Q := physicalSupportProj K
  let P2 := twoSiteSectorProjection P; let Q2 := twoSiteSectorProjection Q
  have hPQ : P * Q = Q :=
    mul_physicalSupportProj_eq_self_of_forall_mul_physicalSlice_eq K P hSupport
  have hQ : IsOrthogonalProjection Q := (Matrix.posSemidef_self_mul_conjTranspose
    (physicalSliceColumns K)).isOrthogonalProjection_supportProj
  have hQP : Q * P = Q := by
    simpa [Matrix.conjTranspose_mul, hQ.1.eq, hP.1.eq] using congrArg Matrix.conjTranspose hPQ
  have hB : Q2 * F.supportedPhysicalBond * Q2 = F.supportedPhysicalBond :=
    F.supportedPhysicalBond_supported_physicalSupportProj hK hη
  change P2 * F.supportedPhysicalBond * P2 = F.supportedPhysicalBond
  conv_lhs => rw [← hB]
  rw [← Matrix.mul_assoc P2, ← Matrix.mul_assoc P2, twoSiteSectorProjection_mul_eq P Q Q hPQ,
    Matrix.mul_assoc _ Q2, twoSiteSectorProjection_mul_eq Q P Q hQP, hB]

/-! ### Pairwise commutativity and exact all-length MPO realization -/

private theorem placeAt_support_comm_placeAlong_physicalBond
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) {N : ℕ} (hN : 2 ≤ N) (x j : Fin N) :
    placeAt (X := fun _ : Fin N ↦ Fin d) x F.physicalSectorSupportProj *
        placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN j) F.physicalBond =
      placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN j) F.physicalBond *
        placeAt (X := fun _ : Fin N ↦ Fin d) x F.physicalSectorSupportProj := by
  by_cases h0 : x = ringWindow hN j 0
  · subst h0; rw [← placeAlong_placeAt_eq (ringWindow hN j) 0, ← placeAlong_mul,
      F.placeAt_two_support_comm_physicalBond hK hη 0, placeAlong_mul]
  · by_cases h1 : x = ringWindow hN j 1
    · subst h1; rw [← placeAlong_placeAt_eq (ringWindow hN j) 1, ← placeAlong_mul,
        F.placeAt_two_support_comm_physicalBond hK hη 1, placeAlong_mul]
    · have hdisj : Disjoint (Finset.univ.map (Function.Embedding.punit x : Unit ↪ Fin N))
          (Finset.univ.map (ringWindow hN j)) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hv1; obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hv2
        fin_cases u <;> [exact h0 hu.symm; exact h1 hu.symm]
      exact (commute_placeAlong_of_disjoint (X := fun _ : Fin N ↦ Fin d)
        (Function.Embedding.punit x) hdisj _ F.physicalBond).eq

private theorem placeAlong_twoSiteSupport_comm_placeAlong_physicalBond
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN i)
          (twoSiteSectorProjection F.physicalSectorSupportProj) *
        placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN j) F.physicalBond =
      placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN j) F.physicalBond *
        placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN i)
          (twoSiteSectorProjection F.physicalSectorSupportProj) := by
  rw [twoSiteSectorProjection_eq_placeAt_mul, placeAlong_mul, placeAlong_placeAt_eq,
    placeAlong_placeAt_eq, Matrix.mul_assoc,
    F.placeAt_support_comm_placeAlong_physicalBond hK hη hN _ j, ← Matrix.mul_assoc,
    F.placeAt_support_comm_placeAlong_physicalBond hK hη hN _ j, Matrix.mul_assoc]

private theorem placeAlong_twoSiteSupport_eq_piKronecker
    (P : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN i) (twoSiteSectorProjection P) =
      Matrix.piKronecker fun v : Fin N ↦
        if v = ringWindow hN i 0 ∨ v = ringWindow hN i 1 then P else 1 := by
  have h2 : twoSiteSectorProjection P = Matrix.piKronecker fun _ : Fin 2 ↦ P := by
    ext σ τ; simp [twoSiteSectorProjection, Matrix.reindex_apply, Matrix.piKronecker_apply,
      finTwoArrowEquiv]
  rw [h2]; apply placeAlong_piKronecker
  · intro u; fin_cases u <;> simp
  · intro v hv; exact ite_eq_right (not_or.mpr ⟨fun h ↦ hv 0 h.symm, fun h ↦ hv 1 h.symm⟩)

/-- All periodic translates of the uncompressed support-projected bond commute
pairwise on every chain of length at least two, covering adjacent three-site
bonds, crossed two-site bonds, and disjoint pairs uniformly.

Source: arXiv:1606.00608, Appendix C.2, Proposition `3to4`, lines 1571--1593. -/
theorem supportedPhysicalBond_pairwise_comm (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.supportedPhysicalBond *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow hN j) F.supportedPhysicalBond =
      placeAlong (X := fun _ ↦ Fin d) (ringWindow hN j) F.supportedPhysicalBond *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.supportedPhysicalBond := by
  rw [← F.twoSiteSupport_mul_physicalBond hK hη, placeAlong_mul, placeAlong_mul]
  let Qi := placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN i)
    (twoSiteSectorProjection F.physicalSectorSupportProj)
  let Qj := placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN j)
    (twoSiteSectorProjection F.physicalSectorSupportProj)
  let Bi := placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN i) F.physicalBond
  let Bj := placeAlong (X := fun _ : Fin N ↦ Fin d) (ringWindow hN j) F.physicalBond
  have hQcomm : Qi * Qj = Qj * Qi := by
    simp only [Qi, Qj, placeAlong_twoSiteSupport_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1; funext v; split_ifs <;> simp
  have hBcomm : Bi * Bj = Bj * Bi := F.physicalBond_pairwise_comm hN i j
  have hQiBj : Qi * Bj = Bj * Qi :=
    F.placeAlong_twoSiteSupport_comm_placeAlong_physicalBond hK hη hN i j
  have hQjBi : Qj * Bi = Bi * Qj :=
    F.placeAlong_twoSiteSupport_comm_placeAlong_physicalBond hK hη hN j i
  change Qi * Bi * (Qj * Bj) = Qj * Bj * (Qi * Bi)
  rw [Matrix.mul_assoc Qi, ← Matrix.mul_assoc Bi, ← hQjBi, Matrix.mul_assoc Qj,
    ← Matrix.mul_assoc Qi, hQcomm, hBcomm, Matrix.mul_assoc Qj, ← Matrix.mul_assoc Qi,
    hQiBj, Matrix.mul_assoc Bj, ← Matrix.mul_assoc Qj]

/-- Adjacent translates of `supportedPhysicalBond` commute for `N ≥ 3`. -/
theorem supportedPhysicalBond_adjacent_comm (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    placeAlong (X := fun _ ↦ Fin d) (ringWindow (by omega) i) F.supportedPhysicalBond *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow (by omega) (finRotate N i))
          F.supportedPhysicalBond =
      placeAlong (X := fun _ ↦ Fin d) (ringWindow (by omega) (finRotate N i))
          F.supportedPhysicalBond *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow (by omega) i) F.supportedPhysicalBond :=
  F.supportedPhysicalBond_pairwise_comm hK hη (by omega) i (finRotate N i)

/-- The two crossed periodic translates of `supportedPhysicalBond` commute at `N = 2`. -/
theorem supportedPhysicalBond_two_zero_one_comm (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    placeAlong (X := fun _ ↦ Fin d) (ringWindow le_rfl (0 : Fin 2)) F.supportedPhysicalBond *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow le_rfl (1 : Fin 2)) F.supportedPhysicalBond =
      placeAlong (X := fun _ ↦ Fin d) (ringWindow le_rfl (1 : Fin 2)) F.supportedPhysicalBond *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow le_rfl (0 : Fin 2)) F.supportedPhysicalBond :=
  F.supportedPhysicalBond_pairwise_comm hK hη le_rfl 0 1

/-- At every chain length `N ≥ 2`, the periodic MPO of `K` is identically the
ordered product of the translated uncompressed support-projected bonds.

Source: arXiv:1606.00608, Appendix C.2, Proposition `3to4`, lines 1581--1593. -/
theorem mpo_eq_product_supportedPhysicalBond (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {N : ℕ} (hN : 2 ≤ N) :
    mpo K N = (List.ofFn fun i : Fin N ↦
      placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.supportedPhysicalBond).prod := by
  let Q := F.physicalSectorSupportProj; let P2 := twoSiteSectorProjection Q
  let f : Fin N → _ := fun i ↦ placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) P2
  let g : Fin N → _ := fun i ↦ placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.physicalBond
  have hprod : (List.ofFn fun i : Fin N ↦
      placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.supportedPhysicalBond).prod =
      (List.ofFn f).prod * (List.ofFn g).prod := by
    have hmap : (List.ofFn fun i : Fin N ↦
        placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) F.supportedPhysicalBond) =
        (List.ofFn (id : Fin N → Fin N)).map fun i ↦ f i * g i := by
      rw [List.map_ofFn]; exact congrArg List.ofFn (funext fun i ↦ by
        rw [← F.twoSiteSupport_mul_physicalBond hK hη, placeAlong_mul]; rfl)
    rw [hmap, list_prod_mul_eq_prod_mul_prod_of_commute f g
      (fun i j ↦ F.placeAlong_twoSiteSupport_comm_placeAlong_physicalBond hK hη hN i j)]
    simp [List.map_ofFn]
  have hQprod : (List.ofFn f).prod = Matrix.piKronecker fun _ : Fin N ↦ Q := by
    have hmap : List.ofFn f = (List.ofFn (id : Fin N → Fin N)).map fun i ↦ Matrix.piKronecker
        fun v : Fin N ↦ if v = ringWindow hN i 0 ∨ v = ringWindow hN i 1 then Q else 1 := by
      rw [List.map_ofFn]; exact congrArg List.ofFn (funext fun i ↦
        placeAlong_twoSiteSupport_eq_piKronecker Q hN i)
    rw [hmap, Matrix.list_prod_map_piKronecker]; congr 1; funext v
    refine list_prod_eq_of_idempotent_of_mem Q
      F.isOrthogonalProjection_physicalSectorSupportProj.2 _ (fun x hx ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> simp
    · refine List.mem_map.mpr ⟨v, List.mem_ofFn.mpr ⟨v, rfl⟩, ?_⟩
      have hv0 : ringWindow hN v 0 = v := by
        ext; change (v + Fin.castLE hN 0 : Fin N).val = v.val
        simp [Fin.add_def, Nat.mod_eq_of_lt v.isLt]
      simp [hv0]
  have hket : ketLeftMul K Q = K := by
    funext ⟨i, j⟩; ext β α
    simpa [ketLeftMul, physicalSlice, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] using congrFun (congrFun (F.physicalSectorSupportProj_mul_physicalSlice β α) i) j
  rw [hprod, hQprod, ← F.mpo_eq_product_physicalBond hN, ← mpo_ketLeftMul, hket]

/-- The uncompressed support-projected commuting bond packaged as `CommutingBond d`. -/
noncomputable def supportedCommutingBond (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    CommutingBond d where
  bond := F.supportedPhysicalBond
  bond_pos := F.supportedPhysicalBond_pos hη
  bond_comm := fun hN i j ↦ F.supportedPhysicalBond_pairwise_comm hK hη hN i j

/-- The uncompressed support-projected commuting form of `K`, realizing
`mpo K N` with scalar one at every length `N ≥ 2`. -/
noncomputable def supportedCommutingForm (F : PhysicalSectorFactorization K)
    (hK : Kraus.IsInjective K) (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    CommutingForm K where
  toCommutingBond := F.supportedCommutingBond hK hη
  realizes_mpo := fun _ hN ↦ ⟨1, zero_lt_one, by
    rw [Complex.ofReal_one, one_smul]; exact F.mpo_eq_product_supportedPhysicalBond hK hη hN⟩

/-! ### Compression-free CPSV16 Proposition `prop3to4` and GSNNCH theorems -/

/-- Direct compression-free construction of a positive commuting bond supported
on every orthogonal projection absorbing the physical slices of `K`, staying
strictly inside the original uncompressed sector spaces of `F`.

Source: arXiv:1606.00608, Appendix C.2, equations `AppUkU=rl`, `Appetakhetc`,
`PjKiPj`, and `generateMPDO`, lines 1383--1450 and 1680--1770; Proposition
`3to4`, lines 1570--1594. -/
theorem exists_commutingForm_supported_uncompressed
    (F : PhysicalSectorFactorization K) (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : IsOrthogonalProjection P) (hK : Kraus.IsInjective K)
    (hSupport : ∀ β α, P * physicalSlice K β α = physicalSlice K β α ∧
      physicalSlice K β α * P = physicalSlice K β α)
    (hη : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    ∃ data : CommutingForm K,
      twoSiteSectorProjection P * data.bond * twoSiteSectorProjection P = data.bond ∧
      ∀ N (hN : 2 ≤ N), mpo K N = data.product hN :=
  ⟨F.supportedCommutingForm hK hη,
    F.supportedPhysicalBond_supported P hP hK (fun β α ↦ (hSupport β α).1) hη,
    fun _ hN ↦ F.mpo_eq_product_supportedPhysicalBond hK hη hN⟩

end PhysicalSectorFactorization

/-- Compression-free construction of an orthogonal commuting sector family from
ambient physical-sector factorizations with positive neighboring operators.

Source: arXiv:1606.00608, Appendix C.2, equations `AppKxKy=0`, `AppUkU=rl`,
`Appetakhetc`, `PjKiPj`, and `generateMPDO`, lines 1383--1450 and 1628--1770;
Proposition `3to4`, lines 1570--1594; Proposition `prop3to4`, lines 1786--1797. -/
theorem nonempty_orthogonalCommutingSectorFamily_uncompressed
    {d g : ℕ} {dim : Fin g → ℕ} (K : (s : Fin g) → MPOTensor d (dim s))
    (P : Fin g → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ s, IsOrthogonalProjection (P s))
    (hPorth : ∀ {s t}, s ≠ t → P s * P t = 0) (hInjective : ∀ s, Kraus.IsInjective (K s))
    (hSupport : ∀ s β α, P s * physicalSlice (K s) β α = physicalSlice (K s) β α ∧
      physicalSlice (K s) β α * P s = physicalSlice (K s) β α)
    (F : (s : Fin g) → PhysicalSectorFactorization (K s))
    (hη : ∀ s k h, ((F s).neighboringOperator k h).PosSemidef) :
    Nonempty (OrthogonalCommutingSectorFamily K) :=
  ⟨{ projection := P, projection_isOrthogonal := hP,
     projection_orthogonal := fun hst ↦ hPorth hst
     bondData := fun s ↦ (F s).supportedCommutingBond (hInjective s) (hη s)
     bond_supported := fun s ↦ (F s).supportedPhysicalBond_supported (P s) (hP s)
       (hInjective s) (fun β α ↦ (hSupport s β α).1) (hη s)
     realizes_mpo := fun s _ hN ↦
       (F s).mpo_eq_product_supportedPhysicalBond (hInjective s) (hη s) hN }⟩

/-- Compression-free proof of CPSV16 Proposition `prop3to4`: the five BNT
physical-sector identities imply the GSNNCH form directly in the original
uncompressed sector spaces, without choosing factor-support isometries or
constructing an auxiliary compressed tensor.

Source: arXiv:1606.00608, Appendix C.2, Case II and equation `biCFK`, lines
1626--1639 and 1666--1676; Proposition `prop3to4`, lines 1786--1797. -/
theorem hasGSNNCHForm_of_bntLayerOrthogonal_uncompressed
    {d D : ℕ} (M : MPOTensor d D) (S : MPSTensor.SectorDecomposition (Fin d × Fin d))
    (hM : MPTensor.SameMPV₂Pos M S.toTensor) (hMPDO : IsMPDO M)
    (hBasisDim : ∀ s, 0 < S.basisDim s) (hSpan : MPSTensor.WordTupleSpanTop S.basis 1)
    (hLayer : IsBNTLayerOrthogonal (fun s ↦ S.basis s))
    (F : (s : Fin S.basisCount) → PhysicalSectorFactorization (S.basis s))
    (hTrace : ∀ s, PhysicalSectorFactorization.NeighboringTraceFactorization (F s)) :
    HasGSNNCHForm M := by
  let K : (s : Fin S.basisCount) → MPOTensor d (S.basisDim s) := fun s ↦ S.basis s
  have hInjective : ∀ s, Kraus.IsInjective (K s) := fun s ↦ hSpan.isInjective_one s
  have hSectorMPDO : ∀ s, IsMPDO (K s) := fun s ↦
    (F s).isMPDO_of_neighboringOperator_pos fun k h ↦ (hTrace s).neighboringOperator_pos k h
  obtain ⟨P, hP, hPorth, hSupport⟩ :=
    exists_pairwise_orthogonal_twoSided_physicalSupport K hInjective hSectorMPDO hLayer
  obtain ⟨family⟩ := nonempty_orthogonalCommutingSectorFamily_uncompressed
    K P hP hPorth hInjective hSupport F fun s k h ↦ (hTrace s).neighboringOperator_pos k h
  intro N hN
  have hsum : mpo M N = ∑ s : Fin S.basisCount, S.coeff N s • mpo (K s) N := by
    ext u v; rw [Matrix.sum_apply]; simp only [Matrix.smul_apply, smul_eq_mul, K]
    exact S.mpo_eq_sum_coeff_basis M hM (by omega) u v
  have hSectorNe : ∀ s, mpo (K s) N ≠ 0 := fun s hzero ↦ by
    let : NeZero (S.basisDim s) := ⟨Nat.ne_of_gt (hBasisDim s)⟩
    exact MPSTensor.mpv_ne_zero_of_isNBlkInjective
      (Kraus.isNBlkInjective_one_of_isInjective (hInjective s)) Nat.one_pos (by omega)
      (funext fun ρ ↦ by rw [MPOTensor.mpv_eq_mpo, hzero]; rfl)
  obtain ⟨coefficient, hCoefficient, hCoefficientEq⟩ :=
    exists_nonnegative_real_eq_sectorCoefficient_of_orthogonalSupport
      K P hP hPorth hSupport (S.coeff N) (mpo M N)
      (hMPDO N (by omega)) (fun s ↦ hSectorMPDO s N (by omega)) hSectorNe hsum (by omega)
  refine ⟨family.toCoefficientRescaledGSNNCHData
    S.copies S.copies_pos coefficient hCoefficient N hN, 1, by norm_num, ?_⟩
  rw [show ((1 : ℝ) : ℂ) = 1 by norm_num, one_smul, hsum,
    Finset.sum_congr rfl fun s _ ↦ by rw [← hCoefficientEq s]]
  exact (family.toCoefficientRescaledGSNNCHData_unnormalizedState
    S.copies S.copies_pos coefficient hCoefficient N hN).symm

end MPOTensor
