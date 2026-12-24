/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.MatrixStarEquivSpatial
public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormOpenWord
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import QICLean.Algebra.Matrix.KroneckerEmbed
public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Algebra.StarSubalgebra.CommutingProduct
public import QICLean.Algebra.Kronecker.CommutingDecomposition
public import QICLean.Algebra.Kronecker.SupportAlgebra
public import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
public import QICLean.Algebra.MatrixAlgebra.SkolemNoetherUnitary
public import Mathlib.Data.Matrix.Basis

/-!
# Actual finite output support factors of supplied MPU gates

The full observable family on one unshifted pair is transported through
its actual supplied unitary gates. Its left output factor carries the
intermediate dimension ℓ, and its right factor carries r. The factors
are derived from the actual two-link output observable, rather than
supplied as presentations of a selected support algebra.

Source: arXiv:1703.09188, StandardForm/SF and Appendix index comparison,
lines 603–622 and 2313–2334.

**Local fix (Appendix gate orientation):** Main-text line 543 directs v
from the intermediate space to the physical pair, so actual forward
conjugation gives v(1⊗X)v†. Appendix line 2333 prints the adjoints in
the reverse order. The left intermediate factor still has size ℓ;
see `docs/paper-gaps/mpu_qca_index_normalization.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker
open Matrix

namespace MPOTensor

/-- Regrouping the bonds of two neighbouring gates around the middle pair. -/
def twoLinkMiddleIndexEquiv (ℓ r : ℕ) :
    (Fin r × ((Fin ℓ × Fin r) × Fin ℓ)) ≃ ((Fin r × Fin ℓ) × (Fin r × Fin ℓ)) where
  toFun x := ((x.1, x.2.1.1), (x.2.1.2, x.2.2))
  invFun x := (x.1.1, ((x.1.2, x.2.1), x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A middle operator acting on the two inner bonds of a pair of gates. -/
noncomputable def twoLinkMiddleMap (ℓ r : ℕ) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ →⋆ₐ[ℂ]
      Matrix ((Fin r × Fin ℓ) × (Fin r × Fin ℓ))
        ((Fin r × Fin ℓ) × (Fin r × Fin ℓ)) ℂ :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ (twoLinkMiddleIndexEquiv ℓ r)).toStarAlgHom.comp
    ((Matrix.rightKroneckerEmbed (m := Fin r)).comp
      (Matrix.leftKroneckerEmbed (n := Fin ℓ)))

private theorem twoLinkMiddleMap_apply {ℓ r : ℕ}
    (C : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ) :
    twoLinkMiddleMap ℓ r C = twoLinkMiddleLift C := by
  ext x y
  change (1 : Matrix (Fin r) (Fin r) ℂ) x.1.1 y.1.1 *
      (C (x.1.2, x.2.1) (y.1.2, y.2.1) *
        (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) x.2.2 y.2.2) = _
  exact (mul_assoc _ _ _).symm

/-- A middle operator conjugated by the two neighbouring gates `v`. -/
noncomputable def twoLinkShiftedMap {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) (hv : v.IsUnitaryBetween) :
    Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ →⋆ₐ[ℂ]
      Matrix ((α × α) × (α × α)) ((α × α) × (α × α)) ℂ :=
  (Matrix.IsUnitaryBetween.conjStarAlgEquiv (v ⊗ₖ v)
    (Matrix.IsUnitaryBetween.kronecker v v hv hv)).toStarAlgHom.comp (twoLinkMiddleMap ℓ r)

/-- The actual two-link observable family as a bundled star-homomorphism.
Source: arXiv:1703.09188, StandardForm/SF, lines 603–622. -/
noncomputable def twoLinkOutputMap {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    Matrix (α × α) (α × α) ℂ →⋆ₐ[ℂ]
      Matrix ((α × α) × (α × α)) ((α × α) × (α × α)) ℂ :=
  (twoLinkShiftedMap v hv).comp
    (Matrix.IsUnitaryBetween.conjStarAlgEquiv u hu).toStarAlgHom

/-- The bundled map is exactly the actual finite observable already used
in the standard-form conjugation identity. Source: arXiv:1703.09188,
StandardForm/SF, lines 603–622. -/
@[simp] theorem twoLinkOutputMap_apply {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (A : Matrix (α × α) (α × α) ℂ) :
    twoLinkOutputMap u v hu hv A = twoLinkOutputObservable u v A := by
  change (v ⊗ₖ v) * twoLinkMiddleMap ℓ r (u * A * uᴴ) * (v ⊗ₖ v)ᴴ = _
  rw [twoLinkMiddleMap_apply]
  rfl

/-- The left shifted output factor carries the source intermediate
ℓ-index. Source: arXiv:1703.09188, Appendix, line 2333. -/
noncomputable def twoLinkLeftOutputMap {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) (hv : v.IsUnitaryBetween) :
    Matrix (Fin ℓ) (Fin ℓ) ℂ →⋆ₐ[ℂ] Matrix (α × α) (α × α) ℂ :=
  (Matrix.IsUnitaryBetween.conjStarAlgEquiv v hv).toStarAlgHom.comp
    (Matrix.rightKroneckerEmbed (m := Fin r))

/-- The right shifted output factor carries the source intermediate
r-index. Source: arXiv:1703.09188, StandardForm and Appendix,
lines 603–622 and 2313–2334. -/
noncomputable def twoLinkRightOutputMap {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) (hv : v.IsUnitaryBetween) :
    Matrix (Fin r) (Fin r) ℂ →⋆ₐ[ℂ] Matrix (α × α) (α × α) ℂ :=
  (Matrix.IsUnitaryBetween.conjStarAlgEquiv v hv).toStarAlgHom.comp
    (Matrix.leftKroneckerEmbed (n := Fin ℓ))

private theorem twoLinkMiddleLift_kronecker {ℓ r : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) ℂ) (B : Matrix (Fin r) (Fin r) ℂ) :
    twoLinkMiddleLift (A ⊗ₖ B) =
      Matrix.rightKroneckerEmbed (m := Fin r) A ⊗ₖ
        Matrix.leftKroneckerEmbed (n := Fin ℓ) B := by
  ext x y
  simp only [twoLinkMiddleLift, Matrix.kroneckerMap_apply,
    Matrix.rightKroneckerEmbed_apply, Matrix.leftKroneckerEmbed_apply]
  ring

private theorem twoLinkShiftedMap_kronecker {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) (hv : v.IsUnitaryBetween)
    (A : Matrix (Fin ℓ) (Fin ℓ) ℂ) (B : Matrix (Fin r) (Fin r) ℂ) :
    twoLinkShiftedMap v hv (A ⊗ₖ B) =
      twoLinkLeftOutputMap v hv A ⊗ₖ twoLinkRightOutputMap v hv B := by
  change (v ⊗ₖ v) * twoLinkMiddleMap ℓ r (A ⊗ₖ B) * (v ⊗ₖ v)ᴴ = _
  rw [twoLinkMiddleMap_apply, twoLinkMiddleLift_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  rfl

/-- Product inputs in intermediate coordinates give the actual product
of the two shifted output factors. The arbitrary physical input is
recovered by the inverse of the supplied unshifted gate.
Source: arXiv:1703.09188, StandardForm and Appendix, lines 603–622 and 2333. -/
theorem twoLinkOutputMap_inverse_conj_kronecker {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (A : Matrix (Fin ℓ) (Fin ℓ) ℂ) (B : Matrix (Fin r) (Fin r) ℂ) :
    twoLinkOutputMap u v hu hv
      ((Matrix.IsUnitaryBetween.conjStarAlgEquiv u hu).symm (A ⊗ₖ B)) =
      twoLinkLeftOutputMap v hv A ⊗ₖ twoLinkRightOutputMap v hv B := by
  change twoLinkShiftedMap v hv ((Matrix.IsUnitaryBetween.conjStarAlgEquiv u hu)
    ((Matrix.IsUnitaryBetween.conjStarAlgEquiv u hu).symm (A ⊗ₖ B))) = _
  rw [StarAlgEquiv.apply_symm_apply]
  exact twoLinkShiftedMap_kronecker v hv A B

private theorem twoLinkShiftedMap_left_slice_mem {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) (hv : v.IsUnitaryBetween)
    (C : Matrix (Fin ℓ × Fin r) (Fin ℓ × Fin r) ℂ) (i j : α × α) :
    Matrix.bipartiteSlice (twoLinkShiftedMap v hv C) i j ∈
      (twoLinkLeftOutputMap v hv).range := by
  classical
  induction C using Matrix.induction_on' with
  | h_zero =>
      rw [map_zero, Matrix.bipartiteSlice_zero]
      exact (twoLinkLeftOutputMap v hv).range.zero_mem
  | h_add C D hC hD =>
      rw [map_add, Matrix.bipartiteSlice_add]
      exact (twoLinkLeftOutputMap v hv).range.add_mem hC hD
  | h_std_basis p q c =>
      obtain ⟨t, s⟩ := p
      obtain ⟨t', s'⟩ := q
      have hsingle : Matrix.single (t, s) (t', s') c =
          Matrix.single t t' c ⊗ₖ Matrix.single s s' (1 : ℂ) := by
        rw [Matrix.single_kronecker_single, mul_one]
      rw [hsingle, twoLinkShiftedMap_kronecker]
      have hcoeff : Matrix.bipartiteSlice
          (twoLinkLeftOutputMap v hv (Matrix.single t t' c) ⊗ₖ
            twoLinkRightOutputMap v hv (Matrix.single s s' 1)) i j =
          (twoLinkRightOutputMap v hv (Matrix.single s s' 1) i j) •
            twoLinkLeftOutputMap v hv (Matrix.single t t' c) := by
        ext x y
        simp only [Matrix.bipartiteSlice_apply, Matrix.kronecker_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hcoeff]
      exact (twoLinkLeftOutputMap v hv).range.smul_mem ⟨Matrix.single t t' c, rfl⟩ _

/-- The least left support algebra of the actual finite output family is
exactly the conjugated ℓ-factor, with no support-factor presentation premise.
Source: arXiv:1703.09188, Appendix, lines 2322–2334. -/
theorem leftSupportAlgebra_twoLinkOutputMap {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) (hα : Nonempty α) :
    Matrix.leftSupportAlgebra (twoLinkOutputMap u v hu hv).range =
      (twoLinkLeftOutputMap v hv).range := by
  classical
  apply le_antisymm
  · apply (Matrix.left_support_algebra_le_iff _ _).mpr
    intro X hX i j
    obtain ⟨A, rfl⟩ := hX
    exact twoLinkShiftedMap_left_slice_mem v hv (u * A * uᴴ) i j
  · rintro X ⟨A, rfl⟩
    let a₀ := Classical.choice hα
    let j : α × α := (a₀, a₀)
    have hX : twoLinkOutputMap u v hu hv
        ((Matrix.IsUnitaryBetween.conjStarAlgEquiv u hu).symm (A ⊗ₖ 1)) ∈
        (twoLinkOutputMap u v hu hv).range := ⟨_, rfl⟩
    have h := Matrix.bipartite_slice_mem_left_support_algebra
      (twoLinkOutputMap u v hu hv).range hX j j
    rw [twoLinkOutputMap_inverse_conj_kronecker, map_one] at h
    have hslice : Matrix.bipartiteSlice (twoLinkLeftOutputMap v hv A ⊗ₖ 1) j j =
        twoLinkLeftOutputMap v hv A := by
      ext x y
      simp only [Matrix.bipartiteSlice_apply, Matrix.kronecker_apply,
        Matrix.one_apply_eq, mul_one]
    rw [hslice] at h
    exact h

private theorem twoLinkLeftOutputMap_injective {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hv : v.IsUnitaryBetween) (hr : 0 < r) :
    Function.Injective (twoLinkLeftOutputMap v hv) := by
  intro A B hAB
  have hK : (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ A = 1 ⊗ₖ B :=
    (Matrix.IsUnitaryBetween.conjStarAlgEquiv v hv).injective hAB
  ext t t'
  have h := congrArg (fun C => C (⟨0, hr⟩, t) (⟨0, hr⟩, t')) hK
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul] using h

/-- The actual least left support algebra has matrix size ℓ. This
presentation is derived from the supplied gates and their actual output
family. Source: arXiv:1703.09188, Appendix, line 2333. -/
noncomputable def twoLinkLeftSupportEquiv {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) (hα : Nonempty α) (hr : 0 < r) :
    ↥(Matrix.leftSupportAlgebra (twoLinkOutputMap u v hu hv).range) ≃⋆ₐ[ℂ]
      Matrix (Fin ℓ) (Fin ℓ) ℂ := by
  rw [leftSupportAlgebra_twoLinkOutputMap u v hu hv hα]
  exact (StarAlgEquiv.ofInjective (twoLinkLeftOutputMap v hv)
    (by exact twoLinkLeftOutputMap_injective v hv hr)).symm

/-- The two source ratio presentations agree for the actual supplied
intermediate dimensions. Source: arXiv:1703.09188, Definition def:index
and Appendix eq:original-index, lines 681–688 and 2329–2334. -/
theorem TwoSiteStandardFormData.left_div_phys_eq_phys_div_right
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) :
    (ℓ : ℚ) / (Fintype.card α : ℚ) = (Fintype.card α : ℚ) / (r : ℚ) := by
  apply (div_eq_div_iff
    (by exact_mod_cast (Fintype.card_pos_iff.mpr S.phys_nonempty).ne' : (Fintype.card α : ℚ) ≠ 0)
    (by exact_mod_cast S.right_pos.ne' : (r : ℚ) ≠ 0)).mpr
  exact_mod_cast S.left_mul_right

end MPOTensor
