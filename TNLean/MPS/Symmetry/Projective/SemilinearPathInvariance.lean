/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.ConjugateProjectiveRepresentation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Group.Units
import QICLean.Algebra.Unitary.IsometricFrameEmbedding
import TNLean.MPS.Symmetry.Projective.ProjectivePathInvariance

/-!
# Cocycles with time reversal and reflection along a continuous path

Time reversal acts on the gauge group of a matrix product tensor by `X ↦ X̄` and reflection by
`X ↦ (X⁻¹)ᵀ`; on scalars the actions are `z ↦ z̄` and `z ↦ z⁻¹`. On unitary matrices both are
complex conjugation.

* `SymmetryParity.exists_factor_eq_of_continuous_path`: the class of the factor system of a
  projective representation twisted by these actions is constant along a continuous path.
* `SymmetryParity.exists_eq_of_continuous_path`: for a finite group, so is the class of a
  one-cocycle.

As for ordinary projective representations, a continuous root of the determinant turns the factor
system into one with values in a finite set of roots of unity.

Source: arXiv:2011.12127, Section III.A, lines 1114–1130 and 1161; arXiv:1010.3732, Section II.F.2.
-/

public section

open Matrix

namespace SymmetryParity

/-- The action of time reversal (`t`) and reflection (`r`) on nonzero scalars: complex conjugation
and inversion. -/
@[expose] noncomputable def scalarAct (t r : SymmetryParity) : ℂˣ →* ℂˣ :=
  (Units.map (parityConj t : ℂ →* ℂ)).comp (if r = 1 then MonoidHom.id ℂˣ else invMonoidHom)

variable {D : ℕ}

/-- The transposed inverse, as an automorphism of the general linear group. -/
@[expose] noncomputable def invTranspose : GL (Fin D) ℂ →* GL (Fin D) ℂ where
  toFun X := ⟨(X⁻¹).valᵀ, X.valᵀ, by rw [← transpose_mul, X.mul_inv, transpose_one],
    by rw [← transpose_mul, X.inv_mul, transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' X Y := Units.ext (by simp [_root_.mul_inv_rev])

/-- Entrywise complex conjugation with a parity, as an automorphism of the general linear group. -/
@[expose] noncomputable def conjGL (t : SymmetryParity) : GL (Fin D) ℂ →* GL (Fin D) ℂ :=
  Units.map (RingHom.mapMatrix (parityConj t : ℂ →+* ℂ)).toMonoidHom

/-- The action of time reversal (`t`) and reflection (`r`) on gauges: complex conjugation and the
transposed inverse. -/
@[expose] noncomputable def gaugeAct (t r : SymmetryParity) : GL (Fin D) ℂ →* GL (Fin D) ℂ :=
  (conjGL t).comp (if r = 1 then MonoidHom.id _ else invTranspose)

theorem conjGL_val (t : SymmetryParity) (X : GL (Fin D) ℂ) :
    (conjGL t X).val = parityConjMatrix t X.val := rfl

theorem conjGL_inv_val (t : SymmetryParity) (X : GL (Fin D) ℂ) :
    (conjGL t X)⁻¹.val = parityConjMatrix t X⁻¹.val := rfl

theorem gaugeAct_smul (t r : SymmetryParity) (u : ℂˣ) (X : GL (Fin D) ℂ) :
    gaugeAct t r (u • X) = scalarAct t r u • gaugeAct t r X := by
  refine Units.ext ?_
  rcases symmetryParity_cases r with rfl | rfl
  · ext i j
    simp [gaugeAct, scalarAct, conjGL_val, Units.smul_def]
  · have h : (u • X)⁻¹ = u⁻¹ • X⁻¹ :=
      inv_eq_of_mul_eq_one_left (Units.ext (by simp [Units.smul_def]))
    ext i j
    simp only [gaugeAct, scalarAct, oddParity_ne_one, ite_false, MonoidHom.comp_apply, conjGL_val,
      invTranspose, MonoidHom.coe_mk, OneHom.coe_mk, h]
    simp [Units.smul_def, conjGL_val]

theorem gaugeAct_comp (t r t' r' : SymmetryParity) (X : GL (Fin D) ℂ) :
    gaugeAct t r (gaugeAct t' r' X) = gaugeAct (t * t') (r * r') X := by
  have h1 (t t' : SymmetryParity) (Y : GL (Fin D) ℂ) : conjGL t (conjGL t' Y) = conjGL (t * t') Y :=
    Units.ext (parityConjMatrix_comp _ _ _)
  have h2 (t : SymmetryParity) (Y : GL (Fin D) ℂ) :
      invTranspose (conjGL t Y) = conjGL t (invTranspose Y) := Units.ext rfl
  have h3 (Y : GL (Fin D) ℂ) : invTranspose (invTranspose Y) = Y := Units.ext rfl
  rcases symmetryParity_cases r with rfl | rfl <;> rcases symmetryParity_cases r' with rfl | rfl <;>
    simp [gaugeAct, h1, h2, h3]

theorem det_gaugeAct (t r : SymmetryParity) (X : GL (Fin D) ℂ) :
    GeneralLinearGroup.det (gaugeAct t r X) = scalarAct t r (GeneralLinearGroup.det X) := by
  have h (Y : GL (Fin D) ℂ) : GeneralLinearGroup.det (conjGL t Y) =
      Units.map (parityConj t : ℂ →* ℂ) (GeneralLinearGroup.det Y) :=
    Units.ext (RingHom.map_det (parityConj t : ℂ →+* ℂ) Y.val).symm
  rcases symmetryParity_cases r with rfl | rfl
  · simp [gaugeAct, scalarAct, h]
  · simp only [gaugeAct, scalarAct, oddParity_ne_one, ite_false, MonoidHom.comp_apply, h]
    congr 1
    refine Units.ext ?_
    rw [invMonoidHom_apply, ← _root_.map_inv]
    exact det_transpose _

/-- On unitary matrices reflection acts as complex conjugation. -/
theorem gaugeAct_of_unitary (t r : SymmetryParity) {X : GL (Fin D) ℂ}
    (hX : X.val ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    (gaugeAct t r X).val = parityConjMatrix (t * r) X.val := by
  rcases symmetryParity_cases r with rfl | rfl
  · simp [gaugeAct, conjGL_val]
  · have h : (invTranspose X).val = parityConjMatrix oddParity X.val := by
      change (X⁻¹).valᵀ = _
      rw [Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup X hX]
      ext i j; simp
    simp only [gaugeAct, oddParity_ne_one, ite_false, MonoidHom.comp_apply, conjGL_val, h,
      parityConjMatrix_comp]

/-- Time reversal and reflection of a conjugated matrix. -/
theorem symmetryLetter_gauge (t r : SymmetryParity) (Z : GL (Fin D) ℂ)
    (M : Matrix (Fin D) (Fin D) ℂ) :
    symmetryLetter t r (Z⁻¹.val * M * Z.val) =
      (gaugeAct t r Z)⁻¹.val * symmetryLetter t r M * (gaugeAct t r Z).val := by
  rcases symmetryParity_cases r with rfl | rfl
  · simp only [gaugeAct, ite_true, MonoidHom.comp_apply, MonoidHom.id_apply, conjGL_val,
      conjGL_inv_val, symmetryLetter, parityConjMatrix_mul]
  · simp only [gaugeAct, oddParity_ne_one, ite_false, MonoidHom.comp_apply, conjGL_val,
      conjGL_inv_val, symmetryLetter, parityConjMatrix_mul, transpose_mul, Matrix.mul_assoc]
    rfl

theorem continuous_scalarAct (t r : SymmetryParity) : Continuous (scalarAct t r) := by
  have h : Continuous (parityConj t : ℂ →* ℂ) := by
    rcases symmetryParity_cases t with rfl | rfl
    · exact continuous_id.congr fun z => (parityConj_one z).symm
    · exact continuous_star.congr fun z => (parityConj_odd z).symm
  refine (Continuous.units_map _ h).comp ?_
  split_ifs
  exacts [continuous_id, continuous_inv]

theorem continuous_gaugeAct (t r : SymmetryParity) :
    Continuous (gaugeAct t r : GL (Fin D) ℂ → GL (Fin D) ℂ) := by
  have h : Continuous (RingHom.mapMatrix (parityConj t : ℂ →+* ℂ) :
      Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ) := by
    rcases symmetryParity_cases t with rfl | rfl
    · exact continuous_id.congr fun M => (parityConjMatrix_one M).symm
    · exact (continuous_id.matrix_map continuous_star).congr fun M =>
        (parityConjMatrix_odd M).symm
  refine (Continuous.units_map _ h).comp ?_
  split_ifs
  · exact continuous_id
  · have h1 := Units.continuous_iff.mp (continuous_id (X := GL (Fin D) ℂ))
    exact Units.continuous_iff.mpr ⟨h1.2.matrix_transpose, h1.1.matrix_transpose⟩

/-! ### Constancy along a path -/

private theorem exists_continuous_unit_root {n : ℕ} (hn : 0 < n) {d : unitInterval → ℂˣ}
    (hd : Continuous d) : ∃ β : unitInterval → ℂˣ, Continuous β ∧ ∀ s, β s ^ n = d s := by
  obtain ⟨β, hβ, hpow, hne⟩ := MPSTensor.exists_continuous_pow_root_path hn (fun s => (d s : ℂ))
    (Units.continuous_val.comp hd) fun s => (d s).ne_zero
  refine ⟨fun s => Units.mk0 (β s) (hne s), Units.continuous_iff.mpr ⟨hβ, ?_⟩, fun s =>
    Units.ext (by simpa using hpow s)⟩
  exact (hβ.inv₀ hne).congr fun s => by simp

private theorem unit_root_path_const {n : ℕ} (hn : 0 < n) {η : unitInterval → ℂˣ}
    (hη : Continuous η) (h : ∀ s, η s ^ n = 1) : η 0 = η 1 :=
  Units.ext (MPSTensor.continuous_rootOfUnity_path_const hn (fun s => (η s : ℂ))
    (Units.continuous_val.comp hη) (fun s => by rw [← Units.val_pow_eq_pow_val, h]; rfl) 0 1)

variable {G : Type*} [Group G] {t r : G → SymmetryParity}

/-- **The class of a twisted factor system is constant along a continuous path.** Let the invertible
matrices `V s g` depend continuously on `s ∈ [0,1]` and satisfy
`V g * θ_g(V h) = ω (g, h) • V (g * h)`, where `θ_g` is the action of time reversal and reflection
on gauges. Then the factor systems at `s = 0` and `s = 1` differ by a coboundary. -/
theorem exists_factor_eq_of_continuous_path [NeZero D] {V : unitInterval → G → GL (Fin D) ℂ}
    (hV : ∀ g, Continuous fun s => V s g) {ω : unitInterval → G → G → ℂˣ}
    (hω : ∀ s g h, V s g * gaugeAct (t g) (r g) (V s h) = ω s g h • V s (g * h)) :
    ∃ ξ : G → ℂˣ, ∀ g h,
      ω 1 g h = ξ g * scalarAct (t g) (r g) (ξ h) * (ξ (g * h))⁻¹ * ω 0 g h := by
  let d (s : unitInterval) (g : G) : ℂˣ := GeneralLinearGroup.det (V s g)
  have hd (s g h) : d s g * scalarAct (t g) (r g) (d s h) = ω s g h ^ D * d s (g * h) := by
    have h1 := congrArg GeneralLinearGroup.det (hω s g h)
    rw [map_mul, det_gaugeAct] at h1
    exact h1.trans (Units.ext (by simp [d, Units.smul_def]))
  have hdc (g) : Continuous fun s => d s g := by
    have h1 := Units.continuous_iff.mp (hV g)
    exact Units.continuous_iff.mpr ⟨h1.1.matrix_det, h1.2.matrix_det⟩
  have hωc (g h) : Continuous fun s => ω s g h := by
    have h1 : Continuous fun s => V s g * gaugeAct (t g) (r g) (V s h) * (V s (g * h))⁻¹ :=
      ((hV g).mul ((continuous_gaugeAct _ _).comp (hV h))).mul (hV _).inv
    have h2 (s) : V s g * gaugeAct (t g) (r g) (V s h) * (V s (g * h))⁻¹ = ω s g h • 1 := by
      rw [hω]
      exact Units.ext (by simp [Units.smul_def])
    simp only [h2] at h1
    obtain ⟨h3, h4⟩ := Units.continuous_iff.mp h1
    refine Units.continuous_iff.mpr ⟨(h3.matrix_elem 0 0).congr fun s => ?_,
      (h4.matrix_elem 0 0).congr fun s => ?_⟩
    · simp [Units.smul_def]
    · have h5 : (ω s g h • (1 : GL (Fin D) ℂ))⁻¹ = (ω s g h)⁻¹ • 1 :=
        inv_eq_of_mul_eq_one_left (Units.ext (by simp [Units.smul_def]))
      simp only [h5]
      simp [Units.smul_def]
  choose β hβ hβd using fun g => exists_continuous_unit_root (NeZero.pos D) (hdc g)
  refine ⟨fun g => β g 1 * (β g 0)⁻¹, fun g h => ?_⟩
  have h1 := unit_root_path_const (NeZero.pos D)
    (η := fun s => ω s g h * β (g * h) s * (β g s * scalarAct (t g) (r g) (β h s))⁻¹)
    (((hωc g h).mul (hβ _)).mul ((hβ g).mul ((continuous_scalarAct _ _).comp (hβ h))).inv)
    fun s => by
      rw [mul_pow, mul_pow, inv_pow, mul_pow, ← map_pow, hβd, hβd, hβd, hd, mul_inv_cancel]
  beta_reduce at h1 ⊢
  rw [map_mul, map_inv]
  rw [mul_inv_eq_iff_eq_mul] at h1
  have h2 : ω 0 g h = ω 1 g h * β (g * h) 1 * (β g 1 * scalarAct (t g) (r g) (β h 1))⁻¹ *
      (β g 0 * scalarAct (t g) (r g) (β h 0)) * (β (g * h) 0)⁻¹ := eq_mul_inv_of_mul_eq h1
  rw [h2]
  ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

/-- **The class of a one-cocycle of a finite group is constant along a continuous path.** -/
theorem exists_eq_of_continuous_path [Finite G] {φ : unitInterval → G → ℂˣ}
    (hφ : ∀ g, Continuous fun s => φ s g)
    (h1 : ∀ s g h, φ s (g * h) = scalarAct (t g) (r g) (φ s h) * φ s g) :
    ∃ c : ℂˣ, ∀ g, φ 1 g * scalarAct (t g) (r g) c = c * φ 0 g := by
  have : Fintype G := Fintype.ofFinite G
  have hn : 0 < Fintype.card G := Fintype.card_pos
  let P (s : unitInterval) : ℂˣ := ∏ k, φ s k
  have hP (s) (g : G) : scalarAct (t g) (r g) (P s) * φ s g ^ Fintype.card G = P s := by
    calc _ = ∏ k, scalarAct (t g) (r g) (φ s k) * φ s g := by
          rw [Finset.prod_mul_distrib, map_prod]; simp
      _ = ∏ k, φ s (g * k) := Finset.prod_congr rfl fun k _ => (h1 s g k).symm
      _ = P s := Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  obtain ⟨γ, hγ, hγP⟩ := exists_continuous_unit_root hn (d := P)
    (continuous_finsetProd _ fun k _ => hφ k)
  refine ⟨γ 1 * (γ 0)⁻¹, fun g => ?_⟩
  have h := unit_root_path_const hn
    (η := fun s => scalarAct (t g) (r g) (γ s) * φ s g * (γ s)⁻¹)
    ((((continuous_scalarAct _ _).comp hγ).mul (hφ g)).mul hγ.inv) fun s => by
      rw [mul_pow, mul_pow, ← map_pow, inv_pow, hγP, hP, mul_inv_cancel]
  beta_reduce at h
  rw [map_mul, map_inv]
  rw [eq_mul_inv_iff_mul_eq] at h
  calc _ = (scalarAct (t g) (r g) (γ 1) * φ 1 g * (γ 1)⁻¹) * γ 1 *
        (scalarAct (t g) (r g) (γ 0))⁻¹ := by
        simp only [mul_assoc, mul_comm, mul_left_comm]; simp
    _ = _ := by
        rw [← h]
        simp only [mul_assoc, mul_comm, mul_left_comm]; simp [mul_comm]

end SymmetryParity
