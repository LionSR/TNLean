/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.OnSite.SymmetricMPS
public import Mathlib.LinearAlgebra.UnitaryGroup
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness

/-!
# No normal MPS of half-integer spin is invariant under on-site `SU(2)`

**Source.** Cirac, Pérez-García, Schuch, Verstraete (arXiv:2011.12127), §III.A,
`Papers/2011.12127/TN-Review-main.tex` line 1100, and §III.C, paragraph
"Kramers theorem and Lieb-Schultz-Mattis" (line 1230): for a chain whose site carries a
half-integer representation of `SU(2)`, no uniform normal MPS exhibits the symmetry, the
tensor-network form of the Lieb–Schultz–Mattis theorem.

The source argues through the Clebsch–Gordan structure of the virtual representations
(integer and half-integer spins alternate). The proof here uses only the pair `iσ_x`, `iσ_z`
inside `SU(2)`: their images anticommute in a half-integer representation, and two
anticommuting physical operators cannot both act on a normal tensor by gauges.

## Main results

* `MPSTensor.not_anticommuting_gauges_of_isNormal`: if `P Q = -Q P`, no normal tensor of
  positive bond dimension has virtual gauges for both `P` and `Q`.
* `MPSTensor.not_isOnSiteSymmetricUpToPhase_of_map_neg_one`: no normal tensor is invariant up
  to phases under a representation of `SU(2)` with `U(-1) = -1`.
* `MPSTensor.not_isOnSiteSymmetricUpToPhase_specialUnitaryGroup`: the case of spin `1/2`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- Cirac, Pérez-García,
  Schuch, Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {d D : ℕ}

/-- Twisting a gauge-transformed family:
if `Bʲ = c Y Cʲ Y⁻¹`, then `∑ⱼ Pᵢⱼ Bʲ = c Y (∑ⱼ Pᵢⱼ Cʲ) Y⁻¹`. -/
private lemma sum_smul_gauge {B C : MPTensor α (Fin D)} (P : Matrix α α ℂ)
    (Y : GL (Fin D) ℂ) (c : ℂ)
    (h : ∀ j, B j = c • ((Y : Matrix (Fin D) (Fin D) ℂ) * C j *
      ((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) (i : α) :
    ∑ j : α, P i j • B j = c • ((Y : Matrix (Fin D) (Fin D) ℂ) *
      (∑ j : α, P i j • C j) * ((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
  simp only [h, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Matrix.mul_smul,
    Matrix.smul_mul, smul_comm c]

/-- The twist by a product is the composite of the twists. -/
private lemma sum_mul_smul (A : MPTensor α (Fin D)) (P Q : Matrix α α ℂ) (i : α) :
    ∑ k : α, (P * Q) i k • A k = ∑ j : α, P i j • ∑ k : α, Q j k • A k := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The composite of two gauged twists is gauged by the product of the gauges. -/
private lemma sum_mul_smul_gauge {A : MPTensor α (Fin D)} {P Q : Matrix α α ℂ}
    {X Y : GL (Fin D) ℂ} {ζ η : ℂ}
    (hX : ∀ i, ∑ j : α, P i j • A j =
      ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i * ((X⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ)))
    (hY : ∀ i, ∑ j : α, Q i j • A j =
      η • ((Y : Matrix (Fin D) (Fin D) ℂ) * A i * ((Y⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ)))
    (i : α) :
    ∑ k : α, (P * Q) i k • A k = (η * ζ) •
      (((Y * X : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((Y * X)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
  classical
  rw [sum_mul_smul, sum_smul_gauge P Y η hY i, hX i]
  simp only [mul_inv_rev, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]

/-- **Anticommuting physical symmetries have no common gauge description.**
Source: arXiv:2011.12127, §III.A (`Papers/2011.12127/TN-Review-main.tex`
lines 1085–1086 and 1117): a physical symmetry acting projectively on the site is
obstructed by eq. `eq:XAX=B`.  If `P Q = -Q P`, no normal tensor of positive bond
dimension satisfies both `∑ⱼ Pᵢⱼ Aʲ = ζ X Aⁱ X⁻¹` and
`∑ⱼ Qᵢⱼ Aʲ = η Y Aⁱ Y⁻¹` with `ζ, η ≠ 0`. -/
theorem not_anticommuting_gauges_of_isNormal [NeZero D] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) {P Q : Matrix α α ℂ} (hPQ : P * Q = -(Q * P))
    (X Y : GL (Fin D) ℂ) {ζ η : ℂ} (hζ : ζ ≠ 0) (hη : η ≠ 0)
    (hX : ∀ i, ∑ j : α, P i j • A j =
      ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i * ((X⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ)))
    (hY : ∀ i, ∑ j : α, Q i j • A j =
      η • ((Y : Matrix (Fin D) (Fin D) ℂ) * A i * ((Y⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ))) :
    False := by
  classical
  have hPQA := sum_mul_smul_gauge hX hY
  have hQPA := sum_mul_smul_gauge hY hX
  -- `(Y X) Aⁱ (Y X)⁻¹ = -(X Y) Aⁱ (X Y)⁻¹`.
  have hrel : ∀ i, (((Y * X : GL (Fin D) ℂ)) : Matrix (Fin D) (Fin D) ℂ) * A i *
      (((Y * X)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = (-1 : ℂ) •
        ((((X * Y : GL (Fin D) ℂ)) : Matrix (Fin D) (Fin D) ℂ) * A i *
          (((X * Y)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
    intro i
    have h1 : ∑ k : α, (P * Q) i k • A k = -∑ k : α, (Q * P) i k • A k := by
      rw [hPQ, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.neg_apply, neg_smul]
    rw [hPQA i, hQPA i, mul_comm ζ η, ← smul_neg] at h1
    rw [smul_right_injective _ (mul_ne_zero hη hζ) h1, neg_one_smul]
  obtain ⟨hc, -⟩ := gauge_phase_unique_of_isNormal hA (X := (Y * X)⁻¹) (Y := (X * Y)⁻¹)
    (c := -1) (fun i => by rw [inv_inv, inv_inv]; exact hrel i)
  norm_num at hc

/-- The matrix `iσ_x` as an element of `SU(2)`. -/
private def iPauliX : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, Complex.I; Complex.I, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_two]⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]⟩

/-- The matrix `iσ_z` as an element of `SU(2)`. -/
private def iPauliZ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_two]⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]⟩

/-- The element `-1` of `SU(2)`, the rotation by `2π`. -/
def specialUnitaryNegOne : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    simp [Matrix.det_neg]⟩

/-- **No normal MPS of half-integer spin is invariant, even up to phases, under on-site
`SU(2)`.** Source: arXiv:2011.12127, §III.A (`Papers/2011.12127/TN-Review-main.tex`
line 1100) and §III.C (line 1230), the tensor-network form of the Lieb–Schultz–Mattis
theorem for a site that transforms under a half-integer representation of `SU(2)`.

The representation `U` is half-integer when the rotation by `2π` acts as `U(-1) = -1`; it need
not be irreducible or unitary. Invariance is up to a scalar at each group element and each
length. The elements `iσ_x` and `iσ_z` satisfy `(iσ_x)(iσ_z) = -(iσ_z)(iσ_x)`, so their images
anticommute, while the fundamental theorem supplies virtual gauges for both. -/
theorem not_isOnSiteSymmetricUpToPhase_of_map_neg_one [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A)
    (U : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin d) (Fin d) ℂ)
    (hU : U specialUnitaryNegOne = -1) : ¬ IsOnSiteSymmetricUpToPhase A U := by
  intro hSym
  obtain ⟨φ, hφ⟩ := hSym.exists_isOnSiteSymmetricUpToCharacter hA
  obtain ⟨X, hX⟩ := hφ iPauliX
  obtain ⟨Z, hZ⟩ := hφ iPauliZ
  have hxz : iPauliX * iPauliZ = specialUnitaryNegOne * (iPauliZ * iPauliX) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [iPauliX, iPauliZ, specialUnitaryNegOne]
  refine not_anticommuting_gauges_of_isNormal hA (P := U iPauliX) (Q := U iPauliZ) ?_ X Z
    ((Group.isUnit iPauliX).map φ).ne_zero ((Group.isUnit iPauliZ).map φ).ne_zero
    (fun i ↦ by simpa [twistedTensor] using hX i) (fun i ↦ by simpa [twistedTensor] using hZ i)
  rw [← map_mul, hxz, map_mul, map_mul, hU, neg_one_mul]

/-- **No normal spin-`1/2` MPS is invariant, even up to phases, under on-site `SU(2)`.**
Source: arXiv:2011.12127, §III.A, `Papers/2011.12127/TN-Review-main.tex` line 1100. The
defining representation of `SU(2)` is half-integer. -/
theorem not_isOnSiteSymmetricUpToPhase_specialUnitaryGroup [NeZero D]
    {A : MPSTensor 2 D} (hA : Kraus.IsNormal A) :
    ¬ IsOnSiteSymmetricUpToPhase A (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype :=
  not_isOnSiteSymmetricUpToPhase_of_map_neg_one hA _ rfl

end MPSTensor
