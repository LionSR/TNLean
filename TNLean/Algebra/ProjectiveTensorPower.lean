/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Product.ProductVector
public import QICLean.Algebra.Cohomology.ProjectiveRepresentation

/-!
# The tensor power of a projective representation by its dimension is linear

If `V g V h = ω(g, h) V (g h)` for invertible matrices of size `D`, then the determinant gives
`ω(g, h) ^ D = det (V g) det (V h) / det (V (g h))`. Hence the powers of `ω` by multiples of `D` are
trivial, and `V ^ {⊗ k}` is a linear representation up to scalars whenever `D` divides `k`.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1612–1617 and 1953–1956.
-/

public section

open Matrix

namespace TNLean

variable {G : Type} [Group G] {D : ℕ} {ω : ScalarCocycle G}

/-- The power of the factor system by the dimension is the coboundary of the determinant. Source:
arXiv:1010.3732, lines 1953–1956. -/
theorem factorSystem_pow_mul_det (V : ProjectiveRepresentation (D := D) ω) (g h : G) :
    ω (g, h) ^ D * GeneralLinearGroup.det (V.X (g * h)) =
      GeneralLinearGroup.det (V.X g) * GeneralLinearGroup.det (V.X h) := by
  ext
  have := congrArg Matrix.det (V.map_mul g h)
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at this
  simpa using this.symm

/-- **A projective representation of dimension `D` becomes linear after its `D`-th power.** For
every `m` the matrices `V g ^ {⊗ D m}`, multiplied by the scalars `det (V g) ^ (-m)`, form a
representation. Source: arXiv:1010.3732, lines 1612–1617 and 1953–1956. -/
theorem exists_linear_tensorPower (V : ProjectiveRepresentation (D := D) ω) (m : ℕ) :
    ∃ ρ : G →* Matrix (Fin (D * m) → Fin D) (Fin (D * m) → Fin D) ℂ, ∀ g,
      ρ g = (((GeneralLinearGroup.det (V.X g))⁻¹ ^ m : ℂˣ) : ℂ) •
        piKronecker (fun _ : Fin (D * m) ↦ (V.X g : Matrix (Fin D) (Fin D) ℂ)) := by
  set K : G → Matrix (Fin (D * m) → Fin D) (Fin (D * m) → Fin D) ℂ := fun g ↦
    (((GeneralLinearGroup.det (V.X g))⁻¹ ^ m : ℂˣ) : ℂ) •
      piKronecker (fun _ : Fin (D * m) ↦ (V.X g : Matrix (Fin D) (Fin D) ℂ)) with hK
  have hscalar (g h : G) : (GeneralLinearGroup.det (V.X g))⁻¹ ^ m *
      (GeneralLinearGroup.det (V.X h))⁻¹ ^ m * ω (g, h) ^ (D * m) =
      (GeneralLinearGroup.det (V.X (g * h)))⁻¹ ^ m := by
    rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_inv, ← factorSystem_pow_mul_det V g h,
      mul_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have hmul (g h : G) : K (g * h) = K g * K h := by
    simp only [hK, Matrix.smul_mul, Matrix.mul_smul, piKronecker_mul, V.map_mul,
      piKronecker_smul, smul_smul, Fintype.card_fin]
    congr 1
    have h := congrArg Units.val (hscalar g h)
    push_cast at h ⊢
    rw [← h]
    ring
  have hinv : IsUnit (K 1) := by
    refine IsUnit.of_mul_eq_one ((GeneralLinearGroup.det (V.X 1) ^ m : ℂˣ) •
      piKronecker fun _ ↦ ((V.X 1)⁻¹ : GL (Fin D) ℂ).val) ?_
    simp only [hK, Matrix.smul_mul, Matrix.mul_smul, piKronecker_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, piKronecker_one, Units.smul_def, smul_smul]
    simp
  exact ⟨{ toFun := K, map_mul' := hmul, map_one' := hinv.mul_left_cancel (by
    rw [← hmul, mul_one, mul_one]) }, fun _ ↦ rfl⟩

end TNLean
