/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The gauge field tensor

For a finite group `G` the gauge field tensor has the matrices `A^h = ∑_a |a)(ah|`, that is
`A^{a⁻¹b} = |a)(b|`. The regular representations on the physical index act as right translations on
the two bonds. The state on a ring is supported on the configurations with product one, and for an
Abelian group it is the GHZ state in the basis of characters.

Coupling the gauge field to a tensor with a global symmetry `U` lifts the symmetry to a local one:
`U_g` at a site together with the regular representations on the two adjacent gauge field sites
leaves every coefficient unchanged. On the trivial gauge field the coupled state is the original
state, up to the factor `|G|`.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, lines 1275–1280, equation `gaugemps`.
-/

@[expose] public section

open MPTensor

open scoped Kronecker Matrix

namespace MPSTensor

variable {G : Type*} [Group G] [DecidableEq G]

/-- **The gauge field tensor** `A^{a⁻¹b} = |a)(b|`.
Source: arXiv:2011.12127, equation `gaugemps`, lines 1277–1279. -/
def gaugeFieldTensor (G : Type*) [Group G] [DecidableEq G] : MPTensor G G :=
  fun h => Matrix.of fun a b => if a⁻¹ * b = h then 1 else 0

theorem gaugeFieldTensor_apply (h a b : G) :
    gaugeFieldTensor G h a b = if a⁻¹ * b = h then 1 else 0 := rfl

@[simp] theorem gaugeFieldTensor_one : gaugeFieldTensor G 1 = 1 := by
  ext a b
  simp [gaugeFieldTensor_apply, Matrix.one_apply, inv_mul_eq_one]

variable [Fintype G]

/-- **The regular representations act on the bonds.** The matrices multiply as the group. Hence the
left translation of the physical index by `g` is multiplication of the left bond by `A^{g⁻¹}`, and
the right translation is multiplication of the right bond by `A^g`; both are right translations of
the bond index. Source: arXiv:2011.12127, line 1280. -/
theorem gaugeFieldTensor_mul (g h : G) :
    gaugeFieldTensor G (g * h) = gaugeFieldTensor G g * gaugeFieldTensor G h := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (a * g)]
  · simp [gaugeFieldTensor_apply, inv_mul_eq_iff_eq_mul, mul_assoc]
  · intro c _ hc
    rw [gaugeFieldTensor_apply, ite_eq_right, zero_mul]
    rintro rfl
    exact hc (by group)
  · simp

/-- The state of the gauge field on a ring: the coefficient is `|G|` if the product of the group
elements is one, and zero otherwise. Source: arXiv:2011.12127, equation `gaugemps`. -/
theorem coeff_gaugeFieldTensor (w : List G) :
    coeff (gaugeFieldTensor G) w = if w.prod = 1 then (Fintype.card G : ℂ) else 0 := by
  have h : Kraus.evalWord (gaugeFieldTensor G) w = gaugeFieldTensor G w.prod := by
    induction w with
    | nil => simp
    | cons g w ih => rw [Kraus.evalWord_cons, ih, List.prod_cons, gaugeFieldTensor_mul]
  rw [coeff, h, Matrix.trace]
  simp [gaugeFieldTensor_apply, eq_comm]

/-- **The gauge field is the GHZ state in the dual basis.** For an Abelian group the state on a ring
is the sum over the characters `χ` of the product states with coefficients `∏ᵢ χ(hᵢ)`.
Source: arXiv:2011.12127, line 1280. -/
theorem mpv_gaugeFieldTensor_eq_sum_addChar {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (h : Fin N → G) :
    mpv (gaugeFieldTensor G) h =
      ∑ χ : AddChar (Additive G) ℂ, ∏ i, χ (Additive.ofMul (h i)) := by
  have h1 : ∀ χ : AddChar (Additive G) ℂ, ∏ i, χ (Additive.ofMul (h i)) =
      χ (Additive.ofMul (∏ i, h i)) := fun χ => by
    exact (map_prod χ.toMonoidHom (fun i => Multiplicative.ofAdd (Additive.ofMul (h i))) _).symm
  simp only [h1]
  rw [AddChar.sum_apply_eq_ite, mpv_eq, coeff_gaugeFieldTensor, List.prod_ofFn]
  simp only [ofMul_eq_zero, Fintype.card_additive]

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- **Matter coupled to the gauge field.** The bond of the matter tensor `A` carries in addition the
bond of the gauge field, and at gauge index `a` on the left bond the tensor is `U_{a⁻¹} A`.
Source: arXiv:2011.12127, lines 1276–1277. -/
noncomputable def gaugedTensor (A : MPTensor α (Fin D)) (U : G →* Matrix α α ℂ) :
    MPTensor (α × G) (Fin D × G) :=
  fun p => Matrix.of fun x y =>
    if x.2⁻¹ * y.2 = p.2 then twistedTensor A U x.2⁻¹ p.1 x.1 y.1 else 0

/-- The right regular representation on the gauge field acts on the right bond. -/
theorem gaugedTensor_mul_right (A : MPTensor α (Fin D)) (U : G →* Matrix α α ℂ) (i : α) (h g : G) :
    gaugedTensor A U (i, h * g) =
      gaugedTensor A U (i, h) * ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ gaugeFieldTensor G g) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (y, b * g⁻¹)]
  · have h1 : (b * g⁻¹)⁻¹ * b = g := by group
    simp only [gaugedTensor, gaugeFieldTensor_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, h1, ite_true, mul_one, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  · rintro ⟨z, c⟩ - hz
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, gaugeFieldTensor_apply]
    by_cases h1 : z = y
    · have h2 : ¬c⁻¹ * b = g := by
        rintro rfl
        exact hz (by simp [h1])
      simp [h2]
    · rw [ite_eq_right h1, zero_mul, mul_zero]
  · simp

/-- The symmetry of the matter and the left regular representation on the gauge field act on the
left bond. -/
theorem sum_smul_gaugedTensor (A : MPTensor α (Fin D)) (U : G →* Matrix α α ℂ) (i : α) (h g : G) :
    ∑ j, U g i j • gaugedTensor A U (j, g⁻¹ * h) =
      ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ gaugeFieldTensor G g⁻¹) * gaugedTensor A U (i, h) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_eq_single (x, a * g⁻¹)]
  · have h1 : (a⁻¹ * b = g⁻¹ * h) ↔ ((a * g⁻¹)⁻¹ * b = h) := by
      rw [mul_inv_rev, inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
    simp only [gaugedTensor, gaugeFieldTensor_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, one_mul, Matrix.smul_apply, smul_eq_mul, h1, inv_mul_cancel_left,
      ite_true]
    split_ifs
    · rw [mul_inv_rev, inv_inv, twistedTensor_mul, twistedTensor, Matrix.sum_apply]
      rfl
    · simp
  · rintro ⟨z, c⟩ - hz
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, gaugeFieldTensor_apply]
    by_cases h1 : x = z
    · have h2 : ¬a⁻¹ * c = g⁻¹ := fun h2 => hz (by rw [h1, ← h2, mul_inv_cancel_left])
      simp [h2]
    · rw [ite_eq_right h1, zero_mul, zero_mul]
  · simp

/-- **The global symmetry becomes local.** Acting with `U_g` on the matter at one site, with the
left regular representation on the gauge field after it and with the right regular representation
on the gauge field before it leaves every coefficient of the coupled state unchanged. The tensor
`A` is arbitrary. Source: arXiv:2011.12127, lines 1276–1280. -/
theorem sum_mul_coeff_gaugedTensor (A : MPTensor α (Fin D)) (U : G →* Matrix α α ℂ)
    (w₁ w₂ : List (α × G)) (i j : α) (h k g : G) :
    ∑ j', U g j j' * coeff (gaugedTensor A U) (w₁ ++ (i, h * g) :: (j', g⁻¹ * k) :: w₂) =
      coeff (gaugedTensor A U) (w₁ ++ (i, h) :: (j, k) :: w₂) := by
  simp only [coeff_eq, Kraus.evalWord_append, Kraus.evalWord_cons]
  have h1 : ∑ j', U g j j' * (Kraus.evalWord (gaugedTensor A U) w₁ *
      (gaugedTensor A U (i, h * g) * (gaugedTensor A U (j', g⁻¹ * k) *
        Kraus.evalWord (gaugedTensor A U) w₂))).trace =
      (Kraus.evalWord (gaugedTensor A U) w₁ * (gaugedTensor A U (i, h * g) *
        ((∑ j', U g j j' • gaugedTensor A U (j', g⁻¹ * k)) *
          Kraus.evalWord (gaugedTensor A U) w₂))).trace := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
  rw [h1, sum_smul_gaugedTensor, gaugedTensor_mul_right]
  have h2 : ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ gaugeFieldTensor G g) *
      ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ gaugeFieldTensor G g⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← gaugeFieldTensor_mul, mul_inv_cancel, gaugeFieldTensor_one,
      Matrix.one_mul, Matrix.one_kronecker_one]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (gaugedTensor A U (j, k) * _), h2,
    Matrix.one_mul]

/-- **On the trivial gauge field the coupled state is the original state,** up to the factor `|G|`,
if the original state has the global symmetry. Source: arXiv:2011.12127, line 1276. -/
theorem IsOnSiteSymmetric.mpv_gaugedTensor_one {A : MPTensor α (Fin D)} {U : G →* Matrix α α ℂ}
    (hA : IsOnSiteSymmetric A U) {N : ℕ} (s : Fin N → α) :
    mpv (gaugedTensor A U) (fun n => (s n, 1)) = Fintype.card G * mpv A s := by
  have h1 : ∀ i, gaugedTensor A U (i, 1) =
      Matrix.blockDiagonal fun a : G => twistedTensor A U a⁻¹ i := fun i => by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [gaugedTensor, Matrix.of_apply, Matrix.blockDiagonal_apply, inv_mul_eq_one]
  have h2 : ∀ w : List α, Kraus.evalWord (gaugedTensor A U) (w.map fun i => (i, 1)) =
      Matrix.blockDiagonal fun a : G => Kraus.evalWord (twistedTensor A U a⁻¹) w := fun w => by
    induction w with
    | nil => simp [← Matrix.blockDiagonal_one, Pi.one_def]
    | cons i w ih =>
      rw [List.map_cons, Kraus.evalWord_cons, ih, h1, ← Matrix.blockDiagonal_mul]
      simp only [Kraus.evalWord_cons]
  have h3 : List.ofFn (fun n => (s n, (1 : G))) = (List.ofFn s).map fun i => (i, 1) := by
    rw [List.map_ofFn]; rfl
  rw [mpv_eq, coeff_eq, h3, h2, Matrix.trace_blockDiagonal]
  have h4 : ∀ a : G, (Kraus.evalWord (twistedTensor A U a⁻¹) (List.ofFn s)).trace = mpv A s :=
    fun a => (hA a⁻¹ N s).symm
  simp [h4]

end MPSTensor
