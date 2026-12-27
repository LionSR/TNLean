/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryFull

/-!
# An abelian cover gives a fully separable interval

Suppose the group is covered by abelian subgroups, with every element counted
once except for a common subgroup `Z`, counted `r + 1` times. Subtracting the
overcount as `r` copies of the complementary projection costs exactly `r |Z|`
units of identity. This gives full separability up to visibility `1 / (1 + r |Z|)`.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix PermutationRepresentation Finset
open scoped Kronecker ComplexOrder

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Simultaneous regular translation, as a product on the original sites. -/
def translate (m : ℕ) (g : G) : Matrix (Fin m → G) (Fin m → G) ℂ :=
  piKronecker fun _ : Fin m => permOp (regular G) g

theorem translate_apply (m : ℕ) (g : G) (x y : Fin m → G) :
    translate m g x y = if g • y = x then 1 else 0 := by
  simp only [translate, piKronecker_apply, permOp_apply_apply, Fintype.prod_boole,
    regular, MulAction.toPermHom_apply, MulAction.toPerm_apply, ← funext_iff]
  rfl

theorem density_translation_sum (n : ℕ) :
    regularBoundaryDensity (G := G) n =
      (Fintype.card (Fin (n + 1) → G) : ℂ)⁻¹ • ∑ g : G, translate (n + 1) g := by
  ext x y
  simp only [density_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, translate_apply]

/-- A decidable finite-set presentation of an abelian subgroup. -/
abbrev AbelianSet (s : Finset G) : Prop :=
  1 ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x * y⁻¹ ∈ s) ∧ (∀ x ∈ s, ∀ y ∈ s, x * y = y * x)

theorem AbelianSet.sums {s : Finset G} (h : AbelianSet s) (m : ℕ) :
    FullySeparable (∑ g ∈ s, translate m g) ∧
      FullySeparable ((s.card : ℂ) • 1 - ∑ g ∈ s, translate m g) := by
  let H := Subgroup.ofDiv (s : Set G) ⟨1, h.1⟩ h.2.1
  let : Fintype H := s.fintypeCoeSort
  let : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun x y => Subtype.ext (h.2.2 x x.property y y.property) }
  have hc : Fintype.card H = s.card := Fintype.card_coe _
  rw [← hc, Finset.sum_subtype s (p := fun g => g ∈ H) (fun _ => Iff.rfl)]
  exact abelian_sums ((regular G).comp H.subtype) m

private theorem sum_cover {ι : Type*} [Fintype ι] (Z : Finset G) (S : ι → Finset G)
    (r : ℕ) (hc : ∀ g, (∑ i, if g ∈ S i then 1 else 0 : ℕ) =
      1 + if g ∈ Z then r else 0) (m : ℕ) :
    (∑ i, ∑ g ∈ S i, translate m g) =
      (∑ g : G, translate m g) + (r : ℂ) • ∑ g ∈ Z, translate m g := by
  have he (s : Finset G) : (∑ g ∈ s, translate m g) =
      ∑ g, if g ∈ s then translate m g else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [he (S _), he Z]
  rw [sum_comm, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  have h := congrArg (fun c : ℕ => c • translate m g) (hc g)
  simpa only [sum_smul, ite_smul, add_smul, Nat.cast_smul_eq_nsmul, smul_ite,
    zero_smul, one_smul, smul_zero] using h

/-- Sufficient condition for full separability on all lengths from an abelian
cover with uniform overlap. The overlap need not be the entire center. -/
theorem fullySeparable_of_cover {ι : Type*} [Fintype ι] (Z : Finset G) (S : ι → Finset G)
    (r : ℕ) (hz : AbelianSet Z) (hs : ∀ i, AbelianSet (S i))
    (hc : ∀ g, (∑ i, if g ∈ S i then 1 else 0 : ℕ) = 1 + if g ∈ Z then r else 0)
    (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (hle : v * (1 + r * (Z.card : ℝ)) ≤ 1) :
    FullySeparable (noisy v (regularBoundaryDensity (G := G) n)) := by
  let q := Fintype.card (Fin (n + 1) → G)
  have hc₀ : 0 ≤ 1 - v * (1 + r * (Z.card : ℝ)) := sub_nonneg.mpr hle
  have h₁ := (fullySeparable_one (X := G) (m := n + 1)).smul hc₀
  have h₂ := (fullySeparable_sum univ (fun i => ((hs i).sums (n + 1)).1)).smul hv
  have h₃ := (hz.sums (n + 1)).2.smul (mul_nonneg hv (Nat.cast_nonneg r))
  have h := ((h₁.add h₂).add h₃).smul (by positivity : 0 ≤ (q : ℝ)⁻¹)
  rw [sum_cover Z S r hc] at h
  rw [noisy, density_translation_sum, mixed]
  convert h using 1
  simp only [q, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_add]
  module

end TNLean.PEPS.RegularBoundary
