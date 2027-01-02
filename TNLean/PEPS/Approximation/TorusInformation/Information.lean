/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Translated
public import TNLean.PEPS.Approximation.TorusInformation.Coverage
public import TNLean.PEPS.Approximation.Tips.Product
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Exponential decoupling and bounded contact on square tori

The constants are fixed before choosing the circumference, the
interaction, the rectangle and the two regions. In particular the
bound applies to bands wrapping around either axis. Only the near
approaches of the inner region to the rectangle's exterior need to
be covered at each scale.

## References

The finite-volume comparison is motivated by Cirac, Garre-Rubio
and Pérez-García, arXiv:1903.09439, §2.2, Question 9. See the
proof and examples in `docs/new-results/torus-information.md`.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ} [NeZero n]

open Approximation

variable {q R : ℕ} {J Δ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}

variable {k : ℕ} {D s : ℝ}

/-- Mutual information of an inner set with the entire exterior.
The case `s = 0` gives the uniform bound at contact. -/
theorem torus_information (k R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {V : Box n n}
      {U : Finset (TorusVertex n n)}, IsTorusGround R J Δ Ω →
      U ⊆ V.sites → Covered V U k D →
      ∀ s : ℝ, (∀ x ∈ U, ∀ y ∉ V.sites, s ≤ (boxGap x y : ℝ)) →
      regionMutualInformation Ω U V.sitesᶜ ≤ C * Real.exp (-(c * s)) := by
  obtain ⟨c, C, hc, hC, hi⟩ := Tips.near_pair_information k (4 * R)
    (show 0 ≤ 2 * D by positivity) hq hJ hΔ
  refine ⟨c, C, hc, hC, ?_⟩
  intro n _ Ω V U hΩ hu h s hs
  rw [← V.information]
  exact hi (hΩ.open_square V) (h.near hu)
    ((Finset.disjoint_map _).mpr ((disjoint_compl_right (a := V.sites)).mono_left hu))
      s (Box.open_clearance hu hs)

/-- An arbitrary exterior test, with the error measured in full
trace norm in the original torus coordinates. -/
theorem torus_product (k R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {V : Box n n}
      {U E : Finset (TorusVertex n n)}, IsTorusGround R J Δ Ω →
      U ⊆ V.sites → Covered V U k D → E ⊆ V.sitesᶜ →
      ∀ hd : Disjoint U E, ∀ s : ℝ, (∀ x ∈ U, ∀ y ∉ V.sites, s ≤ (boxGap x y : ℝ)) →
      Tips.productError Ω hd ≤ C * Real.exp (-(c * s)) := by
  obtain ⟨c, C, hc, hC, hi⟩ := torus_information k R hD hq hJ hΔ
  refine ⟨c / 2, √(2 * C), by positivity, by positivity, ?_⟩
  intro n _ Ω V U E hΩ hu h he hd s hs
  have hle := regionMutualInformation_mono_right (fun _ ↦ Fin q) Ω he
    ((disjoint_compl_right (a := V.sites)).mono_left hu)
  have he' := (Tips.productError_sq hΩ.norm hd).trans
    (mul_le_mul_of_nonneg_left (hle.trans (hi hΩ hu h s hs)) zero_le_two)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
    show -(c / 2 * s) + -(c / 2 * s) = -(c * s) by ring, mul_assoc]
  exact he'

end TNLean.PEPS.TorusInformation
