/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.PhysicalSweep
public import QICLean.Analysis.Projection.TwoProjectionCompression

/-!
# Open-interval input for the filtered parent gap

This part is independent of the entropy proof. On a triple of adjacent
chunks use the gap above the *whole* common kernel, with every inherited
endpoint check. The gap above the unique vector of a complete wire
does not occur in the argument.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires.Parent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {U V : Submodule ℂ E} {θ δ : ℝ}

/-- The second vector alone is required to be orthogonal to the common
kernel. This is convenient under a change of metric. -/
def Angle (U V : Submodule ℂ E) (θ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, y ∈ (U ⊓ V)ᗮ → ‖⟪x, y⟫_ℂ‖ ≤ θ * ‖x‖ * ‖y‖

/-- Two disjoint checks have commuting ground projections. -/
theorem angle_of_commute (h : Commute U.starProjection V.starProjection) (hθ : 0 ≤ θ) :
    Angle U V θ := by
  intro x hx y hyv hy
  have he : V.starProjection x ∈ U ⊓ V := by
    refine ⟨U.starProjection_eq_self_iff.mp ?_, V.starProjection_apply_mem _⟩
    rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp, U.starProjection_eq_self_iff.mpr hx]
  have hz := (Submodule.mem_orthogonal _ _).mp hy _ he
  rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hyv]
    at hz
  rw [hz, norm_zero]
  positivity

/-- Input data on a triple of chunks. `U` is the kernel on the last two,
`V` on the first two. Bond indices in the middle chunk can be used by both.
The projection in the gap inequality is allowed arbitrary rank. -/
structure Triple (U V : Submodule ℂ E) (g : ℝ) (t : ℕ) where
  m : ℕ
  b : ℕ
  k : ℕ → E →L[ℂ] E
  nonneg : ∀ i < m, 0 ≤ k i
  le : ∀ i < m, k i ≤ 1
  local_commute : ∀ i < m, ∀ j < m, i + 1 < j → Commute (k i) (k j)
  last : ∀ i < m, b ≤ i → ∀ x ∈ U, k i x = 0
  first : ∀ i < m, i < b + t → ∀ y ∈ V, k i y = 0
  gap : g • (1 - (U ⊓ V).starProjection) ≤ ∑ i ∈ range m, k i

/-- Detectability on the triple estimates the angle before filtering. -/
theorem Triple.angle {g : ℝ} {t : ℕ} (p : Triple U V g t) (hg : 0 ≤ g)
    (ht : (√(1 + g / ((2 : ℝ) + 1) ^ 2))⁻¹ ^ t ≤ θ) : Angle U V θ := by
  let _ := FiniteDimensional.completeSpace ℂ E
  let P := (U ⊓ V).starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hz (i) (hi : i < p.m) : p.k i * P = 0 := by
    ext x
    have hx := (U ⊓ V).starProjection_apply_mem x
    rcases le_or_gt p.b i with h | h
    · exact p.last i hi h _ hx.1
    · exact p.first i hi (by omega) _ hx.2
  have hh := norm_pow_sqrtComplementProd_mul_one_sub_le p.nonneg p.le hP hz
    (degree_two p.local_commute) hg p.gap t
  simp only [Nat.cast_ofNat] at hh
  intro x hx y hy hy'
  obtain ⟨L, R, he, hl, hr⟩ := sweep_split p.local_commute p.b t
  have he' : ⟪x, (sqrtComplementProd p.k p.m ^ t * (1 - P)) y⟫_ℂ = ⟪x, y⟫_ℂ := by
    have hp : P y = 0 := (U ⊓ V).starProjection_apply_eq_zero_iff.mpr hy'
    rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hp, sub_zero, he, mul_apply_eq_comp,
      hr.fix p.nonneg p.le (fun i hi h ↦ p.first i hi h _ hy), ← adjoint_inner_left,
      hl.adj.fix p.nonneg p.le (fun i hi h ↦ p.last i hi h _ hx)]
  rw [← he', mul_comm θ, mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (le_of_opNorm_le _ (hh.trans ht) y) (norm_nonneg _))

/-- The subspace transported by a filter. -/
def image (T : E →L[ℂ] E) (U : Submodule ℂ E) : Submodule ℂ E := U.map T.toLinearMap

variable {T : E →L[ℂ] E}

omit [FiniteDimensional ℂ E] in
theorem movement (h : ‖T - 1‖ ≤ δ) (x : E) : ‖T x - x‖ ≤ δ * ‖x‖ :=
  le_of_opNorm_le _ h x

omit [FiniteDimensional ℂ E] in
theorem lower (h : ‖T - 1‖ ≤ δ) (hd : δ ≤ 1 / 2) (x : E) : ‖x‖ ≤ 2 * ‖T x‖ := by
  have h₁ := (movement h x).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have h₂ := norm_le_norm_sub_add x (T x)
  rw [norm_sub_rev] at h₂
  linarith only [h₁, h₂]

/-- Transport the angle through a common local filter. Orthogonality in the
image lets us remove the *old* common component of the second preimage
exactly. No continuity of a chosen eigenbasis is required. -/
theorem Angle.filtered (h : Angle U V θ) (hθ : 0 ≤ θ) (hT : ‖T - 1‖ ≤ δ) (hd : δ ≤ 1 / 2) :
    Submodule.IsFriedrichsBound (image T U) (image T V) (4 * θ + 6 * δ) := by
  have hd0 := (norm_nonneg _).trans hT
  intro x' hx' hx y' hy' _
  obtain ⟨x, hxu, rfl⟩ := Submodule.mem_map.mp hx'
  obtain ⟨y, hyv, rfl⟩ := Submodule.mem_map.mp hy'
  let W := U ⊓ V
  let z := Wᗮ.starProjection y
  have hz : z ∈ Wᗮ := Wᗮ.starProjection_apply_mem _
  have hzv : z ∈ V := by
    rw [show z = y - W.starProjection y by exact Submodule.starProjection_orthogonal_val y]
    exact V.sub_mem hyv (W.starProjection_apply_mem y).2
  have hm : T (W.starProjection y) ∈ image T U ⊓ image T V :=
    ⟨⟨_, (W.starProjection_apply_mem y).1, rfl⟩, ⟨_, (W.starProjection_apply_mem y).2, rfl⟩⟩
  have hxy : ⟪T x, T y⟫_ℂ = ⟪x, z⟫_ℂ + ⟪T x - x, z⟫_ℂ + ⟪T x, T z - z⟫_ℂ := by
    have hp : ⟪T x, T (W.starProjection y)⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).mp hx _ hm
    rw [inner_sub_left, inner_sub_right, show z = y - W.starProjection y from
      Submodule.starProjection_orthogonal_val y, map_sub, inner_sub_right (T x) (T y), hp]
    ring
  have hz' : ‖z‖ ≤ 2 * ‖T y‖ := (Wᗮ.norm_starProjection_apply_le y).trans (lower hT hd y)
  have hx' := lower hT hd x
  change ‖⟪T x, T y⟫_ℂ‖ ≤ (4 * θ + 6 * δ) * ‖T x‖ * ‖T y‖
  rw [hxy]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_inner_le_norm _ _)).trans ?_)
  refine (add_le_add (add_le_add (h _ hxu _ hzv hz) (norm_inner_le_norm _ _)) le_rfl).trans ?_
  calc
    _ ≤ θ * (2 * ‖T x‖) * (2 * ‖T y‖) + δ * (2 * ‖T x‖) * (2 * ‖T y‖) +
        ‖T x‖ * (δ * (2 * ‖T y‖)) := by
      have h₁ := movement hT x
      have h₂ := movement hT z
      gcongr <;> first | exact h₁.trans (by gcongr) | exact h₂.trans (by gcongr)
    _ = _ := by ring

end TNLean.MPS.AreaLaw.FilteredWires.Parent

end
