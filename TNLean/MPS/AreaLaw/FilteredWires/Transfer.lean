/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.PositiveContractionDetectability
import Mathlib.Tactic.Linarith

/-!
# Physical transfer through a clean interval

The virtual coordinates can be avoided entirely. The full-chain sweep power `D`
plays the role of the identity transfer, and `|Ω⟩⟨Ω|` is the vacuum. Split the
ordered sweep as `L R`, with `R` commuting with the incoming observable and
`L` with the outgoing one. Both factors fix the ground vector on both sides.
This is the light-cone argument of Gosset and Huang (arXiv:1509.06360).
In the error term, the incoming ray can still be represented by an observable
on the extended ray with at most twice the norm. This second estimate controls
the cost of a prescribed Schmidt label.
-/

@[expose] public section

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Ω v : E} {A B D L R : E →L[ℂ] E} {c : ℝ}

/-- The rank-one reset shared by all cuts on the same wire. -/
def vacuum (Ω : E) := rankOne ℂ Ω Ω

@[simp]
theorem vacuum_apply (Ω v : E) : vacuum Ω v = ⟪Ω, v⟫_ℂ • Ω := rfl

variable [CompleteSpace E]

open scoped Classical in
/-- Subtracting the vacuum from a repeated sweep costs a geometric factor
in operator norm. The positive-contraction detectability lemma is applied
only on the full wire. -/
theorem norm_sweep_sub_vacuum_le {k : ℕ → E →L[ℂ] E} {m d : ℕ}
    (hΩ : ‖Ω‖ = 1) (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1)
    (hkΩ : ∀ i < m, k i Ω = 0)
    (hd : ∀ i < m, ((Finset.range m).filter
      (fun j ↦ j ≠ i ∧ ¬Commute (k i) (k j))).card ≤ d)
    {g : ℝ} (hg : 0 ≤ g)
    (hgap : ∀ x : E, ⟪Ω, x⟫_ℂ = 0 →
      g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (∑ i ∈ Finset.range m, k i) x⟫_ℂ)
    (t : ℕ) :
    ‖sqrtComplementProd k m ^ t - vacuum Ω‖ ≤ (√(1 + g / ((d : ℝ) + 1) ^ 2))⁻¹ ^ t := by
  have hp : IsStarProjection (vacuum Ω) := isStarProjection_rankOne_self hΩ
  have hfix : (sqrtComplementProd k m ^ t) Ω = Ω := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, ih,
        sqrtComplementProd_apply_of_forall_apply_eq_zero hk0 hk1 hkΩ]
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hperp : ⟪Ω, (1 - vacuum Ω) x⟫_ℂ = 0 := by
    simp [inner_sub_right, inner_smul_right, hΩ]
  have h := norm_pow_sqrtComplementProd_le_of_gap hk0 hk1 hkΩ hd hg hgap t hperp
  have hcon := h.trans (mul_le_mul_of_nonneg_left
    (IsStarProjection.norm_apply_le hp.one_sub x) (by positivity))
  simpa only [sub_apply, one_apply_eq_self, map_sub, vacuum_apply, map_smul, hfix] using hcon

/-- The order of the factors matters. The inner factor fixes the vector on
the incoming ray, the outer factor fixes the vector on the outgoing ray. -/
theorem insert_sweep (hD : D = L * R) (hL : adjoint L Ω = Ω) (hR : R Ω = Ω)
    (hA : Commute (adjoint L) A) (hB : Commute R B) :
    ⟪A Ω, D (B Ω)⟫_ℂ = ⟪A Ω, B Ω⟫_ℂ := by
  rw [hD, mul_apply_eq_comp, ← mul_apply_eq_comp R, hB.eq, mul_apply_eq_comp, hR,
    ← adjoint_inner_left, ← mul_apply_eq_comp, hA.eq, mul_apply_eq_comp, hL]

/-- The weighted correlation estimate, with the norms of the two vectors in
place of operator norms. In Schmidt coordinates these are the two weighted
Euclidean norms, even for observables of large operator norm. -/
theorem norm_connected_le (hD : D = L * R) (hL : adjoint L Ω = Ω) (hR : R Ω = Ω)
    (hA : Commute (adjoint L) A) (hB : Commute R B) (h : ‖D - vacuum Ω‖ ≤ c) :
    ‖⟪A Ω, B Ω⟫_ℂ - ⟪A Ω, Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ‖ ≤ ‖A Ω‖ * (c * ‖B Ω‖) := by
  have he : ⟪A Ω, B Ω⟫_ℂ - ⟪A Ω, Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ =
      ⟪A Ω, (D - vacuum Ω) (B Ω)⟫_ℂ := by
    rw [sub_apply, inner_sub_right, vacuum_apply, inner_smul_right,
      insert_sweep hD hL hR hA hB, mul_comm]
  rw [he]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((D - vacuum Ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (norm_nonneg _))

/-- A ray vector can be represented by a physical operator of norm at most
`c` commuting with all the operators beyond its current end. -/
def Ray (Ω : E) (F : Set (E →L[ℂ] E)) (v : E) (c : ℝ) : Prop :=
  ∃ X : E →L[ℂ] E, X Ω = v ∧ ‖X‖ ≤ c ∧ ∀ Y ∈ F, Commute X Y

variable {F G : Set (E →L[ℂ] E)}

omit [CompleteSpace E] in
theorem Ray.start (Ω : E) (F : Set (E →L[ℂ] E)) : Ray Ω F Ω 1 :=
  ⟨1, rfl, norm_id_le, fun Y _ ↦ Commute.one_left Y⟩

omit [CompleteSpace E] in
theorem Ray.norm_le (hv : Ray Ω F v c) (hΩ : ‖Ω‖ = 1) : ‖v‖ ≤ c := by
  obtain ⟨X, rfl, hx, _⟩ := hv
  simpa only [hΩ, mul_one] using (X.le_opNorm Ω).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Passing a selected local contraction extends the ray. -/
theorem Ray.local (hv : Ray Ω F v c) (hGF : G ⊆ F) (hA : ‖A‖ ≤ 1)
    (ha : ∀ Y ∈ G, Commute A Y) : Ray Ω G (A v) c := by
  obtain ⟨X, rfl, hx, hX⟩ := hv
  exact ⟨A * X, rfl, (norm_mul_le _ _).trans ((mul_le_of_le_one_left
    (norm_nonneg X) hA).trans hx), fun Y hY ↦ (ha Y hY).mul_left (hX Y (hGF hY))⟩

omit [CompleteSpace E] in
private theorem scalar_commute (a : ℂ) (Y : E →L[ℂ] E) : Commute (a • (1 : E →L[ℂ] E)) Y :=
  show _ * Y = Y * _ by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- An unused interval resets the ray. -/
theorem Ray.reset (hv : Ray Ω F v c) (hΩ : ‖Ω‖ = 1) (G : Set (E →L[ℂ] E)) :
    Ray Ω G (vacuum Ω v) c := by
  refine ⟨⟪Ω, v⟫_ℂ • 1, rfl, ?_, fun Y _ ↦ scalar_commute _ Y⟩
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) norm_id_le).trans ?_
  exact (norm_inner_le_norm _ _).trans (by rw [hΩ, one_mul]; exact hv.norm_le hΩ)

/-- A clean interval with the vacuum subtracted has two independent costs.
This is the physical operator cost of two. The Hilbert space cost is given by
`norm_sweep_sub_vacuum_le`. No expansion into exponentially many words is needed. -/
theorem Ray.error (hv : Ray Ω F v c) (hΩ : ‖Ω‖ = 1) (hGF : G ⊆ F)
    (hD : D = L * R) (hR : R Ω = Ω) (hr : R ∈ F)
    (hL : ‖L‖ ≤ 1) (hl : ∀ Y ∈ G, Commute L Y) :
    Ray Ω G ((D - vacuum Ω) v) (2 * c) := by
  have he : D v = L v := by
    obtain ⟨X, rfl, _, hX⟩ := hv
    rw [hD, mul_apply_eq_comp, ← mul_apply_eq_comp R, ← (hX R hr).eq, mul_apply_eq_comp, hR]
  obtain ⟨X, hx, hnx, hX⟩ := hv.local hGF hL hl
  obtain ⟨Y, hy, hny, hY⟩ := hv.reset hΩ G
  refine ⟨X - Y, ?_, (norm_sub_le _ _).trans ?_, fun Z hZ ↦ (hX Z hZ).sub_left (hY Z hZ)⟩
  · rw [sub_apply, sub_apply, he, hx, hy]
  · rw [two_mul]; exact add_le_add hnx hny

end TNLean.MPS.AreaLaw.FilteredWires

end
