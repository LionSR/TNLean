/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Pin

/-!
# Rescaled exterior words

Put a positive activity `a` into the scalar partition sum and divide a clean
defect by `a`. If its norm is at most `a²/2`, it now costs `a/2` in the
Hilbert space and `2/a` on exterior observables. Their product is one,
independently of the length or arrangement of the word.
-/

@[expose] public section

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Ω v : E} {F G : Set (E →L[ℂ] E)} {X : E →L[ℂ] E} {c : ℝ}

/-- The elementary transfers on an exterior ray. `F` and `G` describe the
operators beyond the ray before and after the step. The split in `defect`
is in the order of application to the ray, so the left exterior uses adjoints. -/
inductive Step (Ω : E) (F G : Set (E →L[ℂ] E)) : (E →L[ℂ] E) → Prop
  | gate (T : E →L[ℂ] E) (hGF : G ⊆ F) (ht : ‖T‖ ≤ 1) (h : ∀ Y ∈ G, Commute T Y) :
      Step Ω F G T
  | reset : Step Ω F G (vacuum Ω)
  | defect (L R : E →L[ℂ] E) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 2)
      (hGF : G ⊆ F) (hr : R ∈ F) (hR : R Ω = Ω)
      (hL : ‖L‖ ≤ 1) (hl : ∀ Y ∈ G, Commute L Y) (hd : ‖L * R - vacuum Ω‖ ≤ a ^ 2 / 2) :
      Step Ω F G ((a : ℂ)⁻¹ • (L * R - vacuum Ω))

/-- The order of multiplication is from left to right, the order in which the
operators act on the exterior vacuum is from right to left. -/
inductive Exterior (Ω : E) : Set (E →L[ℂ] E) → List (E →L[ℂ] E) → Prop
  | nil (F : Set (E →L[ℂ] E)) : Exterior Ω F []
  | cons {F G : Set (E →L[ℂ] E)} {T : E →L[ℂ] E} {l : List (E →L[ℂ] E)}
      (step : Step Ω F G T) (tail : Exterior Ω F l) : Exterior Ω G (T :: l)

private theorem Ray.scale (hv : Ray Ω F v c) (a : ℂ) : Ray Ω F (a • v) (‖a‖ * c) := by
  obtain ⟨A, rfl, ha, hc⟩ := hv
  refine ⟨a • A, rfl, ?_, fun Y hY ↦ (hc Y hY).smul_left a⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

private theorem norm_defect_le {T : E →L[ℂ] E} {a : ℝ} (ha : 0 < a)
    (ht : ‖T‖ ≤ a ^ 2 / 2) : ‖(a : ℂ)⁻¹ • T‖ ≤ a / 2 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha]
  exact ht.trans_eq (by ring)

theorem Step.norm_le (hΩ : ‖Ω‖ = 1) (h : Step Ω F G X) : ‖X‖ ≤ 1 := by
  cases h with
  | gate _ _ h _ => exact h
  | reset => simp [vacuum, hΩ]
  | defect L R a ha ha' _ _ _ _ _ hd =>
    exact (norm_defect_le ha hd).trans (by linarith only [ha'])

variable [CompleteSpace E]

private theorem Step.extend (hΩ : ‖Ω‖ = 1) (h : Step Ω F G X)
    {s t : ℝ} (hs : ‖v‖ ≤ s) (ht : Ray Ω F v t) (hst : s * t ≤ 1) :
    ∃ s t : ℝ, ‖X v‖ ≤ s ∧ Ray Ω G (X v) t ∧ s * t ≤ 1 := by
  have hn := (X.le_opNorm v).trans ((mul_le_of_le_one_left
    (norm_nonneg _) (h.norm_le hΩ)).trans hs)
  cases h with
  | gate _ hGF hT h => exact ⟨s, t, hn, ht.local hGF hT h, hst⟩
  | reset => exact ⟨s, t, hn, ht.reset hΩ _, hst⟩
  | defect L R a ha _ hGF hr hR hL hl hd =>
    have h := (ht.error hΩ hGF rfl hR hr hL hl).scale (a : ℂ)⁻¹
    refine ⟨a / 2 * s, _, ?_, h, ?_⟩
    · exact (le_opNorm _ v).trans (mul_le_mul (norm_defect_le ha hd) hs
        (norm_nonneg _) (by positivity))
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact le_trans (le_of_eq (show a / 2 * s * (a⁻¹ * (2 * t)) = s * t by
        field_simp)) hst

variable {l : List (E →L[ℂ] E)}

private theorem Exterior.bounds (hΩ : ‖Ω‖ = 1) (h : Exterior Ω F l) :
    ∃ s t : ℝ, ‖l.prod Ω‖ ≤ s ∧ Ray Ω F (l.prod Ω) t ∧ s * t ≤ 1 := by
  induction h with
  | nil F => exact ⟨1, 1, hΩ.le, Ray.start Ω F, (one_mul _).le⟩
  | cons step _ ih =>
    obtain ⟨s, t, hs, ht, hst⟩ := ih
    have hb := step.extend hΩ hs ht hst
    exact hb

/-- The exterior can be arbitrarily long. All its defect activities have
already been put into the scalar weight. -/
theorem Exterior.pin_le (hΩ : ‖Ω‖ = 1) (h : Exterior Ω F l)
    (p : Pin Ω) (hp : p.far ∈ F) :
    ‖p.select (l.prod Ω)‖ ≤ p.prob ^ (1 / 4 : ℝ) := by
  obtain ⟨s, t, hs, ht, hst⟩ := h.bounds hΩ
  refine (p.norm_select_le_interpolate hs ht hp).trans ?_
  exact mul_le_of_le_one_left (Real.rpow_nonneg p.prob_nonneg _)
    ((Real.sqrt_le_sqrt hst).trans_eq Real.sqrt_one)

theorem Exterior.norm_le (hΩ : ‖Ω‖ = 1) (h : Exterior Ω F l) : ‖l.prod‖ ≤ 1 := by
  induction h with
  | nil => exact norm_id_le
  | cons step _ ih =>
    rw [List.prod_cons]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left
      (norm_nonneg _) (step.norm_le hΩ)).trans ih)

end TNLean.MPS.AreaLaw.FilteredWires

end
