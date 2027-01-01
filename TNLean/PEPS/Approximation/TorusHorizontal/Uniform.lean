/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Estimates
public import TNLean.PEPS.Approximation.TorusExtension.LongRectangle

/-!
# Uniform information on horizontal bands

A bound on every vertical strip supplies a bounded cost per cell
on the perpendicular axis. Both the number of cells and the error
term are explicit, even if the circumference is very long.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {D ε J Δ C : ℝ} {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
  {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)}

open Filter

/-- The contact bound can be chosen before the side lengths, the
state and the geometry. Here the buffer used for tapering can be
larger than the strip error scale. -/
theorem uniform_contacts (R : ℕ) {a : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℕ, ∀ {m n b h : ℕ} [NeZero m] [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
      {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)},
      b₀ ≤ b → b ≤ h → (n : ℝ) ≤ D * b → IsTorusGround R J Δ Ω → ‖u‖ = 1 →
      Strips n m b (Embedding.refl _) Ω u (Real.exp (-(a * b))) → ContactBound u 6 b h C := by
  obtain ⟨C, hC, hi⟩ := contact_bound 6 R hD hq hJ hΔ
  obtain ⟨s₀, he⟩ := eventually_atTop.mp (((ExpBound.exp ha).entropy q D).small zero_lt_one)
  refine ⟨C + 1, by positivity, ⌈s₀⌉₊, ?_⟩
  intro m n b h _ _ Ω u hb hh hn hΩ hu hs V X E hv hm hE
  have he' := he b ((Nat.le_ceil _).trans (Nat.cast_le.mpr hb))
  have hh' : (n : ℝ) ≤ D * h := hn.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hD)
  have hl := Real.log_natCast_nonneg q
  refine (hi hΩ hu hh' hs hv hm hE).trans (add_le_add le_rfl (le_trans ?_ he'.le))
  gcongr

/-- Tests winding around the long direction can be estimated by
adding costs, even though no single matched strip contains them. -/
theorem ContactBound.horizontal (hi : ContactBound u 6 b h C) (hu : ‖u‖ = 1)
    (hh : 0 < h) (hw : 16 * h + 8 * b ≤ min m n) (Y : Rows n h)
    {A E : Finset (TorusVertex m n)}
    (hA : ∀ x ∈ A, h ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + h < Y.len)
    (hE : ∀ x ∈ E, Y.len + h ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + h < n) :
    regionMutualInformation u A E ≤ 2 * ↑(m / (8 * h)) * C := by
  obtain ⟨σ⟩ := partition (m := m) hh (by omega)
  simpa only [Fintype.card_fin] using hi.flat σ Y hu hw hA hE

/-- For a bounded aspect ratio and a fixed relative separation,
mutual information across the second circumference is uniformly
bounded. The source needs a gap only on the square. -/
theorem horizontal_information (R : ℕ) {a : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ K : ℝ, 0 < K ∧ ∃ b₀ : ℕ, ∀ {m n b h : ℕ} [NeZero m] [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
      {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)},
      b₀ ≤ b → b ≤ h → 16 * h + 8 * b ≤ min m n → (n : ℝ) ≤ D * b →
      IsTorusGround R J Δ Ω → ‖u‖ = 1 →
      Strips n m b (Embedding.refl _) Ω u (Real.exp (-(a * b))) →
      ∀ (Y : Rows n h) {A E : Finset (TorusVertex m n)},
      (∀ x ∈ A, h ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + h < Y.len) →
      (∀ x ∈ E, Y.len + h ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + h < n) →
      regionMutualInformation u A E ≤ K * ↑(m / (8 * h)) := by
  obtain ⟨C, hC, b₀, hc⟩ := uniform_contacts R ha hD hq hJ hΔ
  refine ⟨2 * C, by positivity, b₀ + 1, ?_⟩
  intro m n b h _ _ Ω u hb hh hw hn hΩ hu hs Y A E hA hE
  rw [mul_right_comm]
  exact ContactBound.horizontal (hc (by omega) hh hn hΩ hu hs) hu (by omega) hw Y hA hE

end TNLean.PEPS.TorusHorizontal
