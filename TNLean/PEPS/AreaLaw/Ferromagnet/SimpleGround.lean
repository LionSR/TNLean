/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Generator
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import Mathlib.Data.Finset.Piecewise

/-!
# Simplicity with positive transverse rates

A nonnegative ground projection provides a nonzero nonnegative column.
The eigenvalue equation propagates any zero along a spin flip. Subtracting
a minimal multiple of this column proves simplicity, without a gap bound.
-/

@[expose] public section

open Matrix Finset Function

noncomputable section

namespace ManyBody.Ferromagnet.SpinModel

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

local notation "Ω" => (V → Fin 2)

private theorem strict_flip (M : SpinModel (fun _ : V ↦ 2) I)
    (hg : ∀ i, 0 < M.rate i 0) (x : Ω) (i : V) (b : Fin 2) (h : x i ≠ b) :
    (M.interaction.hamiltonian x (update x i b)).re < 0 := by
  let y := update x i b
  have hy : y i = b := update_self ..
  have hx : x ≠ y := fun he ↦ h ((congrFun he i).trans hy)
  have he : M.interaction.hamiltonian x y = - ∑ j, M.flip j x y := by
    simp [LocalInteraction.hamiltonian, Fintype.sum_sum_type, interaction,
      Matrix.sum_apply, hx]
  change (M.interaction.hamiltonian x y).re < 0
  rw [he, sum_eq_single i, flip, onSite_entry (n := fun _ : V ↦ 2) (i := i) _ x y]
  · have hs : (splitSite (fun _ : V ↦ 2) i x).2 = (splitSite (fun _ : V ↦ 2) i y).2 :=
      by
        funext j
        change x j.val = y j.val
        simp [y, j.property]
    rw [ite_eq_left hs, mul_one, hy]
    have ha : x i = 0 ∧ b = 1 ∨ x i = 1 ∧ b = 0 := by omega
    rcases ha with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ <;>
      simpa [Transition.adjacent, hi] using hg i
  · intro j _ hj
    have hs : (splitSite (fun _ : V ↦ 2) j x).2 ≠ (splitSite (fun _ : V ↦ 2) j y).2 :=
      fun e ↦ h ((congrFun e ⟨i, hj.symm⟩).trans hy)
    rw [flip, onSite_entry (n := fun _ : V ↦ 2) (i := j) _ x y, ite_eq_right hs, mul_zero]
  · simp

private def realEigen (H : Matrix Ω Ω ℂ) (E : ℝ) (v : Ω → ℝ) :=
  ∀ x, ∑ y, (H x y).re * v y = E * v x

private theorem propagate {H : Matrix Ω Ω ℂ} (ht : IsTransverseFerromagnet H)
    (hg : ∀ x i b, x i ≠ b → (H x (update x i b)).re < 0)
    {E : ℝ} {v : Ω → ℝ} (hv : realEigen H E v) (hn : ∀ x, 0 ≤ v x)
    {x : Ω} (hx : v x = 0) (y : Ω) : v y = 0 := by
  suffices ∀ s : Finset V, v (s.piecewise y x) = 0 by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert i s _ ih =>
    rw [piecewise_insert]
    let z := s.piecewise y x
    change v z = 0 at ih
    by_cases he : z i = y i
    · rw [← he, update_eq_self, ih]
    have h (w : Ω) (_ : w ∈ univ) : (H z w).re * v w ≤ 0 := by
      by_cases hw : z = w
      · rw [← hw, ih, mul_zero]
      have ho : (H z w).re ≤ 0 := by simpa using generator_nonneg ht.generates hw
      exact mul_nonpos_of_nonpos_of_nonneg ho (hn w)
    have h0 := hv z
    rw [ih, mul_zero] at h0
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos h).mp h0 _ (mem_univ _))).resolve_left
      (hg z i _ he).ne

private theorem multiple {H : Matrix Ω Ω ℂ} (ht : IsTransverseFerromagnet H)
    (hg : ∀ x i b, x i ≠ b → (H x (update x i b)).re < 0)
    {E : ℝ} {w v : Ω → ℝ} (hw : realEigen H E w) (hp : ∀ x, 0 < w x)
    (hv : realEigen H E v) : ∃ c : ℝ, ∀ x, v x = c * w x := by
  obtain ⟨a, _, ha⟩ := exists_min_image univ (fun x ↦ v x / w x) univ_nonempty
  let c := v a / w a
  let u := fun x ↦ v x - c * w x
  have hu : realEigen H E u := by
    intro x
    simp only [u, mul_sub, sum_sub_distrib, hv x, mul_left_comm _ c, ← mul_sum, hw x]
  have hn (x) : 0 ≤ u x := sub_nonneg.mpr ((le_div_iff₀ (hp x)).mp (ha x (mem_univ x)))
  have h0 : u a = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hp a).ne').symm
  exact ⟨c, fun x ↦ sub_eq_zero.mp (propagate ht hg hu hn h0 x)⟩

private theorem positive_column {H : Matrix Ω Ω ℂ} (hH : H.IsHermitian)
    (ht : IsTransverseFerromagnet H)
    (hg : ∀ x i b, x i ≠ b → (H x (update x i b)).re < 0)
    {E : ℝ} (hE : IsLeast (spectrum ℝ H) E) :
    ∃ w : Ω → ℝ, realEigen H E w ∧ ∀ x, 0 < w x := by
  have hK := ht.generates.groundProjection hH
  obtain ⟨a, ha⟩ : ∃ a, 0 < (groundProjection H a a).re := by
    by_contra! he
    apply hH.re_trace_groundProjection_pos.not_ge
    simp only [trace, Complex.re_sum, Matrix.diag_apply]
    exact sum_nonpos fun i _ ↦ he i
  let w := fun x ↦ (groundProjection H x a).re
  have hw : realEigen H E w := by
    intro x
    have h := congrArg (fun K ↦ (K x a).re) hH.mul_groundProjection
    simpa [w, Matrix.mul_apply, Complex.mul_re, hK.1, hE.csInf_eq] using h
  have hn : ∀ x, 0 ≤ w x := fun x ↦ hK.2.1 (x, a)
  exact ⟨w, hw, fun x ↦ (hn x).lt_of_ne' fun hx ↦
    ha.ne' (propagate ht hg hw hn hx a)⟩

/-- Positive single-spin flip rates imply a simple ground space for every
choice of diagonal fields and ferromagnetic bonds. -/
theorem simple_ground (M : SpinModel (fun _ : V ↦ 2) I)
    (hg : ∀ i, 0 < M.rate i 0)
    {E : ℝ} (hE : IsLeast (spectrum ℝ M.interaction.hamiltonian) E)
    {ψ : EuclideanSpace ℂ Ω} (hψ : ‖ψ‖ = 1)
    (hm : ψ ∈ groundSpace M.interaction.hamiltonian E) :
    groundSpace M.interaction.hamiltonian E = Submodule.span ℂ {ψ} := by
  let H := M.interaction.hamiltonian
  have ht := M.isTransverseFerromagnet
  have hn := M.strict_flip hg
  obtain ⟨w, hw, hp⟩ := positive_column (LocalInteraction.isHermitian_hamiltonian M.hermitian)
    ht hn hE
  let W : EuclideanSpace ℂ Ω := WithLp.toLp 2 fun x ↦ (w x : ℂ)
  have hreal (x y) : (H x y).im = 0 := by simpa [H] using generator_real ht.generates x y
  have hs : groundSpace H E ≤ Submodule.span ℂ {W} := by
    intro v hv
    have he (x : Ω) := congrFun (mem_groundSpace_iff_mulVec.mp hv) x
    obtain ⟨a, ha⟩ := multiple ht hn hw hp (v := fun x ↦ (v x).re) (by
      intro x
      simpa [mulVec, dotProduct, Complex.mul_re, hreal] using congrArg Complex.re (he x))
    obtain ⟨b, hb⟩ := multiple ht hn hw hp (v := fun x ↦ (v x).im) (by
      intro x
      simpa [mulVec, dotProduct, Complex.mul_im, hreal] using congrArg Complex.im (he x))
    refine Submodule.mem_span_singleton.mpr ⟨⟨a, b⟩, ?_⟩
    ext x
    apply Complex.ext <;> simp [W, Complex.mul_re, Complex.mul_im, ha x, hb x]
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hs hm)
  have hc' : c ≠ 0 := fun h ↦ by simp [← hc, h] at hψ
  rw [← hc, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc')]
  exact hs

end ManyBody.Ferromagnet.SpinModel
