/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Path

/-!
# A cell with one private variable

The two branches of an untouched cell add to the clean sweep. If a gate is
chosen the private branch is zero. At a physical endpoint the vacuum itself
is a valid clean insertion, with no minimum length.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace ManyBody
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V : Type*} [DecidableEq V] {L q : ℕ} {Ω : WireSpace L q}
  {b c : ℕ} {X Y D : WireOp L q} {δ : ℝ}

/-- The two directions of the exterior estimate. -/
def Both (Ω : WireSpace L q) (b c : ℕ) (X : WireOp L q) : Prop :=
  Step Ω (pre L q c) (pre L q b) X ∧ Step Ω (post L q b) (post L q c) (adjoint X)

theorem Both.gate (h : b ≤ c) (hl : X ∈ pre L q c) (hr : X ∈ post L q b) (hn : ‖X‖ ≤ 1) :
    Both Ω b c X :=
  ⟨.gate _ (pre_mono h) hn (fun _ hy ↦ (pre_post hy hr).symm),
    .gate _ (post_anti h) (by simpa using hn) (fun _ hy ↦ pre_post (star_mem hl) hy)⟩

theorem Both.reset : Both Ω b c (vacuum Ω) := by
  refine ⟨.reset, ?_⟩
  rw [vacuum, adjoint_rankOne]
  exact .reset

theorem Both.defect (h : b ≤ c) (hs : Split Ω b c D)
    (hδ : 0 < δ) (hδ' : δ ≤ 2) (hd : ‖D - vacuum Ω‖ ≤ δ ^ 2 / 2) :
    Both Ω b c ((δ : ℂ)⁻¹ • (D - vacuum Ω)) := by
  obtain ⟨X, Y, rfl, hx, hy, hxΩ, hyΩ, hnx, hny⟩ := hs.parts
  refine ⟨.defect X Y δ hδ hδ' (pre_mono h) hy hyΩ hnx
    (fun _ hz ↦ (pre_post hz hx).symm) hd, ?_⟩
  have he : star (X * Y - vacuum Ω) = star Y * star X - vacuum Ω := by
    rw [star_sub, star_mul, star_eq_adjoint (vacuum Ω), vacuum, adjoint_rankOne]
  rw [← star_eq_adjoint, star_smul, he, star_inv₀, ← starRingEnd_apply, Complex.conj_ofReal]
  refine .defect (star Y) (star X) δ hδ hδ' (post_anti h) (star_mem hx) hxΩ
    (by simpa using hny) (fun _ hz ↦ pre_post (star_mem hy) hz) ?_
  rw [← he, norm_star]
  exact hd

theorem Split.endpoint (hΩ : ‖Ω‖ = 1) (h : b = 0 ∨ c = L) :
    Split Ω b c (vacuum Ω) := by
  have hp : IsStarProjection (vacuum Ω) := isStarProjection_rankOne_self hΩ
  have he : vacuum Ω Ω = Ω := by simp [hΩ]
  have hfull : vacuum Ω ∈ sites q (univ : Finset (Fin L)) := by
    simp [sites, supportedOperators_univ]
  have hi : interval L 0 L = univ := by ext x; simp [mem_interval]
  rcases h with rfl | rfl
  · exact ⟨_, 1, (mul_one _).symm, by rwa [post, hi], one_mem _,
      by rw [hp.isSelfAdjoint.adjoint_eq, he], rfl, hp.norm_le, norm_id_le⟩
  · exact ⟨1, _, (one_mul _).symm, one_mem _, by rwa [pre, hi], by simp, he,
      norm_id_le, hp.norm_le⟩

namespace Block

/-- The selected physical product, including the identity when no incident
gate alternative is selected. -/
def localOp (H : Finset V) (f : Finset V → WireOp L q) (A : Finset V) :=
  if A ∩ H = ∅ then 1 else f (A ∩ H)

/-- The cell used in the partition sum. The private event `z` is charged
the real activity `δ` once. -/
def withDefect (Ω : WireSpace L q) (D : WireOp L q) (δ : ℝ) (z : V) (H : Finset V)
    (f : Finset V → WireOp L q) : Block V (WireSpace L q) where
  incident := insert z H
  active A := if z ∈ A then
      if A ∩ H = ∅ then (δ : ℂ)⁻¹ • (D - vacuum Ω) else 0
    else f (A ∩ H)

variable {z : V} {H : Finset V} {f : Finset V → WireOp L q}

private theorem eval_defect (hz : z ∉ H) (A : Finset V) :
    (withDefect Ω D δ z H f).eval Ω A =
      if z ∈ A then if A ∩ H = ∅ then (δ : ℂ)⁻¹ • (D - vacuum Ω) else 0
      else if A ∩ H = ∅ then vacuum Ω else f (A ∩ H) := by
  have he : A ∩ insert z H ∩ H = A ∩ H := by
    rw [inter_assoc, inter_eq_right.mpr (subset_insert _ _)]
  by_cases ha : z ∈ A
  · have hn : A ∩ insert z H ≠ ∅ :=
      ne_empty_iff_nonempty.mpr ⟨z, mem_inter.mpr ⟨ha, mem_insert_self _ _⟩⟩
    simp only [eval, withDefect, hn, ha, he, mem_inter, mem_insert_self, and_self,
      ite_false, ite_true]
  · have hn : A ∩ insert z H = A ∩ H := by
      ext i
      by_cases hi : i = z <;> simp [hi, ha, hz]
    simp [eval, withDefect, ha, hn, hz]

/-- Every selection, including incompatible ones, satisfies the two
exterior transfer rules. -/
theorem both_eval (h : b ≤ c) (hs : Split Ω b c D)
    (hδ : 0 < δ) (hδ' : δ ≤ 2) (hd : ‖D - vacuum Ω‖ ≤ δ ^ 2 / 2)
    (hz : z ∉ H) (hf : ∀ S ⊆ H, S ≠ ∅ →
      f S ∈ pre L q c ∧ f S ∈ post L q b ∧ ‖f S‖ ≤ 1) (A : Finset V) :
    Both Ω b c ((withDefect Ω D δ z H f).eval Ω A) := by
  rw [eval_defect hz]
  split <;> split
  · exact Both.defect h hs hδ hδ' hd
  · exact Both.gate h (zero_mem _) (zero_mem _) (by simp)
  · exact Both.reset
  · rename_i hn
    obtain ⟨hl, hr, hnorm⟩ := hf _ inter_subset_right hn
    exact Both.gate h hl hr hnorm

/-- Recombining the two alternatives produces precisely one allowed path
step. The clean case is an inserted sweep, the touched case the actual
ordered physical product. -/
theorem path_eval (h : b ≤ c) (hs : Split Ω b c D) (hδ : 0 < δ)
    (hz : z ∉ H) (hf : ∀ S ⊆ H, S ≠ ∅ →
      f S ∈ pre L q c ∧ f S ∈ post L q b ∧ ‖f S‖ ≤ 1)
    {A : Finset V} (ha : z ∉ A) :
    let x := withDefect Ω D δ z H f
    Path Ω b c [x.eval Ω A + (δ : ℂ) • x.eval Ω (insert z A)] [localOp H f A] := by
  have he : insert z A ∩ H = A ∩ H := by
    ext i
    by_cases hi : i = z <;> simp [hi, hz]
  simp only [eval_defect hz, localOp, ha, he, mem_insert_self, ite_false, ite_true]
  split
  · rw [smul_inv_smul₀ (by exact_mod_cast hδ.ne'), add_sub_cancel]
    exact .clean h hs (.nil _)
  · rename_i hn
    rw [smul_zero, add_zero]
    obtain ⟨hl, hr, _⟩ := hf _ inter_subset_right hn
    exact .gate h hl hr (.nil _)

end Block

end TNLean.MPS.AreaLaw.FilteredWires

end
