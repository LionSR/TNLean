/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Exterior

/-!
# Decoupling from a matched torus rectangle

A small amount of error in the entire rectangle marginal suffices.
Neither a Hamiltonian nor a metric on the target is needed.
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

variable {W : Type} [Fintype W] [DecidableEq W]
  {ψ : EuclideanSpace ℂ (W → Fin q)} {X P : Finset W} {δ : ℝ}

/-- The region `X` has a matched rectangle around it, with clearance
at least `s` on the source torus. The target rectangle misses `P`. -/
def Buffered (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q))
    (ψ : EuclideanSpace ℂ (W → Fin q)) (X P : Finset W) (s δ : ℝ) : Prop :=
  ∃ (V : Box n n) (g : ↥V.sites ↪ W) (T : Finset ↥V.sites),
    T.map g = X ∧ P ⊆ (Finset.univ.map g)ᶜ ∧
    Matches (Function.Embedding.subtype (· ∈ V.sites)) g Ω ψ δ ∧
    ∀ x ∈ T, ∀ y ∉ V.sites, s ≤ (boxGap x.val y : ℝ)

theorem Buffered.disjoint (h : Buffered Ω ψ X P s δ) : Disjoint X P := by
  obtain ⟨V, g, T, rfl, hp, -⟩ := h
  exact ((disjoint_compl_right (a := Finset.univ.map g)).mono_left
    (Finset.map_subset_map.mpr (Finset.subset_univ _))).mono_right hp

/-- A macroscopic buffer gives exponential decoupling plus an
entropy continuity error independent of the size of the exterior. -/
theorem transferred_information (R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} {W : Type} [Fintype W] [DecidableEq W]
      {ψ : EuclideanSpace ℂ (W → Fin q)} {X P : Finset W} {s δ : ℝ},
      IsTorusGround R J Δ Ω → ‖ψ‖ = 1 → (n : ℝ) ≤ D * s → Buffered Ω ψ X P s δ →
      regionMutualInformation ψ X P ≤ C * Real.exp (-(c * s)) +
        12 * √(δ / 2) * (1 + (n : ℝ) ^ 2 * Real.log q) := by
  obtain ⟨c, C, hc, hC, hi⟩ := torus_information 1 R hD hq hJ hΔ
  refine ⟨c, C, hc, hC, ?_⟩
  intro n _ Ω W _ _ ψ X P s δ hΩ hψ hn h
  obtain ⟨V, g, T, rfl, hp, hm, hs⟩ := h
  have he := hm.register hq hΩ.norm hψ T hp
  rw [Finset.univ_map_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter] at he
  let f := Function.Embedding.subtype (· ∈ V.sites)
  have hu : T.map f ⊆ V.sites := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  have hs' : ∀ x ∈ T.map f, ∀ y ∉ V.sites, s ≤ (boxGap x y : ℝ) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact hs y hy
  refine he.trans (add_le_add (hi hΩ hu (Covered.of_clearance hD hn hs') s hs') ?_)
  have hl := Real.log_natCast_nonneg q
  have hv : Fintype.card ↥V.sites ≤ n ^ 2 := by
    rw [Fintype.card_coe]
    simpa [TorusVertex, ZMod.card, sq] using V.sites.card_le_univ
  have hv' : (Fintype.card ↥V.sites : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hv
  gcongr

end TNLean.PEPS.TorusInformation
