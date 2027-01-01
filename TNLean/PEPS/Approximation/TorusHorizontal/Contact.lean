/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Marks

/-!
# Information at finitely many contacts on a rectangle

The only input from the rectangle is strip accuracy. In particular
the entropy continuity term uses the dimension of a single square,
independently of the length of the new circumference.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {D ε J Δ C : ℝ} {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
  {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)}

/-- Every marked region contained in a tested strip has
bounded information with the exterior of its box. -/
def ContactBound (u : EuclideanSpace ℂ (TorusVertex m n → Fin q)) (k b h : ℕ)
    (C : ℝ) : Prop :=
  ∀ {V : Box m n} {X E : Finset (TorusVertex m n)},
    V.width + 8 * b ≤ min m n → Marked V X k h → E ⊆ V.sitesᶜ →
      regionMutualInformation u X E ≤ C

theorem contact_bound (k R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n b h : ℕ} [NeZero m] [NeZero n]
      {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
      {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)} {ε : ℝ},
      IsTorusGround R J Δ Ω → ‖u‖ = 1 → (n : ℝ) ≤ D * h →
      Strips n m b (Embedding.refl _) Ω u ε →
      ContactBound u k b h (C + 12 * √(ε / 2) * (1 + (n : ℝ) ^ 2 * Real.log q)) := by
  obtain ⟨a, C, _, hC, hi⟩ := torus_information (k + 1) R
    (by positivity : 0 ≤ 2 * (D + 1)) hq hJ hΔ
  refine ⟨C, hC, ?_⟩
  intro m n b h _ _ Ω u ε hΩ hu hn hs V X E hv hm he
  have hw : V.width ≤ n := by omega
  let T := X.subtype (· ∈ V.sites)
  have ht : T.map (offset V hw) ⊆ (origin V hw).sites := by
    rw [← offset_image]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have h₁ := hi hΩ ht (hm.covered hD hn hw) 0 (by intros; positivity)
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁
  have h₂ := (offset_matches V hw hs hv).register hq hΩ.norm hu T (P := E) (by
    rwa [Finset.univ_map_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter])
  rw [offset_image, show T.map (Embedding.subtype (· ∈ V.sites)) = X from
    Finset.subtype_map_of_mem (fun _ hx ↦ hm.1 hx)] at h₂
  have hc : Fintype.card ↥V.sites ≤ n ^ 2 := by
    simpa [TorusVertex, ZMod.card, sq] using Fintype.card_le_of_embedding (offset V hw)
  have hc' : (Fintype.card ↥V.sites : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hc
  have hl := Real.log_natCast_nonneg q
  refine h₂.trans (add_le_add h₁ ?_)
  gcongr

end TNLean.PEPS.TorusHorizontal
