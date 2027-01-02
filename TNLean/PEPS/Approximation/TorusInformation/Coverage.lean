/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Box

/-!
# Covering the close approaches to a boundary

A cover on the torus gives a cover in the opened coordinates.
The centers follow the same permutation. A full band separated
from the exterior by a fixed fraction of the side needs just one
box, while the point-contact criterion allows zero separation.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ} [NeZero n]

open Approximation

variable {q R : ℕ} {J Δ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}

variable {U : Finset (TorusVertex n n)} {V : Box n n} {k : ℕ} {D s : ℝ}

/-- At scale `t` the sites with a nearby exterior partner can be
covered by at most `k` torus boxes of radius `D t`. -/
def Covered (V : Box n n) (U : Finset (TorusVertex n n)) (k : ℕ) (D : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∃ F : Finset (TorusVertex n n), F.card ≤ k ∧
    ∀ x ∈ U, ∀ y ∉ V.sites, (boxGap x y : ℝ) ≤ t → ∃ z ∈ F, (boxGap x z : ℝ) ≤ D * t

theorem Covered.near (h : Covered V U k D) (hu : U ⊆ V.sites) :
    Tips.NearPairs k (2 * D) (U.map V.order.toEmbedding) (V.sitesᶜ.map V.order.toEmbedding) := by
  intro t ht
  obtain ⟨F, hf, hc⟩ := h t ht
  refine ⟨F.image (sitePosition n ∘ V.order), Finset.card_image_le.trans hf, ?_⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨y', hy', hd⟩ := Box.exterior (hu hx) (Finset.mem_compl.mp hy)
  obtain ⟨z, hz, hzx⟩ := hc x hx y' hy' (hd.trans hab)
  refine ⟨_, Finset.mem_image_of_mem (sitePosition n ∘ V.order) hz, ?_⟩
  exact (V.dist x z).trans ((mul_le_mul_of_nonneg_left hzx zero_le_two).trans_eq
    (mul_assoc _ _ _).symm)

theorem Box.open_clearance (hu : U ⊆ V.sites)
    (hs : ∀ x ∈ U, ∀ y ∉ V.sites, s ≤ (boxGap x y : ℝ)) :
    ∀ a ∈ U.map V.order.toEmbedding, ∀ b ∈ V.sitesᶜ.map V.order.toEmbedding,
      s ≤ Tips.gap a b := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨z, hz, hd⟩ := Box.exterior (hu hx) (Finset.mem_compl.mp hy)
  exact (hs x hx z hz).trans hd

/-- A fixed set of marks serves at all scales. The clearance
inequality allows an additive lattice spacing. -/
theorem Covered.of_marks (hD : 0 ≤ D) {F : Finset (TorusVertex n n)} (hf : F.card ≤ k)
    (ht : ∀ x ∈ U, ∀ y ∉ V.sites, ∃ z ∈ F, (boxGap x z : ℝ) ≤ D * (1 + boxGap x y)) :
    Covered V U k (2 * D) := by
  intro t ht'
  refine ⟨F, hf, ?_⟩
  intro x hx y hy hd
  obtain ⟨z, hz, h⟩ := ht x hx y hy
  exact ⟨z, hz, h.trans (by nlinarith)⟩

/-- At macroscopic clearance the entire torus fits in one box
at every scale with any close pairs. -/
theorem Covered.of_clearance (hD : 0 ≤ D) (hn : (n : ℝ) ≤ D * s)
    (hs : ∀ x ∈ U, ∀ y ∉ V.sites, s ≤ (boxGap x y : ℝ)) :
    Covered V U 1 D := by
  intro t _
  refine ⟨{0}, by simp, ?_⟩
  intro x hx y hy hd
  have he : boxGap x 0 ≤ n := max_le ((ZMod.natAbs_valMinAbs_le _).trans (by omega))
    ((ZMod.natAbs_valMinAbs_le _).trans (by omega))
  exact ⟨0, Finset.mem_singleton_self _, (Nat.cast_le.mpr he).trans
    (hn.trans (mul_le_mul_of_nonneg_left ((hs x hx y hy).trans hd) hD))⟩

end TNLean.PEPS.TorusInformation
