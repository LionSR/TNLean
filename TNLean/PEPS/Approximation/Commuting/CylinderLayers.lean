/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.ProjectionLayers
public import TNLean.PEPS.Approximation.Commuting.CylinderJoin

/-!
# Two layers on a concatenated cylinder

In block coordinates the joint projection is the product of two tensor powers.
The second power is conjugated by the rotation of the first strip in each block.
This description includes a ring consisting of just one block.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

variable {k n r : ℕ} [NeZero k] [NeZero n] {Y α ι : Type*}
    [Fintype Y] [DecidableEq Y] [DecidableEq α]
    (hr : r ≤ n) (P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ)

/-- The tests lying wholly in the block after cutting just before column zero. -/
noncomputable def inside (x : ZMod n × ι) :
    Matrix (ZMod n × Y → α) (ZMod n × Y → α) ℂ :=
  if x.1.val + r ≤ n then ringTests hr P x else 1

/-- The complementary tests, crossing the periodic seam of the block. -/
noncomputable def crossing (x : ZMod n × ι) :
    Matrix (ZMod n × Y → α) (ZMod n × Y → α) ℂ :=
  if x.1.val + r ≤ n then 1 else ringTests hr P x

variable [Fintype α] [Fintype ι]

/-- Reconnect the second layer to the next copy and leave the first layer unchanged. -/
theorem joint_ring_layers {hk : r ≤ k * n} (hn : 2 * r ≤ n)
    (h : Compatible (ringTests hk P)) :
    placeAlong (X := fun _ ↦ α) (joinSites k n Y).symm.toEmbedding (joint (ringTests hk P)) =
      joint (fun i : Fin k ↦ placeAlong (X := fun _ ↦ α) (copySites i) (joint (inside hr P))) *
      joint (fun i : Fin k ↦ placeAlong (X := fun _ ↦ α)
        ((copySites i).trans (seamCycle k (firstStrip n r Y)).toEmbedding)
        (joint (crossing hr P))) := by
  simp only [← joint_place]
  apply (h.place (joinSites k n Y).symm.toEmbedding).two_layers
  · rintro i ⟨x, t⟩
    by_cases hx : x.val + r ≤ n
    · exact Or.inr ⟨(concatenate k n (i, x), t),
        by simp [pullback_ring_test hr hk hn, inside, hx]⟩
    · left
      simp [inside, hx]
  · rintro i ⟨x, t⟩
    by_cases hx : x.val + r ≤ n
    · left
      simp [crossing, hx]
    · exact Or.inr ⟨(concatenate k n (i, x), t),
        by simp [pullback_ring_test hr hk hn, crossing, hx]⟩
  · rintro ⟨z, t⟩
    obtain ⟨⟨i, x⟩, rfl⟩ := (concatenate k n).surjective z
    refine ⟨i, (x, t), ?_⟩
    rw [pullback_ring_test hr hk hn, inside, crossing]
    split <;> simp

omit [NeZero k] in
/-- Entries of copies of a matrix after an arbitrary permutation of the sites. -/
theorem copies_apply {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm (Fin k × V)) (M : Matrix (V → α) (V → α) ℂ)
    (σ τ : Fin k × V → α) :
    joint (fun i : Fin k ↦ placeAlong (X := fun _ ↦ α)
        ((copySites i).trans π.toEmbedding) M) σ τ =
      ∏ i : Fin k, M (fun v ↦ σ (π (i, v))) (fun v ↦ τ (π (i, v))) := by
  apply joint_disjoint_apply (fun i ↦ (copySites i).trans π.toEmbedding) (fun _ ↦ M)
  · exact fun _ _ hij _ _ he ↦ hij (congrArg Prod.fst (π.injective he))
  · intro w
    obtain ⟨⟨i, x⟩, rfl⟩ := π.surjective w
    exact ⟨i, x, rfl⟩

end TNLean.PEPS.CommutingTorus
