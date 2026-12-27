/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Labels

/-!
# An interval between two prescribed exterior labels

Overwrite the prefix and then the suffix. Only the middle coordinates of
the original configuration remain. This gives the exterior factor in the
sector decomposition in the actual basis of the cut.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody

namespace TNLean.MPS.AreaLaw.FilteredWires.Schmidt

variable {L q : ℕ} {D F : Finset (Fin L)}

local notation "cfg" => (Fin L → Fin q)
local notation "X" => (fun _ : Fin L ↦ Fin q)

/-- Replace the prefix or suffix, preserving all other coordinates. -/
def putIn (D : Finset (Fin L)) (σ : cfg) (a : In q D) :=
  (cutEquiv X D).symm (a, (cutEquiv X D σ).2)

def putOut (D : Finset (Fin L)) (σ : cfg) (a : Out q D) :=
  (cutEquiv X D).symm ((cutEquiv X D σ).1, a)

private theorem unchanged (h : D ⊆ F) (σ : cfg) (a : In q D) :
    (cutEquiv X F (putIn D σ a)).2 = (cutEquiv X F σ).2 := by
  refine cutEquiv_snd_eq_iff.mpr fun i hi ↦ ?_
  exact cutEquiv_symm_apply_not_mem _ _ (fun h' ↦ hi (h h'))

private theorem overwrite {σ τ : cfg} (h : ∀ i ∈ F, i ∉ D → σ i = τ i)
    (a : In q D) (z : Out q F) :
    putOut F (putIn D σ a) z = putOut F (putIn D τ a) z := by
  have he : (cutEquiv X F (putIn D σ a)).1 = (cutEquiv X F (putIn D τ a)).1 := by
    refine cutEquiv_fst_eq_iff.mpr fun i hi ↦ ?_
    unfold putIn
    by_cases hd : i ∈ D
    · rw [cutEquiv_symm_apply_mem _ _ hd, cutEquiv_symm_apply_mem _ _ hd]
    · rw [cutEquiv_symm_apply_not_mem _ _ hd, cutEquiv_symm_apply_not_mem _ _ hd]
      exact h i hi hd
  rw [putOut, putOut, he]

variable (Ω : WireSpace L q)

private theorem near_apply (u : In q D) (v : WireSpace L q) (σ : cfg) :
    (label Ω D u).near v σ = basis Ω D u (cutEquiv X D σ).1 *
      ∑ a, star (basis Ω D u a) * v (putIn D σ a) := by
  change (place D (proj (basis Ω D u)) *ᵥ v.ofLp) σ = _
  rw [place_mulVec_apply, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private theorem far_apply (u : In q D) :
    ∃ r s : Out q D → ℂ, ∀ (v : WireSpace L q) (σ : cfg),
      (label Ω D u).far v σ = r (cutEquiv X D σ).2 * ∑ a, s a * v (putOut D σ a) := by
  obtain ⟨r, s, he⟩ := mirror_shape (cutMatrix D Ω.ofLp) (basis Ω D u) (prob Ω D u)
  refine ⟨r, s, fun v σ ↦ ?_⟩
  change (right D (mirror _ _ _) *ᵥ v.ofLp) σ = _
  rw [he, ← cutMatrix_cutEquiv (D := D) (right D (vecMulVec r s) *ᵥ v.ofLp) σ,
    cut_right, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [transpose_apply, vecMulVec_apply, cutMatrix_apply, putOut]
  ring

variable {m n : Type*}

/-- The coordinate convention for a single wire through the region. Sites
in `F ∖ D` depend only on the interior coordinate. The others depend only
on the exterior coordinate. -/
def Across (e : m × n → cfg) (D F : Finset (Fin L)) : Prop :=
  (∀ x x' y i, i ∈ D ∨ i ∉ F → e (x, y) i = e (x', y) i) ∧
  ∀ x y y' i, i ∈ F → i ∉ D → e (x, y) i = e (x, y') i

/-- Two selected labels fix a common exterior vector, for every input to
the joint projector, including sectors of weight zero. -/
theorem exterior {e : m × n → cfg} (h : D ⊆ F) (hc : Across e D F)
    (u : In q D) (v : In q F) :
    ∃ b : n → ℂ, ∀ ψ : WireSpace L q, ∃ c : m → ℂ,
      ∀ x y, (label Ω D u).near ((label Ω F v).far ψ) (e (x, y)) = c x * b y := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨0, fun _ ↦ ⟨0, fun x ↦ isEmptyElim x⟩⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, fun _ ↦ ⟨0, fun _ y ↦ isEmptyElim y⟩⟩
  obtain ⟨x₀⟩ := hm
  obtain ⟨y₀⟩ := hn
  obtain ⟨r, s, hr⟩ := far_apply Ω v
  refine ⟨fun y ↦ basis Ω D u (cutEquiv X D (e (x₀, y))).1 * r (cutEquiv X F (e (x₀, y))).2,
    fun ψ ↦ ⟨fun x ↦ ∑ a, star (basis Ω D u a) *
      ∑ z, s z * ψ (putOut F (putIn D (e (x, y₀)) a) z), fun x y ↦ ?_⟩⟩
  have hl : (cutEquiv X D (e (x, y))).1 = (cutEquiv X D (e (x₀, y))).1 :=
    cutEquiv_fst_eq_iff.mpr fun i hi ↦ hc.1 _ _ _ _ (Or.inl hi)
  have hu : (cutEquiv X F (e (x, y))).2 = (cutEquiv X F (e (x₀, y))).2 :=
    cutEquiv_snd_eq_iff.mpr fun i hi ↦ hc.1 _ _ _ _ (Or.inr hi)
  rw [near_apply, hl, mul_sum, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [hr, unchanged h, hu]
  simp_rw [overwrite (hc.2 x y y₀)]
  ring

end TNLean.MPS.AreaLaw.FilteredWires.Schmidt

end
