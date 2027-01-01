/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Partial

/-!
# Joining several copies at a movable cut

Leave every row coordinate unchanged. To compare one placement
with another, move only the copy labels between the two cuts.
Labels in the collar of the origin stay fixed.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {I : Type} [Fintype I] [DecidableEq I]
  {n H b c q : ℕ} [NeZero n] [NeZero H] {μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q)}

/-- Permute the copies on the columns from `c` through `n-1`. -/
def joinAt (π : Equiv.Perm I) (n H c : ℕ) [NeZero n] [NeZero H] :
    Equiv.Perm (I × TorusVertex n H) :=
  partialPerm π (Finset.univ.filter fun z ↦ c ≤ z.1.val)

omit [Fintype I] [DecidableEq I] in
theorem joinAt_apply (π : Equiv.Perm I) (z : I × TorusVertex n H) :
    joinAt π n H c z = (if c ≤ z.2.1.val then π z.1 else z.1, z.2) := by
  simp [joinAt, partialPerm]

omit [Fintype I] [DecidableEq I] in
theorem position_fixed (π : Equiv.Perm I) (hc : 2 * b ≤ c) (hc' : c + 3 * b ≤ n)
    {z : I × TorusVertex n H} (hz : z.2 ∈ gapSites n H (2 * b)) :
    (joinAt π n H c * (joinAt π n H (2 * b))⁻¹) z = z := by
  let y := (joinAt π n H (2 * b))⁻¹ z
  have he : joinAt π n H (2 * b) y = z := Equiv.apply_symm_apply _ _
  have hy := congrArg Prod.snd he
  change y.2 = z.2 at hy
  change joinAt π n H c y = z
  refine Eq.trans ?_ he
  rw [joinAt_apply, joinAt_apply, hy]
  rw [mem_gapSites] at hz
  split_ifs <;> first | rfl | omega

theorem joined_error (π : Equiv.Perm I) (hc : c + b ≤ n)
    (hΩ : ‖Ω‖ = 1) (hi : BandBound Ω b μ) :
    let E := across I (arms n n H b c)
    traceNorm (regionState (move (joinAt π n H c) (copies I Ω)) E -
      regionState (copies I Ω) E) ≤ 2 * √(2 * (Fintype.card I * μ)) := by
  intro E
  have h := hi.arms hc (E := back n n H b c) (fun i hi ↦ by simp at hi; omega)
  refine partial_error π hΩ ?_ ?_ h
  · rw [Finset.disjoint_left]
    intro i h₁ h₂
    simp only [mem_front, Finset.mem_filter] at *
    omega
  · intro i h₁
    rw [mem_back] at h₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

theorem joined_information (I : Type) [Fintype I] [DecidableEq I] (hb : 8 * b ≤ n)
    (hΩ : ‖Ω‖ = 1) (hi : BandBound Ω b μ) :
    regionMutualInformation (copies I Ω) (across I (gapSites n H b))
      (across I (gapSites n H b) ∪ across I (shoulders n H b))ᶜ ≤ Fintype.card I * μ := by
  rw [← across_union, ← across_compl, copies_information I hΩ]
  exact mul_le_mul_of_nonneg_left (hi.gap (by omega)) (Nat.cast_nonneg _)

end TNLean.PEPS.TorusExtension
