/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Exterior
import QICLean.ManyBody.Entropy.ConditionalTwoFamilies
import QICLean.ManyBody.Entropy.RegionEntropyInequalities

/-!
# Restoring the sites near the tips

Restoring a site costs at most twice its log dimension in mutual
information. Below the starting scale there are boundedly many
such sites, independently of either region's size.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}


variable {q R : ℕ} {J Δ : ℝ} {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}

/-- Entropy cost to restore all centers below scale `s`. -/
theorem restore (g : Profile h k D) (hs : 1 ≤ s) (hd : Disjoint U E)
    (hq : 1 ≤ q) (hu : ‖Ω‖ = 1) :
    regionMutualInformation Ω U E ≤ regionMutualInformation Ω (retained h s U) E +
      2 * (volume k D * s ^ 2 * Real.log q) := by
  classical
  let B := retained h s U
  let G := U \ B
  have hG : (G.card : ℝ) ≤ volume k D * s ^ 2 := by
    apply g.count hs
    intro x hx
    obtain ⟨hx, hb⟩ := Finset.mem_sdiff.mp hx
    exact le_of_not_ge fun h ↦ hb (Finset.mem_filter.mpr ⟨hx, h⟩)
  have hGB : Disjoint G B := Finset.sdiff_disjoint
  have hd' : Disjoint G (B ∪ E) :=
    Finset.disjoint_union_right.mpr ⟨hGB, hd.mono_left Finset.sdiff_subset⟩
  rw [← sub_le_iff_le_add', information_increment Ω (show B ⊆ U from Finset.filter_subset _ _) E]
  refine (sub_le_self _ (regionMutualInformation_nonneg (fun _ ↦ Fin q) Ω hu G B hGB)).trans
    ((regionMutualInformation_le_two_regionEntropy (fun _ ↦ Fin q) Ω hu G _ hd').trans ?_)
  have hcard : Fintype.card (RegionConfig (fun _ : SquareLatticeVertex m m ↦ Fin q) G) =
      q ^ G.card := by
    change Fintype.card (G → Fin q) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hent := regionEntropy_le_log_card (fun _ ↦ Fin q) hu G
  rw [hcard, Nat.cast_pow, Real.log_pow] at hent
  have hl := Real.log_nonneg (Nat.one_le_cast (α := ℝ) |>.mpr hq)
  exact mul_le_mul_of_nonneg_left (hent.trans (mul_le_mul_of_nonneg_right hG hl)) zero_le_two

/-- Uniform at contact and exponentially small when the lower profile
on the first region is large. The profile can vary with the separation. -/
theorem profile_information (k : ℕ) (D : ℝ) (R : ℕ) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m : ℕ} {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}
      {h : SquareLatticeVertex m m → ℝ} {U E : Finset (SquareLatticeVertex m m)},
      IsRangeSquareGroundState q R J Δ m Ω → Profile h k D → Separated h U E →
      Disjoint U E → ∀ a : ℝ, (∀ x ∈ U, a ≤ h x) →
      regionMutualInformation Ω U E ≤ C * Real.exp (-(c * a)) := by
  obtain ⟨c, hc, s₀, hs₀, ht⟩ := exterior k D R hq hJ hΔ
  let A := 2 * (volume k D * s₀ ^ 2 * Real.log q)
  have hA : 0 ≤ A := by
    have := volume_nonneg k D
    have := Real.log_nonneg (Nat.one_le_cast (α := ℝ) |>.mpr hq)
    unfold A
    positivity
  refine ⟨c, 2 + A * Real.exp (c * s₀), hc, by positivity, ?_⟩
  intro m Ω h U E hΩ g he hd a ha
  by_cases hs : s₀ ≤ a
  · have hret : retained h a U = U := Finset.filter_true_of_mem ha
    have hi := ht a hs hΩ g he
    rw [hret, decay] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.exp_pos _).le)
  · have hsub := restore g (show 1 ≤ s₀ by linarith) hd hq hΩ.norm_eq_one
    refine (hsub.trans (add_le_add_left (ht s₀ le_rfl hΩ g he) A)).trans ?_
    have hle : Real.exp (-(c * s₀)) ≤ Real.exp (-(c * a)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_not_ge hs) hc.le))
    rw [add_mul, mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left hle zero_le_two) ?_
    rw [← Real.exp_add]
    exact le_mul_of_one_le_right hA (Real.one_le_exp (by nlinarith))

end TNLean.PEPS.Approximation.Tips
