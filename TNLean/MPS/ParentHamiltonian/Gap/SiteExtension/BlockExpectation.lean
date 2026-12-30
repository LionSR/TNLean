/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.BlockState
public import QICLean.ManyBody.Sites.Twirl
import QICLean.Analysis.Norm.L2OpNormReindex

/-!
# Conditional expectation after grouping sites

Project results. Normalized partial trace commutes with arbitrary site
blocking. Applying the one-site commutator estimate to the two blocks
formed by a region and its complement costs just one commutator bound.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- An operator on a set of blocks acts only on their union. -/
theorem reindex_blockConfigEquiv_mem_supportedOperators (f : V → W)
    {D : Finset W} {A : Matrix (Config (blockSystem f X)) (Config (blockSystem f X)) ℂ}
    (hA : A ∈ supportedOperators (blockSystem f X) D) :
    reindex (blockConfigEquiv f X) (blockConfigEquiv f X) A ∈
      supportedOperators X (blockPreimage f D) := by
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hA
  rw [reindex_blockConfigEquiv_place]
  exact place_mem_supportedOperators _

omit [Fintype W] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
private theorem cut_unblock (f : V → W) (D : Finset W)
    (x : RegionConfig (blockSystem f X) D) (y : ComplConfig (blockSystem f X) D) :
    blockConfigEquiv f X ((cutEquiv (blockSystem f X) D).symm (x, y)) =
      (cutEquiv X (blockPreimage f D)).symm
        (blockRegionConfigEquiv f X D x, blockComplConfigEquiv f X D y) := by
  funext i
  rw [blockConfigEquiv_apply]
  by_cases hi : f i ∈ D
  · rw [cutEquiv_symm_apply_mem _ _ hi, cutEquiv_symm_apply_mem _ _
      (show i ∈ blockPreimage f D by simpa using hi)]
    rfl
  · rw [cutEquiv_symm_apply_not_mem _ _ hi, cutEquiv_symm_apply_not_mem _ _
      (show i ∉ blockPreimage f D by simpa using hi)]
    rfl

/-- Blocking commutes with normalized partial trace and placement. -/
theorem reindex_blockConfigEquiv_regionExpectation (f : V → W)
    (D : Finset W) (A : Matrix (Config (blockSystem f X)) (Config (blockSystem f X)) ℂ) :
    reindex (blockConfigEquiv f X) (blockConfigEquiv f X) (regionExpectation D A) =
      regionExpectation (blockPreimage f D)
        (reindex (blockConfigEquiv f X) (blockConfigEquiv f X) A) := by
  let e := blockConfigEquiv f X
  let r := blockRegionConfigEquiv f X D
  let c := blockComplConfigEquiv f X D
  have hs (x : ℂ) (B : Matrix (Config (blockSystem f X)) (Config (blockSystem f X)) ℂ) :
      reindex e e (x • B) = x • reindex e e B := rfl
  rw [regionExpectation, hs, reindex_blockConfigEquiv_place f, regionExpectation,
    Fintype.card_congr c]
  congr 2
  ext a b
  rw [reindex_apply, submatrix_apply, of_apply, of_apply, ← c.sum_comp]
  refine sum_congr rfl fun y _ ↦ ?_
  change A _ _ = A (e.symm _) (e.symm _)
  have he (a) : e.symm ((cutEquiv X (blockPreimage f D)).symm (a, c y)) =
      (cutEquiv (blockSystem f X) D).symm (r.symm a, y) := by
    rw [Equiv.symm_apply_eq]
    have h : e ((cutEquiv (blockSystem f X) D).symm (r.symm a, y)) =
        (cutEquiv X (blockPreimage f D)).symm (r (r.symm a), c y) :=
      cut_unblock f D (r.symm a) y
    rw [h, Equiv.apply_symm_apply]
  rw [he, he]

/-- A single bound for all unitaries on the complement controls localization,
with no factor for the number of sites or local dimension. -/
theorem norm_sub_regionExpectation_le_of_complement (D : Finset V)
    (A : Matrix (Config X) (Config X) ℂ) {ε : ℝ}
    (h : ∀ U ∈ supportedOperators X Dᶜ,
      U ∈ unitary (Matrix (Config X) (Config X) ℂ) → ‖A * U - U * A‖ ≤ ε) :
    ‖A - regionExpectation D A‖ ≤ ε := by
  let f := fun i : V ↦ decide (i ∉ D)
  let e := blockConfigEquiv f X
  let B := reindex e.symm e.symm A
  have hb : reindex e e B = A := (reindex e e).apply_symm_apply A
  have hd : blockPreimage f {false} = D := by ext; simp [f]
  have hc : blockPreimage f {true} = Dᶜ := by ext; simp [f]
  have he : reindex e e (regionExpectation {false} B) = regionExpectation D A := by
    rw [reindex_blockConfigEquiv_regionExpectation f, hb, hd]
  have hn : ‖A - regionExpectation D A‖ = ‖B - regionExpectation {false} B‖ := by
    rw [← l2_opNorm_reindex e e (B - regionExpectation {false} B), ← he, ← hb]
    rfl
  rw [hn, ← show ∑ _i ∈ ({false} : Finset Bool)ᶜ, ε = ε by
    rw [show ({false} : Finset Bool)ᶜ = {true} by ext b; cases b <;> simp, sum_singleton]]
  refine norm_sub_regionExpectation_le _ _ _ ?_
  intro i hi U hU hunit
  have htrue : i = true := by cases i <;> simp_all only [mem_singleton, not_true_eq_false]
  subst i
  have hu := reindex_blockConfigEquiv_mem_supportedOperators f hU
  rw [hc] at hu
  have hv : reindex e e U ∈ unitary (Matrix (Config X) (Config X) ℂ) := by
    rw [← Matrix.unitaryGroup, mem_unitaryGroup_iff', star_eq_conjTranspose,
      conjTranspose_reindex, ← reindex_mul, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hunit, reindex_apply]
    simp
  rw [← l2_opNorm_reindex e e (B * U - U * B)]
  change ‖reindex e e (B * U) - reindex e e (U * B)‖ ≤ ε
  rw [reindex_mul, reindex_mul, hb]
  exact h _ hu hv

end ManyBody
