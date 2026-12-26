/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Commuting.Defs
public import TNLean.MPS.ParentHamiltonian.Commuting.LocalSupport
public import TNLean.MPS.Tensor.GroundSpace.CyclicWindow
import TNLean.MPS.ParentHamiltonian.Commuting.OverlapReduction
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Three-site local support and cyclic transport

This file first identifies the three-site MPS ground space with the
intersection of the kernels of its two adjacent length-two parent interactions.
It then transports the commutation of these two interactions to every
translated three-site window of a longer periodic chain.

The chain-length hypothesis is (3 \leq N), matching the (N>2) condition in
arXiv:1606.00608, Theorem 3.10 and the local relation
\([\tau_1(P_2),P_2]=0\) in Definition 3.9.

## Main statements

* `adjacent_parentRingInteraction_term_eq_zero_iff_mem_groundSpace_succ` characterizes the
  \((L+1)\)-site ground space by the two adjacent length-\(L\) kernels.
* `groundSpace_three_eq_adjacent_twoSite_parent_kernels` gives the three-site
  specialization for the canonical two-site parent interaction.
* `parentRingInteraction_term_adjacent_twoSite_commute_of_threeSite_zero_one_commute` transports
  the three-site commutator to every translated three-site window.

## References

* arXiv:2011.12127, Section IV.C.
* arXiv:1606.00608, Definition 3.9 and Appendix D, Definition D.2.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Three-site kernel intersection -/

/-- On an injective MPS tensor, a vector on \(L+1\) sites lies in the local MPS
ground space precisely when both adjacent length-\(L\) parent interactions
annihilate it.

This is the function-space form of the standard MPS intersection property. It
is obtained from the Euclidean-space statement without changing the two local
operators.

Source: arXiv:2011.12127, Section IV.C, lines 2013--2078. -/
theorem adjacent_parentRingInteraction_term_eq_zero_iff_mem_groundSpace_succ
    {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A) {L : ℕ} (hL : 1 < L)
    {v : NSiteSpace α (L + 1)} :
    Matrix.toLin' ((parentRingInteraction A L (L + 1)).term (0 : Fin (L + 1))) v = 0 ∧
        Matrix.toLin' ((parentRingInteraction A L (L + 1)).term (1 : Fin (L + 1))) v = 0 ↔
      v ∈ groundSpace A (L + 1) := by
  have h := parentRingInteraction_term_zero_one_eq_zero_iff_mem_map_groundSpace_succ
    hA hL (v := WithLp.toLp 2 v)
  rw [mem_map_groundSpace_iff, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.toLp_eq_zero,
    WithLp.toLp_eq_zero] at h
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  exact h

omit [DecidableEq α] in
/-- The three-site MPS ground space of an injective tensor is the intersection
of the kernels of the two adjacent canonical two-site parent interactions:
\[
  G_3(A)=\ker(q_2(A)_{AX})\cap\ker(q_2(A)_{XB}).
\]

This is the three-site specialization of the MPS intersection property, written
in the local-support notation of arXiv:1606.00608, Definition D.2.

Source: arXiv:1606.00608, Definition D.2, lines 2205--2218;
arXiv:2011.12127, Section IV.C, lines 2013--2078. -/
theorem groundSpace_three_eq_adjacent_twoSite_parent_kernels
    {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A) :
    groundSpace A 3 =
      LinearMap.ker (leftPairLift (parentInteraction A 2)) ⊓
        LinearMap.ker (rightPairLift (parentInteraction A 2)) := by
  classical
  ext v
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  rw [← term_two_three_zero_eq_leftPairLift_parentInteraction]
  rw [← term_two_three_one_eq_rightPairLift_parentInteraction]
  exact (adjacent_parentRingInteraction_term_eq_zero_iff_mem_groundSpace_succ
    hA (by omega : 1 < 2)).symm

/-! ### Two-site terms inside a three-site window -/

/-- On a ring of at least three sites, the two-site term at site `i + j`, for `j = 0, 1`, is the
term at site `j` of the three-site ring placed on the window `(i, i + 1, i + 2)`. -/
private theorem translationInvariant_term_two_eq_placeAlong_three
    (h : Matrix (Fin 2 → α) (Fin 2 → α) ℂ) {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : Fin N) (j : Fin 2) :
    (ManyBody.Interaction.translationInvariant N h).term (cyclicForwardSite i j) =
      ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.ringWindow hN i)
        ((ManyBody.Interaction.translationInvariant 3 h).term j.castSucc) := by
  have hw : (ManyBody.ringWindow (by omega : 2 ≤ 3) j.castSucc).trans (ManyBody.ringWindow hN i) =
      ManyBody.ringWindow (by omega : 2 ≤ N) (cyclicForwardSite i j) := by
    ext u
    have hu : (j.val + u.val) % 3 = j.val + u.val := Nat.mod_eq_of_lt (by omega)
    simp [cyclicForwardSite, Fin.add_def, hu, Nat.add_assoc]
  rw [ManyBody.Interaction.translationInvariant_term_of_le _ (by omega : 2 ≤ N),
    ManyBody.Interaction.translationInvariant_term_of_le _ (by omega : 2 ≤ 3), ← hw]
  exact (ManyBody.placeAlong_placeAlong (X := fun _ ↦ α) _ _ h).symm

/-- Restriction to a cyclic window intertwines an operator placed on the window with the
operator. -/
private theorem cyclicRestrictₗ_placeAlong_mulVec {L N : ℕ} [NeZero N] (hL : L ≤ N) (i : Fin N)
    (τ : Fin N → α) (K : Matrix (Fin L → α) (Fin L → α) ℂ) (ψ : NSiteSpace α N) :
    cyclicRestrictₗ L i τ (ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.ringWindow hL i) K *ᵥ ψ) =
      K *ᵥ cyclicRestrictₗ L i τ ψ := by
  funext σ
  rw [cyclicRestrictₗ_apply, ManyBody.placeAlong_mulVec_apply_of _ _ ψ _ (replaceWindow L i τ)
    (replaceWindow_ringWindow hL i τ) fun a v hv ↦
      (replaceWindow_of_forall_ringWindow_ne hL i τ a hv).trans
        (replaceWindow_of_forall_ringWindow_ne hL i τ σ hv).symm,
    funext (replaceWindow_ringWindow hL i τ σ)]
  rfl

/-! ### Restriction intertwiners -/

/-- Restriction to the three-site window beginning at (i) intertwines the
length-two term at (i) with the term at site (0) of the three-site chain.

This is the left-face transport for the local relation
\([\tau_1(P_2),P_2]=0\) in arXiv:1606.00608, Definition 3.9, source lines
517--524. -/
theorem cyclicRestrictₗ_three_parentRingInteraction_term_left
    {A : MPTensor α (Fin D)} {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : Fin N) (τ : (Fin N → α))
    (ψ : NSiteSpace α N) :
    cyclicRestrictₗ 3 i τ (Matrix.toLin' ((parentRingInteraction A 2 N).term i) ψ) =
      Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3))
        (cyclicRestrictₗ 3 i τ ψ) := by
  have h := translationInvariant_term_two_eq_placeAlong_three
    (LinearMap.toMatrix' (parentInteraction A 2)) hN i 0
  rw [Fin.val_zero, cyclicForwardSite_zero] at h
  rw [h]
  exact cyclicRestrictₗ_placeAlong_mulVec hN i τ _ ψ

/-- Restriction to the three-site window beginning at (i) intertwines the
length-two term at (i+1) with the term at site (1) of the three-site chain.

This is the right-face transport for the local relation
\([\tau_1(P_2),P_2]=0\) in arXiv:1606.00608, Definition 3.9, source lines
517--524. -/
theorem cyclicRestrictₗ_three_parentRingInteraction_term_right
    {A : MPTensor α (Fin D)} {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : Fin N) (τ : (Fin N → α))
    (ψ : NSiteSpace α N) :
    cyclicRestrictₗ 3 i τ
        (Matrix.toLin' ((parentRingInteraction A 2 N).term (cyclicForwardSite i 1)) ψ) =
      Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3))
        (cyclicRestrictₗ 3 i τ ψ) := by
  have h := translationInvariant_term_two_eq_placeAlong_three
    (LinearMap.toMatrix' (parentInteraction A 2)) hN i 1
  rw [Fin.val_one] at h
  rw [h]
  exact cyclicRestrictₗ_placeAlong_mulVec hN i τ _ ψ

/-! ### Transport of the commutator -/

/-- Commutation of the two adjacent length-two parent interactions on the
three-site chain implies commutation of every adjacent translated pair on every
periodic chain of length (N>2).

This is the finite-chain transport of the source relation
\([\tau_1(P_2),P_2]=0\) from arXiv:1606.00608, Definition 3.9, source lines
517--524.  The bound (3\leq N) is exactly the (N>2) range in Theorem 3.10,
source lines 534--540.  No assertion is made for (N=2), where the two cyclic
windows traverse the same pair of sites in opposite orders. -/
theorem parentRingInteraction_term_adjacent_twoSite_commute_of_threeSite_zero_one_commute
    {A : MPTensor α (Fin D)}
    (h₃ :
      Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) *
          Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
        Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) *
            Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)))
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : Fin N) :
    Matrix.toLin' ((parentRingInteraction A 2 N).term i) *
        Matrix.toLin' ((parentRingInteraction A 2 N).term (cyclicForwardSite i 1)) =
      Matrix.toLin' ((parentRingInteraction A 2 N).term (cyclicForwardSite i 1)) *
          Matrix.toLin' ((parentRingInteraction A 2 N).term i) := by
  have h0 := translationInvariant_term_two_eq_placeAlong_three
    (LinearMap.toMatrix' (parentInteraction A 2)) hN i 0
  have h1 := translationInvariant_term_two_eq_placeAlong_three
    (LinearMap.toMatrix' (parentInteraction A 2)) hN i 1
  rw [Fin.val_zero, cyclicForwardSite_zero] at h0
  rw [Fin.val_one] at h1
  simp only [Matrix.toLin'_apply', Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul] at h₃ ⊢
  rw [h0, h1, ← ManyBody.placeAlong_mul, ← ManyBody.placeAlong_mul]
  exact congrArg (fun K ↦ Matrix.mulVecLin (ManyBody.placeAlong (X := fun _ ↦ α) _ K))
    (Matrix.toLin'.injective h₃)

/-- If the two placements of the two-site parent interaction on three sites commute, then the
translated two-site parent interactions commute on every periodic chain of length greater
than two.

Source: arXiv:1606.00608, Definition 3.9, lines 517--524, and Theorem 3.10, lines 534--540. -/
theorem isNNCPH_of_hasOverlappingTwoSiteCommutation {A : MPTensor α (Fin D)}
    (h : HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2))
    {N : ℕ} (hN : 2 < N) : IsNNCPH A N :=
  have := NeZero.of_gt hN
  isNNCPH_of_adjacent_twoSite_commute hN.le <|
    parentRingInteraction_term_adjacent_twoSite_commute_of_threeSite_zero_one_commute
      (term_two_three_zero_one_commute_of_overlapping_two_site_commutation A h) hN

end MPSTensor
