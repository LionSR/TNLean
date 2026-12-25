/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Uncle.UncleTrialLocalization
import TNLean.MPS.ParentHamiltonian.Uncle.UncleTrialEnergy

/-!
# Pinned-wall endpoint residuals

Cutting a moving-wall interval into two pieces writes a five-segment trial as the sum of
two five-segment trials, one for each piece that may carry the wall. At an endpoint of a
moving interval one piece is the endpoint site itself. In the other summand the endpoint
bond lies inside a single segment, so the local uncle projector annihilates it, and only the
trial with the wall pinned to the endpoint site remains.

Source: arXiv:1210.6613, proof of Lemma lowenergystates, lines 1289–1296.
No norm growth or asymptotic energy estimate is supplied as a premise.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators InnerProductSpace

namespace MPSTensor

open ManyBody.Interaction (translationInvariant)

variable {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}

omit [DecidableEq α] [Fintype α] in
/-- Cutting the first moving interval at an interior point: the wall lies either in the
right piece or in the left piece.
Source: arXiv:1210.6613, phiN-def, lines 1196–1224. -/
theorem uncleTwoWallTrial_cast_split_first [Finite α]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) {p r q s t p' q' T : ℕ} (r₁ r₂ : ℕ)
    (hr : r = r₁ + r₂) (h : p + r + q + s + t = T) (h₁ : p' + r₂ + q + s + t = T)
    (h₂ : p + r₁ + q' + s + t = T) (σ : Fin T → α) :
    uncleTwoWallTrial A B R L p r q s t (σ ∘ Fin.cast h) =
      uncleTwoWallTrial A B R L p' r₂ q s t (σ ∘ Fin.cast h₁) +
        uncleTwoWallTrial A B R L p r₁ q' s t (σ ∘ Fin.cast h₂) := by
  subst hr
  obtain rfl : p' = p + r₁ := by omega
  obtain rfl : q' = r₂ + q := by omega
  simp only [uncleTwoWallTrial_cast_apply_segments, uncleConfigSegment_add,
    uncleTwoWallCoefficient, uncleDomainWallWord_append, Kraus.evalWord_append,
    Nat.zero_add, ← Nat.add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
    Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- Cutting the second moving interval at an interior point: the wall lies either in the
right piece or in the left piece.
Source: arXiv:1210.6613, phiN-def, lines 1196–1224. -/
theorem uncleTwoWallTrial_cast_split_second [Finite α]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) {p r q s t q' t' T : ℕ} (s₁ s₂ : ℕ)
    (hs : s = s₁ + s₂) (h : p + r + q + s + t = T) (h₁ : p + r + q' + s₂ + t = T)
    (h₂ : p + r + q + s₁ + t' = T) (σ : Fin T → α) :
    uncleTwoWallTrial A B R L p r q s t (σ ∘ Fin.cast h) =
      uncleTwoWallTrial A B R L p r q' s₂ t (σ ∘ Fin.cast h₁) +
        uncleTwoWallTrial A B R L p r q s₁ t' (σ ∘ Fin.cast h₂) := by
  subst hs
  obtain rfl : q' = q + s₁ := by omega
  obtain rfl : t' = s₂ + t := by omega
  simp only [uncleTwoWallTrial_cast_apply_segments, uncleConfigSegment_add,
    uncleTwoWallCoefficient, uncleDomainWallWord_append, Kraus.evalWord_append,
    ← Nat.add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]

/-- The four actual globally pinned trials, on the original source chain.
Their five segment lengths place the fixed wall at the indicated physical
endpoint; every cast is the proved source length equality.
Source: arXiv:1210.6613, proof of Lemma lowenergystates, lines 1289–1296. -/
def uncleTrialPinnedGlobalState
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (N : ℕ) (hN : 0 < N) (i : Fin (6 * N + 1)) :
    EuclideanSpace ℂ (Fin (6 * N + 1) → α) :=
  if i.val = N - 1 then
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm fun σ ↦
      uncleTwoWallTrial A B R L N 1 (3 * N - 1) (N + 1) N
        (σ ∘ Fin.cast (by omega))
  else if i.val = 2 * N then
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm fun σ ↦
      uncleTwoWallTrial A B R L (2 * N) 1 (2 * N - 1) (N + 1) N
        (σ ∘ Fin.cast (by omega))
  else if i.val = 4 * N - 1 then
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm fun σ ↦
      uncleTwoWallTrial A B R L N (N + 1) (2 * N - 1) 1 (2 * N)
        (σ ∘ Fin.cast (by omega))
  else if i.val = 5 * N then
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm fun σ ↦
      uncleTwoWallTrial A B R L N (N + 1) (3 * N - 1) 1 N
        (σ ∘ Fin.cast (by omega))
  else 0

omit [DecidableEq α] [Fintype α] in
/-- At an endpoint bond the source trial is the pinned trial plus a five-segment trial having
that bond inside one of its segments. -/
private theorem uncleTwoWallTrialSource_eq_pinned_add [Finite α]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (N : ℕ) (hN : 0 < N) (i : Fin (6 * N + 1)) (hi : i ∈ uncleTrialEndpointBonds N hN) :
    ∃ (p r q s t : ℕ) (h : p + r + q + s + t = 6 * N + 1),
      (i.val + 2 ≤ p ∨ (p ≤ i.val ∧ i.val + 2 ≤ p + r) ∨
        (p + r ≤ i.val ∧ i.val + 2 ≤ p + r + q) ∨
        (p + r + q ≤ i.val ∧ i.val + 2 ≤ p + r + q + s) ∨ p + r + q + s ≤ i.val) ∧
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm (uncleTwoWallTrialSource A B R L N) =
        uncleTrialPinnedGlobalState A B R L N hN i +
          (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
            (fun σ ↦ uncleTwoWallTrial A B R L p r q s t (σ ∘ Fin.cast h)) := by
  have h01 : 2 * N ≠ N - 1 := by omega
  have h02 : 4 * N - 1 ≠ N - 1 := by omega
  have h12 : 4 * N - 1 ≠ 2 * N := by omega
  have h03 : 5 * N ≠ N - 1 := by omega
  have h13 : 5 * N ≠ 2 * N := by omega
  have h23 : 5 * N ≠ 4 * N - 1 := by omega
  rw [funext (uncleTwoWallTrialSource_cast_apply A B R L N hN)]
  rcases (mem_uncleTrialEndpointBonds_iff N hN i).mp hi with rfl | rfl | rfl | rfl
  · refine ⟨N + 1, N, 2 * N - 1, N + 1, N, by omega, by simp only; omega, ?_⟩
    simp only [uncleTrialPinnedGlobalState, ite_true]
    ext σ
    exact (uncleTwoWallTrial_cast_split_first A B R L 1 N (by omega) _ (by omega) (by omega)
      σ).trans (add_comm _ _)
  · refine ⟨N, N, 2 * N, N + 1, N, by omega, by simp only; omega, ?_⟩
    simp only [uncleTrialPinnedGlobalState, ite_true, h01, ite_false]
    ext σ
    exact uncleTwoWallTrial_cast_split_first A B R L N 1 rfl _ (by omega) (by omega) σ
  · refine ⟨N, N + 1, 2 * N, N, N, by omega, by simp only; omega, ?_⟩
    simp only [uncleTrialPinnedGlobalState, ite_true, h02, h12, ite_false]
    ext σ
    exact (uncleTwoWallTrial_cast_split_second A B R L 1 N (by omega) _ (by omega) (by omega)
      σ).trans (add_comm _ _)
  · refine ⟨N, N + 1, 2 * N - 1, N, N + 1, by omega, by simp only; omega, ?_⟩
    simp only [uncleTrialPinnedGlobalState, ite_true, h03, h13, h23, ite_false]
    ext σ
    exact uncleTwoWallTrial_cast_split_second A B R L N 1 rfl _ (by omega) (by omega) σ

/-- At each endpoint bond the local projector sees only the trial whose wall is pinned to the
endpoint site. Source: arXiv:1210.6613, proof of Lemma lowenergystates, lines 1289–1296. -/
theorem uncleInteraction_trial_eq_pinnedGlobalState
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (N : ℕ) (hN : 0 < N) (i : Fin (6 * N + 1))
    (hi : i ∈ uncleTrialEndpointBonds N hN) (τ : Fin (6 * N + 1) → α) :
    Matrix.toEuclideanLin (uncleInteraction A B R L) (LinearMap.withLpMap 2 (cyclicRestrictₗ 2 i τ)
        ((WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
          (uncleTwoWallTrialSource A B R L N))) =
      Matrix.toEuclideanLin (uncleInteraction A B R L)
        (LinearMap.withLpMap 2 (cyclicRestrictₗ 2 i τ)
          (uncleTrialPinnedGlobalState A B R L N hN i)) := by
  obtain ⟨p, r, q, s, t, h, hseg, heq⟩ :=
    uncleTwoWallTrialSource_eq_pinned_add A B R L N hN i hi
  have hbound : i.val + 2 ≤ 6 * N + 1 := by
    have := (mem_uncleTrialEndpointBonds_iff N hN i).mp hi
    simp only [Fin.ext_iff] at this
    omega
  have hzero := uncleInteraction_twoWallTrial_contiguous_eq_zero A B R L h i.val hbound hseg τ
  rw [← cyclicRestrictₗ_eq_contiguousRestrictₗ hbound] at hzero
  rw [heq, map_add, map_add]
  exact add_eq_left.mpr hzero

/-- The trial energy is bounded by the restrictions of the four pinned trials, after removing
the summands with the wall elsewhere.
Source: arXiv:1210.6613, proof of Lemma lowenergystates, lines 1289–1296. -/
theorem re_inner_hamiltonian_uncleInteraction_trial_le_pinned_norms
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (N : ℕ) (hN : 0 < N) :
    let φ := (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
      (uncleTwoWallTrialSource A B R L N)
    (⟪Matrix.toEuclideanLin
        (translationInvariant (6 * N + 1) (uncleInteraction A B R L)).hamiltonian φ, φ⟫_ℂ).re ≤
      (((Fintype.card α ^ 2 : ℕ) : ℝ)⁻¹) * ∑ i ∈ uncleTrialEndpointBonds N hN,
        ∑ τ : (Fin (6 * N + 1) → α), ‖LinearMap.withLpMap 2 (cyclicRestrictₗ 2 i τ)
          (uncleTrialPinnedGlobalState A B R L N hN i)‖ ^ 2 := by
  dsimp only
  rw [re_inner_hamiltonian_uncleInteraction_trial_eq_sum_endpoints A B R L N hN]
  gcongr with i hi τ
  rw [uncleInteraction_trial_eq_pinnedGlobalState A B R L N hN i hi τ]
  exact norm_uncleInteraction_apply_le A B R L _

end MPSTensor
