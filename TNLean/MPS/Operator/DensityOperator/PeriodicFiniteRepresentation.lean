/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.Tensor.VaryingBond.CutRank
import TNLean.MPS.Tensor.VaryingBond.PeriodicCompression
import TNLean.MPS.Tensor.VaryingBond.PeriodicBondPadding
import TNLean.MPS.Tensor.Words.CyclicTraceForcedBond
import Mathlib.Analysis.Complex.Polynomial.Basic
import TNLean.MPS.Tensor.VaryingBond.MinimalCutRepresentation
import TNLean.MPS.Tensor.Words.CyclicRotation

/-!
# Periodic MPS representations of finite cyclic-invariant vectors

At any positive length, a cyclically invariant vector has a periodic
trace-MPS representation whose matrix size is the sum of its Schmidt ranks
at the incoming cuts. The minimal open chain supplies these ranks. Removing
unused bond coordinates in the cyclic construction gives a worst-case
bound of `4 d^⌊N/2⌋` for positive physical dimension.

Exact vector invariance is essential: invariance of the one-dimensional
line, or invariance of its rank-one density matrix, allows a nontrivial
translation eigenphase and does not assert this conclusion.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorems 1 and 3, lines 431--458
and 620--649; the finite-prefix issue in SPWC10, arXiv:0909.5347,
Theorem 5, lines 850--880.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

/-- A site-independent tensor representing a cyclically invariant state at the
sum of its Schmidt ranks, one for each incoming open-chain cut. This is an
upper bound on the minimal periodic bond dimension. -/
theorem exists_mpv_eq_of_cyclic_invariant_sum_cutRank {d N : ℕ} (hN : 0 < N)
    (ψ : (Fin N → Fin d) → ℂ)
    (hTI : ∀ (s : Fin N) (σ : Fin N → Fin d), ψ (fun k ↦ σ (k + s)) = ψ σ) :
    ∃ A : MPSTensor d (∑ k : Fin N, ManyBody.cutRank (ManyBody.interval N 0 k) ψ),
      ∀ σ, mpv A σ = ψ σ := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  by_cases hψ : ψ = 0
  · exact ⟨0, fun σ ↦ by simp [mpv_eq, coeff_eq, List.ofFn_succ, hψ]⟩
  have : NeZero d := ⟨by
    rintro rfl
    exact hψ (funext fun σ ↦ Fin.elim0 (σ 0))⟩
  obtain ⟨B, hB, hr, -, -⟩ := OBCChainTensor.exists_coeff_eq_of_cutRank_le hψ
    (fun k ↦ MPSPreparation.cutRank_le_pow_half ψ k.val)
  have hBTI : B.IsTranslationInvariantState := by
    intro s σ
    simp only [hB]
    exact hTI s σ
  have hdim : ∑ k : Fin (n + 1), B.bondDim k.castSucc =
      ∑ k : Fin (n + 1), ManyBody.cutRank (ManyBody.interval (n + 1) 0 k) ψ :=
    Finset.sum_congr rfl fun k _ ↦ hr k.castSucc
  rw [← hdim]
  obtain ⟨A, hA⟩ := B.exists_site_independent_tensor_sum_bondDim hBTI
  exact ⟨A, fun σ ↦ (hA σ).trans (congrFun hB σ)⟩

/-- The dimension obtained by bounding each Schmidt rank by the smaller
configuration space across the cut. A one-letter alphabet only needs one
coordinate at positive length. -/
def cyclicBondBound (d N : ℕ) : ℕ :=
  if d = 1 then min N 1 else ∑ k ∈ Finset.range N, d ^ min k (N - k)

theorem cyclicBondBound_mono {d : ℕ} (hd : 0 < d) : Monotone (cyclicBondBound d) := by
  intro m n hmn
  unfold cyclicBondBound
  split
  · exact min_le_min_right _ hmn
  · apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
    exact Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_right hd
      (min_le_min_left _ (Nat.sub_le_sub_right hmn k))

private lemma cyclicBondBound_add_two {d : ℕ} (hd : d ≠ 1) (n : ℕ) :
    cyclicBondBound d (n + 2) = d * cyclicBondBound d n + d + 1 := by
  simp only [cyclicBondBound, ite_eq_right hd]
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [show min (k + 1) (n + 2 - (k + 1)) = min k (n - k) + 1 by omega, pow_succ']
    · rw [show min (n + 1) (n + 2 - (n + 1)) = 1 by omega, pow_one]

/-- Closed form for the sum-of-cuts bound, valid for even and odd lengths.
It obeys `B(n+2) = d B(n) + d + 1`. -/
theorem cyclicBondBound_geometric {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    (d - 1) * cyclicBondBound d N + (d + 1) = d ^ (N / 2 + 1) + d ^ ((N + 1) / 2) := by
  have hne : d ≠ 1 := by omega
  induction N using Nat.twoStepInduction with
  | zero => simp [cyclicBondBound, hne]
  | one => simp [cyclicBondBound, hne]; omega
  | more n ih _ =>
    rw [cyclicBondBound_add_two hne,
      show (n + 2) / 2 + 1 = n / 2 + 1 + 1 by omega,
      show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega,
      pow_succ' d (n / 2 + 1), pow_succ' d ((n + 1) / 2), ← mul_add, ← ih]
    generalize cyclicBondBound d n = b
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 + k - 1 = 1 + k by omega]
    ring

/-- The coefficient of `d^⌊N/2⌋` can be bounded independently of `N`. -/
theorem cyclicBondBound_le_four_mul_pow_half {d : ℕ} (hd : 0 < d) (N : ℕ) :
    cyclicBondBound d N ≤ 4 * d ^ (N / 2) := by
  by_cases he : d = 1
  · simp [he, cyclicBondBound]
  have hd2 : 2 ≤ d := by omega
  have hle : d ^ ((N + 1) / 2) ≤ d ^ (N / 2 + 1) := Nat.pow_le_pow_right hd (by omega)
  have h := cyclicBondBound_geometric hd2 N
  rw [pow_succ'] at hle h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d - 1 by omega)
  calc
    _ ≤ 2 * (d * d ^ (N / 2)) := by omega
    _ ≤ (d - 1) * (4 * d ^ (N / 2)) := by
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

/-- A cyclically invariant vector has a periodic MPS representation at
the sum-of-cuts bound. The construction includes the zero vector. -/
theorem exists_mpv_eq_of_cyclic_invariant {d N : ℕ} (hN : 0 < N)
    (ψ : (Fin N → Fin d) → ℂ)
    (hTI : ∀ (s : Fin N) (σ : Fin N → Fin d), ψ (fun k ↦ σ (k + s)) = ψ σ) :
    ∃ A : MPSTensor d (cyclicBondBound d N), ∀ σ, mpv A σ = ψ σ := by
  by_cases he : d = 1
  · subst d
    rw [cyclicBondBound, ite_eq_left rfl, min_eq_right hN]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ψ 0) hN
    let A : MPSTensor 1 1 := fun _ ↦ Matrix.of (fun _ _ ↦ z)
    refine ⟨A, fun σ ↦ ?_⟩
    rw [mpv_apply_of_bondOne, Subsingleton.elim σ 0]
    change (∏ _ : Fin N, z) = ψ 0
    rw [Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hz]
  obtain ⟨A, hA⟩ := exists_mpv_eq_of_cyclic_invariant_sum_cutRank hN ψ hTI
  have hle : (∑ k : Fin N, ManyBody.cutRank (ManyBody.interval N 0 k) ψ) ≤
      cyclicBondBound d N := by
    rw [cyclicBondBound, ite_eq_right he,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ d ^ min k (N - k))]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases le_total k.val (N - k.val) with hk | hk
    · rw [min_eq_left hk]
      simpa only [min_eq_right k.isLt.le] using MPSPreparation.cutRank_le_pow ψ k.val
    · rw [min_eq_right hk]
      exact MPSPreparation.cutRank_le_pow_sub ψ k.val
  exact ⟨padBond A _, fun σ ↦ (mpv_padBond A hle hN σ).trans (hA σ)⟩

/-- The same construction for a vector in the finite Hilbert space. -/
theorem exists_mpvState_eq_of_cyclic_invariant {d N : ℕ} (hN : 0 < N)
    (ψ : MPVSpace (Fin d) N)
    (hTI : ∀ (s : Fin N) (σ : Fin N → Fin d), ψ (fun k ↦ σ (k + s)) = ψ σ) :
    ∃ A : MPSTensor d (cyclicBondBound d N), mpvState A N = ψ := by
  obtain ⟨A, hA⟩ := exists_mpv_eq_of_cyclic_invariant hN (fun σ ↦ ψ σ) hTI
  exact ⟨A, PiLp.ext fun σ ↦ hA σ⟩

/-- Every periodic trace-MPS vector has exactly zero cyclic momentum.
Source: the periodic trace convention in PGVWC07, lines 400--429. -/
theorem mpvState_cyclic_invariant {d D N : ℕ} (A : MPSTensor d D)
    (s : Fin N) (σ : Fin N → Fin d) :
    mpvState A N (fun k ↦ σ (k + s)) = mpvState A N σ := by
  change mpv A (σ ∘ finCycle s) = mpv A σ
  rw [finCycle_eq_finRotate_iterate]
  exact mpv_comp_finRotate_pow A s.val σ

/-- At positive length, a vector has a periodic trace-MPS
representation exactly when cyclic translation fixes the vector itself.
An invariant line alone is insufficient for this equivalence.
Source: PGVWC07, Theorem 3 and its periodic trace convention,
lines 400--429 and 620--649. -/
theorem exists_mpvState_eq_iff_cyclic_invariant {d N : ℕ} (hN : 0 < N)
    (ψ : MPVSpace (Fin d) N) :
    (∃ (D : ℕ) (A : MPSTensor d D), mpvState A N = ψ) ↔
      ∀ (s : Fin N) (σ : Fin N → Fin d), ψ (fun k ↦ σ (k + s)) = ψ σ := by
  constructor
  · rintro ⟨D, A, rfl⟩
    exact mpvState_cyclic_invariant A
  · intro hTI
    obtain ⟨A, hA⟩ := exists_mpvState_eq_of_cyclic_invariant hN ψ hTI
    exact ⟨_, A, hA⟩

end MPSTensor
