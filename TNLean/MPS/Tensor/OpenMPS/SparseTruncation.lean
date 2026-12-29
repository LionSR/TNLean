/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.SequentialTruncation
import TNLean.MPS.Tensor.OpenMPS.CutMatrixGrowth
import TNLean.MPS.Tensor.VaryingBond.OpenMPSRank
import TNLean.Algebra.ResidueCover
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Sequential truncation on selected cuts

A bond-rank bound at one cut controls every cut at distance at most `b`
at cost `q^b`. Truncating only one residue class modulo `2b+1` thus
suffices. Choose the class of least total discarded mass. The resulting
bound divides the usual sum of Schmidt tails at rank `K` by `2b+1`,
at output bond dimension `q^b K`. This is useful when the Schmidt tail
decreases slowly. The cuts near either end can be omitted altogether.

Project refinement of the one-dimensional note, `part2a_mps_information.tex`,
prop:VC, lines 39–62, and Hastings, arXiv:0705.2024v4, lines 505–557.
-/

@[expose] public section

open ManyBody (interval cutMatrix)
open Matrix Finset
open scoped InnerProductSpace ComplexOrder

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- Rank-`K` leading projections on the cuts in `S` and identities
elsewhere. -/
noncomputable def selectedProjections (ψ : EuclideanSpace ℂ (Fin L → Fin q))
    (S : Finset ℕ) (K : ℕ) (j : ℕ) : LeftBlockMatrix L q j :=
  if j ∈ S then
    (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q)
      (interval L 0 j) ψ).leadingEigenprojection K
  else 1

/-- The actual reverse-order product on the selected cuts. -/
noncomputable def selectedTruncation (ψ : EuclideanSpace ℂ (Fin L → Fin q))
    (S : Finset ℕ) (K : ℕ) : EuclideanSpace ℂ (Fin L → Fin q) :=
  sequentialTruncation (selectedProjections ψ S K) (L - 1) ψ

/-- Discarded Schmidt weight at the cut after `j` sites. -/
noncomputable def discardedWeight (ψ : EuclideanSpace ℂ (Fin L → Fin q)) (K j : ℕ) : ℝ :=
  1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j) ψ).kyFanNorm K

/-- A single ordered product meets every selected rank constraint
and pays only the corresponding discarded weights. -/
theorem selectedTruncation_rank_error (ψ : EuclideanSpace ℂ (Fin L → Fin q)) (hψ : ‖ψ‖ = 1)
    {S : Finset ℕ} (hs : S ⊆ Ico 1 L) (K : ℕ) :
    (∀ j ∈ S, (cutMatrix (interval L 0 j) (selectedTruncation ψ S K)).rank ≤ K) ∧
    ‖selectedTruncation ψ S K - ψ‖ ^ 2 ≤ ∑ j ∈ S, discardedWeight ψ K j := by
  have hspec (k : ℕ) := (ManyBody.regionState_isHermitian
    (X := fun _ ↦ Fin q) (interval L 0 k) ψ).leadingEigenprojection_spec K
  have hp (k : ℕ) : IsStarProjection (selectedProjections ψ S K k) := by
    unfold selectedProjections
    split
    · exact ⟨(hspec k).2.1, isHermitian_iff_isSelfAdjoint.mp (hspec k).1⟩
    · exact IsStarProjection.one _
  constructor
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp (hs hj)
    refine ((sequentialTruncation_prefix_rank_error _ ψ hp).1 j hj₁ hj₂).trans ?_
    rw [selectedProjections, ite_eq_left hj]
    exact (hspec j).2.2.2.1.trans_le (min_le_left _ _)
  · refine (norm_sequentialTruncation_sub_sq_le_sum _ hp ψ).trans_eq ?_
    have he : (Ico 1 L).filter (· ∈ S) = S := by
      ext j; exact mem_filter.trans ⟨And.right, fun hj ↦ ⟨hs hj, hj⟩⟩
    conv_rhs => rw [← he, sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold selectedProjections
    split
    · refine (hspec j).2.2.2.2.2.trans ?_
      rw [ManyBody.trace_regionState_eq_one hψ, Complex.one_re]
      rfl
    · simp

/-- Propagate a rank bound over a distance at most `b` in either
direction across the open chain. -/
theorem rank_cutMatrix_le_of_near [NeZero q] (ψ : EuclideanSpace ℂ (Fin L → Fin q))
    {i j b K : ℕ} (hi : i ≤ L) (hj : j ≤ L) (h₁ : i ≤ j + b) (h₂ : j ≤ i + b)
    (hr : (cutMatrix (interval L 0 i) ψ).rank ≤ K) :
    (cutMatrix (interval L 0 j) ψ).rank ≤ q ^ b * K := by
  rcases le_total i j with h | h
  · have he := rank_cutMatrix_add_le ψ i (j - i) (by omega)
    rw [Nat.add_sub_of_le h] at he
    exact he.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (NeZero.one_le (n := q)) (by omega)) hr)
  · have he := rank_cutMatrix_le_add ψ j (i - j) (by omega)
    rw [Nat.add_sub_of_le h] at he
    exact he.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (NeZero.one_le (n := q)) (by omega)) hr)

/-- **Sparse truncation with a free spacing.** For some set of
internal cuts, the actual ordered truncation has bond dimension at
most `D`. It pays at most one `(2b+1)`-st of the sum of tails in the
interior. The parameter `a` can be any integer with `q^a ≤ K`. -/
theorem exists_selectedTruncation [NeZero q] (ψ : EuclideanSpace ℂ (Fin L → Fin q))
    (hψ : ‖ψ‖ = 1) {a b K D : ℕ} (ha : q ^ a ≤ K) (hb : q ^ b * K ≤ D) :
    ∃ S ⊆ Ico (a + 1) (L - a),
      IsOpenMPS L q D (fun x ↦ selectedTruncation ψ S K x) ∧
      ‖selectedTruncation ψ S K - ψ‖ ^ 2 ≤
        (∑ j ∈ Ico (a + 1) (L - a), discardedWeight ψ K j) / (2 * b + 1) := by
  obtain ⟨S, hs, hc, he⟩ :=
    exists_cover_sum_le (Ico (a + 1) (L - a)) (discardedWeight ψ K) b
  have hi : S ⊆ Ico 1 L := fun j hj ↦ mem_Ico.mpr (by
    have := mem_Ico.mp (hs hj); omega)
  obtain ⟨hr, herr⟩ := selectedTruncation_rank_error ψ hψ hi K
  refine ⟨S, hs, isOpenMPS_of_internal_cutMatrix_rank_le _ ?_, herr.trans he⟩
  intro j hj hjL
  let Φ := selectedTruncation ψ S K
  have hh : q ^ (b + a) * 1 ≤ D := by
    rw [mul_one, pow_add]
    exact (Nat.mul_le_mul_left _ ha).trans hb
  by_cases h₁ : j ≤ a + b
  · exact (rank_cutMatrix_le_of_near Φ (Nat.zero_le _) hjL.le (Nat.zero_le _)
      (by omega) (rank_cutMatrix_zero_le Φ)).trans hh
  by_cases h₂ : L ≤ j + (b + a)
  · exact (rank_cutMatrix_le_of_near Φ le_rfl hjL.le h₂
      (by omega) (rank_cutMatrix_le_one_of_le le_rfl Φ)).trans hh
  obtain ⟨k, hk, h₃, h₄⟩ := hc j (by omega) (fun i hi ↦ mem_Ico.mpr (by
    have := mem_Icc.mp hi; omega))
  exact (rank_cutMatrix_le_of_near Φ (mem_Ico.mp (hi hk)).2.le hjL.le h₃ h₄ (hr k hk)).trans hb

/-- **Sparse approximation with unit norm.** Normalizing the actual
truncation gives the same bound for the infidelity. A product state
suffices when the bound is at least one. -/
theorem exists_isOpenMPS_of_spaced_tails [NeZero q] (ψ : EuclideanSpace ℂ (Fin L → Fin q))
    (hψ : ‖ψ‖ = 1) {a b K D : ℕ} (ha : q ^ a ≤ K) (hb : q ^ b * K ≤ D) :
    ∃ χ : EuclideanSpace ℂ (Fin L → Fin q), ‖χ‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ χ x) ∧
      1 - ‖⟪χ, ψ⟫_ℂ‖ ^ 2 ≤
        (∑ j ∈ Ico (a + 1) (L - a), discardedWeight ψ K j) / (2 * b + 1) := by
  have hq := NeZero.pos q
  have hK : 0 < K := lt_of_lt_of_le (by positivity) ha
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hb
  obtain ⟨S, -, hmps, herr⟩ := exists_selectedTruncation ψ hψ ha hb
  obtain ⟨χ, hχ, hχ', h⟩ := exists_normalized_of_isOpenMPS_approximation hψ hD hmps herr
  exact ⟨χ, hχ, hχ', by linarith only [h]⟩

end TNLean.MPS.AreaLaw
