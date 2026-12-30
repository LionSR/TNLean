/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SupportCounts
public import QICLean.ManyBody.Hamiltonian.Chain.CutCommutators
import QICLean.ManyBody.Dynamics.CommutatorRecursion

/-!
# Interaction strengths at the two ends of an interval

Project estimates for the finite-range extension of Hastings, arXiv:0705.2024v4,
lines 88–96, 775–794. Use the total norm crossing a cut for propagation and
the total norm with a specified first or last site for the energy estimates.
These are separate conditions. Large one-site fields have no propagation cost.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {L q R : ℕ} {J b : ℝ}

namespace ChainSupport

/-- Left (`false`) or right (`true`) endpoint of a nonempty support. -/
def endpoint (right : Bool) (X : ChainSupport L R) : Fin L :=
  if right then X.val.max' X.property.1 else X.val.min' X.property.1

/-- Both endpoints are occupied. -/
theorem endpoint_mem (right : Bool) (X : ChainSupport L R) : X.endpoint right ∈ X.val := by
  cases right
  · exact min'_mem _ X.property.1
  · exact max'_mem _ X.property.1

/-- Fix either endpoint. All free sites lie in a one-sided window. -/
theorem card_endpoint_profile_le (P : ℕ → Prop) [DecidablePred P]
    (L R : ℕ) (right : Bool) (a : ℕ) :
    (univ.filter (fun X : ChainSupport L R ↦ (X.endpoint right).val = a ∧ P X.val.card)).card ≤
      profileCount P 1 R := by
  let W := if right then interval L (a - R) a else tailWindow L R a
  have hw : W.card ≤ R := by
    cases right
    · exact (card_tailWindow L R a).le.trans (min_le_left _ _)
    · exact (card_interval_le _ _).trans (by omega)
  refine le_trans ?_ (profileCount_mono P 1 hw)
  rw [← card_powerset_filter_profile]
  refine card_le_card_of_injOn (fun X ↦ X.val.erase (X.endpoint right)) ?_ ?_
  · intro X hX
    obtain ⟨he, hP⟩ := (mem_filter.mp hX).2
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, by rwa [card_erase_add_one (X.endpoint_mem right)]⟩
    intro x hmem
    obtain ⟨hne, hx⟩ := mem_erase.mp hmem
    have h₁ := X.property.2 _ hx _ (X.endpoint_mem right)
    have h₂ := X.property.2 _ (X.endpoint_mem right) _ hx
    cases right
    · have h₃ := X.start_le_and_le_add hx
      change X.start = a at he
      change x ≠ X.val.min' X.property.1 at hne
      unfold start at he h₃
      exact mem_interval.mpr (by omega)
    · have h₃ : x ≤ X.endpoint true := le_max' _ _ hx
      exact mem_interval.mpr (by omega)
  · intro X hX Y hY he
    have heq : X.endpoint right = Y.endpoint right :=
      Fin.ext ((mem_filter.mp hX).2.1.trans (mem_filter.mp hY).2.1.symm)
    have he' := congrArg (insert (X.endpoint right)) he
    rw [insert_erase (X.endpoint_mem right), heq, insert_erase (Y.endpoint_mem right)] at he'
    exact Subtype.ext he'

/-- There are at most `2^R` supports with one endpoint prescribed. -/
theorem card_endpoint_le (L R : ℕ) (right : Bool) (a : ℕ) :
    (univ.filter (fun X : ChainSupport L R ↦ (X.endpoint right).val = a)).card ≤ 2 ^ R := by
  simpa using card_endpoint_profile_le (fun _ ↦ True) L R right a

end ChainSupport

/-- Commutator constant for a half-chain. One term crosses the cut and one
has an endpoint in the last `R` sites of the half-chain. -/
def boundaryCommutatorConst (R : ℕ) := 2 * chainCutCount R * (R * 2 ^ R)

namespace ChainInteraction

/-- The sum of the term norms over each bond is at most `b`. -/
def HasCutBound (h : ChainInteraction L q R) (b : ℝ) : Prop :=
  ∀ j : ℕ, ∑ X ∈ ChainSupport.crossing L R j, ‖h.term X‖ ≤ b

/-- Range budget in units of the norm of one term. A sparse interaction may
use a smaller parameter than its maximum term norm. -/
structure HasRangeBudget (h : ChainInteraction L q R) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  cut : h.HasCutBound (chainCutCount R * J)
  endpoint : ∀ (right : Bool) (a : ℕ),
    ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ (X.endpoint right).val = a),
      ‖h.term X‖ ≤ (2 ^ R : ℕ) * J

variable {h : ChainInteraction L q R}

private theorem sum_norm_le (hhJ : ∀ X, ‖h.term X‖ ≤ J) (hJ : 0 ≤ J)
    {S : Finset (ChainSupport L R)} {n : ℕ} (hc : S.card ≤ n) :
    ∑ X ∈ S, ‖h.term X‖ ≤ n * J := by
  refine (sum_le_card_nsmul S _ J (fun X _ ↦ hhJ X)).trans ?_
  rw [nsmul_eq_mul]
  gcongr

/-- A termwise bound implies the range budget, uniformly in the chain length. -/
theorem hasRangeBudget_of_norm_le (h : ChainInteraction L q R) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
    (hJ : 0 ≤ J) : h.HasRangeBudget J :=
  ⟨hJ, fun j ↦ sum_norm_le hhJ hJ (ChainSupport.card_crossing_le L R j),
    fun right a ↦ sum_norm_le hhJ hJ (ChainSupport.card_endpoint_le L R right a)⟩

/-- Sharp bound on the total norm incident at a site when each term costs at most `J`. -/
theorem sum_norm_incident_le (h : ChainInteraction L q R) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
    (x : Fin L) : ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val),
      ‖h.term X‖ ≤ chainSiteCount R * J :=
  sum_norm_le hhJ (h.norm_bound_nonneg hhJ x) (ChainSupport.card_incident_le x)

/-- Group terms by the location of a chosen endpoint. -/
theorem sum_norm_of_endpoint_le (hb : 0 ≤ b) (right : Bool)
    (he : ∀ i : ℕ, ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦
      (X.endpoint right).val = i), ‖h.term X‖ ≤ b)
    {S : Finset (ChainSupport L R)} {a z n : ℕ} (hn : z - a ≤ n)
    (hs : ∀ X ∈ S, (X.endpoint right).val ∈ Ico a z) :
    ∑ X ∈ S, ‖h.term X‖ ≤ n * b := by
  rw [← sum_fiberwise_of_maps_to (g := fun X : ChainSupport L R ↦ (X.endpoint right).val)
    (t := Ico a z) hs]
  calc
    _ ≤ ∑ _i ∈ Ico a z, b := by
      refine sum_le_sum fun i _ ↦ le_trans ?_ (he i)
      exact sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (subset_univ _)) (fun _ _ _ ↦ norm_nonneg _)
    _ ≤ _ := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      gcongr

/-- A crossing term starts in the last `R` sites before the cut. -/
theorem hasCutBound_of_start (hb : 0 ≤ b)
    (he : ∀ i : ℕ, ∑ X ∈ univ.filter (fun X : ChainSupport L R ↦
      (X.endpoint false).val = i), ‖h.term X‖ ≤ b) :
    h.HasCutBound (R * b) := by
  intro j
  refine sum_norm_of_endpoint_le hb false he (a := j - R) (z := j) (by omega) ?_
  intro X hX
  obtain ⟨⟨x, hx, hxj⟩, y, hy, hyj⟩ := ChainSupport.mem_crossing.mp hX
  have := X.start_le_and_le_add hx
  have := X.start_le_and_le_add hy
  exact mem_Ico.mpr (show j - R ≤ X.start ∧ X.start < j by omega)

namespace HasRangeBudget

/-- Bound a collection by the number of possible positions of an endpoint. -/
theorem sum_norm_of_endpoint (hb : h.HasRangeBudget J) (right : Bool)
    {S : Finset (ChainSupport L R)} {a z n : ℕ} (hn : z - a ≤ n)
    (hs : ∀ X ∈ S, (X.endpoint right).val ∈ Ico a z) :
    ∑ X ∈ S, ‖h.term X‖ ≤ (n * 2 ^ R : ℕ) * J := by
  rw [Nat.cast_mul, mul_assoc]
  have := hb.nonneg
  exact sum_norm_of_endpoint_le (by positivity) right (hb.endpoint right) hn hs

/-- The buffer contains only terms starting in an interval of length at most `2m+R`. -/
theorem buffer_le (hb : h.HasRangeBudget J) (j m : ℕ) :
    ‖h.partialHamiltonian (cutBufferSupports L R j m)‖ ≤
      ((2 * m + R) * 2 ^ R : ℕ) * J := by
  refine (norm_sum_le _ _).trans (hb.sum_norm_of_endpoint false
    (a := j - m - R) (z := j + m) (by omega) ?_)
  intro X hX
  obtain ⟨x, hx, hn⟩ := not_subset.mp (mem_filter.mp hX).2.2
  have h₁ := mem_interval.mp (subset_window_of_mem_cutBufferSupports hX (X.endpoint_mem false))
  have h₂ : X.endpoint false ≤ x := min'_le _ _ hx
  rw [mem_interval] at hn
  rw [mem_Ico]
  omega

/-- Centering costs at most a factor of two in operator norm. -/
theorem centered_buffer_le (hb : h.HasRangeBudget J) {ψ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hψ : ‖ψ‖ = 1) (j m : ℕ) :
    ‖centeredObservable ψ (h.partialHamiltonian (cutBufferSupports L R j m))‖ ≤
      2 * (((2 * m + R) * 2 ^ R : ℕ) * J) :=
  (norm_centeredObservable_le (norm_pos_iff.mp (by rw [hψ]; exact one_pos)) _).trans
    (mul_le_mul_of_nonneg_left (hb.buffer_le j m) zero_le_two)


private theorem norm_inner_le (hb : h.HasRangeBudget J) (D : Finset (Fin L)) (right : Bool)
    (j a z : ℕ) (hn : z - a ≤ R)
    (he : crossingTerms (fun X : ChainSupport L R ↦ X.val) D = ChainSupport.crossing L R j)
    (hw : ∀ X ∈ ChainSupport.crossing L R j, ∀ Y : ChainSupport L R, Y.val ⊆ D →
      ¬Disjoint Y.val X.val → (Y.endpoint right).val ∈ Ico a z) :
    ‖h.hamiltonian * h.partialHamiltonian (univ.filter fun X ↦ X.val ⊆ D) -
        h.partialHamiltonian (univ.filter fun X ↦ X.val ⊆ D) * h.hamiltonian‖ ≤
      boundaryCommutatorConst R * J ^ 2 := by
  have := hb.nonneg
  rw [h.commutator_partialHamiltonian_inner_eq_sum, he]
  let w := (↑(R * 2 ^ R : ℕ) : ℝ) * J
  calc
    _ ≤ ∑ X ∈ ChainSupport.crossing L R j, 2 * w * ‖h.term X‖ := by
      refine norm_sum_le_of_le _ fun X hX ↦ ?_
      rw [h.term_commutator_partialHamiltonian_eq]
      let S := (univ.filter fun Y : ChainSupport L R ↦ Y.val ⊆ D).filter
        fun Y ↦ ¬Disjoint Y.val X.val
      have hs : ∑ Y ∈ S, ‖h.term Y‖ ≤ w := hb.sum_norm_of_endpoint right hn fun Y hY ↦
        hw X hX Y (mem_filter.mp (mem_filter.mp hY).1).2 (mem_filter.mp hY).2
      refine le_trans (norm_sum_le_of_le S (fun Y _ ↦
        norm_commutator_le (h.term X) (h.term Y))) ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      gcongr
    _ = 2 * w * ∑ X ∈ ChainSupport.crossing L R j, ‖h.term X‖ :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * w * (chainCutCount R * J) :=
      mul_le_mul_of_nonneg_left (hb.cut j) (by unfold w; positivity)
    _ = _ := by unfold w boundaryCommutatorConst; push_cast; ring

/-- The last site of a contributing inner term on the left is within `R` of the cut. -/
theorem commutator_left_le (hb : h.HasRangeBudget J) (j m : ℕ) :
    ‖h.hamiltonian * h.partialHamiltonian (cutLeftSupports L R j m) -
        h.partialHamiltonian (cutLeftSupports L R j m) * h.hamiltonian‖ ≤
      boundaryCommutatorConst R * J ^ 2 := by
  refine hb.norm_inner_le (interval L 0 (j - m)) true (j - m) (j - m - R) (j - m)
    (by omega) rfl ?_
  intro X hX Y hY hXY
  obtain ⟨x, hx, hxj⟩ := (ChainSupport.mem_crossing.mp hX).2
  obtain ⟨y, hy, hyX⟩ := not_disjoint_iff.mp hXY
  have h₁ := X.property.2 _ hyX _ hx
  have h₂ : y ≤ Y.endpoint true := le_max' _ _ hy
  have h₃ := mem_interval.mp (hY (Y.endpoint_mem true))
  rw [mem_Ico]
  omega

/-- The first site of a contributing inner term on the right is within `R` of the cut. -/
theorem commutator_right_le (hb : h.HasRangeBudget J) (j m : ℕ) :
    ‖h.hamiltonian * h.partialHamiltonian (cutRightSupports L R j m) -
        h.partialHamiltonian (cutRightSupports L R j m) * h.hamiltonian‖ ≤
      boundaryCommutatorConst R * J ^ 2 := by
  refine hb.norm_inner_le (interval L (j + m) L) false (j + m) (j + m) (j + m + R)
    (by omega) ?_ ?_
  · rw [← compl_interval_zero, crossingTerms_compl]; rfl
  intro X hX Y hY hXY
  obtain ⟨x, hx, hxj⟩ := (ChainSupport.mem_crossing.mp hX).1
  obtain ⟨y, hy, hyX⟩ := not_disjoint_iff.mp hXY
  have h₁ := X.property.2 _ hx _ hyX
  have h₂ : Y.endpoint false ≤ y := min'_le _ _ hy
  have h₃ := mem_interval.mp (hY (Y.endpoint_mem false))
  rw [mem_Ico]
  omega

/-- Both boundaries of a buffer contribute. -/
theorem commutator_buffer_le (hb : h.HasRangeBudget J) (j m : ℕ) :
    ‖h.hamiltonian * h.partialHamiltonian (cutBufferSupports L R j m) -
        h.partialHamiltonian (cutBufferSupports L R j m) * h.hamiltonian‖ ≤
      2 * (boundaryCommutatorConst R * J ^ 2) := by
  rw [h.commutator_partialHamiltonian_cutBufferSupports_eq, norm_neg, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb.commutator_left_le j m)
    (hb.commutator_right_le j m))

end HasRangeBudget
end ChainInteraction
end ManyBody
